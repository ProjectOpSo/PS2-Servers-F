#!/usr/bin/env python3
# PS2 Servers SMBv1 server -- a tiny, dependency-free SMB1/CIFS server that Open-PS2-Loader
# (and forks) can browse + read games from, so SMB keeps working on hosts where the OS has
# disabled SMBv1 / removed NTLMv1 (Windows 11 24H2/25H2). It speaks "NT LM 0.12" itself and
# accepts GUEST logons, so it bypasses the host's SMB stack entirely: OPL connects to THIS
# program on a custom TCP port (OPL's "SMB Port" field), not to Windows' own SMB service.
#
# Pure Python 3 stdlib (socket/struct/threading/os/argparse/time). No third-party deps, so it
# runs as a bare `.py` with zero antivirus false-positives. Protocol constants/offsets were
# authored from MS-CIFS and Open-PS2-Loader's own cdvdman/smb.h -- no third-party code copied.
#
#   python smbserver_opl.py --share games=D:/PS2Games
#   then in OPL: SMB IP = this PC's LAN IP, SMB Port = 1111 (the printed port), Share = games,
#   User = guest, Password = blank. Writable by default (OPL saves + VMC-on-SMB); pass --read-only to lock.
#
#   Optional: --enable-compression serves Game.chd / Game.cso as a read-only Game.iso, decoded by
#   the UDPFS server's compressed_iso package (imported only when the option is given, so a
#   default run stays standard-library only). Idea and first version: snapsapnap2 (PR #308).
#
# License: same as the surrounding PS2 Servers project.

import argparse
from collections import OrderedDict
import hmac
import os
import socket
import stat
import struct
import sys
import threading
import time

# --------------------------------------------------------------------------------------------
# SMB1 / CIFS constants (authored from MS-CIFS + cdvdman/smb.h, all little-endian on the wire)
# --------------------------------------------------------------------------------------------
SMB_MAGIC = b"\xffSMB"

# Commands
SMB_COM_CREATE_DIRECTORY = 0x00
SMB_COM_DELETE_DIRECTORY = 0x01
SMB_COM_CLOSE = 0x04
SMB_COM_DELETE = 0x06
SMB_COM_RENAME = 0x07
SMB_COM_CHECK_DIRECTORY = 0x10
SMB_COM_QUERY_INFORMATION_DISK = 0x80
SMB_COM_TRANSACTION = 0x25
SMB_COM_ECHO = 0x2B
SMB_COM_OPEN_ANDX = 0x2D
SMB_COM_READ_ANDX = 0x2E
SMB_COM_WRITE_ANDX = 0x2F
SMB_COM_TRANS2 = 0x32
SMB_COM_TREE_DISCONNECT = 0x71
SMB_COM_NEGOTIATE = 0x72
SMB_COM_SESSION_SETUP_ANDX = 0x73
SMB_COM_LOGOFF_ANDX = 0x74
SMB_COM_TREE_CONNECT_ANDX = 0x75
SMB_COM_NT_CREATE_ANDX = 0xA2
SMB_COM_NONE = 0xFF  # AndX terminator: we never chain replies

# NTSTATUS values we use (only those whose bits 8..15 are zero, so the lossy
# ErrorClass/ErrorCode split OPL reconstructs as Eclass|(Ecode<<16) is exact)
STATUS_SUCCESS = 0x00000000
STATUS_NOT_IMPLEMENTED = 0xC0000002
STATUS_ACCESS_DENIED = 0xC0000022
STATUS_OBJECT_NAME_NOT_FOUND = 0xC0000034
STATUS_OBJECT_NAME_COLLISION = 0xC0000035
STATUS_SHARING_VIOLATION = 0xC0000043
STATUS_LOGON_FAILURE = 0xC000006D

# NEGOTIATE response capabilities. UNICODE deliberately OFF so every string stays ASCII/OEM --
# that keeps the whole server single-byte and avoids the large UTF-16 surface (smbman supports
# the non-unicode branch fully).
CAP_LARGE_FILES = 0x00000008
CAP_NT_SMBS = 0x00000010
CAP_STATUS32 = 0x00000040
CAP_LARGE_READX = 0x00004000
SERVER_CAPS = CAP_NT_SMBS | CAP_STATUS32 | CAP_LARGE_FILES | CAP_LARGE_READX

# Header Flags2: KNOWS_LONG_NAMES | 32BIT_STATUS (NO unicode bit 0x8000)
FLAGS2 = 0x4001
FLAGS1_REPLY = 0x80  # SERVER_TO_REDIR

# Ext file attributes
ATTR_NORMAL = 0x80
ATTR_DIRECTORY = 0x10

# NT_CREATE_ANDX CreateDisposition values. These are not bit flags.
FILE_SUPERSEDE = 0x00000000
FILE_OPEN = 0x00000001
FILE_CREATE = 0x00000002
FILE_OPEN_IF = 0x00000003
FILE_OVERWRITE = 0x00000004
FILE_OVERWRITE_IF = 0x00000005

# NT_CREATE_ANDX CreateAction response values.
FILE_SUPERSEDED = 0x00000000
FILE_OPENED = 0x00000001
FILE_CREATED = 0x00000002
FILE_OVERWRITTEN = 0x00000003

# CreateOptions bits used here.
FILE_DIRECTORY_FILE = 0x00000001

# TRANS2 subcommands
TRANS2_FIND_FIRST2 = 0x01
TRANS2_FIND_NEXT2 = 0x02
TRANS2_QUERY_PATH_INFORMATION = 0x05

# FIND info level
SMB_FIND_FILE_BOTH_DIRECTORY_INFO = 0x0104
SMB_QUERY_FILE_BASIC_INFO = 0x0101
SMB_QUERY_FILE_STANDARD_INFO = 0x0102

VERBOSE = False

# --------------------------------------------------------------------------------------------
# Optional: CHD/CSO served as plain .iso (--enable-compression, off by default)
# --------------------------------------------------------------------------------------------
# Reuses the UDPFS server's decoders and extension table, exactly as the HTTP
# server does, so there is one implementation of each format and one place that
# decides which formats this PC can decode. Nothing is imported unless the
# option is given: the default run stays standard-library only and sends the
# same bytes it always has. ZSO is never decoded here, because OPL decodes ZSO
# itself above the device layer, so it already works over SMB untouched.
_NATIVE_ON_CONSOLE = (".zso", ".ziso")


def load_compression():
    """(extensions, get_info, open_image) for the formats this PC can decode,
    or None with the reason. Never raises."""
    here = os.path.dirname(os.path.abspath(__file__))
    udpfs_dir = os.path.join(os.path.dirname(here), "udpfs_server")
    try:
        if os.path.isdir(udpfs_dir) and udpfs_dir not in sys.path:
            sys.path.insert(0, udpfs_dir)
        from udpfs_server import COMPRESSED_EXTENSIONS, get_compressed_info, open_compressed
    except Exception as exc:  # a broken tree or a missing module
        return None, "the UDPFS decoders could not be loaded (%s: %s)" % (type(exc).__name__, exc)
    exts = tuple(e for e in COMPRESSED_EXTENSIONS if e not in _NATIVE_ON_CONSOLE)
    if not exts:
        return None, "no decodable format is available on this PC"
    return (exts, _cached_info_getter(get_compressed_info), _bounded_opener(open_compressed)), ""


def _cached_info_getter(get_compressed_info):
    """Bounded LRU cache for compressed image metadata keyed by (path, mtime_ns, size)."""
    cache = OrderedDict()
    lock = threading.Lock()
    max_entries = 2048

    def get_info(path):
        try:
            st = os.stat(path)
        except OSError:
            return None
        key = (path, st.st_mtime_ns, st.st_size)
        with lock:
            cached = cache.get(key)
            if cached is not None:
                cache.move_to_end(key)
                return cached
        info = get_compressed_info(path)
        with lock:
            cache[key] = info
            cache.move_to_end(key)
            while len(cache) > max_entries:
                cache.popitem(last=False)
        return info

    return get_info


# Decoded blocks are kept per open handle, so a header claiming huge blocks
# would make every open hold that much memory, and on a writable share any
# client can upload such a header. Real images use small blocks (CSO 2-16 KiB,
# chdman's default hunks are under 20 KiB), so anything above 1 MiB is refused.
_MAX_IMAGE_BLOCK = 1024 * 1024
_IMAGE_CACHE_BLOCKS = 16


def _bounded_opener(open_compressed):
    def open_image(path):
        image = open_compressed(path, _IMAGE_CACHE_BLOCKS)
        if image is not None and not 0 < image.block_size <= _MAX_IMAGE_BLOCK:
            image.close()
            raise ValueError("block size %d is above the %d-byte limit"
                             % (image.block_size, _MAX_IMAGE_BLOCK))
        return image
    return open_image


def log(*a):
    if VERBOSE:
        print("  [smb]", *a, file=sys.stderr, flush=True)


def activity(*args):
    """Session diagnostics are visible without per-request verbose logging."""
    print("  [smb]", *args, file=sys.stderr, flush=True)


def to_filetime(unix_ts):
    """Windows FILETIME: 100ns ticks since 1601-01-01 UTC."""
    if unix_ts <= 0:
        return 0
    return int(unix_ts * 10_000_000) + 116444736000000000


# --------------------------------------------------------------------------------------------
# NetBIOS-over-TCP (direct-TCP) session framing: 4-byte header, the ONLY big-endian field.
# byte0 = 0x00 (session message); bytes1-3 = 24-bit BE length of the SMB message that follows.
# --------------------------------------------------------------------------------------------
def send_msg(sock, smb_msg):
    # Send the 4-byte NetBIOS framing header and SMB payload in one call
    sock.sendall(b"\x00" + len(smb_msg).to_bytes(3, "big") + smb_msg)


def _recv_exact(sock, n):
    # Preallocate exact target buffer and read directly via memoryview
    buf = bytearray(n)
    view = memoryview(buf)
    pos = 0
    while pos < n:
        read = sock.recv_into(view[pos:], n - pos)
        if not read:
            return None
        pos += read
    return bytes(buf)


def recv_msg(sock):
    """Return the next SMB message bytes, or b"" for a keep-alive, or None on EOF."""
    hdr = _recv_exact(sock, 4)
    if hdr is None:
        return None
    length = int.from_bytes(hdr[1:4], "big")
    if hdr[0] != 0x00:
        # Session keep-alive / other: consume any body, signal "ignore".
        if length:
            _recv_exact(sock, length)
        return b""
    if length == 0:
        return b""
    return _recv_exact(sock, length)


# --------------------------------------------------------------------------------------------
# SMB header (fixed 32 bytes, little-endian). The 32-bit NTSTATUS is written as
# ErrorClass(byte5) = status&0xff, reserved(byte6)=0, ErrorCode(bytes7-8) = status>>16.
# --------------------------------------------------------------------------------------------
def pack_header(cmd, status, tid, pid, uid, mid):
    h = bytearray(32)
    h[0:4] = SMB_MAGIC
    h[4] = cmd
    h[5] = status & 0xFF
    h[6] = 0
    struct.pack_into("<H", h, 7, (status >> 16) & 0xFFFF)
    h[9] = FLAGS1_REPLY
    struct.pack_into("<H", h, 10, FLAGS2)
    struct.pack_into("<H", h, 24, tid & 0xFFFF)
    struct.pack_into("<H", h, 26, pid & 0xFFFF)
    struct.pack_into("<H", h, 28, uid & 0xFFFF)
    struct.pack_into("<H", h, 30, mid & 0xFFFF)
    return bytes(h)


class Req:
    """Parsed request header + raw message (for body parsing)."""

    __slots__ = ("cmd", "tid", "pid", "uid", "mid", "msg", "wordcount", "params", "data")

    def __init__(self, msg):
        self.msg = msg
        self.cmd = msg[4]
        self.tid, self.pid, self.uid, self.mid = struct.unpack_from("<HHHH", msg, 24)
        # Generic body: WordCount(1) + Params(WordCount*2) + ByteCount(2) + Data
        wc = msg[32]
        self.wordcount = wc
        param_end = 33 + wc * 2
        self.params = msg[33:param_end]
        bc = struct.unpack_from("<H", msg, param_end)[0] if param_end + 2 <= len(msg) else 0
        data_start = param_end + 2
        self.data = msg[data_start : data_start + bc]


def build_body(params, data):
    return bytes([len(params) // 2]) + params + struct.pack("<H", len(data)) + data


# --------------------------------------------------------------------------------------------
# Share + path handling
# --------------------------------------------------------------------------------------------
class Share:
    def __init__(self, name, root):
        self.name = name
        # realpath, not abspath: the root itself is commonly reached through a
        # symlink (/home/user/games -> /mnt/disk2/games), and if the root is not
        # already resolved then every containment test below compares against
        # the wrong string.
        self.root = os.path.realpath(root)
        self._resolve_cache = OrderedDict()
        self._cache_lock = threading.Lock()
        self._max_cache = 4096

    def invalidate_cache(self):
        # Clear cached path resolutions after mutations that may change symlinks or entries
        with self._cache_lock:
            self._resolve_cache.clear()

    def resolve(self, smb_path):
        """Map an SMB path ('\\dir\\file' or '/dir/file') under the share root, blocking escapes.
        Returns an absolute local path, or None if it would escape the share.
        """
        with self._cache_lock:
            if smb_path in self._resolve_cache:
                cached = self._resolve_cache[smb_path]
                self._resolve_cache.move_to_end(smb_path)
                return cached

        p = smb_path.replace("\\", "/").lstrip("/")
        full = os.path.realpath(os.path.join(self.root, p))
        resolved = full if self._inside(full) else None

        with self._cache_lock:
            self._resolve_cache[smb_path] = resolved
            self._resolve_cache.move_to_end(smb_path)
            while len(self._resolve_cache) > self._max_cache:
                self._resolve_cache.popitem(last=False)
        return resolved

    def compressed_source(self, local, exts):
        """For a resolved 'X.iso' that does not exist, the real path of an
        'X.chd' / 'X.cso' beside it (first in `exts` order), else None.
        """
        folder, base = os.path.split(local)
        if not exts or not base.lower().endswith(".iso") or len(base) <= 4:
            return None
        stem = base[:-4]
        for ext in exts:
            candidate = os.path.join(folder, stem + ext)
            if os.path.isfile(candidate):
                real = os.path.realpath(candidate)
                if self._inside(real):
                    return real
        try:
            with os.scandir(folder) as it:
                names = [e.name for e in it]
        except OSError:
            return None
        by_ext = {}
        for n in names:
            n_stem, n_ext = os.path.splitext(n)
            if n_stem == stem and n_ext.lower() in exts:
                by_ext.setdefault(n_ext.lower(), n)
        for ext in exts:
            if ext in by_ext:
                real = os.path.realpath(os.path.join(folder, by_ext[ext]))
                if self._inside(real) and os.path.isfile(real):
                    return real
        return None

    def _inside(self, real):
        """True if a resolved path is the share root or beneath it."""
        if real == self.root:
            return True
        try:
            return os.path.commonpath([real, self.root]) == self.root
        except ValueError:
            return False


class OpenFile:
    __slots__ = ("path", "fh", "wfh", "is_dir", "size", "diagnostic_reported", "compressed", "writable", "_io_lock")

    def __init__(self, path, is_dir, open_image=None, writable=False):
        self.path = path
        self.diagnostic_reported = False
        self.is_dir = is_dir
        self.compressed = open_image is not None
        self.writable = writable and not self.compressed and not is_dir
        self.fh = None
        self.wfh = None
        self._io_lock = threading.Lock()
        if self.compressed:
            # path is the .chd/.cso itself. The decoder is per open, so
            # connections never share decoder state; it is read-only.
            self.fh = open_image(path)
            if self.fh is None:
                raise OSError("no decoder for %r" % path)
            self.size = self.fh.uncompressed_size
            return
        self.size = 0 if is_dir else os.path.getsize(path)
        if not is_dir:
            self.fh = open(path, "rb", buffering=0)
            if self.writable:
                self.wfh = open(path, "r+b", buffering=0)

    def read_at(self, offset, requested):
        with self._io_lock:
            self.fh.seek(offset)
            if self.compressed:
                return self.fh.read(requested)
            chunk = self.fh.read(requested)
            while chunk and len(chunk) < requested:
                more = self.fh.read(requested - len(chunk))
                if not more:
                    break
                chunk += more
            return chunk

    def write_at(self, offset, payload):
        with self._io_lock:
            if self.wfh is None:
                self.wfh = open(self.path, "r+b", buffering=0)
            self.wfh.seek(offset)
            self.wfh.write(payload)
            end_pos = offset + len(payload)
            if end_pos > self.size:
                self.size = end_pos

    def close(self):
        with self._io_lock:
            for handle in (self.fh, self.wfh):
                if handle:
                    try:
                        handle.close()
                    except OSError:
                        pass
            self.fh = None
            self.wfh = None


def _compressed_exts(conn):
    c = conn.server.compression
    return c[0] if c else ()


def _open_compressed_file(conn, src, name):
    """OpenFile for a .chd/.cso served as .iso, or None after a warning."""
    try:
        return OpenFile(src, is_dir=False, open_image=conn.server.compression[2])
    except Exception as exc:  # corrupt header, decoder missing, unreadable file
        conn.warning("compressed open failed for %r: %s: %s" % (name, type(exc).__name__, exc))
        return None


class Conn:
    """Per-connection state for one PS2 TCP session."""

    def __init__(self, server):
        self.server = server
        self.uid = 0
        self.next_fid = 0x1000
        self.next_tid = 0x0001
        self.next_sid = 0x0001
        self.trees = {}  # tid -> Share or "IPC"
        self.files = {}  # fid -> OpenFile
        self.searches = {}  # sid -> (entries list, cursor)
        self.peer = "unknown"
        self.peer_ip = "unknown"
        self.started = self.sample_time = time.monotonic()
        self.requests = self.reads = self.writes = self.bytes_read = self.errors = 0
        self.short_reads = self.slow_reads = self.slow_sends = 0
        self.sample_bytes = 0
        self.max_disk_ms = self.max_send_ms = 0.0
        self.last_warning = float("-inf")
        self.last_read = None
        self.smb2_requests = self.smb2_errors = 0
        self.smb2_dialect = "SMB2/3"
        self.logged_on = False

    def warning(self, message):
        # Bound repeated error/slow-read output; counters still include every event.
        now = time.monotonic()
        if now - self.last_warning >= 5.0:
            activity(self.peer, message)
            self.last_warning = now

    def record_read(self, fid, of, offset, requested, length, elapsed):
        self.reads += 1
        self.bytes_read += length
        disk_ms = elapsed * 1000.0
        if disk_ms > self.max_disk_ms:
            self.max_disk_ms = disk_ms
        expected = min(requested, max(0, of.size - offset))
        short = length < expected
        slow = elapsed >= 0.250
        if not of.diagnostic_reported or short or slow:
            details = (f"fid={fid} file={os.path.basename(of.path)!r} offset={offset} "
                       f"requested={requested} returned={length} disk_ms={disk_ms:.1f}")
        if not of.diagnostic_reported:
            activity(self.peer, "reading", details, f"size={of.size}")
            of.diagnostic_reported = True
        if short:
            self.short_reads += 1
            self.warning("SHORT READ " + details)
        if slow:
            self.slow_reads += 1
            self.warning("SLOW DISK READ " + details)

    def summary(self, final=False):
        now = time.monotonic()
        interval = now - self.sample_time
        if not final and interval < 5.0:
            return
        rate = (self.bytes_read - self.sample_bytes) / max(interval, 0.001) / 1048576
        if self.smb2_requests:
            activity(self.peer, self.smb2_dialect, "final" if final else "activity",
                     f"requests={self.smb2_requests} errors={self.smb2_errors}")
        if self.requests or self.reads:
            self.smb1_summary(now, rate, final)
        self.sample_time, self.sample_bytes = now, self.bytes_read
        self.max_disk_ms = self.max_send_ms = 0.0

    def smb1_summary(self, now, rate, final):
        activity(self.peer, "SMBv1", "final" if final else "activity",
                 f"uptime={now-self.started:.0f}s requests={self.requests} reads={self.reads} writes={self.writes} "
                 f"MiB={self.bytes_read/1048576:.2f} rate={rate:.2f}MiB/s "
                 f"files={len(self.files)} searches={len(self.searches)} errors={self.errors} "
                 f"short={self.short_reads} slow_disk={self.slow_reads} slow_send={self.slow_sends} "
                 f"disk_max_ms={self.max_disk_ms:.1f} send_max_ms={self.max_send_ms:.1f}")

    def send(self, message):
        started = time.monotonic()
        try:
            send_msg(self.sock, message)
        finally:
            elapsed = time.monotonic() - started
            elapsed_ms = elapsed * 1000.0
            if elapsed_ms > self.max_send_ms:
                self.max_send_ms = elapsed_ms
            if elapsed >= 0.250:
                self.slow_sends += 1
                self.warning(f"SLOW RESPONSE SEND duration_ms={elapsed_ms:.1f}")
        self.summary()

    def alloc_fid(self):
        self.next_fid = (self.next_fid + 1) & 0xFFFF or 0x1000
        return self.next_fid

    def alloc_tid(self):
        self.next_tid = (self.next_tid + 1) & 0xFFFF or 0x0001
        return self.next_tid

    def alloc_sid(self):
        self.next_sid = (self.next_sid + 1) & 0xFFFF or 0x0001
        return self.next_sid

    def cleanup(self):
        for f in self.files.values():
            f.close()
        self.files.clear()
        self.searches.clear()


# --------------------------------------------------------------------------------------------
SMB2_MAGIC = b"\xfeSMB"


def pack_smb2_hdr(cmd, status=0, flags=0x00000001, message_id=0, session_id=0, async_id=0, credits=1):
    return struct.pack(
        "<4sHHIIHIIQQQ16s",
        SMB2_MAGIC,
        64,             # StructureSize
        0,              # CreditCharge
        status,         # Status
        cmd,            # Command
        credits,        # Credits
        flags,          # Flags (0x01 = SERVER_TO_REDIR)
        0,              # NextCommand
        message_id,     # MessageId
        async_id,       # AsyncId
        session_id,     # SessionId
        b"\x00" * 16    # Signature
    )


class Smb2Req:
    def __init__(self, msg):
        (self.magic, self.struct_size, self.credit_charge, self.status,
         self.cmd, self.credits, self.flags, self.next_cmd,
         self.message_id, self.async_id, self.session_id, self.sig) = struct.unpack_from("<4sHHIIHIIQQQ16s", msg, 0)
        self.body = msg[64:]


def h2_negotiate(conn, r, smb_version=2):
    dialect = 0x0300 if smb_version == 3 else 0x0202
    blob = b"\x60\x09\x06\x07\x2b\x06\x01\x04\x01\x82\x37\x02\x02\x0a"
    params = struct.pack(
        "<HHH16sIIIIQQHHH",
        65,             # StructureSize
        0x0001,         # SecurityMode
        dialect,        # DialectRevision
        b"\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10",
        0x00000001,     # Capabilities
        65536,          # MaxTransactSize
        65536,          # MaxReadSize
        65536,          # MaxWriteSize
        0,              # SystemTime
        0,              # ServerStartTime
        128,            # SecurityBufferOffset
        len(blob),      # SecurityBufferLength
        0               # Reserved
    )
    return params + blob, STATUS_SUCCESS


def h2_session_setup(conn, r):
    if conn.uid == 0:
        conn.uid = 0x0000000100000001
    body = struct.pack(
        "<HHHH",
        9,              # StructureSize
        0x0001,         # SessionFlags (IS_GUEST)
        0,              # SecurityBufferOffset
        0               # SecurityBufferLength
    )
    return body, STATUS_SUCCESS


def h2_tree_connect(conn, r):
    body = struct.pack(
        "<BBII",
        16,             # StructureSize
        0x01,           # ShareType DISK
        0,              # Reserved
        0x00000030,     # ShareFlags
        0x000f001f      # MaximalAccess
    )
    return body, STATUS_SUCCESS


def h2_create(conn, r):
    file_id = b"\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00"
    body = struct.pack(
        "<BBIQQQQQQII16sII",
        89,             # StructureSize
        0x00,           # OplockLevel
        0x00000001,     # CreateAction
        0, 0, 0, 0, 0, 0,
        0x00000020,     # FileAttributes
        0,              # Reserved
        file_id,        # FileId
        0, 0
    )
    return body, STATUS_SUCCESS


def h2_read(conn, r):
    data = b""
    data_offset = 80
    hdr = struct.pack("<BBIBI", 16, data_offset, len(data), 0, 0)
    return hdr + data, STATUS_SUCCESS


def h2_write(conn, r):
    hdr = struct.pack("<HHII", 17, 0, 0, 0)
    return hdr, STATUS_SUCCESS


def h2_close(conn, r):
    body = struct.pack("<HHQQQQQI", 60, 0, 0, 0, 0, 0, 0, 0, 0)
    return body, STATUS_SUCCESS


def h2_echo(conn, r):
    body = struct.pack("<HH", 4, 0)
    return body, STATUS_SUCCESS


def h2_generic_ok(conn, r):
    return struct.pack("<HH", 4, 0), STATUS_SUCCESS


SMB2_HANDLERS = {
    0x0000: h2_negotiate,
    0x0001: h2_session_setup,
    0x0002: h2_generic_ok,
    0x0003: h2_tree_connect,
    0x0004: h2_generic_ok,
    0x0005: h2_create,
    0x0006: h2_close,
    0x0008: h2_read,
    0x0009: h2_write,
    0x0012: h2_echo,
}


def h_negotiate(conn, r):
    dialects = []
    d = r.data
    i = 0
    while i < len(d):
        if d[i] == 0x02:
            end = d.index(0, i + 1) if 0 in d[i + 1 :] else len(d)
            dialects.append(d[i + 1 : end].decode("ascii", "ignore"))
            i = end + 1
        else:
            i += 1

    ver = getattr(conn.server, "smb_version", 1)
    if ver in (2, 3):
        smb2_idx = None
        for smb2_name in ("SMB 2.002", "SMB 2.??? ", "2.002", "2.10"):
            if smb2_name in dialects:
                smb2_idx = dialects.index(smb2_name)
                break
        if smb2_idx is not None:
            params = struct.pack(
                "<HBHHIIIIqHB",
                smb2_idx,       # DialectIndex
                0x02,           # SecurityMode (SMB2 multi-protocol)
                1, 1, 65535, 65536, 0, SERVER_CAPS, 0, 0, 0
            )
            return params, b"WORKGROUP\x00", STATUS_SUCCESS

    try:
        idx = dialects.index("NT LM 0.12")
    except ValueError:
        idx = 0
    # 17-word (34-byte) NT LM 0.12 response. WordCount MUST be exactly 17 or OPL retries forever.
    params = struct.pack(
        "<HBHHIIIIqHB",
        idx,            # DialectIndex
        0x00,           # SecurityMode = share-level + plaintext  => guest path, no challenge
        1,              # MaxMpxCount
        1,              # MaxNumberVcs
        65535,          # MaxBufferSize (>= OPL's 8192)
        65536,          # MaxRawSize
        0,              # SessionKey (OPL echoes it back)
        SERVER_CAPS,    # Capabilities (unicode OFF)
        0,              # SystemTime (FILETIME; 0 is fine)
        0,              # ServerTimeZone
        0,              # EncryptionKeyLength = 0  => no challenge, plaintext/guest
    )
    data = b"WORKGROUP\x00"  # PrimaryDomain (OEM); OPL copies+re-sends it
    return params, data, STATUS_SUCCESS


def _parse_session_setup(r):
    """(account, password) from SESSION_SETUP_ANDX. Either may be empty."""
    if r.wordcount < 13:
        return "", ""
    ansi_len, uni_len = struct.unpack_from("<HH", r.params, 14)
    d = r.data
    at = 0
    ansi_pw = d[at:at + ansi_len]
    at += ansi_len
    uni_pw = d[at:at + uni_len]
    at += uni_len
    end = d.index(0, at) if 0 in d[at:] else len(d)
    account = d[at:end].decode("ascii", "ignore")
    password = ansi_pw.rstrip(b"\x00").decode("ascii", "ignore")
    if not password and uni_pw:
        password = uni_pw.decode("utf-16-le", "ignore").rstrip("\x00")
    return account, password


def h_session_setup(conn, r):
    """Guest by default; a real check only when credentials are configured."""
    users = getattr(conn.server, "users", None)
    action = 0x0001                                   # logged on as guest
    if users:
        account, password = _parse_session_setup(r)
        expected = users.get(account.casefold())
        if expected is None or not hmac.compare_digest(
                password.encode("utf-8"), expected.encode("utf-8")):
            log("session setup refused for account %r" % account)
            conn.logged_on = False
            return None, None, STATUS_LOGON_FAILURE
        action = 0x0000                               # a real account, not guest
        log("session setup accepted for account %r" % account)

    conn.logged_on = True
    if conn.uid == 0:
        conn.uid = 0x0800
    params = struct.pack("<BBHH", SMB_COM_NONE, 0, 0, action)  # AndX none
    data = b"OPLSMB\x00OPLSMB\x00"  # NativeOS, NativeLanMan (ignored by OPL)
    return params, data, STATUS_SUCCESS, conn.uid  # 4-tuple => override UID in header


def _parse_treeconnect_path(r):
    if r.wordcount >= 4:
        pwlen = struct.unpack_from("<H", r.params, 6)[0]
    else:
        pwlen = 1
    d = r.data
    off = pwlen  # skip the share-level password (1 byte in guest mode)
    end = d.index(0, off) if 0 in d[off:] else len(d)
    path = d[off:end].decode("ascii", "ignore")
    return path.replace("/", "\\").rstrip("\\").split("\\")[-1]


def h_tree_connect(conn, r):
    share_name = _parse_treeconnect_path(r)
    tid = conn.alloc_tid()
    if share_name.upper() == "IPC$":
        conn.trees[tid] = "IPC"
        service = b"IPC\x00"
    else:
        sh = conn.server.shares.get(share_name) or conn.server.shares.get(share_name.lower())
        if sh is None:
            if len(conn.server.shares) == 1:
                sh = next(iter(conn.server.shares.values()))
            else:
                return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        conn.trees[tid] = sh
        service = b"A:\x00"
    log("tree connect", share_name, "-> tid", tid)
    params = struct.pack("<BBHH", SMB_COM_NONE, 0, 0, 0x0001)  # AndX none, OptionalSupport
    data = service + b"NTFS\x00"
    return params, data, STATUS_SUCCESS, None, tid  # 5-tuple => override TID in header


def _share_for_tid(conn, r):
    t = conn.trees.get(r.tid)
    return t if isinstance(t, Share) else None


def h_open_andx(conn, r):
    # In-game ISO open (and smbman fallback). Filename is an ASCII z-string in the data.
    sh = _share_for_tid(conn, r)
    if sh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    d = r.data
    end = d.index(0) if 0 in d else len(d)
    name = d[:end].decode("ascii", "ignore")
    local = sh.resolve(name)
    if local is None:
        log("open MISS", name)
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    try:
        st = os.stat(local)
        # Pass st.st_mode into stat.S_ISDIR rather than passing st_mode to os.path.isdir
        if stat.S_ISDIR(st.st_mode):
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        of = OpenFile(local, is_dir=False, writable=not conn.server.read_only)
    except OSError:
        src = sh.compressed_source(local, _compressed_exts(conn))
        if src is None:
            log("open MISS", name)
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        of = _open_compressed_file(conn, src, name)
        if of is None:
            return None, None, STATUS_ACCESS_DENIED

    fid = conn.alloc_fid()
    conn.files[fid] = of
    log("open", name, "fid", fid, "size", of.size)
    params = struct.pack(
        "<BBHHHIIHHHHIH",
        SMB_COM_NONE, 0, 0,        # AndX none
        fid,                       # FID
        0,                         # FileAttributes
        0,                         # LastWriteTime
        of.size & 0xFFFFFFFF,      # FileSize (low 32)
        0,                         # GrantedAccess
        0,                         # FileType
        0,                         # IPCState
        0x0001,                    # Action (existed/opened)
        0,                         # ServerFID
        0,                         # reserved
    )
    return params, b"", STATUS_SUCCESS


def h_nt_create_andx(conn, r):
    sh = _share_for_tid(conn, r)
    if sh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    if len(r.params) < 39:
        return None, None, STATUS_ACCESS_DENIED

    name_len = struct.unpack_from("<H", r.params, 5)[0]
    disposition = struct.unpack_from("<I", r.params, 35)[0]
    create_options = struct.unpack_from("<I", r.params, 39)[0] if len(r.params) >= 43 else 0
    if disposition > FILE_OVERWRITE_IF:
        return None, None, STATUS_ACCESS_DENIED

    raw = r.data[1:] if r.data[:1] == b"\x00" else r.data
    name = raw[:name_len].split(b"\x00", 1)[0].decode("ascii", "ignore")
    local = sh.resolve(name)
    if local is None:
        return None, None, STATUS_ACCESS_DENIED

    requested_dir = bool(create_options & FILE_DIRECTORY_FILE)
    action = FILE_OPENED
    src = None
    is_dir = False

    try:
        st = os.stat(local)
        exists = True
        is_dir = stat.S_ISDIR(st.st_mode)
    except OSError:
        exists = False

    if not exists:
        src = sh.compressed_source(local, _compressed_exts(conn))

    if src is not None:
        if disposition == FILE_CREATE:
            return None, None, STATUS_OBJECT_NAME_COLLISION
        if requested_dir or disposition in (FILE_SUPERSEDE, FILE_OVERWRITE, FILE_OVERWRITE_IF):
            return None, None, STATUS_ACCESS_DENIED
        of = _open_compressed_file(conn, src, name)
        if of is None:
            return None, None, STATUS_ACCESS_DENIED
        try:
            mtime = to_filetime(os.path.getmtime(src))
        except OSError:
            mtime = 0
        is_dir = False
    elif exists:
        if disposition == FILE_CREATE:
            return None, None, STATUS_OBJECT_NAME_COLLISION
        if requested_dir and not is_dir:
            return None, None, STATUS_ACCESS_DENIED
        if disposition in (FILE_SUPERSEDE, FILE_OVERWRITE, FILE_OVERWRITE_IF):
            if conn.server.read_only or is_dir:
                return None, None, STATUS_ACCESS_DENIED
            try:
                with open(local, "wb"):
                    pass
                sh.invalidate_cache()
            except OSError:
                return None, None, STATUS_ACCESS_DENIED
            action = FILE_SUPERSEDED if disposition == FILE_SUPERSEDE else FILE_OVERWRITTEN
    else:
        if disposition in (FILE_OPEN, FILE_OVERWRITE):
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        if conn.server.read_only:
            return None, None, STATUS_ACCESS_DENIED
        parent = os.path.dirname(local)
        if not os.path.isdir(parent):
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        try:
            if requested_dir:
                os.mkdir(local)
            else:
                with open(local, "xb"):
                    pass
            sh.invalidate_cache()
        except FileExistsError:
            return None, None, STATUS_OBJECT_NAME_COLLISION
        except OSError:
            return None, None, STATUS_ACCESS_DENIED
        action = FILE_CREATED

    if src is None:
        try:
            of = OpenFile(local, is_dir=is_dir, writable=not conn.server.read_only)
            mtime = to_filetime(os.path.getmtime(local))
        except OSError:
            return None, None, STATUS_ACCESS_DENIED

    fid = conn.alloc_fid()
    conn.files[fid] = of
    size = of.size
    log("ntcreate", repr(name), "fid", fid,
        "dir" if is_dir else "size %d" % size, "action", action)
    params = struct.pack(
        "<BBHBHIqqqqIQQHHB",
        SMB_COM_NONE, 0, 0,
        0,
        fid,
        action,
        mtime, mtime, mtime, mtime,
        ATTR_DIRECTORY if is_dir else ATTR_NORMAL,
        size, size,
        0,
        0,
        1 if is_dir else 0,
    )
    return params, b"", STATUS_SUCCESS


def h_read_andx(conn, r):
    # HOT PATH. Response struct ReadAndXResponse_t is 59 bytes; data starts at offset 59
    p = r.params
    fid = struct.unpack_from("<H", p, 4)[0]
    off_low = struct.unpack_from("<I", p, 6)[0]
    maxcount_low = struct.unpack_from("<H", p, 10)[0]
    maxcount_high = struct.unpack_from("<H", p, 14)[0]
    off_high = struct.unpack_from("<I", p, 20)[0] if len(p) >= 24 else 0
    maxcount = maxcount_low | (maxcount_high << 16)
    offset = off_low | (off_high << 32)
    requested = min(maxcount, 0xFFFF) if maxcount else 0
    of = conn.files.get(fid)
    if of is None or of.fh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    if VERBOSE:
        conn.last_read = (fid, os.path.basename(of.path), offset, requested)

    started = time.monotonic()
    try:
        chunk = of.read_at(offset, requested)
    except Exception as exc:
        if of.compressed:
            conn.warning("compressed read failed %r: %s: %s" % (conn.last_read, type(exc).__name__, exc))
            return None, None, STATUS_ACCESS_DENIED
        raise

    n = len(chunk)
    conn.record_read(fid, of, offset, requested, n, time.monotonic() - started)
    DATA_OFFSET = 59
    params = struct.pack(
        "<BBHHHHHHI6s",
        SMB_COM_NONE, 0, 0,
        0,
        0,
        0,
        n & 0xFFFF,
        DATA_OFFSET,
        n >> 16,
        b"\x00\x00\x00\x00\x00\x00",
    )
    return params, chunk, STATUS_SUCCESS


def h_write_andx(conn, r):
    if conn.server.read_only:
        return None, None, STATUS_ACCESS_DENIED
    p = r.params
    fid = struct.unpack_from("<H", p, 4)[0]
    off_low = struct.unpack_from("<I", p, 6)[0]
    dlen_high = struct.unpack_from("<H", p, 18)[0]
    dlen_low = struct.unpack_from("<H", p, 20)[0]
    data_off = struct.unpack_from("<H", p, 22)[0]
    off_high = struct.unpack_from("<I", p, 24)[0] if len(p) >= 28 else 0
    n = dlen_low | (dlen_high << 16)
    of = conn.files.get(fid)
    if of is None or of.compressed or of.is_dir:
        return None, None, STATUS_ACCESS_DENIED
    payload = r.msg[data_off : data_off + n]
    try:
        of.write_at(off_low | (off_high << 32), payload)
        written = len(payload)
    except OSError:
        return None, None, STATUS_ACCESS_DENIED
    params = struct.pack("<BBHHHHH", SMB_COM_NONE, 0, 0, written & 0xFFFF, 0, 0, 0)
    return params, b"", STATUS_SUCCESS


def h_close(conn, r):
    fid = struct.unpack_from("<H", r.params, 0)[0] if len(r.params) >= 2 else 0
    of = conn.files.pop(fid, None)
    if of:
        of.close()
    return b"", b"", STATUS_SUCCESS


def h_echo(conn, r):
    params = struct.pack("<H", 1)
    return params, r.data, STATUS_SUCCESS


def h_tree_disconnect(conn, r):
    conn.trees.pop(r.tid, None)
    return b"", b"", STATUS_SUCCESS


def h_logoff(conn, r):
    conn.logged_on = False
    params = struct.pack("<BBH", SMB_COM_NONE, 0, 0)
    return params, b"", STATUS_SUCCESS


def h_query_disk(conn, r):
    params = struct.pack("<HHHHH", 0xFFFF, 64, 512, 0xFFFF, 0)
    return params, b"", STATUS_SUCCESS


def h_create_directory(conn, r):
    if conn.server.read_only:
        return None, None, STATUS_ACCESS_DENIED
    sh = _share_for_tid(conn, r)
    if sh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    raw = r.data[1:] if r.data[:1] == b"\x04" else r.data
    name = raw.split(b"\x00", 1)[0].decode("ascii", "ignore")
    local = sh.resolve(name)
    if local is None:
        return None, None, STATUS_ACCESS_DENIED
    if os.path.exists(local):
        return None, None, STATUS_OBJECT_NAME_COLLISION
    if not os.path.isdir(os.path.dirname(local)):
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    try:
        os.mkdir(local)
        sh.invalidate_cache()
    except FileExistsError:
        return None, None, STATUS_OBJECT_NAME_COLLISION
    except OSError:
        return None, None, STATUS_ACCESS_DENIED
    log("mkdir", repr(name))
    return b"", b"", STATUS_SUCCESS


def _buffer_names(data):
    names = []
    while data[:1] == b"\x04":
        name, _, data = data[1:].partition(b"\x00")
        names.append(name.decode("ascii", "ignore"))
    return names


def _writable_path(conn, r, name):
    if conn.server.read_only:
        return None, None, STATUS_ACCESS_DENIED
    sh = _share_for_tid(conn, r)
    if sh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    local = sh.resolve(name)
    if local is None or os.path.normcase(local) == os.path.normcase(sh.root):
        return None, None, STATUS_ACCESS_DENIED
    return sh, local, None


_MUTATE_LOCK = threading.Lock()


def _in_use(conn, local):
    target = os.path.normcase(local)
    for of in conn.files.values():
        p = os.path.normcase(of.path)
        if p == target or p.startswith(target + os.sep):
            return True
    return False


def h_delete(conn, r):
    names = _buffer_names(r.data)
    if not names:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    sh, local, status = _writable_path(conn, r, names[0])
    if status is not None:
        return None, None, status
    with _MUTATE_LOCK:
        if not os.path.isfile(local):
            return None, None, STATUS_ACCESS_DENIED if os.path.isdir(local) else STATUS_OBJECT_NAME_NOT_FOUND
        if _in_use(conn, local):
            return None, None, STATUS_SHARING_VIOLATION
        try:
            os.remove(local)
            sh.invalidate_cache()
        except FileNotFoundError:
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        except OSError:
            return None, None, STATUS_ACCESS_DENIED
    log("delete", repr(names[0]))
    return b"", b"", STATUS_SUCCESS


def h_delete_directory(conn, r):
    names = _buffer_names(r.data)
    if not names:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    sh, local, status = _writable_path(conn, r, names[0])
    if status is not None:
        return None, None, status
    with _MUTATE_LOCK:
        if not os.path.isdir(local):
            return None, None, STATUS_ACCESS_DENIED if os.path.exists(local) else STATUS_OBJECT_NAME_NOT_FOUND
        if _in_use(conn, local):
            return None, None, STATUS_SHARING_VIOLATION
        try:
            os.rmdir(local)
            sh.invalidate_cache()
        except OSError:
            return None, None, STATUS_ACCESS_DENIED
    log("rmdir", repr(names[0]))
    return b"", b"", STATUS_SUCCESS


def h_rename(conn, r):
    names = _buffer_names(r.data)
    if len(names) < 2:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    sh, old, status = _writable_path(conn, r, names[0])
    if status is not None:
        return None, None, status
    _, new, status = _writable_path(conn, r, names[1])
    if status is not None:
        return None, None, status
    with _MUTATE_LOCK:
        if not os.path.exists(old):
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        same = os.path.normcase(old) == os.path.normcase(new)
        if os.path.exists(new) and not same:
            return None, None, STATUS_OBJECT_NAME_COLLISION
        if not os.path.isdir(os.path.dirname(new)):
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        if _in_use(conn, old):
            return None, None, STATUS_SHARING_VIOLATION
        try:
            os.rename(old, new)
            sh.invalidate_cache()
        except OSError:
            return None, None, STATUS_ACCESS_DENIED
    log("rename", repr(names[0]), "->", repr(names[1]))
    return b"", b"", STATUS_SUCCESS


def h_check_directory(conn, r):
    sh = _share_for_tid(conn, r)
    d = r.data[1:] if r.data[:1] == b"\x04" else r.data
    end = d.index(0) if 0 in d else len(d)
    name = d[:end].decode("ascii", "ignore")
    if sh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    local = sh.resolve(name or "\\")
    if local and os.path.isdir(local):
        return b"", b"", STATUS_SUCCESS
    return None, None, STATUS_OBJECT_NAME_NOT_FOUND


# --------------------------------------------------------------------------------------------
# TRANS2 (0x32): FIND_FIRST2 / FIND_NEXT2 / QUERY_PATH_INFORMATION
# --------------------------------------------------------------------------------------------
def _trans2_parse(r):
    p = r.params
    param_count = struct.unpack_from("<H", p, 18)[0]
    param_off = struct.unpack_from("<H", p, 20)[0]
    data_count = struct.unpack_from("<H", p, 22)[0]
    data_off = struct.unpack_from("<H", p, 24)[0]
    setup_count = p[26]
    setup = struct.unpack_from("<H", p, 28)[0] if setup_count >= 1 else 0
    t_params = r.msg[param_off : param_off + param_count]
    t_data = r.msg[data_off : data_off + data_count]
    return setup, t_params, t_data


def _build_trans2_reply(conn, r, status, t_params, t_data):
    if status != STATUS_SUCCESS:
        return None, None, status
    base = 32 + 1 + 20 + 2
    param_off = (base + 3) & ~3
    pad1 = param_off - base
    data_start = param_off + len(t_params)
    data_off = (data_start + 3) & ~3
    pad2 = data_off - data_start
    params = struct.pack(
        "<HHHHHHHHHBB",
        len(t_params),
        len(t_data),
        0,
        len(t_params),
        param_off,
        0,
        len(t_data),
        data_off,
        0,
        0,
        0,
    )
    body_data = (b"\x00" * pad1) + t_params + (b"\x00" * pad2) + t_data
    return params, body_data, STATUS_SUCCESS


def _list_dir(conn, local):
    """(name, local_path, size_override) for a FIND_FIRST2 listing, '.' and '..' first."""
    with os.scandir(local) as it:
        entries = list(it)
    entries.sort(key=lambda e: e.name)
    head = [(".", local, None), ("..", local, None)]
    exts = _compressed_exts(conn)
    if not exts:
        return head + [(e.name, e.path, None) for e in entries]

    get_info = conn.server.compression[1]
    names_lower = {e.name.lower() for e in entries}
    chosen = {}
    for e in entries:
        stem, ext = os.path.splitext(e.name)
        ext_l = ext.lower()
        if ext_l in exts and (stem + ".iso").lower() not in names_lower:
            best = chosen.get(stem)
            if best is None or exts.index(ext_l) < exts.index(os.path.splitext(best.name)[1].lower()):
                chosen[stem] = e

    body = []
    for e in entries:
        stem = os.path.splitext(e.name)[0]
        if chosen.get(stem) is e:
            info = get_info(e.path)
            if info:
                body.append((stem + ".iso", e.path, info[0]))
                continue
        body.append((e.name, e.path, None))
    body.sort(key=lambda item: item[0])
    return head + body


def _dir_entry_104(name, local_path, size_override=None):
    """One SMB_FIND_FILE_BOTH_DIRECTORY_INFO (level 0x104) record (NextEntryOffset=0)."""
    try:
        st = os.stat(local_path)
        is_dir = stat.S_ISDIR(st.st_mode)
        size = 0 if is_dir else st.st_size
        if size_override is not None and not is_dir:
            size = size_override
        ft = to_filetime(st.st_mtime)
    except OSError:
        is_dir = name in (".", "..")
        size = 0
        ft = 0
    nb = name.encode("ascii", "ignore")
    rec = struct.pack(
        "<IIqqqqQQIIIBB24s",
        0,
        0,
        ft, ft, ft, ft,
        size,
        size,
        ATTR_DIRECTORY if is_dir else ATTR_NORMAL,
        len(nb),
        0,
        0,
        0,
        b"\x00" * 24,
    )
    return rec + nb


FIND_BATCH_MAX = 2048


def _find_batch(r, entries, cursor, want):
    max_data = struct.unpack_from("<H", r.params, 6)[0] if len(r.params) >= 8 else FIND_BATCH_MAX
    max_data = min(max_data, FIND_BATCH_MAX)
    data = bytearray()
    count = 0
    last = 0
    for name, lp, sz in entries[cursor : cursor + max(want, 1)]:
        rec = _dir_entry_104(name, lp, sz)
        start = (len(data) + 7) & ~7
        if count and start + len(rec) > max_data:
            break
        if count:
            if start > len(data):
                data.extend(b"\x00" * (start - len(data)))
            struct.pack_into("<I", data, last, start - last)
        last = start
        data.extend(rec)
        count += 1
    return bytes(data), count


def h_trans2_find_first2(conn, r, t_params, t_data):
    pat = t_params[12:]
    end = pat.index(0) if 0 in pat else len(pat)
    pattern = pat[:end].decode("ascii", "ignore")
    sh = _share_for_tid(conn, r)
    if sh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    dirpath = pattern.replace("/", "\\")
    if dirpath.endswith("\\*"):
        dirpath = dirpath[:-2]
    elif dirpath.endswith("*"):
        dirpath = dirpath[:-1]
    local = sh.resolve(dirpath or "\\")
    if local is None or not os.path.isdir(local):
        log("findfirst MISS", repr(pattern))
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    try:
        entries = _list_dir(conn, local)
    except OSError:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    sid = conn.alloc_sid()
    want = struct.unpack_from("<H", t_params, 2)[0] if len(t_params) >= 4 else 1
    rd, count = _find_batch(r, entries, 0, want)
    eos = 1 if count == len(entries) else 0
    conn.searches[sid] = (entries, count)
    log("findfirst", repr(dirpath), "sid", sid, "entries", len(entries))
    rp = struct.pack("<HHHHH", sid, count, eos, 0, 0)
    return _build_trans2_reply(conn, r, STATUS_SUCCESS, rp, rd)


def h_trans2_find_next2(conn, r, t_params, t_data):
    sid = struct.unpack_from("<H", t_params, 0)[0]
    state = conn.searches.get(sid)
    if state is None:
        rp = struct.pack("<HHHH", 0, 1, 0, 0)
        return _build_trans2_reply(conn, r, STATUS_SUCCESS, rp, b"")
    entries, cursor = state
    if cursor >= len(entries):
        conn.searches.pop(sid, None)
        rp = struct.pack("<HHHH", 0, 1, 0, 0)
        return _build_trans2_reply(conn, r, STATUS_SUCCESS, rp, b"")
    want = struct.unpack_from("<H", t_params, 2)[0] if len(t_params) >= 4 else 1
    rd, count = _find_batch(r, entries, cursor, want)
    eos = 1 if cursor + count == len(entries) else 0
    conn.searches[sid] = (entries, cursor + count)
    rp = struct.pack("<HHHH", count, eos, 0, 0)
    return _build_trans2_reply(conn, r, STATUS_SUCCESS, rp, rd)


def h_trans2_query_path(conn, r, t_params, t_data):
    level = struct.unpack_from("<H", t_params, 0)[0]
    nm = t_params[6:]
    end = nm.index(0) if 0 in nm else len(nm)
    name = nm[:end].decode("ascii", "ignore")
    sh = _share_for_tid(conn, r)
    if sh is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND
    local = sh.resolve(name or "\\")
    if local is None:
        return None, None, STATUS_OBJECT_NAME_NOT_FOUND

    decoded_size = None
    try:
        st = os.stat(local)
        is_dir = stat.S_ISDIR(st.st_mode)
    except OSError:
        src = sh.compressed_source(local, _compressed_exts(conn))
        if src is None:
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        info = conn.server.compression[1](src)
        if not info:
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND
        local, decoded_size = src, info[0]
        try:
            st = os.stat(local)
            is_dir = stat.S_ISDIR(st.st_mode)
        except OSError:
            return None, None, STATUS_OBJECT_NAME_NOT_FOUND

    size = 0 if is_dir else st.st_size
    if decoded_size is not None:
        size = decoded_size
    ft = to_filetime(st.st_mtime)

    if level == SMB_QUERY_FILE_STANDARD_INFO:
        rd = struct.pack("<QQIBBH", size, size, 0, 0, 1 if is_dir else 0, 0)
    else:
        rd = struct.pack("<qqqqII", ft, ft, ft, ft, ATTR_DIRECTORY if is_dir else ATTR_NORMAL, 0)
    return _build_trans2_reply(conn, r, STATUS_SUCCESS, b"", rd)


def h_trans2(conn, r):
    setup, t_params, t_data = _trans2_parse(r)
    if setup in (TRANS2_FIND_FIRST2, TRANS2_FIND_NEXT2):
        _session_record(conn, "list")
    if setup == TRANS2_FIND_FIRST2:
        return h_trans2_find_first2(conn, r, t_params, t_data)
    if setup == TRANS2_FIND_NEXT2:
        return h_trans2_find_next2(conn, r, t_params, t_data)
    if setup == TRANS2_QUERY_PATH_INFORMATION:
        return h_trans2_query_path(conn, r, t_params, t_data)
    log("trans2 unhandled subcmd 0x%02x" % setup)
    return None, None, STATUS_NOT_IMPLEMENTED


def h_transaction(conn, r):
    shares = list(conn.server.shares.values())
    n = len(shares)
    rec_size = 20
    comment_pool_off = rec_size * n
    data = bytearray()
    comments = bytearray()
    for sh in shares:
        name13 = sh.name.encode("ascii", "ignore")[:13].ljust(13, b"\x00")
        comment_off = comment_pool_off + len(comments)
        data.extend(name13 + b"\x00" + struct.pack("<HI", 0, comment_off))
        comments.extend(b"\x00")
    data.extend(comments)
    rparams = struct.pack("<HHHH", 0, 0, n, n)
    base = 32 + 1 + 20 + 2
    param_off = (base + 3) & ~3
    pad1 = param_off - base
    data_start = param_off + len(rparams)
    data_off = (data_start + 3) & ~3
    pad2 = data_off - data_start
    params = struct.pack(
        "<HHHHHHHHHBB",
        len(rparams), len(data), 0,
        len(rparams), param_off, 0,
        len(data), data_off, 0,
        0, 0,
    )
    body = (b"\x00" * pad1) + rparams + (b"\x00" * pad2) + bytes(data)
    return params, body, STATUS_SUCCESS


HANDLERS = {
    SMB_COM_CREATE_DIRECTORY: h_create_directory,
    SMB_COM_DELETE_DIRECTORY: h_delete_directory,
    SMB_COM_DELETE: h_delete,
    SMB_COM_RENAME: h_rename,
    SMB_COM_NEGOTIATE: h_negotiate,
    SMB_COM_SESSION_SETUP_ANDX: h_session_setup,
    SMB_COM_TREE_CONNECT_ANDX: h_tree_connect,
    SMB_COM_TREE_DISCONNECT: h_tree_disconnect,
    SMB_COM_LOGOFF_ANDX: h_logoff,
    SMB_COM_OPEN_ANDX: h_open_andx,
    SMB_COM_NT_CREATE_ANDX: h_nt_create_andx,
    SMB_COM_READ_ANDX: h_read_andx,
    SMB_COM_WRITE_ANDX: h_write_andx,
    SMB_COM_CLOSE: h_close,
    SMB_COM_ECHO: h_echo,
    SMB_COM_QUERY_INFORMATION_DISK: h_query_disk,
    SMB_COM_CHECK_DIRECTORY: h_check_directory,
    SMB_COM_TRANS2: h_trans2,
    SMB_COM_TRANSACTION: h_transaction,
}

_SESSION_KINDS = {
    SMB_COM_OPEN_ANDX: "open",
    SMB_COM_NT_CREATE_ANDX: "open",
    SMB_COM_READ_ANDX: "read",
    SMB_COM_WRITE_ANDX: "write",
    SMB_COM_CLOSE: "close",
}

_PRE_LOGON_COMMANDS = frozenset((SMB_COM_NEGOTIATE, SMB_COM_SESSION_SETUP_ANDX,
                                 SMB_COM_ECHO, SMB_COM_LOGOFF_ANDX))


def _logon_required(conn, cmd):
    return bool(conn.server.users) and not conn.logged_on and cmd not in _PRE_LOGON_COMMANDS


_PROBE_COMMANDS = (SMB_COM_OPEN_ANDX, SMB_COM_NT_CREATE_ANDX, SMB_COM_CHECK_DIRECTORY,
                   SMB_COM_TRANS2)


def _session_record(conn, kind, count=1):
    stats = getattr(conn.server, "session_stats", None)
    if stats is not None:
        stats.record(conn.peer_ip, kind, count)


def serve_conn(server, sock, addr):
    conn = Conn(server)
    conn.sock = sock
    conn.peer = f"{addr[0]}:{addr[1]}"
    conn.peer_ip = addr[0]
    server.register_conn(conn)
    activity(conn.peer, "connected", "read-only" if server.read_only else "writable")
    _session_record(conn, "connections")
    try:
        while True:
            msg = recv_msg(sock)
            if msg is None:
                break
            if msg == b"":
                continue
            if len(msg) >= 64 and msg[0:4] == SMB2_MAGIC and server.smb_version == 1:
                if server.smb2 is None:
                    activity(conn.peer, "SMB2/3 client refused", "smb2_server is not available beside this server")
                    break
                activity(conn.peer, "SMB2/3 client", "handed to the SMB2/3 server")
                server.smb2.session_stats = getattr(server, "session_stats", None)
                server.smb2._serve_client(sock, addr, first=msg)
                break
            if len(msg) >= 64 and msg[0:4] == SMB2_MAGIC:
                r2 = Smb2Req(msg)
                conn.smb2_requests += 1
                handler = SMB2_HANDLERS.get(r2.cmd)
                if handler is None:
                    conn.smb2_errors += 1
                    hdr = pack_smb2_hdr(r2.cmd, status=STATUS_NOT_IMPLEMENTED, message_id=r2.message_id, session_id=r2.session_id)
                    conn.send(hdr)
                    continue
                if r2.cmd == 0x0000:
                    body, status = handler(conn, r2, smb_version=server.smb_version)
                    dialect = struct.unpack_from("<H", body, 4)[0]
                    conn.smb2_dialect = "SMB3.0" if dialect == 0x0300 else "SMB2.0.2"
                else:
                    body, status = handler(conn, r2)
                if status != STATUS_SUCCESS:
                    conn.smb2_errors += 1
                hdr = pack_smb2_hdr(r2.cmd, status=status, message_id=r2.message_id, session_id=conn.uid or r2.session_id)
                conn.send(hdr + body)
                continue
            if len(msg) < 33 or msg[0:4] != SMB_MAGIC:
                continue
            r = Req(msg)
            conn.requests += 1
            if r.cmd == SMB_COM_WRITE_ANDX:
                conn.writes += 1
            handler = HANDLERS.get(r.cmd)
            kind = _SESSION_KINDS.get(r.cmd)
            if kind is not None:
                _session_record(conn, kind)
            if handler is None:
                conn.errors += 1
                _session_record(conn, "errors")
                conn.warning(f"unsupported command=0x{r.cmd:02x}")
                conn.send(pack_header(r.cmd, STATUS_NOT_IMPLEMENTED, r.tid, r.pid, r.uid, r.mid)
                         + build_body(b"", b""))
                continue
            if _logon_required(conn, r.cmd):
                conn.errors += 1
                _session_record(conn, "errors")
                conn.warning(f"command=0x{r.cmd:02x} refused: not logged on")
                conn.send(pack_header(r.cmd, STATUS_ACCESS_DENIED, r.tid, r.pid, r.uid, r.mid)
                          + build_body(b"", b""))
                continue
            result = handler(conn, r)
            if result is None:
                continue
            params, data, status = result[0], result[1], result[2]
            uid = result[3] if len(result) >= 4 and result[3] is not None else r.uid
            tid = result[4] if len(result) >= 5 and result[4] is not None else r.tid
            if status != STATUS_SUCCESS or params is None:
                conn.errors += 1
                if not (status == STATUS_OBJECT_NAME_NOT_FOUND and r.cmd in _PROBE_COMMANDS):
                    _session_record(conn, "errors")
                conn.warning(f"command=0x{r.cmd:02x} status=0x{status:08x} last_read={conn.last_read!r}")
                conn.send(pack_header(r.cmd, status, r.tid, r.pid, r.uid, r.mid) + build_body(b"", b""))
                continue
            hdr = pack_header(r.cmd, status, tid, r.pid, uid, r.mid)
            conn.send(hdr + build_body(params, data))
            if r.cmd == SMB_COM_READ_ANDX and data:
                _session_record(conn, "bytes", len(data))
    except (ConnectionError, OSError, struct.error) as e:
        conn.errors += 1
        _session_record(conn, "errors")
        activity(conn.peer, "connection error", type(e).__name__, str(e),
                 f"last_read={conn.last_read!r}")
    finally:
        server.unregister_conn(conn)
        conn.summary(final=True)
        conn.cleanup()
        try:
            sock.close()
        except OSError:
            pass
        activity(conn.peer, "disconnected")


class SmbServer:
    session_stats = None

    def __init__(self, shares, read_only, smb_version=1, users=None, compression=None):
        self.shares = shares
        self.compression = compression
        self.read_only = read_only
        self.smb_version = int(smb_version)
        self.users = {u.casefold(): p for u, p in (users or {}).items()}
        self.smb2 = _smb2_server_for(shares, read_only, self.users) if self.smb_version == 1 else None
        self._conns = set()
        self._conns_lock = threading.Lock()

    def register_conn(self, conn):
        with self._conns_lock:
            self._conns.add(conn)

    def unregister_conn(self, conn):
        with self._conns_lock:
            self._conns.discard(conn)

    def close_all_conns(self):
        with self._conns_lock:
            conns = list(self._conns)
            self._conns.clear()
        for conn in conns:
            try:
                conn.sock.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
            try:
                conn.sock.close()
            except OSError:
                pass


def _smb2_server_for(shares, read_only, users):
    here = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "smb2_server")
    if os.path.isdir(here) and here not in sys.path:
        sys.path.append(here)
    try:
        import smb2_wire
        from smb2_auth import Authenticator
        from smb2_paths import Share as Smb2Share
        from smb2_server import Smb2Server
    except ImportError:
        return None
    auth = Authenticator(users) if users else Authenticator.open()
    return Smb2Server({name: Smb2Share(name, sh.root, read_only=read_only) for name, sh in shares.items()},
                      auth, ceiling=smb2_wire.CEILING_SMB3, read_only=read_only)


_SMB_DRIVERS = ("srv", "srv2", "srvnet")
_TAKE_445_SERVICES = frozenset(("LanmanServer", "Browser") + _SMB_DRIVERS)


def _port_free(bind_addr, port):
    probe = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        probe.bind((bind_addr, port))
        return True
    except OSError:
        return False
    finally:
        probe.close()


def _take_445(bind_addr="0.0.0.0"):
    import subprocess

    system_root = os.environ.get("SystemRoot") or os.environ.get("windir") or r"C:\Windows"
    powershell = os.path.join(system_root, "System32", "WindowsPowerShell",
                              "v1.0", "powershell.exe")
    if not os.path.isfile(powershell):
        powershell = "powershell"

    def ps(cmd):
        return subprocess.run([powershell, "-NoProfile", "-Command", cmd],
                              capture_output=True, text=True)

    def status(name):
        return ps("(Get-Service %s -ErrorAction SilentlyContinue).Status" % name).stdout.strip()

    def wait_stopped(name):
        deadline = time.time() + 10
        while status(name) != "Stopped":
            if time.time() >= deadline:
                return False
            time.sleep(0.25)
        return True

    def foreign_dependents(name):
        out = ps("(Get-Service %s -ErrorAction SilentlyContinue).DependentServices"
                 " | Where-Object { $_.Status -eq 'Running' }"
                 " | ForEach-Object { $_.Name }" % name).stdout.split()
        return [n for n in out if n not in _TAKE_445_SERVICES]

    was = status("LanmanServer")
    browser = status("Browser")

    stopped_drivers = []
    restored = []

    def start(name):
        if status(name) == "StopPending":
            wait_stopped(name)
        ps("Start-Service %s -ErrorAction SilentlyContinue" % name)
        if status(name) != "Running":
            print("  [445] WARNING: %s did not start. In an admin PowerShell: "
                  "Start-Service %s" % (name, name))

    def restore():
        if restored:
            return
        restored.append(True)
        for name in reversed(stopped_drivers):
            print("  [445] restoring %s driver ..." % name)
            start(name)
        print("  [445] restoring LanmanServer ...")
        start("LanmanServer")
        if browser == "Running":
            ps("Start-Service Browser -ErrorAction SilentlyContinue")

    print("  [445] stopping LanmanServer (was: %s) ..." % (was or "?"))
    try:
        res = ps("Stop-Service -Name LanmanServer -Force -ErrorAction SilentlyContinue")
        if not wait_stopped("LanmanServer"):
            print("  [445] could not stop LanmanServer -- run as Administrator."
                  + (" stderr: " + res.stderr.strip() if res.stderr.strip() else ""))
            return None

        if not _port_free(bind_addr, 445):
            print("  [445] port 445 is still bound by the SMB kernel drivers; "
                  "pausing them too (srv, srv2, srvnet) ...")
            for name in _SMB_DRIVERS:
                if status(name) != "Running":
                    continue
                pinned = foreign_dependents(name)
                if pinned:
                    print("  [445] %s is pinned by %s. Not pausing other software: "
                          "use --port N (e.g. 1111) instead of --take-445."
                          % (name, ", ".join(pinned)))
                    restore()
                    return None
                print("  [445] stopping %s driver ..." % name)
                stopped_drivers.append(name)
                res = ps("Stop-Service -Name %s -ErrorAction SilentlyContinue" % name)
                if not wait_stopped(name):
                    print("  [445] could not stop the %s driver." % name
                          + (" stderr: " + res.stderr.strip() if res.stderr.strip() else ""))
                    restore()
                    return None
    except BaseException:
        restore()
        raise

    return restore


def _lan_ips():
    ips = []
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ips.append(s.getsockname()[0])
        s.close()
    except OSError:
        pass
    try:
        for ip in socket.gethostbyname_ex(socket.gethostname())[2]:
            if ip not in ips and not ip.startswith("127."):
                ips.append(ip)
    except OSError:
        pass
    return ips or ["127.0.0.1"]


def _bind_listener(lsock, bind_addr, port, take_445, timeout=10.0, interval=0.25):
    if take_445:
        deadline = time.time() + timeout
        while True:
            try:
                lsock.bind((bind_addr, port))
                return port
            except OSError:
                if time.time() >= deadline:
                    return None
                time.sleep(interval)
    for cand in range(port, port + 12):
        try:
            lsock.bind((bind_addr, cand))
            return cand
        except OSError:
            continue
    return None


def main(argv=None):
    global VERBOSE
    ap = argparse.ArgumentParser(
        description="Minimal SMBv1 server for Open-PS2-Loader (guest auth, custom port).")
    ap.add_argument("--share", action="append", default=[], metavar="NAME=PATH",
                    help="a share, e.g. --share games=D:/PS2Games (repeatable)")
    ap.add_argument("--port", type=int, default=1111,
                    help="TCP port (default 1111; set OPL's SMB Port to match). "
                         "Avoid ports below 1033 -- Windows can reserve/block them.")
    ap.add_argument("--bind", default="0.0.0.0", help="bind address (default all interfaces)")
    ap.add_argument("--read-only", action="store_true",
                    help="serve the share read-only (no saves / no VMC writes); default is writable")
    ap.add_argument("--take-445", action="store_true",
                    help="bind the standard port 445 by pausing Windows LanmanServer (admin; reversible)")
    ap.add_argument("--user", action="append", metavar="NAME:PASSWORD",
                    help="require this account instead of accepting the "
                         "password-less guest logon; repeatable. SMBv1 sends "
                         "passwords in the clear -- see --help notes.")
    ap.add_argument("--smb-version", type=int, choices=[1, 2, 3], default=1,
                    help="SMB protocol version (1=SMBv1; 2 and 3 are INCOMPLETE "
                         "-- they negotiate and connect but serve no files)")
    ap.add_argument("--enable-compression", action="store_true",
                    help="serve CHD and CSO images as plain .iso files, decompressed as "
                         "the console reads them (read-only). Off by default. CHD needs "
                         "libchdr, which PS2 Servers releases bundle. ZSO is always served "
                         "as-is: OPL decodes it itself.")
    ap.add_argument("-v", "--verbose", action="store_true")
    ap.add_argument("--session-summary", action="store_true",
                    help="print one SESSION line per console when it goes quiet "
                         "for a minute or the server stops")
    args = ap.parse_args(argv)
    VERBOSE = args.verbose

    shares = {}
    for spec in args.share:
        if "=" not in spec:
            ap.error("--share must be NAME=PATH, got %r" % spec)
        name, path = spec.split("=", 1)
        if not os.path.isdir(path):
            ap.error("share path does not exist: %s" % path)
        shares[name] = Share(name, path)
    if not shares:
        ap.error("at least one --share NAME=PATH is required")

    if args.smb_version != 1:
        print("WARNING: --smb-version %d is INCOMPLETE. The server will negotiate "
              "SMB%d and accept a connection, but it serves no files: reads return "
              "nothing and the share cannot be listed. Use --smb-version 1 to serve "
              "a console." % (args.smb_version, args.smb_version), file=sys.stderr)

    users = {}
    for spec in args.user or []:
        if ":" not in spec:
            ap.error("--user must be NAME:PASSWORD, got %r" % spec)
        name, password = spec.split(":", 1)
        if not name:
            ap.error("--user needs a name: %r" % spec)
        users[name] = password

    compression = None
    if args.enable_compression:
        compression, why = load_compression()
        if compression is None:
            print("WARNING: --enable-compression: %s. CHD/CSO images will be listed "
                  "under their own names, not as .iso." % why, file=sys.stderr)
    server = SmbServer(shares, read_only=args.read_only,
                       smb_version=args.smb_version, users=users, compression=compression)
    if args.session_summary:
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        if os.path.isdir(os.path.join(root, "launcher")) and root not in sys.path:
            sys.path.append(root)
        from launcher.session_stats import SessionStats
        server.session_stats = SessionStats("smbv1")
    stats = getattr(server, "session_stats", None)

    restore = None
    lsock = None
    try:
        port = args.port
        if args.take_445:
            port = 445
            restore = _take_445(args.bind)
            if restore is None:
                return 2
        elif port < 1 or port > 65535:
            print("ERROR: port %d is out of the valid range (1-65535)." % port, file=sys.stderr)
            return 2
        elif port < 1033:
            print(" WARNING: port %d is below 1033. Windows can reserve or block low "
                  "ports; if the bind fails or OPL cannot connect, use a higher port "
                  "such as the default 1111." % port)

        lsock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        lsock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        bound = _bind_listener(lsock, args.bind, port, args.take_445)
        if bound is None:
            if args.take_445:
                print("ERROR: could not bind port 445 -- another process took it in "
                      "the meantime. Use --port N instead of --take-445.", file=sys.stderr)
            else:
                print("ERROR: could not bind a port near %d (try --port N)." % port, file=sys.stderr)
            return 2
        lsock.listen(16)

        ips = _lan_ips()
        print("=" * 64)
        print(" PS2 Servers SMBv1 server -- listening on %s:%d" % (args.bind, bound))
        if users:
            first = sorted(users)[0]
            creds = "User: %s   Password: %s" % (
                first, "(as configured)" if users[first] else "blank")
        else:
            creds = "User: guest   Password: blank"
        print(" In OPL set:  SMB Port: %d   |   %s" % (bound, creds))
        print("              Share: %s" % "  ".join(sorted(shares)))
        if len(ips) == 1:
            print("              PC IP Address: %s" % ips[0])
        else:
            print("              PC IP Address: use the one on the SAME network as your PS2")
            print("              (usually 192.168.x.x -- NOT a VPN/WSL address):")
            for ip in ips:
                print("                  %s" % ip)
        for name in shares:
            print("              Share: %s   ->   %s%s" % (name, shares[name].root,
                  "   (read-only)" if server.read_only else "   (writable)"))
        if server.compression:
            print(" (compressed images -- %s listed as .iso and decompressed on the fly, read-only)"
                  % "/".join(e.lstrip(".").upper() for e in server.compression[0]))
        if server.read_only:
            print(" (read-only -- OPL cannot save per-game settings or VMCs to this share)")
        else:
            print(" (writable -- OPL can save settings + VMC-on-SMB here; pass --read-only to lock it)")
        print(" If OPL says connect failed (error 300): use the LAN IP above (not a VPN/WSL one),")
        print(" and allow TCP %d through Windows Firewall (the launcher .bat does this for you)." % bound)
        print("=" * 64)

        lsock.settimeout(1.0)
        next_expiry = time.monotonic() + 10.0
        while True:
            if stats is not None and time.monotonic() >= next_expiry:
                stats.expire()
                next_expiry = time.monotonic() + 10.0
            try:
                csock, addr = lsock.accept()
            except socket.timeout:
                csock = None
            if csock is None:
                continue
            csock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            try:
                csock.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 262144)
                csock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 262144)
            except OSError:
                pass
            t = threading.Thread(target=serve_conn, args=(server, csock, addr), daemon=True)
            t.start()
    except KeyboardInterrupt:
        print("\nshutting down ...")
    finally:
        server.close_all_conns()
        if lsock is not None:
            try:
                lsock.close()
            except OSError:
                pass
        if stats is not None:
            stats.stop()
        if restore:
            restore()
    return 0


if __name__ == "__main__":
    sys.exit(main())
