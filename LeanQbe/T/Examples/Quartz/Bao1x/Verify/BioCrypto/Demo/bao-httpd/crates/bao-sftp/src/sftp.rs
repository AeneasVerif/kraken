//! Streaming SFTP v3 server (`draft-ietf-secsh-filexfer-02`) compatible with stock OpenSSH `sftp`.
//!
//! # Low-RAM Streaming Architecture
//! - **Control packets** (`INIT`, `OPEN`, `CLOSE`, `READ`, `STAT`, `LSTAT`, `FSTAT`, `SETSTAT`,
//!   `FSETSTAT`, `OPENDIR`, `READDIR`, `REMOVE`, `MKDIR`, `RMDIR`, `REALPATH`, `RENAME`, etc.)
//!   are buffered in a `1,024 B` fixed control buffer.
//! - **`SSH_FXP_WRITE` packets** (which stock OpenSSH `sftp` sends in `32,768 B` chunks by
//!   default!) are **streamed incrementally**: only the tiny `<= 64 B` write header is parsed,
//!   and raw payload bytes are fed directly into `BaoVfs::write_handle` (which fills a single
//!   `512 B` CoW block cache in `BaoRramFs`). Stock `sftp` therefore works with **zero `-B`
//!   flags** and **~1 KiB** of framing RAM!
//! - **`SSH_FXP_READ` replies** cap each `SSH_FXP_DATA` payload to `max_read_chunk` (default
//!   `2,048 B`), which SFTP v3 explicitly permits (OpenSSH `sftp` loops on short reads until
//!   `SSH_FX_EOF`).

use alloc::vec::Vec;

use acme_min::FlashStorage;

use crate::error::{
    DEFAULT_DIR_MODE, DEFAULT_FILE_MODE, DirEntry, FileKind, FileStat, FsError, OpenFlags,
    POSIX_PERM_MASK, SetAttr, next_nonzero_id, try_alloc_string, zeroize_bytes,
};
use crate::path::{MAX_VFS_PATH_LEN, canonicalize_path, parent_and_name};
use crate::vfs::{BaoVfs, VfsHandle};

/// Supported SFTP protocol version (`3`, `draft-ietf-secsh-filexfer-02`).
pub const SFTP_VERSION: u32 = 3;

/// Maximum incoming payload size for non-`WRITE` control packets (`1 KiB`).
pub const MAX_CONTROL_PACKET_LEN: usize = 1_024;

/// Maximum accepted `SSH_FXP_WRITE` packet length (`256 KiB`, streamed without buffering!).
pub const MAX_WRITE_PACKET_LEN: usize = 256 * 1024;

/// Hard upper bound on `SSH_FXP_DATA` chunk size returned by `SSH_FXP_READ` (`2 KiB`).
pub const MAX_READ_CHUNK: usize = 2_048;

/// Default `SSH_FXP_DATA` chunk size returned by `SSH_FXP_READ` (`2 KiB`).
pub const DEFAULT_MAX_READ_CHUNK: usize = 2_048;

/// Maximum concurrent open file + directory handles per SFTP session.
pub const MAX_OPEN_HANDLES: usize = 4;

/// Maximum directory entries returned per `SSH_FXP_READDIR` reply packet.
const READDIR_BATCH_SIZE: usize = 8;

/// Maximum handle length accepted inside `SSH_FXP_WRITE` header buffer.
const MAX_WRITE_HANDLE_LEN: usize = 44;

/// Conservative upper bound on any `SSH_FXP_STATUS` or `SSH_FXP_HANDLE` reply packet length
/// (`4 + 1 + 4 + 4 + 4 + msg.len() + 4 <= 64` for all static messages).
const MAX_STATUS_REPLY_LEN: usize = 64;

// SFTP v3 packet types
pub const SSH_FXP_INIT: u8 = 1;
pub const SSH_FXP_VERSION: u8 = 2;
pub const SSH_FXP_OPEN: u8 = 3;
pub const SSH_FXP_CLOSE: u8 = 4;
pub const SSH_FXP_READ: u8 = 5;
pub const SSH_FXP_WRITE: u8 = 6;
pub const SSH_FXP_LSTAT: u8 = 7;
pub const SSH_FXP_FSTAT: u8 = 8;
pub const SSH_FXP_SETSTAT: u8 = 9;
pub const SSH_FXP_FSETSTAT: u8 = 10;
pub const SSH_FXP_OPENDIR: u8 = 11;
pub const SSH_FXP_READDIR: u8 = 12;
pub const SSH_FXP_REMOVE: u8 = 13;
pub const SSH_FXP_MKDIR: u8 = 14;
pub const SSH_FXP_RMDIR: u8 = 15;
pub const SSH_FXP_REALPATH: u8 = 16;
pub const SSH_FXP_STAT: u8 = 17;
pub const SSH_FXP_RENAME: u8 = 18;
pub const SSH_FXP_READLINK: u8 = 19;
pub const SSH_FXP_SYMLINK: u8 = 20;
pub const SSH_FXP_STATUS: u8 = 101;
pub const SSH_FXP_HANDLE: u8 = 102;
pub const SSH_FXP_DATA: u8 = 103;
pub const SSH_FXP_NAME: u8 = 104;
pub const SSH_FXP_ATTRS: u8 = 105;
pub const SSH_FXP_EXTENDED: u8 = 200;

// SFTP v3 status codes
pub const SSH_FX_OK: u32 = 0;
pub const SSH_FX_EOF: u32 = 1;
pub const SSH_FX_NO_SUCH_FILE: u32 = 2;
pub const SSH_FX_PERMISSION_DENIED: u32 = 3;
pub const SSH_FX_FAILURE: u32 = 4;
pub const SSH_FX_BAD_MESSAGE: u32 = 5;
pub const SSH_FX_OP_UNSUPPORTED: u32 = 8;

// SFTP v3 open flags (`pflags`)
pub const SSH_FXF_READ: u32 = 0x0000_0001;
pub const SSH_FXF_WRITE: u32 = 0x0000_0002;
pub const SSH_FXF_APPEND: u32 = 0x0000_0004;
pub const SSH_FXF_CREAT: u32 = 0x0000_0008;
pub const SSH_FXF_TRUNC: u32 = 0x0000_0010;
pub const SSH_FXF_EXCL: u32 = 0x0000_0020;

// SFTP v3 attribute flags
pub const SSH_FILEXFER_ATTR_SIZE: u32 = 0x0000_0001;
pub const SSH_FILEXFER_ATTR_UIDGID: u32 = 0x0000_0002;
pub const SSH_FILEXFER_ATTR_PERMISSIONS: u32 = 0x0000_0004;
pub const SSH_FILEXFER_ATTR_ACMODTIME: u32 = 0x0000_0008;
pub const SSH_FILEXFER_ATTR_EXTENDED: u32 = 0x8000_0000;

/// Errors returned by [`SftpSession::feed_bytes`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SftpError {
    /// Fatal framing/protocol violation (e.g., zero-length packet or packet exceeding hard cap).
    Protocol,
    /// Output sink could not accept reply bytes (buffer full or allocation failed).
    TxFull,
}

/// Sink receiving encoded SFTP v3 reply packets destined for SSH `CHANNEL_DATA`.
pub trait SftpTxSink {
    fn write_all(&mut self, bytes: &[u8]) -> Result<(), SftpError>;

    /// Remaining free capacity in bytes for fixed-size sinks (e.g. [`SliceTxSink`]), or `None`
    /// for dynamically growing sinks such as `Vec<u8>`.
    fn remaining_capacity(&self) -> Option<usize> {
        None
    }

    /// Transactional pre-check before emitting a complete SFTP packet of `total_len` bytes.
    ///
    /// Guarantees atomic packet emission: if `Ok(())` is returned, the subsequent `write_all`
    /// calls totaling `total_len` bytes will fit without emitting a partial/torn packet.
    fn reserve_packet(&mut self, total_len: usize) -> Result<(), SftpError> {
        if let Some(rem) = self.remaining_capacity()
            && rem < total_len
        {
            return Err(SftpError::TxFull);
        }
        Ok(())
    }
}

impl SftpTxSink for Vec<u8> {
    fn write_all(&mut self, bytes: &[u8]) -> Result<(), SftpError> {
        self.try_reserve(bytes.len())
            .map_err(|_| SftpError::TxFull)?;
        self.extend_from_slice(bytes);
        Ok(())
    }

    fn remaining_capacity(&self) -> Option<usize> {
        None
    }

    fn reserve_packet(&mut self, total_len: usize) -> Result<(), SftpError> {
        self.try_reserve(total_len).map_err(|_| SftpError::TxFull)
    }
}

/// Zero-allocation fixed-slice TX sink for bare-metal callers.
pub struct SliceTxSink<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> SliceTxSink<'a> {
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    pub fn written(&self) -> &[u8] {
        &self.buf[..self.pos]
    }

    pub fn len(&self) -> usize {
        self.pos
    }

    pub fn is_empty(&self) -> bool {
        self.pos == 0
    }

    pub fn clear(&mut self) {
        self.pos = 0;
    }
}

impl SftpTxSink for SliceTxSink<'_> {
    fn write_all(&mut self, bytes: &[u8]) -> Result<(), SftpError> {
        let end = self.pos.checked_add(bytes.len()).ok_or(SftpError::TxFull)?;
        if end > self.buf.len() {
            return Err(SftpError::TxFull);
        }
        self.buf[self.pos..end].copy_from_slice(bytes);
        self.pos = end;
        Ok(())
    }

    fn remaining_capacity(&self) -> Option<usize> {
        Some(self.buf.len().saturating_sub(self.pos))
    }
}

struct DirHandleState {
    stat: FileStat,
    entries: Vec<DirEntry>,
    cursor: usize,
}

enum OpenSftpHandle {
    File(VfsHandle),
    Dir(DirHandleState),
}

struct HandleSlot {
    id: u32,
    kind: OpenSftpHandle,
}

enum RxState {
    /// Accumulating the 5-byte packet prefix: `u32 len_be || u8 pkt_type`.
    Header { buf: [u8; 5], filled: usize },
    /// Accumulating a non-`WRITE` control packet payload (`<= MAX_CONTROL_PACKET_LEN`).
    ControlBody {
        pkt_type: u8,
        expected: usize,
        filled: usize,
    },
    /// Draining an oversized control packet while preserving stream framing.
    SkipControl {
        pkt_type: u8,
        remaining: usize,
        req_id_buf: [u8; 4],
        req_id_filled: usize,
    },
    /// Accumulating the variable-length header of an `SSH_FXP_WRITE` packet:
    /// `req_id (4) + handle_len (4) + handle (handle_len) + offset (8) + data_len (4)`.
    WriteHeader {
        pkt_remaining: usize,
        buf: [u8; 64],
        filled: usize,
        target_hdr_len: usize, // 8 initially (req_id + handle_len), then 8 + handle_len + 12
    },
    /// Streaming `SSH_FXP_WRITE` payload bytes directly into `BaoVfs::write_handle`.
    WriteData {
        req_id: u32,
        handle: Option<VfsHandle>,
        offset: u64,
        data_remaining: usize,
        first_err: Option<FsError>,
    },
    /// Draining a malformed `SSH_FXP_WRITE` packet after capturing `req_id`.
    SkipWrite {
        req_id: Option<u32>,
        status: u32,
        msg: &'static str,
        remaining: usize,
    },
}

impl RxState {
    const HEADER_EMPTY: Self = Self::Header {
        buf: [0u8; 5],
        filled: 0,
    };
}

/// Streaming SFTP v3 server state machine.
pub struct SftpSession {
    initialized: bool,
    poisoned: bool,
    rx_state: RxState,
    ctrl_buf: [u8; MAX_CONTROL_PACKET_LEN],
    read_buf: Vec<u8>,
    max_read_chunk: usize,
    handles: [Option<HandleSlot>; MAX_OPEN_HANDLES],
    next_handle_id: u32,
}

impl Drop for SftpSession {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.ctrl_buf);
        zeroize_bytes(&mut self.read_buf);
    }
}

impl Default for SftpSession {
    fn default() -> Self {
        Self::new()
    }
}

impl SftpSession {
    /// Create a new uninitialized SFTP v3 session with default `2,048 B` read chunks.
    pub fn new() -> Self {
        Self::with_max_read_chunk(DEFAULT_MAX_READ_CHUNK)
    }

    /// Create a new SFTP v3 session with a custom `SSH_FXP_READ` chunk cap (clamped to
    /// `64..=MAX_READ_CHUNK`).
    pub fn with_max_read_chunk(max_read_chunk: usize) -> Self {
        Self {
            initialized: false,
            poisoned: false,
            rx_state: RxState::HEADER_EMPTY,
            ctrl_buf: [0u8; MAX_CONTROL_PACKET_LEN],
            read_buf: Vec::new(),
            max_read_chunk: max_read_chunk.clamp(64, MAX_READ_CHUNK),
            handles: [None, None, None, None],
            next_handle_id: 1,
        }
    }

    /// Whether `SSH_FXP_INIT` has completed.
    pub fn is_initialized(&self) -> bool {
        self.initialized
    }

    /// Whether the session has been permanently poisoned by a fatal framing/protocol error.
    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    /// Number of currently open SFTP file + directory handles.
    pub fn open_handle_count(&self) -> usize {
        self.handles.iter().filter(|h| h.is_some()).count()
    }

    /// Update the maximum `SSH_FXP_DATA` chunk size (`64..=MAX_READ_CHUNK`).
    pub fn set_max_read_chunk(&mut self, max_read_chunk: usize) {
        self.max_read_chunk = max_read_chunk.clamp(64, MAX_READ_CHUNK);
    }

    /// Abort and release all open file/directory handles (call on SSH disconnect/EOF so
    /// uncommitted RRAM write transactions are cleanly discarded without affecting committed
    /// state!).
    pub fn abort_all<S: FlashStorage>(&mut self, vfs: &mut BaoVfs<S>) {
        for slot in &mut self.handles {
            if let Some(entry) = slot.take()
                && let OpenSftpHandle::File(vh) = entry.kind
            {
                vfs.abort(vh);
            }
        }
        self.rx_state = RxState::HEADER_EMPTY;
        zeroize_bytes(&mut self.ctrl_buf);
        zeroize_bytes(&mut self.read_buf);
    }

    /// Feed arbitrarily fragmented or coalesced SFTP channel bytes into the session.
    ///
    /// Reply packets are emitted atomically into `out` (never partial/torn). Returns `Ok(consumed)`
    /// indicating how many bytes from `incoming` were consumed:
    /// - If `out` fills up before the next reply packet fits and at least one byte was already
    ///   consumed in this call, returns `Ok(consumed)` cleanly at a packet boundary so the caller
    ///   can flush `out` and resume with `&incoming[consumed..]`.
    /// - If `out` cannot accept the very next reply and `0` bytes were consumed, returns
    ///   `Err(SftpError::TxFull)` without consuming bytes or mutating VFS state.
    /// - On any fatal framing/protocol violation, poisons the session and returns
    ///   `Err(SftpError::Protocol)`; all subsequent calls immediately return
    ///   `Err(SftpError::Protocol)`.
    pub fn feed_bytes<S: FlashStorage>(
        &mut self,
        incoming: &[u8],
        vfs: &mut BaoVfs<S>,
        now_unix_s: u32,
        out: &mut impl SftpTxSink,
    ) -> Result<usize, SftpError> {
        if self.poisoned {
            return Err(SftpError::Protocol);
        }
        let res = self.feed_bytes_inner(incoming, vfs, now_unix_s, out);
        if matches!(res, Err(SftpError::Protocol)) {
            self.poisoned = true;
        }
        res
    }

    fn finish_or_skip_write(
        &mut self,
        out: &mut dyn SftpTxSink,
        req_id: u32,
        status: u32,
        msg: &'static str,
        rem: usize,
    ) -> Result<(), SftpError> {
        if rem == 0 {
            out.reserve_packet(MAX_STATUS_REPLY_LEN)?;
            self.rx_state = RxState::HEADER_EMPTY;
            send_status(out, req_id, status, msg)
        } else {
            self.rx_state = RxState::SkipWrite {
                req_id: Some(req_id),
                status,
                msg,
                remaining: rem,
            };
            Ok(())
        }
    }

    fn feed_bytes_inner<S: FlashStorage>(
        &mut self,
        mut incoming: &[u8],
        vfs: &mut BaoVfs<S>,
        now_unix_s: u32,
        out: &mut dyn SftpTxSink,
    ) -> Result<usize, SftpError> {
        let total_in = incoming.len();
        macro_rules! try_tx {
            ($expr:expr) => {
                match $expr {
                    Ok(()) => {}
                    Err(SftpError::TxFull) => return tx_full_or_consumed(total_in, incoming.len()),
                    Err(e) => return Err(e),
                }
            };
        }

        while !incoming.is_empty() {
            // Fast path: when aligned at a packet boundary and a complete control packet is
            // present in `incoming`, dispatch transactionally BEFORE advancing `incoming` so
            // `TxFull` stops cleanly at the exact packet boundary.
            if matches!(self.rx_state, RxState::Header { filled: 0, .. }) && incoming.len() >= 5 {
                let pkt_len =
                    u32::from_be_bytes([incoming[0], incoming[1], incoming[2], incoming[3]])
                        as usize;
                let pkt_type = incoming[4];
                if pkt_len == 0 {
                    return Err(SftpError::Protocol);
                }
                let payload_len = pkt_len - 1;
                if pkt_type != SSH_FXP_WRITE
                    && payload_len <= MAX_CONTROL_PACKET_LEN
                    && incoming.len() >= 4 + pkt_len
                {
                    self.ctrl_buf[..payload_len].copy_from_slice(&incoming[5..5 + payload_len]);
                    try_tx!(self.dispatch_control(pkt_type, payload_len, vfs, now_unix_s, out));
                    incoming = &incoming[4 + pkt_len..];
                    continue;
                }
            }

            match &mut self.rx_state {
                RxState::Header { buf, filled } => {
                    let need = 5 - *filled;
                    let take = need.min(incoming.len());
                    buf[*filled..*filled + take].copy_from_slice(&incoming[..take]);

                    if *filled + take < 5 {
                        *filled += take;
                        incoming = &incoming[take..];
                        continue;
                    }

                    let pkt_len =
                        u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]) as usize;
                    let pkt_type = buf[4];
                    if pkt_len == 0 {
                        return Err(SftpError::Protocol);
                    }
                    let payload_len = pkt_len - 1;

                    if pkt_type == SSH_FXP_WRITE {
                        if !self.initialized {
                            return Err(SftpError::Protocol);
                        }
                        if pkt_len > MAX_WRITE_PACKET_LEN || payload_len == 0 {
                            return Err(SftpError::Protocol);
                        }
                        incoming = &incoming[take..];
                        if payload_len < 20 {
                            // Too short to even contain req_id + handle_len + offset + data_len.
                            self.rx_state = RxState::SkipWrite {
                                req_id: None,
                                status: SSH_FX_BAD_MESSAGE,
                                msg: "truncated write",
                                remaining: payload_len,
                            };
                        } else {
                            self.rx_state = RxState::WriteHeader {
                                pkt_remaining: payload_len,
                                buf: [0u8; 64],
                                filled: 0,
                                target_hdr_len: 8,
                            };
                        }
                    } else if payload_len > MAX_CONTROL_PACKET_LEN {
                        if pkt_len > MAX_WRITE_PACKET_LEN {
                            return Err(SftpError::Protocol);
                        }
                        incoming = &incoming[take..];
                        self.rx_state = RxState::SkipControl {
                            pkt_type,
                            remaining: payload_len,
                            req_id_buf: [0u8; 4],
                            req_id_filled: 0,
                        };
                    } else if payload_len == 0 {
                        try_tx!(self.dispatch_control(pkt_type, 0, vfs, now_unix_s, out));
                        incoming = &incoming[take..];
                        self.rx_state = RxState::HEADER_EMPTY;
                    } else {
                        incoming = &incoming[take..];
                        self.rx_state = RxState::ControlBody {
                            pkt_type,
                            expected: payload_len,
                            filled: 0,
                        };
                    }
                }

                RxState::ControlBody {
                    pkt_type,
                    expected,
                    filled,
                } => {
                    let need = *expected - *filled;
                    let take = need.min(incoming.len());
                    self.ctrl_buf[*filled..*filled + take].copy_from_slice(&incoming[..take]);

                    if *filled + take < *expected {
                        *filled += take;
                        incoming = &incoming[take..];
                    } else {
                        let ty = *pkt_type;
                        let len = *expected;
                        try_tx!(self.dispatch_control(ty, len, vfs, now_unix_s, out));
                        incoming = &incoming[take..];
                        self.rx_state = RxState::HEADER_EMPTY;
                    }
                }

                RxState::SkipControl {
                    pkt_type,
                    remaining,
                    req_id_buf,
                    req_id_filled,
                } => {
                    let take = (*remaining).min(incoming.len());
                    if take == *remaining {
                        // Finishing oversized control packet: check TX headroom before consuming.
                        let ty = *pkt_type;
                        if ty == SSH_FXP_INIT {
                            if out.reserve_packet(9).is_err() {
                                return tx_full_or_consumed(total_in, incoming.len());
                            }
                        } else if !self.initialized {
                            return Err(SftpError::Protocol);
                        } else if out.reserve_packet(MAX_STATUS_REPLY_LEN).is_err() {
                            return tx_full_or_consumed(total_in, incoming.len());
                        }
                    }

                    if *req_id_filled < 4 {
                        let copy_n = (4 - *req_id_filled).min(take);
                        req_id_buf[*req_id_filled..*req_id_filled + copy_n]
                            .copy_from_slice(&incoming[..copy_n]);
                        *req_id_filled += copy_n;
                    }
                    *remaining -= take;
                    incoming = &incoming[take..];

                    if *remaining == 0 {
                        let ty = *pkt_type;
                        let got_id = *req_id_filled == 4;
                        let req_id = u32::from_be_bytes(*req_id_buf);
                        self.rx_state = RxState::HEADER_EMPTY;
                        if ty == SSH_FXP_INIT {
                            // Even if client sent huge extensions in INIT, respond with VERSION 3.
                            self.initialized = true;
                            send_version(out)?;
                        } else if !self.initialized {
                            return Err(SftpError::Protocol);
                        } else if got_id {
                            send_status(out, req_id, SSH_FX_FAILURE, "packet too large")?;
                        }
                    }
                }

                RxState::WriteHeader {
                    pkt_remaining,
                    buf,
                    filled,
                    target_hdr_len,
                } => {
                    let need = *target_hdr_len - *filled;
                    let take = need.min(incoming.len());
                    buf[*filled..*filled + take].copy_from_slice(&incoming[..take]);

                    if *filled + take < *target_hdr_len {
                        *filled += take;
                        *pkt_remaining -= take;
                        incoming = &incoming[take..];
                        continue;
                    }

                    let rem = *pkt_remaining - take;
                    if *target_hdr_len == 8 {
                        let mut r = WireReader::new(&buf[..8]);
                        let req_id = r.read_u32().unwrap();
                        let handle_len = r.read_u32().unwrap() as usize;
                        if !self.initialized {
                            return Err(SftpError::Protocol);
                        }
                        if handle_len > MAX_WRITE_HANDLE_LEN {
                            try_tx!(self.finish_or_skip_write(
                                out,
                                req_id,
                                SSH_FX_FAILURE,
                                "invalid handle",
                                rem,
                            ));
                            incoming = &incoming[take..];
                        } else {
                            let full_hdr = 8 + handle_len + 12; // handle + offset(8) + data_len(4)
                            if full_hdr - 8 > rem {
                                try_tx!(self.finish_or_skip_write(
                                    out,
                                    req_id,
                                    SSH_FX_BAD_MESSAGE,
                                    "truncated write header",
                                    rem,
                                ));
                                incoming = &incoming[take..];
                            } else {
                                *filled += take;
                                *pkt_remaining = rem;
                                incoming = &incoming[take..];
                                *target_hdr_len = full_hdr;
                            }
                        }
                    } else {
                        // Full write header assembled!
                        let mut r = WireReader::new(&buf[..*target_hdr_len]);
                        let req_id = r.read_u32().unwrap();
                        let handle_bytes = r.read_bytes().unwrap();
                        let offset = r.read_u64().unwrap();
                        let data_len = r.read_u32().unwrap() as usize;

                        if data_len != rem {
                            let msg = if data_len > rem {
                                "write data truncated"
                            } else {
                                "trailing write bytes"
                            };
                            try_tx!(self.finish_or_skip_write(
                                out,
                                req_id,
                                SSH_FX_BAD_MESSAGE,
                                msg,
                                rem,
                            ));
                            incoming = &incoming[take..];
                        } else {
                            let (vfs_handle, first_err) =
                                match lookup_file_handle_in(&self.handles, handle_bytes) {
                                    Ok(vh) => (Some(vh), None),
                                    Err(e) => (None, Some(e)),
                                };

                            if data_len == 0 {
                                if out.reserve_packet(MAX_STATUS_REPLY_LEN).is_err() {
                                    return tx_full_or_consumed(total_in, incoming.len());
                                }
                                incoming = &incoming[take..];
                                self.rx_state = RxState::HEADER_EMPTY;
                                let res = match (vfs_handle, first_err) {
                                    (Some(vh), None) => {
                                        vfs.write_handle(vh, offset, &[], now_unix_s)
                                    }
                                    (_, Some(e)) => Err(e),
                                    _ => Err(FsError::InvalidHandle),
                                };
                                send_fs_result(out, req_id, res)?;
                            } else {
                                incoming = &incoming[take..];
                                self.rx_state = RxState::WriteData {
                                    req_id,
                                    handle: vfs_handle,
                                    offset,
                                    data_remaining: data_len,
                                    first_err,
                                };
                            }
                        }
                    }
                }

                RxState::WriteData {
                    req_id,
                    handle,
                    offset,
                    data_remaining,
                    first_err,
                } => {
                    let take = (*data_remaining).min(incoming.len());
                    if take == *data_remaining
                        && out.reserve_packet(MAX_STATUS_REPLY_LEN).is_err()
                    {
                        return tx_full_or_consumed(total_in, incoming.len());
                    }

                    let chunk = &incoming[..take];
                    if first_err.is_none()
                        && let Some(vh) = *handle
                        && let Err(e) = vfs.write_handle(vh, *offset, chunk, now_unix_s)
                    {
                        *first_err = Some(e);
                    }
                    *offset = offset.saturating_add(take as u64);
                    *data_remaining -= take;
                    incoming = &incoming[take..];

                    if *data_remaining == 0 {
                        let id = *req_id;
                        let err = *first_err;
                        self.rx_state = RxState::HEADER_EMPTY;
                        match err {
                            None => send_status(out, id, SSH_FX_OK, "OK")?,
                            Some(e) => send_fs_error(out, id, e)?,
                        }
                    }
                }

                RxState::SkipWrite {
                    req_id,
                    status,
                    msg,
                    remaining,
                } => {
                    let take = (*remaining).min(incoming.len());
                    if take == *remaining
                        && req_id.is_some()
                        && out.reserve_packet(MAX_STATUS_REPLY_LEN).is_err()
                    {
                        return tx_full_or_consumed(total_in, incoming.len());
                    }
                    *remaining -= take;
                    incoming = &incoming[take..];
                    if *remaining == 0 {
                        let id = *req_id;
                        let st = *status;
                        let m = *msg;
                        self.rx_state = RxState::HEADER_EMPTY;
                        if let Some(rid) = id {
                            send_status(out, rid, st, m)?;
                        }
                    }
                }
            }
        }
        Ok(total_in - incoming.len())
    }

    fn dispatch_control<S: FlashStorage>(
        &mut self,
        pkt_type: u8,
        payload_len: usize,
        vfs: &mut BaoVfs<S>,
        now_unix_s: u32,
        out: &mut dyn SftpTxSink,
    ) -> Result<(), SftpError> {
        let mut r = WireReader::new(&self.ctrl_buf[..payload_len]);

        if pkt_type == SSH_FXP_INIT {
            let _client_ver = r.read_u32().ok_or(SftpError::Protocol)?;
            out.reserve_packet(9)?;
            self.initialized = true;
            return send_version(out);
        }

        if !self.initialized {
            return Err(SftpError::Protocol);
        }

        let Some(req_id) = r.read_u32() else {
            return Err(SftpError::Protocol);
        };

        macro_rules! read_or_bad {
            ($expr:expr, $msg:expr) => {
                match $expr {
                    Some(v) => v,
                    None => return send_status(out, req_id, SSH_FX_BAD_MESSAGE, $msg),
                }
            };
        }

        match pkt_type {
            SSH_FXP_OPEN => {
                let path = read_or_bad!(r.read_str(), "bad open path");
                let pflags = read_or_bad!(r.read_u32(), "bad open flags");
                let attrs = read_or_bad!(r.read_attrs(), "bad open attrs");
                let flags = OpenFlags {
                    read: (pflags & SSH_FXF_READ) != 0,
                    write: (pflags & SSH_FXF_WRITE) != 0,
                    append: (pflags & SSH_FXF_APPEND) != 0,
                    create: (pflags & SSH_FXF_CREAT) != 0,
                    truncate: (pflags & SSH_FXF_TRUNC) != 0,
                    exclusive: (pflags & SSH_FXF_EXCL) != 0,
                };
                let mode = attrs.mode.unwrap_or(DEFAULT_FILE_MODE);
                let mtime = attrs.mtime.unwrap_or(now_unix_s);

                // Ensure TX sink can hold reply BEFORE mutating VFS or handle table.
                out.reserve_packet(MAX_STATUS_REPLY_LEN)?;
                // Ensure we have a free SFTP handle slot before opening in VFS.
                if self.handles.iter().all(|s| s.is_some()) {
                    return send_fs_error(out, req_id, FsError::TooManyHandles);
                }
                match vfs.open(path, flags, mode, mtime) {
                    Ok(vh) => {
                        let hid = self.insert_handle(OpenSftpHandle::File(vh));
                        send_handle(out, req_id, hid)
                    }
                    Err(e) => send_fs_error(out, req_id, e),
                }
            }

            SSH_FXP_CLOSE => {
                let hbytes = read_or_bad!(r.read_bytes(), "bad handle");
                run_status_op(out, req_id, || {
                    let slot_idx =
                        find_handle_slot_in(&self.handles, hbytes).ok_or(FsError::InvalidHandle)?;
                    match self.handles[slot_idx].take().unwrap().kind {
                        OpenSftpHandle::File(vh) => vfs.close(vh, now_unix_s),
                        OpenSftpHandle::Dir(_) => Ok(()),
                    }
                })
            }

            SSH_FXP_READ => {
                let hbytes = read_or_bad!(r.read_bytes(), "bad read handle");
                let offset = read_or_bad!(r.read_u64(), "bad read offset");
                let req_len = read_or_bad!(r.read_u32(), "bad read len");
                let vh = match self.lookup_file_handle(hbytes) {
                    Ok(vh) => vh,
                    Err(e) => return send_fs_error(out, req_id, e),
                };
                let to_read = (req_len as usize).min(self.max_read_chunk);
                if to_read == 0 {
                    return send_status(out, req_id, SSH_FX_EOF, "EOF");
                }
                if self.read_buf.len() < to_read {
                    let add = to_read - self.read_buf.len();
                    if self.read_buf.try_reserve_exact(add).is_err() {
                        return send_fs_error(out, req_id, FsError::NoSpace);
                    }
                    self.read_buf.resize(to_read, 0);
                }
                match vfs.read_handle(vh, offset, &mut self.read_buf[..to_read]) {
                    Ok(0) => send_status(out, req_id, SSH_FX_EOF, "EOF"),
                    Ok(n) => send_data(out, req_id, &self.read_buf[..n]),
                    Err(e) => send_fs_error(out, req_id, e),
                }
            }

            SSH_FXP_STAT | SSH_FXP_LSTAT => {
                let path = read_or_bad!(r.read_str(), "bad stat path");
                match vfs.stat(path) {
                    Ok(st) => send_attrs(out, req_id, &st),
                    Err(e) => send_fs_error(out, req_id, e),
                }
            }

            SSH_FXP_FSTAT => {
                let hbytes = read_or_bad!(r.read_bytes(), "bad fstat handle");
                let Some(slot_idx) = self.find_handle_slot(hbytes) else {
                    return send_fs_error(out, req_id, FsError::InvalidHandle);
                };
                match &self.handles[slot_idx].as_ref().unwrap().kind {
                    OpenSftpHandle::File(vh) => match vfs.fstat(*vh) {
                        Ok(st) => send_attrs(out, req_id, &st),
                        Err(e) => send_fs_error(out, req_id, e),
                    },
                    OpenSftpHandle::Dir(ds) => send_attrs(out, req_id, &ds.stat),
                }
            }

            SSH_FXP_SETSTAT => {
                let path = read_or_bad!(r.read_str(), "bad setstat path");
                let attrs = read_or_bad!(r.read_attrs(), "bad setstat attrs");
                run_status_op(out, req_id, || vfs.setstat(path, attrs))
            }

            SSH_FXP_FSETSTAT => {
                let hbytes = read_or_bad!(r.read_bytes(), "bad fsetstat handle");
                let attrs = read_or_bad!(r.read_attrs(), "bad fsetstat attrs");
                run_status_op(out, req_id, || {
                    let vh = self.lookup_file_handle(hbytes)?;
                    vfs.fsetstat(vh, attrs)
                })
            }

            SSH_FXP_OPENDIR => {
                let path = read_or_bad!(r.read_str(), "bad opendir path");
                out.reserve_packet(MAX_STATUS_REPLY_LEN)?;
                if self.handles.iter().all(|s| s.is_some()) {
                    return send_fs_error(out, req_id, FsError::TooManyHandles);
                }
                let dir_stat = match vfs.stat(path) {
                    Ok(st) if st.kind == FileKind::Directory => st,
                    Ok(_) => return send_fs_error(out, req_id, FsError::NotDirectory),
                    Err(e) => return send_fs_error(out, req_id, e),
                };
                let parent_stat = match canonicalize_path(path, MAX_VFS_PATH_LEN) {
                    Ok(rel) if !rel.is_empty() => {
                        let (parent, _) = parent_and_name(&rel);
                        vfs.stat(parent).unwrap_or(dir_stat)
                    }
                    _ => dir_stat,
                };
                let mut entries = Vec::new();
                let (Ok(()), Ok(dot), Ok(dotdot)) = (
                    entries.try_reserve(2),
                    try_alloc_string("."),
                    try_alloc_string(".."),
                ) else {
                    return send_fs_error(out, req_id, FsError::NoSpace);
                };
                entries.push(DirEntry {
                    name: dot,
                    stat: dir_stat,
                });
                entries.push(DirEntry {
                    name: dotdot,
                    stat: parent_stat,
                });

                match vfs.readdir(path) {
                    Ok(mut children) => {
                        if entries.try_reserve(children.len()).is_err() {
                            return send_fs_error(out, req_id, FsError::NoSpace);
                        }
                        entries.append(&mut children);
                        let hid = self.insert_handle(OpenSftpHandle::Dir(DirHandleState {
                            stat: dir_stat,
                            entries,
                            cursor: 0,
                        }));
                        send_handle(out, req_id, hid)
                    }
                    Err(e) => send_fs_error(out, req_id, e),
                }
            }

            SSH_FXP_READDIR => {
                let hbytes = read_or_bad!(r.read_bytes(), "bad readdir handle");
                let Some(slot_idx) = self.find_handle_slot(hbytes) else {
                    return send_fs_error(out, req_id, FsError::InvalidHandle);
                };
                let OpenSftpHandle::Dir(ds) = &mut self.handles[slot_idx].as_mut().unwrap().kind
                else {
                    return send_fs_error(out, req_id, FsError::NotDirectory);
                };
                if ds.cursor >= ds.entries.len() {
                    return send_status(out, req_id, SSH_FX_EOF, "EOF");
                }
                let end = (ds.cursor + READDIR_BATCH_SIZE).min(ds.entries.len());
                let slice = &ds.entries[ds.cursor..end];
                send_name_batch(out, req_id, slice)?;
                ds.cursor = end;
                Ok(())
            }

            SSH_FXP_REMOVE => {
                let path = read_or_bad!(r.read_str(), "bad remove path");
                run_status_op(out, req_id, || vfs.remove(path))
            }

            SSH_FXP_MKDIR => {
                let path = read_or_bad!(r.read_str(), "bad mkdir path");
                let attrs = read_or_bad!(r.read_attrs(), "bad mkdir attrs");
                let mode = attrs.mode.unwrap_or(DEFAULT_DIR_MODE);
                let mtime = attrs.mtime.unwrap_or(now_unix_s);
                run_status_op(out, req_id, || vfs.mkdir(path, mode, mtime))
            }

            SSH_FXP_RMDIR => {
                let path = read_or_bad!(r.read_str(), "bad rmdir path");
                run_status_op(out, req_id, || vfs.rmdir(path))
            }

            SSH_FXP_REALPATH => {
                let path = read_or_bad!(r.read_str(), "bad realpath");
                match vfs.canonicalize_abs(path) {
                    Ok(abs) => {
                        let stat = vfs.stat(&abs).ok();
                        send_realpath(out, req_id, &abs, stat.as_ref())
                    }
                    Err(e) => send_fs_error(out, req_id, e),
                }
            }

            SSH_FXP_RENAME => {
                let old_path = read_or_bad!(r.read_str(), "bad rename old");
                let new_path = read_or_bad!(r.read_str(), "bad rename new");
                run_status_op(out, req_id, || vfs.rename(old_path, new_path))
            }

            SSH_FXP_READLINK | SSH_FXP_SYMLINK | SSH_FXP_EXTENDED => {
                send_status(out, req_id, SSH_FX_OP_UNSUPPORTED, "unsupported")
            }

            _ => send_status(out, req_id, SSH_FX_OP_UNSUPPORTED, "unknown packet"),
        }
    }

    fn insert_handle(&mut self, kind: OpenSftpHandle) -> u32 {
        let slot_idx = self
            .handles
            .iter()
            .position(|s| s.is_none())
            .expect("caller checked free handle slot");
        let id = next_nonzero_id(&mut self.next_handle_id);
        self.handles[slot_idx] = Some(HandleSlot { id, kind });
        id
    }

    fn find_handle_slot(&self, handle_bytes: &[u8]) -> Option<usize> {
        find_handle_slot_in(&self.handles, handle_bytes)
    }

    fn lookup_file_handle(&self, handle_bytes: &[u8]) -> Result<VfsHandle, FsError> {
        lookup_file_handle_in(&self.handles, handle_bytes)
    }
}

#[inline]
fn tx_full_or_consumed(total_in: usize, remaining_in: usize) -> Result<usize, SftpError> {
    let consumed = total_in - remaining_in;
    if consumed > 0 {
        Ok(consumed)
    } else {
        Err(SftpError::TxFull)
    }
}

fn find_handle_slot_in(
    handles: &[Option<HandleSlot>; MAX_OPEN_HANDLES],
    handle_bytes: &[u8],
) -> Option<usize> {
    if handle_bytes.len() != 4 {
        return None;
    }
    let id = u32::from_be_bytes([
        handle_bytes[0],
        handle_bytes[1],
        handle_bytes[2],
        handle_bytes[3],
    ]);
    handles
        .iter()
        .position(|s| matches!(s, Some(slot) if slot.id == id))
}

fn lookup_file_handle_in(
    handles: &[Option<HandleSlot>; MAX_OPEN_HANDLES],
    handle_bytes: &[u8],
) -> Result<VfsHandle, FsError> {
    let idx = find_handle_slot_in(handles, handle_bytes).ok_or(FsError::InvalidHandle)?;
    match &handles[idx].as_ref().unwrap().kind {
        OpenSftpHandle::File(vh) => Ok(*vh),
        OpenSftpHandle::Dir(_) => Err(FsError::IsDirectory),
    }
}

// =============================================================================
// Wire Reader & Encoders
// =============================================================================

struct WireReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn read_u32(&mut self) -> Option<u32> {
        let bytes = self.buf.get(self.pos..self.pos + 4)?;
        self.pos += 4;
        Some(u32::from_be_bytes(bytes.try_into().ok()?))
    }

    fn read_u64(&mut self) -> Option<u64> {
        let bytes = self.buf.get(self.pos..self.pos + 8)?;
        self.pos += 8;
        Some(u64::from_be_bytes(bytes.try_into().ok()?))
    }

    fn read_bytes(&mut self) -> Option<&'a [u8]> {
        let len = self.read_u32()? as usize;
        if self.buf.len().saturating_sub(self.pos) < len {
            return None;
        }
        let slice = &self.buf[self.pos..self.pos + len];
        self.pos += len;
        Some(slice)
    }

    fn read_str(&mut self) -> Option<&'a str> {
        let bytes = self.read_bytes()?;
        core::str::from_utf8(bytes).ok()
    }

    fn read_attrs(&mut self) -> Option<SetAttr> {
        let flags = self.read_u32()?;
        let mut out = SetAttr::default();
        if (flags & SSH_FILEXFER_ATTR_SIZE) != 0 {
            let sz = self.read_u64()?;
            out.size = Some(sz.min(u32::MAX as u64) as u32);
        }
        if (flags & SSH_FILEXFER_ATTR_UIDGID) != 0 {
            let _uid = self.read_u32()?;
            let _gid = self.read_u32()?;
        }
        if (flags & SSH_FILEXFER_ATTR_PERMISSIONS) != 0 {
            let perms = self.read_u32()?;
            out.mode = Some((perms as u16) & POSIX_PERM_MASK);
        }
        if (flags & SSH_FILEXFER_ATTR_ACMODTIME) != 0 {
            let _atime = self.read_u32()?;
            let mtime = self.read_u32()?;
            out.mtime = Some(mtime);
        }
        if (flags & SSH_FILEXFER_ATTR_EXTENDED) != 0 {
            let count = self.read_u32()?;
            for _ in 0..count {
                let _k = self.read_bytes()?;
                let _v = self.read_bytes()?;
            }
        }
        Some(out)
    }
}

fn map_fs_error(e: FsError) -> (u32, &'static str) {
    match e {
        FsError::NotFound => (SSH_FX_NO_SUCH_FILE, "no such file"),
        FsError::PermissionDenied => (SSH_FX_PERMISSION_DENIED, "permission denied"),
        FsError::Unsupported => (SSH_FX_OP_UNSUPPORTED, "unsupported"),
        FsError::AlreadyExists => (SSH_FX_FAILURE, "already exists"),
        FsError::IsDirectory => (SSH_FX_FAILURE, "is a directory"),
        FsError::NotDirectory => (SSH_FX_FAILURE, "not a directory"),
        FsError::NotEmpty => (SSH_FX_FAILURE, "directory not empty"),
        FsError::InvalidPath => (SSH_FX_PERMISSION_DENIED, "invalid path"),
        FsError::NameTooLong => (SSH_FX_FAILURE, "name too long"),
        FsError::NoSpace => (SSH_FX_FAILURE, "no space left"),
        FsError::TooManyInodes => (SSH_FX_FAILURE, "too many files"),
        FsError::TooManyHandles => (SSH_FX_FAILURE, "too many open handles"),
        FsError::InvalidHandle => (SSH_FX_FAILURE, "invalid handle"),
        FsError::Io => (SSH_FX_FAILURE, "i/o error"),
        FsError::Corrupt => (SSH_FX_FAILURE, "filesystem corrupt"),
    }
}

fn send_fs_error(out: &mut dyn SftpTxSink, req_id: u32, e: FsError) -> Result<(), SftpError> {
    let (code, msg) = map_fs_error(e);
    send_status(out, req_id, code, msg)
}

fn run_status_op(
    out: &mut dyn SftpTxSink,
    req_id: u32,
    op: impl FnOnce() -> Result<(), FsError>,
) -> Result<(), SftpError> {
    out.reserve_packet(MAX_STATUS_REPLY_LEN)?;
    send_fs_result(out, req_id, op())
}

fn send_fs_result(
    out: &mut dyn SftpTxSink,
    req_id: u32,
    res: Result<(), FsError>,
) -> Result<(), SftpError> {
    match res {
        Ok(()) => send_status(out, req_id, SSH_FX_OK, "OK"),
        Err(e) => send_fs_error(out, req_id, e),
    }
}

fn write_pkt_hdr(
    out: &mut dyn SftpTxSink,
    pkt_type: u8,
    req_id: u32,
    body_len: usize,
) -> Result<(), SftpError> {
    out.reserve_packet(4 + body_len)?;
    let mut hdr = [0u8; 9];
    hdr[0..4].copy_from_slice(&(body_len as u32).to_be_bytes());
    hdr[4] = pkt_type;
    hdr[5..9].copy_from_slice(&req_id.to_be_bytes());
    out.write_all(&hdr)
}

fn write_wire_bytes(out: &mut dyn SftpTxSink, data: &[u8]) -> Result<(), SftpError> {
    out.write_all(&(data.len() as u32).to_be_bytes())?;
    out.write_all(data)
}

fn send_version(out: &mut dyn SftpTxSink) -> Result<(), SftpError> {
    write_pkt_hdr(out, SSH_FXP_VERSION, SFTP_VERSION, 5)
}

fn send_status(
    out: &mut dyn SftpTxSink,
    req_id: u32,
    code: u32,
    msg: &str,
) -> Result<(), SftpError> {
    // 1 (type) + 4 (req_id) + 4 (code) + 4 (msg len) + msg.len + 4 (lang len = 0)
    write_pkt_hdr(out, SSH_FXP_STATUS, req_id, 17 + msg.len())?;
    out.write_all(&code.to_be_bytes())?;
    write_wire_bytes(out, msg.as_bytes())?;
    out.write_all(&0u32.to_be_bytes())
}

fn send_handle(out: &mut dyn SftpTxSink, req_id: u32, hid: u32) -> Result<(), SftpError> {
    write_pkt_hdr(out, SSH_FXP_HANDLE, req_id, 13)?;
    write_wire_bytes(out, &hid.to_be_bytes())
}

fn send_data(out: &mut dyn SftpTxSink, req_id: u32, data: &[u8]) -> Result<(), SftpError> {
    write_pkt_hdr(out, SSH_FXP_DATA, req_id, 9 + data.len())?;
    write_wire_bytes(out, data)
}

/// Encoded length of full SFTP v3 `ATTRS` (flags + size + uid + gid + perms + atime + mtime = 32 B).
const FULL_ATTRS_LEN: usize = 4 + 8 + 4 + 4 + 4 + 4 + 4;

fn encode_full_attrs(stat: &FileStat) -> [u8; FULL_ATTRS_LEN] {
    let mut buf = [0u8; FULL_ATTRS_LEN];
    let flags = SSH_FILEXFER_ATTR_SIZE
        | SSH_FILEXFER_ATTR_UIDGID
        | SSH_FILEXFER_ATTR_PERMISSIONS
        | SSH_FILEXFER_ATTR_ACMODTIME;
    buf[0..4].copy_from_slice(&flags.to_be_bytes());
    buf[4..12].copy_from_slice(&(stat.size as u64).to_be_bytes());
    buf[20..24].copy_from_slice(&stat.sftp_permissions().to_be_bytes());
    buf[24..28].copy_from_slice(&stat.mtime.to_be_bytes()); // atime
    buf[28..32].copy_from_slice(&stat.mtime.to_be_bytes()); // mtime
    buf
}

fn send_attrs(out: &mut dyn SftpTxSink, req_id: u32, stat: &FileStat) -> Result<(), SftpError> {
    write_pkt_hdr(out, SSH_FXP_ATTRS, req_id, 5 + FULL_ATTRS_LEN)?;
    out.write_all(&encode_full_attrs(stat))
}

fn send_realpath(
    out: &mut dyn SftpTxSink,
    req_id: u32,
    abs_path: &str,
    stat: Option<&FileStat>,
) -> Result<(), SftpError> {
    let attrs_len = if stat.is_some() { FULL_ATTRS_LEN } else { 4 };
    let body_len = 9 + 2 * (4 + abs_path.len()) + attrs_len;
    write_pkt_hdr(out, SSH_FXP_NAME, req_id, body_len)?;
    out.write_all(&1u32.to_be_bytes())?; // count = 1
    write_wire_bytes(out, abs_path.as_bytes())?;
    write_wire_bytes(out, abs_path.as_bytes())?;
    if let Some(st) = stat {
        out.write_all(&encode_full_attrs(st))
    } else {
        out.write_all(&0u32.to_be_bytes())
    }
}

/// Fixed length of the `ls -l` prefix before the entry filename:
/// `"drwxr-xr-x 1 root root 12345678 Jan  1 00:00 "` (45 bytes).
const LONGNAME_PREFIX_LEN: usize = 45;

fn send_name_batch(
    out: &mut dyn SftpTxSink,
    req_id: u32,
    entries: &[DirEntry],
) -> Result<(), SftpError> {
    let mut total_body = 9; // type + req_id + count
    for e in entries {
        total_body += 4 + e.name.len() + 4 + (LONGNAME_PREFIX_LEN + e.name.len()) + FULL_ATTRS_LEN;
    }

    write_pkt_hdr(out, SSH_FXP_NAME, req_id, total_body)?;
    out.write_all(&(entries.len() as u32).to_be_bytes())?;

    for e in entries {
        let name_bytes = e.name.as_bytes();
        let prefix = format_longname_prefix(&e.stat);
        write_wire_bytes(out, name_bytes)?;
        out.write_all(&((LONGNAME_PREFIX_LEN + name_bytes.len()) as u32).to_be_bytes())?;
        out.write_all(&prefix)?;
        out.write_all(name_bytes)?;
        out.write_all(&encode_full_attrs(&e.stat))?;
    }
    Ok(())
}

fn write_u32_right(dst: &mut [u8], mut n: u32, pad: u8) {
    dst.fill(pad);
    let mut i = dst.len();
    loop {
        i -= 1;
        dst[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 || i == 0 {
            break;
        }
    }
}

fn format_longname_prefix(stat: &FileStat) -> [u8; LONGNAME_PREFIX_LEN] {
    let mut buf = *b"---------- 1 root root          Jan  1 00:00 ";
    if stat.kind == FileKind::Directory {
        buf[0] = b'd';
    }
    const RWX: [u8; 3] = *b"rwx";
    for i in 0..9 {
        if (stat.mode & (1 << (8 - i))) != 0 {
            buf[1 + i] = RWX[i % 3];
        }
    }
    write_u32_right(&mut buf[23..31], stat.size.min(99_999_999), b' ');
    let (mon, day, hour, min) = unix_to_mdhm(stat.mtime);
    buf[32..35].copy_from_slice(mon.as_bytes());
    write_u32_right(&mut buf[36..38], day, b' ');
    write_u32_right(&mut buf[39..41], hour, b'0');
    write_u32_right(&mut buf[42..44], min, b'0');
    buf
}

/// Convert Unix seconds to `(month_abbrev, day, hour, minute)` using Howard Hinnant's civil-from-days.
fn unix_to_mdhm(secs: u32) -> (&'static str, u32, u32, u32) {
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let hour = rem / 3_600;
    let min = (rem % 3_600) / 60;

    let z = days + 719_468;
    let doe = z.rem_euclid(146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as usize;
    let mon = MONTHS.get(m.saturating_sub(1)).copied().unwrap_or("Jan");
    (mon, d, hour, min)
}
