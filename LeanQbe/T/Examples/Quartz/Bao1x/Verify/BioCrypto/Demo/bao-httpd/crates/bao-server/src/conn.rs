//! Per-connection state machines and bounded transient `HandshakeSlot` pool.
//!
//! Memory discipline for Baochip-1x (1.2 MiB hard RAM cap):
//! - `HandshakePool` pre-allocates `max_handshakes` (`16..32`) transient `HandshakeSlot`s
//!   once at boot and releases each slot immediately upon `HandshakePoll::Complete` or
//!   on timeout/eviction (cancelling in-flight BIO crypto jobs!).
//! - Established HTTPS connections retain only `EstablishedConn` (140 B) plus compact
//!   streaming cursors (`TxStream`); zero-copy `ResponseBody::Prebaked(&'static [u8])`
//!   chunks encrypt straight into the single shared `RecordScratch` and `smoltcp` TX ring.

use alloc::boxed::Box;
use alloc::vec::Vec;

use bao_traits::{AsyncP256Sign, AsyncX25519};
use http_core::{MAX_BODY_BYTES, MAX_HEADER_BYTES};
use tls_slim::{EstablishedConn, HandshakeSlot};

/// Maximum buffered HTTP/1.1 request bytes (headers + body = 2560 B).
pub const MAX_HTTP_RX_BYTES: usize = MAX_HEADER_BYTES + MAX_BODY_BYTES;
/// Maximum single TLS application-data record reassembled if larger than TCP RX ring (4 KiB).
pub const MAX_TLS_RECORD_REASM: usize = 4096;

/// Fallible append helper preventing `handle_alloc_error` OOM panics on capped SRAM (`DIFF-5-01`).
#[inline]
pub fn try_extend_vec(dst: &mut Vec<u8>, src: &[u8]) -> bool {
    if dst.try_reserve_exact(src.len()).is_err() {
        return false;
    }
    dst.extend_from_slice(src);
    true
}

/// Fallible append helper for plaintext buffers (`MED-03` / `F3`): when appending `src` requires
/// reallocating `dst`, grows in bounded chunks (`<= 256 -> 256`, `<= 1024 -> 1024`, else
/// `next_power_of_two().min(MAX_HTTP_RX_BYTES.max(new_len))`, falling back to
/// `try_reserve_exact(new_len)`) to avoid `O(n^2)` 1-byte realloc+zeroize amplification,
/// and volatile-zeroizes the old backing buffer before dropping it.
#[inline]
pub fn try_extend_vec_zeroizing(dst: &mut Vec<u8>, src: &[u8]) -> bool {
    if src.is_empty() {
        return true;
    }
    if dst.capacity().saturating_sub(dst.len()) >= src.len() {
        dst.extend_from_slice(src);
        return true;
    }
    let Some(new_len) = dst.len().checked_add(src.len()) else {
        return false;
    };
    let target_cap = if new_len <= 256 {
        256
    } else if new_len <= 1024 {
        1024
    } else {
        new_len
            .checked_next_power_of_two()
            .unwrap_or(new_len)
            .min(MAX_HTTP_RX_BYTES.max(new_len))
    };
    let mut next = Vec::new();
    if next.try_reserve_exact(target_cap).is_err()
        && (target_cap == new_len || next.try_reserve_exact(new_len).is_err())
    {
        return false;
    }
    next.extend_from_slice(dst);
    next.extend_from_slice(src);
    tls_slim::sha256::zeroize(dst);
    *dst = next;
    true
}

/// Fallible `Vec` clone from slice preventing `handle_alloc_error` OOM panics (`DIFF-5-01`).
#[inline]
pub fn try_vec_from_slice(src: &[u8]) -> Option<Vec<u8>> {
    let mut v = Vec::new();
    try_extend_vec(&mut v, src).then_some(v)
}

/// Shared draining TX staging buffer helper unifying `HandshakeEntry`, `EstablishedState`,
/// and `HttpSlotState` while preserving exact public fields (`DIFF-5-01` OOM safety).
struct DrainBuf<'a> {
    buf: &'a mut Vec<u8>,
    off: &'a mut usize,
}

impl<'a> DrainBuf<'a> {
    #[inline]
    fn new(buf: &'a mut Vec<u8>, off: &'a mut usize) -> Self {
        Self { buf, off }
    }

    #[inline]
    fn clear_release(self) {
        *self.buf = Vec::new();
        *self.off = 0;
    }

    fn set(self, bytes: &[u8]) -> bool {
        self.buf.clear();
        *self.off = 0;
        try_extend_vec(self.buf, bytes)
    }

    fn enqueue(self, bytes: &[u8]) -> bool {
        if *self.off >= self.buf.len() {
            self.buf.clear();
            *self.off = 0;
        }
        try_extend_vec(self.buf, bytes)
    }

    fn advance(self, n: usize) -> bool {
        *self.off = self.off.saturating_add(n).min(self.buf.len());
        if *self.off >= self.buf.len() {
            // Release any temporary staging allocation once flushed.
            self.clear_release();
            true
        } else {
            false
        }
    }
}

/// One pre-allocated transient TLS 1.3 handshake slot.
pub struct HandshakeEntry {
    pub slot: Box<HandshakeSlot>,
    pub in_use: bool,
    pub tx_pending: Vec<u8>,
    pub tx_off: usize,
    /// True once ServerHello + encrypted handshake flight has been generated.
    pub flight_sent: bool,
    /// True once the initial TLS `ClientHello` record has been passed to the inspection hook.
    pub hello_inspected: bool,
    /// True while an async X25519 or P-256 crypto job is actively in flight (`OPT-1.1`).
    pub crypto_pending: bool,
}

impl HandshakeEntry {
    fn new() -> Self {
        Self {
            slot: Box::new(HandshakeSlot::new()),
            in_use: false,
            tx_pending: Vec::new(),
            tx_off: 0,
            flight_sent: false,
            hello_inspected: false,
            crypto_pending: false,
        }
    }

    fn reset(&mut self) {
        // `DIFF-5-13`: in-place reset avoids ~4.8 KiB stack temporary on RV32IMAC.
        self.slot.reset();
        self.in_use = false;
        DrainBuf::new(&mut self.tx_pending, &mut self.tx_off).clear_release();
        self.flight_sent = false;
        self.hello_inspected = false;
        self.crypto_pending = false;
    }

    #[inline]
    pub fn has_pending_tx(&self) -> bool {
        self.tx_off < self.tx_pending.len()
    }

    pub fn set_pending_tx(&mut self, bytes: &[u8]) -> bool {
        DrainBuf::new(&mut self.tx_pending, &mut self.tx_off).set(bytes)
    }

    pub fn advance_tx(&mut self, n: usize) {
        let _ = DrainBuf::new(&mut self.tx_pending, &mut self.tx_off).advance(n);
    }
}

/// Fixed pre-allocated pool of transient `HandshakeSlot`s.
pub struct HandshakePool {
    entries: Vec<HandshakeEntry>,
    in_use_count: usize,
}

impl HandshakePool {
    pub fn new(capacity: usize) -> Self {
        let cap = capacity.max(1);
        let mut entries = Vec::with_capacity(cap);
        for _ in 0..cap {
            entries.push(HandshakeEntry::new());
        }
        Self {
            entries,
            in_use_count: 0,
        }
    }

    #[inline]
    pub fn in_use_count(&self) -> usize {
        self.in_use_count
    }

    /// Allocate a free `HandshakeSlot` index, or `None` when saturated (triggers early shedding).
    pub fn allocate(&mut self) -> Option<usize> {
        for (idx, entry) in self.entries.iter_mut().enumerate() {
            if !entry.in_use {
                entry.reset();
                // `Neon #41 Q2 Rank 4`: enable split early-cert flight only on solo (`c=1`)
                // handshakes so `c >= 2` bursts coalesce into ONE ServerFlight TLS record.
                if self.in_use_count == 0 {
                    entry.slot.enable_early_cert_flight();
                }
                entry.in_use = true;
                self.in_use_count += 1;
                return Some(idx);
            }
        }
        None
    }

    #[inline]
    pub fn get(&self, idx: usize) -> Option<&HandshakeEntry> {
        self.entries.get(idx)
    }

    #[inline]
    pub fn get_mut(&mut self, idx: usize) -> Option<&mut HandshakeEntry> {
        self.entries.get_mut(idx)
    }

    /// Release a completed `HandshakeSlot` immediately back to the pool.
    pub fn free(&mut self, idx: usize) {
        if let Some(entry) = self.entries.get_mut(idx) {
            if entry.in_use {
                entry.reset();
                self.in_use_count = self.in_use_count.saturating_sub(1);
            }
        }
    }

    /// Cancel any in-flight BIO X25519 / P-256 job and release the slot.
    pub fn cancel_and_free(
        &mut self,
        idx: usize,
        x25519: &mut dyn AsyncX25519,
        p256: &mut dyn AsyncP256Sign,
    ) -> bool {
        let Some(entry) = self.entries.get_mut(idx).filter(|e| e.in_use) else {
            return false;
        };
        entry.slot.cancel(x25519, p256);
        self.free(idx);
        true
    }
}

/// Active outbound HTTP response stream for an established HTTPS connection.
pub enum TxStream {
    Idle,
    /// Zero-copy static XIP RRAM stream (chunks encrypted directly into shared `RecordScratch`).
    Prebaked {
        data: &'static [u8],
        offset: usize,
        close_after: bool,
    },
    /// Deferred dynamic response remainder (only populated if TCP TX ring was temporarily full).
    Dynamic {
        data: Vec<u8>,
        offset: usize,
        close_after: bool,
    },
}

impl TxStream {
    #[inline]
    pub fn is_idle(&self) -> bool {
        matches!(self, Self::Idle)
    }

    #[inline]
    pub fn remaining(&self) -> &[u8] {
        match self {
            Self::Idle => &[],
            Self::Prebaked { data, offset, .. } => &data[*offset..],
            Self::Dynamic { data, offset, .. } => &data[*offset..],
        }
    }

    /// Advance offset by `n` bytes. Returns `Some(close_after)` if stream is now complete.
    pub fn advance(&mut self, n: usize) -> Option<bool> {
        let (len, offset, close) = match self {
            Self::Idle => return None,
            Self::Prebaked {
                data,
                offset,
                close_after,
            } => (data.len(), offset, *close_after),
            Self::Dynamic {
                data,
                offset,
                close_after,
            } => (data.len(), offset, *close_after),
        };
        *offset = offset.saturating_add(n).min(len);
        if *offset >= len {
            // Overwriting with `Self::Idle` runs `Drop::drop`, zeroizing `Self::Dynamic::data`.
            *self = Self::Idle;
            Some(close)
        } else {
            None
        }
    }
}

impl Drop for TxStream {
    fn drop(&mut self) {
        if let Self::Dynamic { data, .. } = self {
            tls_slim::sha256::zeroize(data);
        }
    }
}

/// Sentinel value for [`EstablishedState::req_started_at_ms`] indicating no active
/// HTTP request header deadline (saves 8 B vs `Option<u64>`, `Neon #39 #5`).
pub const NO_REQ_STARTED: u64 = u64::MAX;

/// Sentinel value for [`EstablishedState::tx_window_offset_ms`] indicating the sliding
/// slow-reader drain window is not armed (saves 4 B vs `u64`, `Neon #39 #5`).
pub const NO_TX_WINDOW: u32 = u32::MAX;

/// Per-connection state for an established TLS 1.3 HTTPS socket.
pub struct EstablishedState {
    pub conn: EstablishedConn,
    /// Pre-encrypted TLS wire bytes awaiting TCP TX ring room (e.g. NST or KeyUpdate reply).
    pub raw_tx: Vec<u8>,
    pub raw_tx_off: usize,
    /// Zero-copy static or deferred dynamic HTTP response stream.
    pub tx_stream: TxStream,
    /// Lazy TLS record reassembly buffer (0 bytes allocated in steady state).
    pub rx_tls: Vec<u8>,
    /// Lazy split/pipelined HTTP plaintext buffer (0 bytes allocated in steady state).
    pub rx_http: Vec<u8>,
    /// Non-resettable monotonic timestamp (ms) when the first byte of the current
    /// HTTP request arrived (`F-05` post-TLS slowloris deadline), or [`NO_REQ_STARTED`].
    pub req_started_at_ms: u64,
    /// Non-resettable monotonic timestamp (ms) when the current large `tx_stream` started (`SH-01`).
    pub tx_stream_started_at_ms: u64,
    /// Cumulative plaintext bytes encrypted into TLS for the current large `tx_stream` (`SH-01`).
    pub tx_stream_bytes_sent: u32,
    /// Sliding-window drain checkpoint offset (ms) from `tx_stream_started_at_ms` for
    /// burst-then-trickle detection (`XAUD-W4A-M02`), or [`NO_TX_WINDOW`].
    pub tx_window_offset_ms: u32,
    /// Drained bytes at `tx_stream_started_at_ms + tx_window_offset_ms` (`XAUD-W4A-M02`).
    pub tx_window_drained_bytes: u32,
    /// True when we need to transmit TLS `close_notify` and close the socket once TX drains.
    pub pending_close_notify: bool,
    /// True when a keep-alive response finished encrypting but spilled into `raw_tx` (`MED-01`):
    /// defers `mark_keepalive_idle()` until `raw_tx` completely drains into `smoltcp`.
    pub pending_keepalive_idle: bool,
    /// True once local TLS/TCP close has been initiated.
    pub closing: bool,
    /// Consecutive 0-byte TLS `AppData` records observed since the last non-empty record (`F-05`).
    pub empty_app_records: u8,
    /// True if the active `tx_stream` holds a large-stream concurrency slot (`SH-01`).
    pub tx_stream_is_large: bool,
}

impl EstablishedState {
    pub fn new(conn: EstablishedConn) -> Self {
        Self {
            conn,
            raw_tx: Vec::new(),
            raw_tx_off: 0,
            tx_stream: TxStream::Idle,
            rx_tls: Vec::new(),
            rx_http: Vec::new(),
            req_started_at_ms: NO_REQ_STARTED,
            tx_stream_started_at_ms: 0,
            tx_stream_bytes_sent: 0,
            tx_window_offset_ms: NO_TX_WINDOW,
            tx_window_drained_bytes: 0,
            pending_close_notify: false,
            pending_keepalive_idle: false,
            closing: false,
            empty_app_records: 0,
            tx_stream_is_large: false,
        }
    }

    #[inline(always)]
    pub const fn req_started_ms(&self) -> Option<u64> {
        if self.req_started_at_ms == NO_REQ_STARTED {
            None
        } else {
            Some(self.req_started_at_ms)
        }
    }

    #[inline(always)]
    pub const fn set_req_started_ms(&mut self, ts: Option<u64>) {
        self.req_started_at_ms = match ts {
            Some(v) => v,
            None => NO_REQ_STARTED,
        };
    }

    #[inline(always)]
    pub const fn arm_tx_window(&mut self) {
        self.tx_window_offset_ms = 0;
        self.tx_window_drained_bytes = 0;
    }

    #[inline]
    pub fn has_raw_tx(&self) -> bool {
        self.raw_tx_off < self.raw_tx.len()
    }

    pub fn enqueue_raw_tx(&mut self, bytes: &[u8]) -> bool {
        DrainBuf::new(&mut self.raw_tx, &mut self.raw_tx_off).enqueue(bytes)
    }

    pub fn advance_raw_tx(&mut self, n: usize) {
        let _ = DrainBuf::new(&mut self.raw_tx, &mut self.raw_tx_off).advance(n);
    }
}

impl Drop for EstablishedState {
    fn drop(&mut self) {
        // `DIFF-5-07`: scrub buffered plaintext HTTP request data on close/abort/eviction.
        tls_slim::sha256::zeroize(&mut self.rx_http);
    }
}

/// Slot state parallel to `https_pool.slots()`.
///
/// Shrunk to exact 256 B power-of-2 stride on 32-bit RV32IMAC (`Neon #39 #5`),
/// saving 3,072 B SRAM across 128 slots and eliminating `mul 0x118`.
#[cfg_attr(target_pointer_width = "32", repr(align(16)))]
pub enum HttpsSlotState {
    Empty,
    Handshaking {
        conn_gen: u32,
        hs_idx: usize,
    },
    Established {
        conn_gen: u32,
        state: EstablishedState,
    },
}

#[cfg(target_pointer_width = "32")]
const _: () = assert!(core::mem::size_of::<HttpsSlotState>() == 256);
