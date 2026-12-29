//! Bare-metal zero-copy IPv4/TCP fast-path connection pool (`FastTcpPool`).

use alloc::boxed::Box;
use alloc::vec;
use core::mem::size_of;

use crate::checksum::{rfc1071_fold16, rfc1071_sum};
use crate::config::{
    ConfigError, FastTcpConfig, FastTcpCounters, HygieneSweepResult, PoolMemoryBreakdown,
    SlotPhase, TcpState,
};
use crate::hash_table::{ConnHashTable, IsnGenerator};
use crate::ring::{RxRingState, TxRingState};
use crate::wire::{
    AlignedTxBuf, DEFAULT_MSS, ETH_HDR_LEN, ETH_TYPE_ARP, ETH_TYPE_IPV4, IP_PROTO_ICMP,
    IP_PROTO_TCP, IPV4_MIN_HDR_LEN, MAX_FRAME_LEN, MIN_MSS, ParsedFrame, ParsedTcp, RxReject,
    TCP_ACK, TCP_FIN, TCP_MIN_HDR_LEN, TCP_PSH, TCP_RST, TCP_SYN, TCP_URG, TcpTxHeader,
    build_arp_reply, build_icmp_echo_reply_direct, build_tcp_direct_header,
    build_tcp_frame_parts_direct, ipv4_to_u32, is_valid_peer_ip, is_valid_unicast_mac,
    parse_arp_frame, parse_tcp_mss_option,
};

/// Maximum slots supported by the O(1) 256-bit slot bitmasks.
pub const MAX_SLOTS: usize = 256;

/// Minimum interval (ms) between RFC 5961 Challenge ACKs on a single slot (prevents amplification).
const CHALLENGE_ACK_COOLDOWN_MS: u64 = 200;

/// Minimum interval (ms) between duplicate-FIN re-ACKs on a single slot (`LOW-03`).
const DUP_FIN_ACK_COOLDOWN_MS: u64 = 50;

/// Minimum interval (ms) between duplicate-SYN SYN-ACK retransmits in `SynRcvd` (`LOW-08`).
const SYN_RCVD_DUP_SYN_COOLDOWN_MS: u64 = 200;

/// Global RFC 5961 Challenge ACK rate cap per 1000 ms window across all slots (`LOW-06`).
const GLOBAL_CHALLENGE_ACK_CAP_PER_SEC: u16 = 100;

/// Global stateless/unexpected RST rate cap per 1000 ms window (`LOW-06`).
const GLOBAL_STATELESS_RST_CAP_PER_SEC: u16 = 200;

/// Global ARP reply rate cap per 1000 ms window (`Neon #32 MED-01`).
const GLOBAL_ARP_REPLY_CAP_PER_SEC: u16 = 50;

/// Global ICMPv4 Echo reply rate cap per 1000 ms window (`Neon #32 MED-01`).
const GLOBAL_ICMP_REPLY_CAP_PER_SEC: u16 = 50;

/// Maximum RTO ceiling (ms).
const MAX_RTO_MS: u16 = 3_000;

/// Maximum zero-window persist probe interval (ms).
const MAX_PERSIST_MS: u16 = 2_000;

/// Minimum preferred age (ms) before evicting an existing pre-ClientHello slot on `max_pre_ch` pressure.
const PRE_CH_EVICT_MIN_AGE_MS: u64 = 20;

/// Minimum age (ms) before evicting a stale half-open `SynRcvd` slot when `max_syn_received` is full.
const SYN_RCVD_EVICT_MIN_AGE_MS: u64 = 100;

// Compact per-slot bitflags (`FastTcpSlot::flags`).
const FLAG_ACK_NEEDED: u16 = 1 << 0;
const FLAG_FIN_QUEUED: u16 = 1 << 1;
const FLAG_FIN_SENT: u16 = 1 << 2;
const FLAG_FIN_ACKED: u16 = 1 << 3;
const FLAG_RST_PENDING: u16 = 1 << 4;
const FLAG_HS_STARTED: u16 = 1 << 5;
const FLAG_HS_DONE: u16 = 1 << 6;
const FLAG_ZERO_WND_PROBING: u16 = 1 << 7;
const FLAG_CLOSE_AFTER_ACK: u16 = 1 << 8;
const FLAG_IN_PRE_CH: u16 = 1 << 9;
const FLAG_SYNACK_PENDING: u16 = 1 << 10;
const FLAG_FIN_EVER_SENT: u16 = 1 << 11;

/// Urgent control flags flushed in `poll_tx` Pass 1a (`tx_urgent_count`).
const FLAG_TX_URGENT: u16 = FLAG_RST_PENDING | FLAG_SYNACK_PENDING;

/// Sentinel value for `FastTcpPool::last_rx_slot` indicating an empty 1-entry MRU cache.
const NO_LAST_RX_SLOT: u16 = u16::MAX;

/// Standard 6-bit TCP control-flag mask (`FIN|SYN|RST|PSH|ACK|URG`) for `TCP-11`.
const TCP_BASE_FLAGS_MASK: u8 = TCP_FIN | TCP_SYN | TCP_RST | TCP_PSH | TCP_ACK | TCP_URG;

/// Sentinel value for `FastTcpSlot::last_challenge_ack_ms` indicating no Challenge ACK sent yet (`TCP-10`).
const NO_CHALLENGE_ACK_YET: u64 = u64::MAX;

/// Sequence-number comparison helpers (RFC 9293 modular 32-bit arithmetic).
#[inline(always)]
pub const fn seq_lt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

#[inline(always)]
pub const fn seq_le(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) <= 0
}

#[inline(always)]
pub const fn seq_gt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) > 0
}

#[inline(always)]
pub const fn seq_ge(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) >= 0
}

/// Minimal zero-allocation L2 Ethernet frame transmitter trait.
///
/// Return `Ok(())` when the frame was accepted by the NIC/driver, or `Err(())`
/// when the TX queue is temporarily full (backpressure).
pub trait FrameTx {
    fn send_frame(&mut self, frame: &[u8]) -> Result<(), ()>;

    /// Optional zero-copy direct-to-DMA TCP frame TX path (`Ok(true)` = sent directly,
    /// `Ok(false)` = unsupported -> caller falls back to [`Self::send_frame`], `Err(())` = TX full).
    #[inline]
    fn send_tcp_frame_direct(
        &mut self,
        _frame_len: usize,
        _hdr_words: &[u32],
        _tcp_partial_sum: u32,
        _p1: &[u8],
        _p2: &[u8],
    ) -> Result<bool, ()> {
        Ok(false)
    }
}

/// Zero-copy RX payload & TCP connection lifecycle callback trait.
pub trait FastTcpHandler {
    /// Invoked when a 3-way handshake completes (`SynRcvd -> Established`).
    fn on_accept(&mut self, _slot_idx: usize, _now_ms: u64) {}

    /// Zero-copy in-order payload delivery straight from the RX Ethernet frame.
    ///
    /// Return the number of bytes consumed immediately (`0..=payload.len()`).
    /// Any unconsumed tail `&payload[consumed..]` is automatically saved into
    /// the slot's RX ring buffer for later [`FastTcpPool::recv_slot`] reads.
    fn on_rx_data(&mut self, _slot_idx: usize, _payload: &[u8], _now_ms: u64) -> usize {
        0
    }

    /// Invoked when the peer delivers an in-order `FIN` (`Established -> CloseWait`).
    fn on_peer_fin(&mut self, _slot_idx: usize, _now_ms: u64) {}

    /// Invoked whenever a slot transitions to `Closed` (RST, clean FIN teardown,
    /// RTO abort, or hygiene timeout/eviction).
    fn on_closed(&mut self, _slot_idx: usize, _now_ms: u64) {}
}

/// Convenience [`FastTcpHandler`] that buffers all received payload bytes into per-slot RX rings.
#[derive(Debug, Default, Clone, Copy)]
pub struct BufferingHandler;

impl FastTcpHandler for BufferingHandler {}

/// Private `Sized` adapter forwarding `&mut dyn FrameTx` into shared generic helpers
/// exclusively on the RRAM `.text` `*_cold` path (never instantiated in `.sram_hot`).
struct DynFrameTx<'a>(&'a mut dyn FrameTx);

impl FrameTx for DynFrameTx<'_> {
    #[inline(always)]
    fn send_frame(&mut self, frame: &[u8]) -> Result<(), ()> {
        self.0.send_frame(frame)
    }

    #[inline(always)]
    fn send_tcp_frame_direct(
        &mut self,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<bool, ()> {
        self.0
            .send_tcp_frame_direct(frame_len, hdr_words, tcp_partial_sum, p1, p2)
    }
}

/// Private `Sized` adapter forwarding `&mut dyn FastTcpHandler` into shared generic helpers
/// exclusively on the RRAM `.text` `*_cold` path (never instantiated in `.sram_hot`).
struct DynHandler<'a>(&'a mut dyn FastTcpHandler);

impl FastTcpHandler for DynHandler<'_> {
    #[inline(always)]
    fn on_accept(&mut self, slot_idx: usize, now_ms: u64) {
        self.0.on_accept(slot_idx, now_ms);
    }

    #[inline(always)]
    fn on_rx_data(&mut self, slot_idx: usize, payload: &[u8], now_ms: u64) -> usize {
        self.0.on_rx_data(slot_idx, payload, now_ms)
    }

    #[inline(always)]
    fn on_peer_fin(&mut self, slot_idx: usize, now_ms: u64) {
        self.0.on_peer_fin(slot_idx, now_ms);
    }

    #[inline(always)]
    fn on_closed(&mut self, slot_idx: usize, now_ms: u64) {
        self.0.on_closed(slot_idx, now_ms);
    }
}

/// Compile-time section routing marker ensuring `*_cold` methods in RRAM `.text` NEVER
/// reference or monomorphize any `.sram_hot` function, while hot generic methods stay
/// 100% monomorphized inside `.sram_hot` with zero indirect vtable jumps.
trait TxPath {
    #[allow(clippy::too_many_arguments)]
    fn emit_slot_frame<T: FrameTx>(
        pool: &mut FastTcpPool,
        idx: usize,
        seq: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        tx_ring_range: Option<(usize, usize)>,
        tx: &mut T,
    ) -> Result<(), ()>;

    fn flush_slot_tx<T: FrameTx>(
        pool: &mut FastTcpPool,
        idx: usize,
        now_ms: u64,
        tx: &mut T,
        max_frames: usize,
        refresh_activity: bool,
    ) -> (usize, bool);
}

struct HotPath;

impl TxPath for HotPath {
    #[inline(always)]
    fn emit_slot_frame<T: FrameTx>(
        pool: &mut FastTcpPool,
        idx: usize,
        seq: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        tx_ring_range: Option<(usize, usize)>,
        tx: &mut T,
    ) -> Result<(), ()> {
        pool.emit_slot_frame_hot(idx, seq, flags, window, mss_opt, tx_ring_range, tx)
    }

    #[inline(always)]
    fn flush_slot_tx<T: FrameTx>(
        pool: &mut FastTcpPool,
        idx: usize,
        now_ms: u64,
        tx: &mut T,
        max_frames: usize,
        refresh_activity: bool,
    ) -> (usize, bool) {
        pool.flush_slot_tx_hot(idx, now_ms, tx, max_frames, refresh_activity)
    }
}

struct ColdPath;

impl TxPath for ColdPath {
    #[inline(always)]
    fn emit_slot_frame<T: FrameTx>(
        pool: &mut FastTcpPool,
        idx: usize,
        seq: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        tx_ring_range: Option<(usize, usize)>,
        tx: &mut T,
    ) -> Result<(), ()> {
        pool.emit_slot_frame_cold(idx, seq, flags, window, mss_opt, tx_ring_range, tx)
    }

    #[inline(always)]
    fn flush_slot_tx<T: FrameTx>(
        pool: &mut FastTcpPool,
        idx: usize,
        now_ms: u64,
        tx: &mut T,
        max_frames: usize,
        refresh_activity: bool,
    ) -> (usize, bool) {
        pool.flush_slot_tx_cold(idx, now_ms, tx, max_frames, refresh_activity)
    }
}

/// Result of processing one incoming L2 Ethernet frame via [`FastTcpPool::on_rx_frame`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RxOutcome {
    /// Valid TCP segment processed for `slot_idx`.
    TcpSlot(usize),
    /// Valid ARP request answered with an ARP reply.
    ArpReplied,
    /// Valid ICMPv4 echo request answered with an echo reply.
    IcmpReplied,
    /// SYN dropped by overload/admission gate (`max_syn_received` or pool full).
    SynDroppedOverload,
    /// Stateless RST emitted for stray packet targeting no active slot.
    StatelessRstSent,
    /// Frame ignored/dropped (bad checksum, fragment, wrong IP/port, etc.).
    Ignored(RxReject),
}

/// Compact per-connection TCP state block (exact 128 B power-of-2 stride to eliminate
/// `mul 0x78` on RV32IMAC, `Neon #39 #5`).
#[derive(Debug, Clone, Copy)]
#[repr(align(16))]
pub struct FastTcpSlot {
    peer_ip: u32,
    peer_mac: [u8; 6],
    peer_port: u16,

    snd_una: u32,
    snd_nxt: u32,
    snd_max: u32,
    rcv_nxt: u32,
    snd_wl1: u32,
    snd_wl2: u32,

    generation: u32,
    tx_offset: u32,
    syn_to_est_ms: u32,

    phase_entered_ms: u64,
    last_activity_ms: u64,
    retrans_deadline_ms: u64,
    last_challenge_ack_ms: u64,
    last_dup_fin_ack_ms: u64,

    rx_ring: RxRingState,
    tx_ring: TxRingState,

    cwnd: u16,
    ssthresh: u16,
    tx_cap: u16,
    snd_wnd: u16,
    peer_mss: u16,
    rto_ms: u16,
    ip_id: u16,
    flags: u16,

    state: TcpState,
    phase: SlotPhase,
    dup_ack_count: u8,
    retrans_count: u8,
    persist_count: u8,
}

impl FastTcpSlot {
    const fn empty() -> Self {
        Self {
            peer_ip: 0,
            peer_mac: [0; 6],
            peer_port: 0,
            snd_una: 0,
            snd_nxt: 0,
            snd_max: 0,
            rcv_nxt: 0,
            snd_wl1: 0,
            snd_wl2: 0,
            generation: 0,
            tx_offset: 0,
            syn_to_est_ms: 0,
            phase_entered_ms: 0,
            last_activity_ms: 0,
            retrans_deadline_ms: 0,
            last_challenge_ack_ms: NO_CHALLENGE_ACK_YET,
            last_dup_fin_ack_ms: NO_CHALLENGE_ACK_YET,
            rx_ring: RxRingState { head: 0, len: 0 },
            tx_ring: TxRingState {
                head: 0,
                sent: 0,
                len: 0,
            },
            cwnd: 0,
            ssthresh: u16::MAX,
            tx_cap: 0,
            snd_wnd: 0,
            peer_mss: DEFAULT_MSS,
            rto_ms: 200,
            ip_id: 0,
            flags: 0,
            state: TcpState::Closed,
            phase: SlotPhase::Free,
            dup_ack_count: 0,
            retrans_count: 0,
            persist_count: 0,
        }
    }

    #[inline(always)]
    const fn flag(&self, bit: u16) -> bool {
        (self.flags & bit) != 0
    }

    #[inline(always)]
    pub const fn state(&self) -> TcpState {
        self.state
    }

    #[inline(always)]
    pub const fn phase(&self) -> SlotPhase {
        self.phase
    }

    #[inline(always)]
    pub const fn peer_ip(&self) -> [u8; 4] {
        self.peer_ip.to_be_bytes()
    }

    #[inline(always)]
    pub const fn peer_ip_u32(&self) -> u32 {
        self.peer_ip
    }

    #[inline(always)]
    pub const fn peer_port(&self) -> u16 {
        self.peer_port
    }

    #[inline(always)]
    pub const fn peer_mac(&self) -> [u8; 6] {
        self.peer_mac
    }

    #[inline(always)]
    pub const fn generation(&self) -> u32 {
        self.generation
    }

    #[inline(always)]
    pub const fn peer_mss(&self) -> u16 {
        self.peer_mss
    }

    #[inline(always)]
    pub const fn snd_una(&self) -> u32 {
        self.snd_una
    }

    #[inline(always)]
    pub const fn snd_nxt(&self) -> u32 {
        self.snd_nxt
    }

    #[inline(always)]
    pub const fn snd_max(&self) -> u32 {
        self.snd_max
    }

    #[inline(always)]
    pub const fn rcv_nxt(&self) -> u32 {
        self.rcv_nxt
    }

    #[inline(always)]
    pub const fn snd_wnd(&self) -> u16 {
        self.snd_wnd
    }

    #[inline(always)]
    pub const fn rx_buffered(&self) -> usize {
        self.rx_ring.len()
    }

    #[inline(always)]
    pub const fn tx_queued(&self) -> usize {
        self.tx_ring.len()
    }

    #[inline(always)]
    pub const fn tx_inflight(&self) -> usize {
        self.tx_ring.inflight()
    }

    #[inline(always)]
    pub const fn tx_capacity(&self) -> usize {
        self.tx_cap as usize
    }

    #[inline(always)]
    pub const fn tx_unsent(&self) -> usize {
        self.tx_ring.unsent()
    }

    #[inline(always)]
    pub const fn handshake_started(&self) -> bool {
        self.flag(FLAG_HS_STARTED)
    }

    #[inline(always)]
    pub const fn handshake_done(&self) -> bool {
        self.flag(FLAG_HS_DONE)
    }

    #[inline(always)]
    pub const fn is_rst_pending(&self) -> bool {
        self.flag(FLAG_RST_PENDING)
    }

    #[inline(always)]
    const fn has_pending_tx(&self) -> bool {
        if self.state as u8 == TcpState::Closed as u8 {
            return false;
        }
        if self.flag(FLAG_RST_PENDING) || self.flag(FLAG_ACK_NEEDED) {
            return true;
        }
        if self.state as u8 == TcpState::SynRcvd as u8 {
            return self.flag(FLAG_SYNACK_PENDING);
        }
        let eff_wnd = if self.snd_wnd < self.cwnd {
            self.snd_wnd as usize
        } else {
            self.cwnd as usize
        };
        let can_send_data =
            self.tx_ring.unsent() > 0 && eff_wnd > self.tx_ring.inflight();
        let can_send_fin = self.tx_ring.unsent() == 0
            && self.flag(FLAG_FIN_QUEUED)
            && !self.flag(FLAG_FIN_SENT)
            && !self.flag(FLAG_ZERO_WND_PROBING);
        can_send_data || can_send_fin
    }

    #[inline(always)]
    const fn rcv_wnd(&self, rx_buf_size: usize) -> u16 {
        let free = self.rx_ring.free(rx_buf_size);
        if free > u16::MAX as usize {
            u16::MAX
        } else {
            free as u16
        }
    }

    #[inline(always)]
    fn next_ip_id(&mut self) -> u16 {
        let id = self.ip_id;
        self.ip_id = self.ip_id.wrapping_add(1);
        id
    }
}

const _: () = assert!(size_of::<FastTcpSlot>() == 128);

/// Word/halfword 6-byte MAC equality helper (zero `memcmp(..., 6)` on RV32IMAC `opt-level="s"`).
#[inline(always)]
const fn mac_eq(a: [u8; 6], b: [u8; 6]) -> bool {
    let a0 = u32::from_ne_bytes([a[0], a[1], a[2], a[3]]);
    let b0 = u32::from_ne_bytes([b[0], b[1], b[2], b[3]]);
    let a1 = u16::from_ne_bytes([a[4], a[5]]);
    let b1 = u16::from_ne_bytes([b[4], b[5]]);
    ((a0 ^ b0) | ((a1 ^ b1) as u32)) == 0
}

#[cold]
#[inline(never)]
fn update_peer_mac_cold(dst: &mut [u8; 6], src: [u8; 6]) {
    let w = u32::from_ne_bytes([src[0], src[1], src[2], src[3]]).to_ne_bytes();
    let h = u16::from_ne_bytes([src[4], src[5]]).to_ne_bytes();
    dst[0] = w[0];
    dst[1] = w[1];
    dst[2] = w[2];
    dst[3] = w[3];
    dst[4] = h[0];
    dst[5] = h[1];
}

/// Pure 32-bit slot bitmask helpers (`[u32; 8]` for 256 slots — ZERO `__ashldi3`/`__lshrdi3`
/// on RV32IMAC, `Neon #33 #2`).
#[inline(always)]
fn mask_set(mask: &mut [u32; 8], idx: usize) {
    if idx < MAX_SLOTS {
        mask[idx >> 5] |= 1u32 << (idx & 31);
    }
}

#[inline(always)]
fn mask_clear(mask: &mut [u32; 8], idx: usize) {
    if idx < MAX_SLOTS {
        mask[idx >> 5] &= !(1u32 << (idx & 31));
    }
}

#[inline(always)]
fn mask_first_set(mask: &[u32; 8]) -> Option<usize> {
    let mut w = 0usize;
    while w < 8 {
        let bits = mask[w];
        if bits != 0 {
            return Some((w << 5) + bits.trailing_zeros() as usize);
        }
        w += 1;
    }
    None
}

/// Zero-closure cyclic `[u32; 8]` bitmask cursor over `tx_ready_mask` starting at `cursor`
/// (`Neon #48 Rank #4`). Reads each mask word lazily via `next_idx(&self.tx_ready_mask)` so
/// callers can mutably borrow `self` between yielded slot indices with zero stack snapshots.
struct TxReadyIter {
    n: usize,
    words: usize,
    start_bit: usize,
    total_steps: usize,
    w: usize,
    step: usize,
    bits: u32,
    base: usize,
}

impl TxReadyIter {
    #[inline(always)]
    fn new(cursor: usize, n: usize, words: usize) -> Self {
        let start_bit = cursor & 31;
        Self {
            n,
            words,
            start_bit,
            total_steps: words + usize::from(start_bit != 0),
            w: cursor >> 5,
            step: 0,
            bits: 0,
            base: 0,
        }
    }

    #[inline(always)]
    fn next_idx(&mut self, mask: &[u32; 8]) -> Option<usize> {
        loop {
            if self.bits != 0 {
                let idx = self.base + self.bits.trailing_zeros() as usize;
                self.bits &= self.bits - 1;
                if idx < self.n {
                    return Some(idx);
                }
                self.bits = 0;
            }
            if self.step >= self.total_steps {
                return None;
            }
            let mut bits = mask[self.w];
            if self.step == 0 {
                bits &= !0u32 << self.start_bit;
            } else if self.step == self.words {
                bits &= (1u32 << self.start_bit) - 1;
            }
            self.base = self.w << 5;
            self.bits = bits;
            self.step += 1;
            self.w += 1;
            if self.w == self.words {
                self.w = 0;
            }
        }
    }
}

#[inline(always)]
const fn mask_u32_to_u64(mask: &[u32; 8]) -> [u64; 4] {
    [
        (mask[0] as u64) | ((mask[1] as u64) << 32),
        (mask[2] as u64) | ((mask[3] as u64) << 32),
        (mask[4] as u64) | ((mask[5] as u64) << 32),
        (mask[6] as u64) | ((mask[7] as u64) << 32),
    ]
}

/// Pre-allocated, zero-hot-alloc bare-metal IPv4/TCP fast-path connection pool.
pub struct FastTcpPool {
    config: FastTcpConfig,
    local_ip_u32: u32,
    rx_buf_size: usize,
    /// `rx_buf_size.trailing_zeros()` when power-of-2 (`idx << shift`), or `255` fallback (`Neon #39 #5`).
    rx_buf_shift: u8,
    slots: Box<[FastTcpSlot]>,
    rx_slab: Box<[u8]>,
    tx_slab: Box<[u8]>,
    table: ConnHashTable,
    isn_gen: IsnGenerator,
    free_mask: [u32; 8],
    active_mask: [u32; 8],
    tx_ready_mask: [u32; 8],
    tx_rr_cursor: usize,
    tx_ready_count: u16,
    tx_urgent_count: u16,
    tx_ack_count: u16,
    last_rx_slot: u16,
    active_count: u16,
    syn_rcvd_count: u16,
    pre_ch_count: u16,
    stateless_ip_id: u16,
    syn_gate_active: bool,
    challenge_ack_window_ms: u64,
    challenge_ack_window_count: u16,
    stateless_rst_window_ms: u64,
    stateless_rst_window_count: u16,
    arp_reply_window_ms: u64,
    arp_reply_window_count: u16,
    icmp_reply_window_ms: u64,
    icmp_reply_window_count: u16,
    counters: FastTcpCounters,
}

impl FastTcpPool {
    /// Pre-allocate all slots, RX/TX ring slabs, and O(1) connection hash table once at boot.
    ///
    /// Fails closed with [`ConfigError::ZeroRandomSeed`] if `config.random_seed == 0` (`TCP-04`).
    /// Zero heap allocations occur after this constructor returns.
    pub fn new(mut config: FastTcpConfig) -> Result<Self, ConfigError> {
        if config.random_seed == 0 {
            return Err(ConfigError::ZeroRandomSeed);
        }
        const MAX_TX_CAP_ALIGNED: usize = (u16::MAX as usize) & !3; // 65_532
        let num_sockets = config.num_sockets.clamp(1, MAX_SLOTS);
        let rx_buf_size = config.rx_buf_size.clamp(256, u16::MAX as usize);
        let rx_buf_shift = if rx_buf_size.is_power_of_two() {
            rx_buf_size.trailing_zeros() as u8
        } else {
            255u8
        };
        let tx_buf_size = (config.tx_buf_size.clamp(536, MAX_TX_CAP_ALIGNED) + 3) & !3;
        let tx_buf_fast_size =
            if config.fast_tx_slots > 0 && config.tx_buf_fast_size > tx_buf_size {
                (config.tx_buf_fast_size.min(MAX_TX_CAP_ALIGNED) + 3) & !3
            } else {
                0
            };
        let fast_tx_slots = if tx_buf_fast_size > tx_buf_size {
            config.fast_tx_slots.min(num_sockets)
        } else {
            0
        };
        if config.initial_rto_ms == 0 {
            config.initial_rto_ms = 200;
        }
        if config.persist_probe_ms == 0 {
            config.persist_probe_ms = 200;
        }
        config.num_sockets = num_sockets;
        config.rx_buf_size = rx_buf_size;
        config.tx_buf_size = tx_buf_size;
        config.tx_buf_fast_size = tx_buf_fast_size;
        config.fast_tx_slots = fast_tx_slots;

        let mut slots = vec![FastTcpSlot::empty(); num_sockets].into_boxed_slice();
        let total_tx_bytes = fast_tx_slots
            .saturating_mul(tx_buf_fast_size)
            .saturating_add((num_sockets - fast_tx_slots).saturating_mul(tx_buf_size));
        // Reserve 3 extra prefix bytes so every slot's TX slice base lands at exact `addr % 4 == 2`
        // regardless of heap alignment (`Neon #39 #2`): since `MSS = 1460 % 4 == 0` and every
        // `tx_cap % 4 == 0`, peeling the first 2 payload bytes into `DirectTcpHeader::hdr_words`
        // aligns `rem_p1` to `0 mod 4` on 100% of full-MTU bulk segments!
        let tx_slab = vec![0u8; total_tx_bytes.saturating_add(3)].into_boxed_slice();
        let align_pad = (2usize.wrapping_sub(tx_slab.as_ptr() as usize)) & 3;
        let mut tx_cursor: usize = align_pad;
        for (i, slot) in slots.iter_mut().enumerate() {
            let cap = if i < fast_tx_slots {
                tx_buf_fast_size
            } else {
                tx_buf_size
            };
            slot.tx_offset = tx_cursor as u32;
            slot.tx_cap = cap as u16;
            tx_cursor = tx_cursor.saturating_add(cap);
        }
        let rx_slab = vec![0u8; num_sockets * rx_buf_size].into_boxed_slice();
        let table = ConnHashTable::new(num_sockets, config.random_seed);
        let isn_gen = IsnGenerator::new(config.random_seed);

        let mut free_mask = [0u32; 8];
        for i in 0..num_sockets {
            mask_set(&mut free_mask, i);
        }

        Ok(Self {
            local_ip_u32: ipv4_to_u32(config.local_ip),
            config,
            rx_buf_size,
            rx_buf_shift,
            slots,
            rx_slab,
            tx_slab,
            table,
            isn_gen,
            free_mask,
            active_mask: [0u32; 8],
            tx_ready_mask: [0u32; 8],
            tx_rr_cursor: 0,
            tx_ready_count: 0,
            tx_urgent_count: 0,
            tx_ack_count: 0,
            last_rx_slot: NO_LAST_RX_SLOT,
            active_count: 0,
            syn_rcvd_count: 0,
            pre_ch_count: 0,
            stateless_ip_id: 1,
            syn_gate_active: false,
            challenge_ack_window_ms: NO_CHALLENGE_ACK_YET,
            challenge_ack_window_count: 0,
            stateless_rst_window_ms: NO_CHALLENGE_ACK_YET,
            stateless_rst_window_count: 0,
            arp_reply_window_ms: NO_CHALLENGE_ACK_YET,
            arp_reply_window_count: 0,
            icmp_reply_window_ms: NO_CHALLENGE_ACK_YET,
            icmp_reply_window_count: 0,
            counters: FastTcpCounters::default(),
        })
    }

    /// Convenience constructor for host tests: substitutes a non-zero deterministic seed
    /// when `config.random_seed == 0`. Never compiled on bare-metal `target_os = "none"`
    /// (`RA80-L04`); production firmware MUST call [`Self::new`] with TRNG entropy.
    #[cfg(not(target_os = "none"))]
    #[doc(hidden)]
    pub fn new_for_test(mut config: FastTcpConfig) -> Self {
        if config.random_seed == 0 {
            config.random_seed = 0x5445_5354_5345_4544; // "TESTSEED"
        }
        match Self::new(config) {
            Ok(pool) => pool,
            Err(_) => unreachable!("non-zero seed is always valid"),
        }
    }

    /// Exact memory breakdown of this pool's pre-allocated structures.
    pub fn memory_breakdown(&self) -> PoolMemoryBreakdown {
        let slot_struct_bytes = size_of::<FastTcpSlot>();
        let slots_total_bytes = self.slots.len() * slot_struct_bytes;
        let hash_table_bytes = self.table.capacity() * size_of::<u16>();
        let rx_slab_bytes = self.rx_slab.len();
        let tx_slab_bytes: usize = self.slots.iter().map(|s| s.tx_cap as usize).sum();
        let tx_scratch_bytes = 0;
        PoolMemoryBreakdown {
            num_sockets: self.slots.len(),
            slot_struct_bytes,
            slots_total_bytes,
            hash_table_bytes,
            rx_slab_bytes,
            tx_slab_bytes,
            tx_scratch_bytes,
            total_bytes: slots_total_bytes
                + hash_table_bytes
                + rx_slab_bytes
                + self.tx_slab.len()
                + tx_scratch_bytes,
        }
    }

    #[inline]
    pub fn config(&self) -> &FastTcpConfig {
        &self.config
    }

    #[inline]
    pub fn num_sockets(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub fn slots(&self) -> &[FastTcpSlot] {
        &self.slots
    }

    #[inline]
    pub fn slot(&self, idx: usize) -> Option<&FastTcpSlot> {
        self.slots.get(idx)
    }

    #[inline]
    pub fn counters(&self) -> FastTcpCounters {
        self.counters
    }

    #[inline]
    pub fn active_slots_mask(&self) -> [u64; 4] {
        mask_u32_to_u64(&self.active_mask)
    }

    /// Native 32-bit active slot bitmask (`[u32; 8]`, zero `__ashldi3` on RV32IMAC).
    #[inline(always)]
    pub const fn active_slots_mask_u32(&self) -> [u32; 8] {
        self.active_mask
    }

    #[inline]
    pub fn tx_ready_slots_mask(&self) -> [u64; 4] {
        mask_u32_to_u64(&self.tx_ready_mask)
    }

    /// O(1) check whether any slot currently has pending TX work (zero mask packing).
    #[inline(always)]
    pub const fn has_tx_ready(&self) -> bool {
        self.tx_ready_count != 0
    }

    /// Iterate over every currently active (non-`Closed`) slot index in O(active).
    #[inline]
    pub fn for_each_active_slot(&self, mut f: impl FnMut(usize)) {
        let n = self.slots.len();
        if n == 0 {
            return;
        }
        let end_word = (n - 1) >> 5;
        let mut w = 0usize;
        while w <= end_word && w < 8 {
            let mut bits = self.active_mask[w];
            let base = w << 5;
            while bits != 0 {
                f(base + bits.trailing_zeros() as usize);
                bits &= bits - 1;
            }
            w += 1;
        }
    }

    #[inline]
    pub fn active_conns(&self) -> u16 {
        self.active_count
    }

    #[inline]
    pub fn syn_rcvd_count(&self) -> usize {
        self.syn_rcvd_count as usize
    }

    #[inline]
    pub fn pre_ch_count(&self) -> usize {
        self.pre_ch_count as usize
    }

    pub fn inflight_handshakes(&self) -> u16 {
        let mut n = 0u16;
        self.for_each_active_slot(|idx| {
            if self.slots[idx].phase == SlotPhase::Handshaking {
                n = n.saturating_add(1);
            }
        });
        n
    }

    pub fn idle_keepalive_conns(&self) -> u16 {
        let mut n = 0u16;
        self.for_each_active_slot(|idx| {
            if self.slots[idx].phase == SlotPhase::KeepAliveIdle {
                n = n.saturating_add(1);
            }
        });
        n
    }

    #[inline]
    pub fn utilization_pct(&self) -> u8 {
        let cap = self.slots.len();
        if cap == 0 {
            return 100;
        }
        let active = self.active_count as usize;
        // `Neon #33 #6`: power-of-2 fast path eliminates hardware `divu` on 128-slot pools.
        let pct = if cap.is_power_of_two() {
            (active * 100) >> cap.trailing_zeros()
        } else {
            (active * 100) / cap
        };
        pct.min(100) as u8
    }

    /// Enable or disable the L2/admission SYN gate (mirrors `bao-server` overload protection).
    ///
    /// When active, incoming pure `SYN` packets for unknown 4-tuples are dropped immediately
    /// (`RxOutcome::SynDroppedOverload`) with zero slot allocation and zero RST emitted,
    /// while existing established/handshaking connections continue uninterrupted.
    #[inline]
    pub fn set_syn_gate_active(&mut self, active: bool) {
        self.syn_gate_active = active;
    }

    /// Whether the L2/admission SYN gate is currently active.
    #[inline]
    pub fn syn_gate_active(&self) -> bool {
        self.syn_gate_active
    }

    /// TX ring buffer capacity in bytes for `idx` (reflecting tiered `fast_tx_slots`).
    #[inline]
    pub fn slot_tx_capacity(&self, idx: usize) -> usize {
        self.slots.get(idx).map(|s| s.tx_cap as usize).unwrap_or(0)
    }

    /// Free bytes available in `slot_idx`'s TX ring buffer.
    #[inline]
    pub fn tx_free(&self, idx: usize) -> usize {
        let Some(slot) = self.slots.get(idx) else {
            return 0;
        };
        if !matches!(slot.state, TcpState::Established | TcpState::CloseWait)
            || slot.flag(FLAG_FIN_QUEUED)
            || slot.flag(FLAG_RST_PENDING)
        {
            return 0;
        }
        slot.tx_ring.free(slot.tx_cap as usize)
    }

    /// Free bytes available in `idx`'s TX ring buffer (ergonomic alias for `bao-server`).
    #[inline]
    pub fn tx_free_space(&self, idx: usize) -> usize {
        self.tx_free(idx)
    }

    /// Unread bytes currently buffered in `idx`'s RX ring buffer.
    #[inline]
    pub fn rx_available(&self, idx: usize) -> usize {
        self.slots.get(idx).map(|s| s.rx_ring.len()).unwrap_or(0)
    }

    /// First contiguous unread RX slice for `idx` (non-empty whenever `rx_available(idx) > 0`).
    #[inline]
    pub fn rx_peek_slice(&self, idx: usize) -> &[u8] {
        self.peek_rx_slot(idx).0
    }

    #[inline]
    pub fn can_send(&self, idx: usize) -> bool {
        self.tx_free(idx) > 0
    }

    #[inline]
    pub fn can_recv(&self, idx: usize) -> bool {
        self.slots
            .get(idx)
            .map(|s| !s.rx_ring.is_empty())
            .unwrap_or(false)
    }

    /// Process one raw L2 Ethernet frame on the zero-copy fast path.
    ///
    /// - Answers rate-limited ARP requests (`50/s`) and (if enabled) ICMP echo requests (`50/s`).
    /// - Validates L2 destination MAC (`LOW-01`), IPv4/TCP checksums, and looks up existing
    ///   TCP slots in O(1) via MRU cache + [`ConnHashTable`].
    /// - Delivers in-order TCP payloads straight from `&frame[..]` to `handler.on_rx_data()`
    ///   with zero intermediate copies and zero 44-byte `ParsedFrame` by-value `memcpy` (`Neon #33 #3`).
    #[inline(never)]
    #[cfg_attr(
        all(feature = "sram-hot", target_arch = "riscv32"),
        unsafe(link_section = ".sram_hot.dp")
    )]
    pub fn on_rx_frame<T: FrameTx, H: FastTcpHandler>(
        &mut self,
        frame: &[u8],
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> RxOutcome {
        self.on_rx_frame_inner::<HotPath, T, H>(frame, now_ms, tx, handler)
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::on_rx_frame`]
    /// for low-rate secondary pools (e.g. Port-22 SSH), preventing `.sram_hot` duplication.
    #[inline(never)]
    pub fn on_rx_frame_cold(
        &mut self,
        frame: &[u8],
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
    ) -> RxOutcome {
        let mut dtx = DynFrameTx(tx);
        let mut dh = DynHandler(handler);
        self.on_rx_frame_inner::<ColdPath, _, _>(frame, now_ms, &mut dtx, &mut dh)
    }

    #[inline(always)]
    fn on_rx_frame_inner<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        frame: &[u8],
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> RxOutcome {
        self.counters.rx_frames = self.counters.rx_frames.wrapping_add(1);

        if frame.len() < ETH_HDR_LEN {
            return self.reject_frame(RxReject::TooShort);
        }
        let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
        if ethertype != ETH_TYPE_IPV4 {
            return self.on_rx_non_ipv4(frame, ethertype, now_ms, tx);
        }
        if frame.len() < ETH_HDR_LEN + IPV4_MIN_HDR_LEN {
            return self.reject_frame(RxReject::TooShort);
        }
        // `Neon #32 LOW-01`: IPv4 frames MUST target our unicast `local_mac`.
        let lm = self.config.mac_addr;
        if frame[0] != lm[0]
            || frame[1] != lm[1]
            || frame[2] != lm[2]
            || frame[3] != lm[3]
            || frame[4] != lm[4]
            || frame[5] != lm[5]
        {
            return self.reject_frame(RxReject::NotForUs);
        }
        let ver_ihl = frame[14];
        if (ver_ihl >> 4) != 4 {
            return self.reject_frame(RxReject::BadIpv4Header);
        }
        let ihl_bytes = ((ver_ihl & 0x0f) as usize) * 4;
        if ihl_bytes < IPV4_MIN_HDR_LEN {
            return self.reject_frame(RxReject::BadIpv4Header);
        }
        let total_len = u16::from_be_bytes([frame[16], frame[17]]) as usize;
        if total_len < ihl_bytes || ETH_HDR_LEN + total_len > frame.len() {
            return self.reject_frame(RxReject::BadIpv4Header);
        }
        // Reject all IPv4 fragments (MF=1 or non-zero fragment offset).
        let flags_frag = u16::from_be_bytes([frame[20], frame[21]]);
        if (flags_frag & 0x3FFF) != 0 {
            return self.reject_frame(RxReject::Ipv4Fragment);
        }
        let src_ip = u32::from_be_bytes([frame[26], frame[27], frame[28], frame[29]]);
        let dst_ip = u32::from_be_bytes([frame[30], frame[31], frame[32], frame[33]]);
        if dst_ip != self.local_ip_u32 {
            return self.reject_frame(RxReject::NotForUs);
        }
        if !is_valid_peer_ip(src_ip, self.local_ip_u32, self.config.prefix_len) {
            return self.reject_frame(RxReject::BadSourceIp);
        }
        let ip_addrs_sum = (src_ip >> 16) + (src_ip & 0xffff) + (dst_ip >> 16) + (dst_ip & 0xffff);
        let ip_ok = if ihl_bytes == IPV4_MIN_HDR_LEN {
            let ip_sum = u16::from_be_bytes([frame[14], frame[15]]) as u32
                + (total_len as u32)
                + u16::from_be_bytes([frame[18], frame[19]]) as u32
                + (flags_frag as u32)
                + u16::from_be_bytes([frame[22], frame[23]]) as u32
                + u16::from_be_bytes([frame[24], frame[25]]) as u32
                + ip_addrs_sum;
            rfc1071_fold16(ip_sum) == 0xffff
        } else {
            Self::verify_ipv4_opts_checksum(frame, ihl_bytes)
        };
        if !ip_ok {
            return self.reject_frame(RxReject::BadIpv4Checksum);
        }
        let src_mac = [frame[6], frame[7], frame[8], frame[9], frame[10], frame[11]];
        if !is_valid_unicast_mac(src_mac) {
            return self.reject_frame(RxReject::BadSourceMac);
        }
        let Some(l4) = frame.get(ETH_HDR_LEN + ihl_bytes..ETH_HDR_LEN + total_len) else {
            return self.reject_frame(RxReject::BadIpv4Header);
        };
        let proto = frame[23];
        if proto != IP_PROTO_TCP {
            return self.on_rx_non_tcp_ipv4(l4, proto, src_mac, src_ip, now_ms, tx);
        }

        if l4.len() < TCP_MIN_HDR_LEN {
            return self.reject_frame(RxReject::BadTcpHeader);
        }
        let src_port = u16::from_be_bytes([l4[0], l4[1]]);
        let dst_port = u16::from_be_bytes([l4[2], l4[3]]);
        if dst_port != self.config.listen_port {
            return self.reject_frame(RxReject::WrongPort);
        }
        if src_port == 0 {
            return self.reject_frame(RxReject::BadTcpHeader);
        }
        let data_off_byte = l4[12];
        let data_off = ((data_off_byte >> 4) as usize) * 4;
        if data_off < TCP_MIN_HDR_LEN || data_off > l4.len() {
            return self.reject_frame(RxReject::BadTcpHeader);
        }
        let seq = u32::from_be_bytes([l4[4], l4[5], l4[6], l4[7]]);
        let ack = u32::from_be_bytes([l4[8], l4[9], l4[10], l4[11]]);
        let flags = l4[13];
        let window = u16::from_be_bytes([l4[14], l4[15]]);
        let tcp_pseudo = ip_addrs_sum + (IP_PROTO_TCP as u32) + (l4.len() as u32);
        let tcp_cksum_ok = if l4.len() == TCP_MIN_HDR_LEN {
            let sum = tcp_pseudo
                + (src_port as u32)
                + (dst_port as u32)
                + (seq >> 16)
                + (seq & 0xffff)
                + (ack >> 16)
                + (ack & 0xffff)
                + ((data_off_byte as u32) << 8)
                + (flags as u32)
                + (window as u32)
                + u16::from_be_bytes([l4[16], l4[17]]) as u32
                + u16::from_be_bytes([l4[18], l4[19]]) as u32;
            rfc1071_fold16(sum) == 0xffff
        } else {
            let tcp_body = rfc1071_fold16(rfc1071_sum(l4)) as u32;
            rfc1071_fold16(tcp_pseudo + tcp_body) == 0xffff
        };
        if !tcp_cksum_ok {
            return self.reject_frame(RxReject::BadTcpChecksum);
        }

        // TCP-11: Reject invalid flag combinations (NULL/ECN-only scan, SYN+FIN, SYN+RST, FIN+RST).
        let base_flags = flags & TCP_BASE_FLAGS_MASK;
        if base_flags == 0
            || (base_flags & (TCP_SYN | TCP_FIN)) == (TCP_SYN | TCP_FIN)
            || (base_flags & (TCP_SYN | TCP_RST)) == (TCP_SYN | TCP_RST)
            || (base_flags & (TCP_FIN | TCP_RST)) == (TCP_FIN | TCP_RST)
        {
            return self.reject_frame(RxReject::BadTcpHeader);
        }

        let mss = if (flags & TCP_SYN) != 0 && data_off > TCP_MIN_HDR_LEN {
            l4.get(TCP_MIN_HDR_LEN..data_off)
                .and_then(parse_tcp_mss_option)
        } else {
            None
        };
        let Some(payload) = l4.get(data_off..) else {
            return self.reject_frame(RxReject::BadTcpHeader);
        };
        self.counters.rx_tcp_valid = self.counters.rx_tcp_valid.wrapping_add(1);

        let seg = ParsedTcp {
            src_mac,
            src_ip,
            dst_ip,
            src_port,
            dst_port,
            seq,
            ack,
            flags,
            window,
            mss,
            payload,
        };
        self.handle_tcp_segment::<P, T, H>(&seg, now_ms, tx, handler)
    }

    #[cold]
    #[inline(never)]
    fn reject_frame(&mut self, reason: RxReject) -> RxOutcome {
        self.record_reject(reason);
        RxOutcome::Ignored(reason)
    }

    #[cold]
    #[inline(never)]
    fn verify_ipv4_opts_checksum(frame: &[u8], ihl_bytes: usize) -> bool {
        frame
            .get(ETH_HDR_LEN..ETH_HDR_LEN + ihl_bytes)
            .is_some_and(|hdr| rfc1071_fold16(rfc1071_sum(hdr)) == 0xffff)
    }

    /// Cold non-IPv4 handler: ARP requests (`LOW-01` dst MAC check + `MED-01` 50/s rate cap)
    /// and unknown EtherTypes.
    #[cold]
    #[inline(never)]
    fn on_rx_non_ipv4(
        &mut self,
        frame: &[u8],
        ethertype: u16,
        now_ms: u64,
        tx: &mut dyn FrameTx,
    ) -> RxOutcome {
        if ethertype != ETH_TYPE_ARP {
            return self.reject_frame(RxReject::UnknownEtherType);
        }
        // `Neon #32 LOW-01`: ARP frames MUST target our unicast MAC or L2 broadcast.
        let dst_mac = [frame[0], frame[1], frame[2], frame[3], frame[4], frame[5]];
        if dst_mac != self.config.mac_addr && dst_mac != [0xff; 6] {
            return self.reject_frame(RxReject::NotForUs);
        }
        match parse_arp_frame(frame, self.local_ip_u32, self.config.prefix_len) {
            ParsedFrame::ArpRequest { src_mac, src_ip } => {
                // `Neon #32 MED-01`: Cap ARP replies at 50/s globally.
                if !Self::allow_global_rate(
                    &mut self.arp_reply_window_ms,
                    &mut self.arp_reply_window_count,
                    GLOBAL_ARP_REPLY_CAP_PER_SEC,
                    now_ms,
                ) {
                    return RxOutcome::Ignored(RxReject::NotForUs);
                }
                let mut tx_scratch = AlignedTxBuf::new();
                let len = build_arp_reply(
                    &mut tx_scratch,
                    self.config.mac_addr,
                    self.local_ip_u32,
                    src_mac,
                    src_ip,
                );
                if len > 0 && tx.send_frame(tx_scratch.frame(len)).is_ok() {
                    self.arp_reply_window_count = self.arp_reply_window_count.saturating_add(1);
                    self.counters.tx_frames = self.counters.tx_frames.wrapping_add(1);
                    self.counters.rx_arp_replies = self.counters.rx_arp_replies.wrapping_add(1);
                } else {
                    self.counters.tx_full_drops = self.counters.tx_full_drops.wrapping_add(1);
                }
                RxOutcome::ArpReplied
            }
            ParsedFrame::Ignored(reason) => self.reject_frame(reason),
            _ => self.reject_frame(RxReject::NotForUs),
        }
    }

    /// Cold non-TCP IPv4 handler: ICMPv4 Echo Requests (`MED-01` 50/s rate cap).
    #[cold]
    #[inline(never)]
    fn on_rx_non_tcp_ipv4(
        &mut self,
        l4: &[u8],
        proto: u8,
        src_mac: [u8; 6],
        src_ip: u32,
        now_ms: u64,
        tx: &mut dyn FrameTx,
    ) -> RxOutcome {
        if !self.config.enable_icmp_echo || proto != IP_PROTO_ICMP {
            return self.reject_frame(RxReject::NotForUs);
        }
        if l4.len() < 8 || ETH_HDR_LEN + IPV4_MIN_HDR_LEN + l4.len() > MAX_FRAME_LEN {
            return self.reject_frame(RxReject::BadIcmp);
        }
        // ICMP Echo Request: type == 8, code == 0.
        if l4[0] != 8 || l4[1] != 0 || rfc1071_fold16(rfc1071_sum(l4)) != 0xffff {
            return self.reject_frame(RxReject::BadIcmp);
        }
        // `Neon #32 MED-01`: Cap ICMP Echo replies at 50/s globally.
        if !Self::allow_global_rate(
            &mut self.icmp_reply_window_ms,
            &mut self.icmp_reply_window_count,
            GLOBAL_ICMP_REPLY_CAP_PER_SEC,
            now_ms,
        ) {
            return RxOutcome::Ignored(RxReject::NotForUs);
        }
        let ip_id = self.next_stateless_ip_id();
        let mut tx_scratch = AlignedTxBuf::new();
        let len = build_icmp_echo_reply_direct(
            &mut tx_scratch,
            self.config.mac_addr,
            self.local_ip_u32,
            src_mac,
            src_ip,
            ip_id,
            l4,
        );
        if len > 0 && tx.send_frame(tx_scratch.frame(len)).is_ok() {
            self.icmp_reply_window_count = self.icmp_reply_window_count.saturating_add(1);
            self.counters.tx_frames = self.counters.tx_frames.wrapping_add(1);
            self.counters.rx_icmp_replies = self.counters.rx_icmp_replies.wrapping_add(1);
        } else {
            self.counters.tx_full_drops = self.counters.tx_full_drops.wrapping_add(1);
        }
        RxOutcome::IcmpReplied
    }

    #[cold]
    #[inline(never)]
    fn record_reject(&mut self, reason: RxReject) {
        match reason {
            RxReject::BadIpv4Checksum | RxReject::BadTcpChecksum => {
                self.counters.rx_dropped_bad_checksum =
                    self.counters.rx_dropped_bad_checksum.wrapping_add(1);
            }
            RxReject::Ipv4Fragment => {
                self.counters.rx_dropped_fragment =
                    self.counters.rx_dropped_fragment.wrapping_add(1);
            }
            RxReject::BadSourceIp => {
                self.counters.rx_dropped_bad_src_ip =
                    self.counters.rx_dropped_bad_src_ip.wrapping_add(1);
            }
            _ => {
                self.counters.rx_dropped_invalid =
                    self.counters.rx_dropped_invalid.wrapping_add(1);
            }
        }
    }

    #[inline(always)]
    fn handle_tcp_segment<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        seg: &ParsedTcp<'_>,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> RxOutcome {
        // 1-entry MRU peer cache (`Elegance #11 #10`): skips HalfSipHash-1-3 on 100% of
        // `c=1` ACKs and coalesced RX bursts while staying invalidated on `release_slot`.
        let cached = self.last_rx_slot as usize;
        let existing = if let Some(s) = self.slots.get(cached)
            && s.state != TcpState::Closed
            && s.peer_ip == seg.src_ip
            && s.peer_port == seg.src_port
        {
            Some(cached)
        } else {
            let slots_ref = &self.slots;
            let found = self.table.lookup(seg.src_ip, seg.src_port, |idx| {
                let s = &slots_ref[idx];
                s.state != TcpState::Closed
                    && s.peer_ip == seg.src_ip
                    && s.peer_port == seg.src_port
            });
            if let Some(idx) = found {
                self.last_rx_slot = idx as u16;
            }
            found
        };

        let Some(slot_idx) = existing else {
            return self.handle_new_connection::<P, T, H>(seg, now_ms, tx, handler);
        };

        // TCP-15-09: Short-circuit doomed slots awaiting RST flush; never invoke
        // `on_accept`, `on_rx_data`, or `on_peer_fin` once `FLAG_RST_PENDING` is set.
        if self.slots[slot_idx].flag(FLAG_RST_PENDING) {
            return self.handle_doomed_rst_slot(slot_idx, now_ms, tx, handler);
        }

        // TCP-01: Do NOT overwrite `peer_mac` before sequence & ACK validation passes!
        let state = self.slots[slot_idx].state;
        match state {
            TcpState::Closed => RxOutcome::Ignored(RxReject::NotForUs),
            TcpState::SynRcvd => {
                self.handle_syn_rcvd::<P, T, H>(slot_idx, seg, now_ms, tx, handler);
                RxOutcome::TcpSlot(slot_idx)
            }
            TcpState::Established
            | TcpState::CloseWait
            | TcpState::FinWait1
            | TcpState::FinWait2
            | TcpState::Closing
            | TcpState::LastAck => {
                self.handle_established_or_closing::<P, T, H>(slot_idx, seg, now_ms, tx, handler);
                RxOutcome::TcpSlot(slot_idx)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_doomed_rst_slot(
        &mut self,
        slot_idx: usize,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
    ) -> RxOutcome {
        if self.emit_slot_rst_cold(slot_idx, tx).is_ok() {
            self.release_slot_cold(slot_idx, now_ms, handler);
        }
        RxOutcome::TcpSlot(slot_idx)
    }

    #[cold]
    #[inline(never)]
    fn handle_new_connection<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        seg: &ParsedTcp<'_>,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> RxOutcome {
        // Never reply to RST.
        if (seg.flags & TCP_RST) != 0 {
            return RxOutcome::Ignored(RxReject::NotForUs);
        }

        // Pure SYN (`SYN=1, ACK=0`): run L2/admission gate BEFORE touching any slot.
        if (seg.flags & (TCP_SYN | TCP_ACK)) == TCP_SYN {
            if self.syn_gate_active {
                self.counters.syn_dropped_overload =
                    self.counters.syn_dropped_overload.wrapping_add(1);
                return RxOutcome::SynDroppedOverload;
            }
            let max_syn = self
                .config
                .hygiene
                .effective_max_syn_received(self.slots.len());
            if (self.syn_rcvd_count as usize) >= max_syn {
                // Evict oldest stale half-open `SynRcvd` slot (`>= 100 ms` old) before dropping
                // a fresh visitor SYN so lingering SYN flood slots never starve legit bursts.
                let mut oldest_stale_syn: Option<(usize, u64)> = None;
                self.for_each_active_slot(|idx| {
                    let s = &self.slots[idx];
                    if s.state == TcpState::SynRcvd
                        && !s.flag(FLAG_RST_PENDING)
                        && now_ms.saturating_sub(s.phase_entered_ms) >= SYN_RCVD_EVICT_MIN_AGE_MS
                        && oldest_stale_syn.is_none_or(|(_, ts)| s.phase_entered_ms < ts)
                    {
                        oldest_stale_syn = Some((idx, s.phase_entered_ms));
                    }
                });
                if let Some((victim, _)) = oldest_stale_syn {
                    self.release_slot(victim, now_ms, handler);
                    self.counters.reaped_syn_rcvd = self.counters.reaped_syn_rcvd.wrapping_add(1);
                } else {
                    self.counters.syn_dropped_overload =
                        self.counters.syn_dropped_overload.wrapping_add(1);
                    return RxOutcome::SynDroppedOverload;
                }
            }
            let Some(slot_idx) = mask_first_set(&self.free_mask) else {
                self.counters.syn_dropped_overload =
                    self.counters.syn_dropped_overload.wrapping_add(1);
                return RxOutcome::SynDroppedOverload;
            };

            let iss = match self.config.isn_fn {
                Some(f) => f(),
                None => self.isn_gen.generate(
                    self.local_ip_u32,
                    self.config.listen_port,
                    seg.src_ip,
                    seg.src_port,
                    now_ms,
                ),
            };
            let peer_mss = seg
                .mss
                .map(|m| m.clamp(MIN_MSS, DEFAULT_MSS))
                .unwrap_or(MIN_MSS);
            let slot_tx_cap = self.slots[slot_idx].tx_cap as u32;
            let iw10 = (10u32 * peer_mss as u32)
                .min(slot_tx_cap)
                .max(peer_mss as u32);

            if !self.table.insert(seg.src_ip, seg.src_port, slot_idx) {
                self.counters.syn_dropped_overload =
                    self.counters.syn_dropped_overload.wrapping_add(1);
                return RxOutcome::SynDroppedOverload;
            }

            mask_clear(&mut self.free_mask, slot_idx);
            mask_set(&mut self.active_mask, slot_idx);
            self.active_count = self.active_count.saturating_add(1);
            self.syn_rcvd_count = self.syn_rcvd_count.saturating_add(1);
            self.counters.syn_accepted = self.counters.syn_accepted.wrapping_add(1);

            self.replace_slot_flags(slot_idx, 0);
            self.last_rx_slot = slot_idx as u16;
            let slot = &mut self.slots[slot_idx];
            slot.generation = slot.generation.wrapping_add(1);
            slot.peer_ip = seg.src_ip;
            slot.peer_mac = seg.src_mac;
            slot.peer_port = seg.src_port;
            slot.rcv_nxt = seg.seq.wrapping_add(1);
            slot.snd_una = iss;
            slot.snd_nxt = iss.wrapping_add(1);
            slot.snd_max = iss.wrapping_add(1);
            slot.snd_wl1 = seg.seq;
            slot.snd_wl2 = iss;
            slot.snd_wnd = seg.window;
            slot.peer_mss = peer_mss;
            slot.cwnd = iw10.min(u16::MAX as u32) as u16;
            slot.ssthresh = u16::MAX;
            slot.rto_ms = self.config.initial_rto_ms;
            slot.rx_ring.reset();
            slot.tx_ring.reset();
            slot.state = TcpState::SynRcvd;
            slot.phase = SlotPhase::SynReceived;
            slot.dup_ack_count = 0;
            slot.retrans_count = 0;
            slot.persist_count = 0;
            slot.syn_to_est_ms = 0;
            slot.phase_entered_ms = now_ms;
            slot.last_activity_ms = now_ms;
            slot.retrans_deadline_ms = now_ms.saturating_add(self.config.initial_rto_ms as u64);
            slot.last_challenge_ack_ms = NO_CHALLENGE_ACK_YET;
            slot.last_dup_fin_ack_ms = NO_CHALLENGE_ACK_YET;

            if self.emit_syn_ack::<P, T>(slot_idx, tx).is_err() {
                // LOW-02: Retry SYN-ACK on the very next `poll_tx` tick instead of waiting 200 ms RTO.
                self.set_slot_flag(slot_idx, FLAG_SYNACK_PENDING, true);
                self.mark_tx_ready(slot_idx);
            }
            return RxOutcome::TcpSlot(slot_idx);
        }

        // RFC 9293 §3.10.7.1 + LOW-06: emit rate-limited stateless RST (200/s global cap)
        // for stray non-SYN segment targeting closed port.
        let (rst_seq, rst_ack, rst_flags) = if (seg.flags & TCP_ACK) != 0 {
            (seg.ack, 0u32, TCP_RST)
        } else {
            let seg_len = seg.payload.len() as u32
                + u32::from((seg.flags & TCP_FIN) != 0)
                + u32::from((seg.flags & TCP_SYN) != 0);
            (0u32, seg.seq.wrapping_add(seg_len), TCP_RST | TCP_ACK)
        };
        let ip_id = self.next_stateless_ip_id();
        if !self.emit_stateless_rst(
            seg.src_mac,
            seg.src_ip,
            seg.src_port,
            rst_seq,
            rst_ack,
            rst_flags,
            ip_id,
            now_ms,
            tx,
        ) {
            return RxOutcome::Ignored(RxReject::NotForUs);
        }
        RxOutcome::StatelessRstSent
    }

    #[cold]
    #[inline(never)]
    fn handle_syn_rcvd<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        slot_idx: usize,
        seg: &ParsedTcp<'_>,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) {
        let slot = &self.slots[slot_idx];

        // Retransmitted SYN from same peer (lost SYN-ACK): rate-limited SYN|ACK retransmit (`LOW-08`).
        if (seg.flags & (TCP_SYN | TCP_ACK)) == TCP_SYN {
            if seg.seq == slot.rcv_nxt.wrapping_sub(1) {
                let synack_pending = slot.flag(FLAG_SYNACK_PENDING);
                if (synack_pending
                    || now_ms.saturating_sub(slot.last_activity_ms) >= SYN_RCVD_DUP_SYN_COOLDOWN_MS)
                    && self.emit_syn_ack::<P, T>(slot_idx, tx).is_ok()
                {
                    self.set_slot_flag(slot_idx, FLAG_SYNACK_PENDING, false);
                    self.slots[slot_idx].last_activity_ms = now_ms;
                    if !self.slots[slot_idx].has_pending_tx() {
                        self.clear_tx_ready(slot_idx);
                    }
                }
            } else if seg.seq == slot.rcv_nxt {
                // RFC 5961 §4.2: in-window pure SYN in SynRcvd -> rate-limited Challenge ACK.
                self.send_challenge_ack(slot_idx, now_ms, tx);
            }
            return;
        }

        // RST in SynRcvd (`Neon #32 LOW-03` / RFC 5961 §3.2): accept ONLY if exact `seq == rcv_nxt`.
        if (seg.flags & TCP_RST) != 0 {
            if seg.seq == slot.rcv_nxt {
                self.release_slot(slot_idx, now_ms, handler);
            } else {
                self.counters.rfc5961_rst_rejected =
                    self.counters.rfc5961_rst_rejected.wrapping_add(1);
            }
            return;
        }

        // TCP-02 / TCP-15-05 / LOW-01: Check `seg.seq != rcv_nxt` BEFORE `seg.ack != snd_nxt`
        // (RFC 9293 §3.10.7.4 Step 1) so off-path segments with wrong seq emit a rate-limited
        // Challenge ACK instead of an un-rate-limited RST.
        if seg.seq != slot.rcv_nxt {
            self.counters.rx_dropped_unacceptable_seq =
                self.counters.rx_dropped_unacceptable_seq.wrapping_add(1);
            self.send_challenge_ack(slot_idx, now_ms, tx);
            return;
        }

        // TCP-15-05 / LOW-02: RFC 5961 §4.2: Reject any in-window SYN (including `SYN|ACK`)
        // with a Challenge ACK before completing 3WHS.
        if (seg.flags & TCP_SYN) != 0 {
            self.send_challenge_ack(slot_idx, now_ms, tx);
            return;
        }

        if (seg.flags & TCP_ACK) == 0 {
            return;
        }

        // ACK must acknowledge our SYN (`seg.ack == snd_nxt`).
        if seg.ack != slot.snd_nxt {
            // RFC 9293 + LOW-06: rate-limited RST with `seq = seg.ack` to pinned `peer_mac`, stay in SynRcvd.
            let peer_mac = slot.peer_mac;
            let ip_id = self.slots[slot_idx].next_ip_id();
            let _ = self.emit_stateless_rst(
                peer_mac,
                seg.src_ip,
                seg.src_port,
                seg.ack,
                0,
                TCP_RST,
                ip_id,
                now_ms,
                tx,
            );
            return;
        }

        // TCP-06 / Track 12B P0: Enforce concurrent pre-ClientHello slot cap at 3WHS completion.
        // Instead of RSTing the brand-new arriving visitor when Slowloris attackers fill all
        // `max_pre_ch` slots, evict the oldest existing `FLAG_IN_PRE_CH` slot (preferring 0-byte
        // `rx_ring.is_empty()` stalled attackers and `age >= 20 ms`, falling back to younger
        // stalled slots under sustained floods) so legit 3WHS visitors succeed cleanly!
        let max_pre_ch = self
            .config
            .hygiene
            .effective_max_pre_ch_slots(self.slots.len());
        if (self.pre_ch_count as usize) >= max_pre_ch {
            // Lexicographic `(tier, phase_entered_ms)` eviction key (`Elegance #11 #15`):
            //   tier 0/1: age >= 20 ms (`rx_ring.len() < 5` before `>= 5`)
            //   tier 2/3: 0 < age < 20 ms (`< 5` before `>= 5`)
            //   tier 4/5: age == 0 && max_pre_ch >= 8 (`< 5` before `>= 5`)
            let mut best: Option<((u8, u64), usize)> = None;

            self.for_each_active_slot(|idx| {
                if idx == slot_idx {
                    return;
                }
                let s = &self.slots[idx];
                if !s.flag(FLAG_IN_PRE_CH) || s.flag(FLAG_RST_PENDING) {
                    return;
                }
                let age = now_ms.saturating_sub(s.phase_entered_ms);
                let age_band: u8 = if age >= PRE_CH_EVICT_MIN_AGE_MS {
                    0
                } else if age > 0 {
                    2
                } else if max_pre_ch >= 8 {
                    4
                } else {
                    return;
                };
                // `Audit #84 MED-02`: treat `< 5` bytes (incomplete TLS record header) as the
                // stalled/empty tier so 1-byte Slowloris drips cannot outrank fresh visitors.
                let tier = age_band + u8::from(s.rx_ring.len() >= 5);
                let key = (tier, s.phase_entered_ms);
                if best.is_none_or(|(prev_key, _)| key < prev_key) {
                    best = Some((key, idx));
                }
            });

            let victim = best.map(|(_, idx)| idx);

            if let Some(v) = victim {
                self.counters.pre_ch_dropped_overload =
                    self.counters.pre_ch_dropped_overload.wrapping_add(1);
                let _ = self.rst_or_defer_slot(v, now_ms, tx, handler);
            } else {
                self.counters.pre_ch_dropped_overload =
                    self.counters.pre_ch_dropped_overload.wrapping_add(1);
                let _ = self.rst_or_defer_slot(slot_idx, now_ms, tx, handler);
                return;
            }
        }

        // Complete 3-way handshake!
        self.syn_rcvd_count = self.syn_rcvd_count.saturating_sub(1);
        self.pre_ch_count = self.pre_ch_count.saturating_add(1);
        self.counters.handshakes_completed =
            self.counters.handshakes_completed.wrapping_add(1);

        self.set_slot_flag(slot_idx, FLAG_SYNACK_PENDING, false);
        self.set_slot_flag(slot_idx, FLAG_IN_PRE_CH, true);
        {
            let slot = &mut self.slots[slot_idx];
            slot.peer_mac = seg.src_mac;
            slot.snd_una = slot.snd_nxt;
            slot.snd_max = slot.snd_nxt;
            slot.snd_wnd = seg.window;
            slot.snd_wl1 = seg.seq;
            slot.snd_wl2 = seg.ack;
            slot.state = TcpState::Established;
            slot.phase = SlotPhase::Handshaking;
            slot.syn_to_est_ms =
                now_ms.saturating_sub(slot.phase_entered_ms).min(u32::MAX as u64) as u32;
            slot.phase_entered_ms = now_ms;
            slot.last_activity_ms = now_ms;
            slot.retrans_deadline_ms = 0;
            slot.retrans_count = 0;
            slot.rto_ms = self.config.initial_rto_ms;
        }
        if !self.slots[slot_idx].has_pending_tx() {
            self.clear_tx_ready(slot_idx);
        }

        handler.on_accept(slot_idx, now_ms);

        // Process any payload or FIN piggybacked on the 3WHS ACK!
        if !seg.payload.is_empty() || (seg.flags & TCP_FIN) != 0 {
            self.process_rx_data_and_fin_slow::<P, T, H>(slot_idx, seg, now_ms, tx, handler);
        }
    }

    #[inline(always)]
    fn handle_established_or_closing<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        slot_idx: usize,
        seg: &ParsedTcp<'_>,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) {
        let rcv_nxt = self.slots[slot_idx].rcv_nxt;
        let rcv_wnd = self.slots[slot_idx].rcv_wnd(self.rx_buf_size) as u32;

        // 1. RFC 9293 §3.10.7.4 Step 1 (`TCP-02`): Fast-path exact in-order `seg.seq == rcv_nxt`;
        //    outline out-of-order / zero-window / unacceptable-seq handling (`Neon #33 #3`).
        let seg_len = seg.payload.len() as u32 + u32::from((seg.flags & TCP_FIN) != 0);
        if (seg.seq != rcv_nxt || (seg_len != 0 && rcv_wnd == 0))
            && !self.check_and_handle_non_inorder_seq(slot_idx, seg, seg_len, rcv_nxt, rcv_wnd, now_ms, tx)
        {
            return;
        }

        // 2 & 3. RFC 5961 §3.2 RST & §4.2 In-window SYN defense (combined cold branch).
        if (seg.flags & (TCP_RST | TCP_SYN)) != 0 {
            self.handle_established_rst_or_syn(slot_idx, seg, rcv_nxt, now_ms, tx, handler);
            return;
        }

        // 4. RFC 9293: ACK bit must be set in Established/Closing states.
        if (seg.flags & TCP_ACK) == 0 {
            return;
        }

        // 5. ACK processing + congestion control + fast retransmit.
        if !self.process_ack::<P, T, H>(slot_idx, seg, now_ms, tx, handler) {
            return;
        }

        // If ACK closed the connection (`LastAck` / `Closing` completed), we are done.
        if self.slots[slot_idx].state == TcpState::Closed {
            return;
        }

        // TCP-01 / LOW-04: Only update `peer_mac` on exact in-order, non-stale-ACK segments.
        // `seg.src_mac` was already validated by `is_valid_unicast_mac` at L2 ingress (`on_rx_frame`).
        // Guarding with word/halfword `mac_eq` + cold update avoids `memcpy(..., 6)` in `.sram_hot` (`Neon #39 #8`).
        if seg.seq == rcv_nxt && seq_ge(seg.ack, self.slots[slot_idx].snd_una) {
            if !mac_eq(self.slots[slot_idx].peer_mac, seg.src_mac) {
                update_peer_mac_cold(&mut self.slots[slot_idx].peer_mac, seg.src_mac);
            }
        }

        // 6. Payload and FIN processing (`Neon #33 #3`): keep tiny in-order no-FIN fast path
        //    in `.sram_hot`, outline out-of-order / overlap / window-trim / FIN teardown.
        if matches!(
            self.slots[slot_idx].state,
            TcpState::Established | TcpState::FinWait1 | TcpState::FinWait2
        ) && !self.slots[slot_idx].flag(FLAG_CLOSE_AFTER_ACK)
        {
            let has_fin = (seg.flags & TCP_FIN) != 0;
            let payload = seg.payload;
            if !payload.is_empty()
                && !has_fin
                && seg.seq == rcv_nxt
                && payload.len() <= rcv_wnd as usize
            {
                let accepted = payload.len();
                let rx_empty = self.slots[slot_idx].rx_ring.is_empty();
                let consumed = if rx_empty {
                    handler.on_rx_data(slot_idx, payload, now_ms).min(accepted)
                } else {
                    0
                };
                if consumed < accepted {
                    if let Some(tail) = payload.get(consumed..) {
                        let start = self.rx_slot_offset(slot_idx);
                        let mut ring = self.slots[slot_idx].rx_ring;
                        let _ = ring.write(&mut self.rx_slab[start..start + self.rx_buf_size], tail);
                        self.slots[slot_idx].rx_ring = ring;
                    }
                }
                if consumed > 0 {
                    self.counters.rx_zero_copy_deliveries =
                        self.counters.rx_zero_copy_deliveries.wrapping_add(1);
                } else {
                    self.counters.rx_buffered_deliveries =
                        self.counters.rx_buffered_deliveries.wrapping_add(1);
                }
                let slot = &mut self.slots[slot_idx];
                slot.rcv_nxt = slot.rcv_nxt.wrapping_add(accepted as u32);
                slot.last_activity_ms = now_ms;
                self.set_slot_flag(slot_idx, FLAG_ACK_NEEDED, true);
                self.mark_tx_ready(slot_idx);
            } else if !payload.is_empty() || has_fin {
                self.process_rx_data_and_fin_slow::<P, T, H>(slot_idx, seg, now_ms, tx, handler);
            }
        }
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_and_handle_non_inorder_seq(
        &mut self,
        slot_idx: usize,
        seg: &ParsedTcp<'_>,
        seg_len: u32,
        rcv_nxt: u32,
        rcv_wnd: u32,
        now_ms: u64,
        tx: &mut dyn FrameTx,
    ) -> bool {
        let acceptable = if seg_len == 0 {
            if rcv_wnd == 0 {
                seg.seq == rcv_nxt
            } else {
                seq_ge(seg.seq, rcv_nxt) && seq_lt(seg.seq, rcv_nxt.wrapping_add(rcv_wnd))
            }
        } else if rcv_wnd == 0 {
            false
        } else {
            let seg_end = seg.seq.wrapping_add(seg_len - 1);
            seq_lt(seg.seq, rcv_nxt.wrapping_add(rcv_wnd)) && seq_ge(seg_end, rcv_nxt)
        };
        if acceptable {
            return true;
        }
        if (seg.flags & TCP_RST) != 0 {
            self.counters.rfc5961_rst_rejected =
                self.counters.rfc5961_rst_rejected.wrapping_add(1);
        } else {
            self.counters.rx_dropped_unacceptable_seq =
                self.counters.rx_dropped_unacceptable_seq.wrapping_add(1);
            // TCP-08 / TCP-15-06 / LOW-03: Rate-limited re-ACK for duplicate FIN retransmissions
            // in CloseWait|Closing|LastAck or FinWait2 awaiting deferred final ACK.
            let is_dup_fin = (seg.flags & TCP_FIN) != 0
                && (matches!(
                    self.slots[slot_idx].state,
                    TcpState::CloseWait | TcpState::Closing | TcpState::LastAck
                ) || (self.slots[slot_idx].state == TcpState::FinWait2
                    && self.slots[slot_idx].flag(FLAG_CLOSE_AFTER_ACK)))
                && seg.seq.wrapping_add(seg_len) == rcv_nxt;
            if is_dup_fin {
                let last = self.slots[slot_idx].last_dup_fin_ack_ms;
                if last == NO_CHALLENGE_ACK_YET
                    || now_ms.saturating_sub(last) >= DUP_FIN_ACK_COOLDOWN_MS
                {
                    if self.emit_bare_ack_cold(slot_idx, tx).is_ok() {
                        self.slots[slot_idx].last_dup_fin_ack_ms = now_ms;
                    }
                }
            } else {
                self.send_challenge_ack(slot_idx, now_ms, tx);
            }
        }
        false
    }

    #[cold]
    #[inline(never)]
    fn handle_established_rst_or_syn(
        &mut self,
        slot_idx: usize,
        seg: &ParsedTcp<'_>,
        rcv_nxt: u32,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
    ) {
        if (seg.flags & TCP_RST) != 0 {
            if seg.seq == rcv_nxt {
                self.release_slot_cold(slot_idx, now_ms, handler);
            } else {
                self.counters.rfc5961_rst_rejected =
                    self.counters.rfc5961_rst_rejected.wrapping_add(1);
                self.send_challenge_ack(slot_idx, now_ms, tx);
            }
        } else {
            // RFC 5961 §4.2 In-window SYN defense -> Challenge ACK & drop.
            self.send_challenge_ack(slot_idx, now_ms, tx);
        }
    }

    #[cold]
    #[inline(never)]
    fn compute_cong_avoid_inc(mss: u32, cwnd: u32) -> u32 {
        ((mss * mss) / cwnd.max(1)).max(1)
    }

    #[cold]
    #[inline(never)]
    fn process_ack_fin_close<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        slot_idx: usize,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) {
        let mut close_now = false;
        let mut need_closing_ack = false;
        {
            let slot = &mut self.slots[slot_idx];
            match slot.state {
                TcpState::FinWait1 => {
                    slot.state = TcpState::FinWait2;
                }
                TcpState::Closing => {
                    if slot.flag(FLAG_ACK_NEEDED) {
                        need_closing_ack = true;
                    } else {
                        close_now = true;
                    }
                }
                TcpState::LastAck => {
                    close_now = true;
                }
                _ => {}
            }
        }
        if need_closing_ack {
            if self.emit_bare_ack::<P, T>(slot_idx, tx).is_ok() {
                self.set_slot_flag(slot_idx, FLAG_ACK_NEEDED, false);
                self.release_slot(slot_idx, now_ms, handler);
            } else {
                self.set_slot_flag(slot_idx, FLAG_ACK_NEEDED | FLAG_CLOSE_AFTER_ACK, true);
                self.mark_tx_ready(slot_idx);
            }
        } else if close_now {
            self.release_slot(slot_idx, now_ms, handler);
        }
    }

    #[cold]
    #[inline(never)]
    fn process_dup_ack_or_wnd_reopen(
        &mut self,
        slot_idx: usize,
        seg: &ParsedTcp<'_>,
        window_changed: bool,
        now_ms: u64,
        tx: &mut dyn FrameTx,
    ) {
        let is_pure_dup = seg.payload.is_empty()
            && (seg.flags & TCP_FIN) == 0
            && !window_changed
            && self.slots[slot_idx].tx_ring.inflight() > 0
            && !self.slots[slot_idx].flag(FLAG_ZERO_WND_PROBING);

        if is_pure_dup {
            let slot = &mut self.slots[slot_idx];
            slot.dup_ack_count = slot.dup_ack_count.saturating_add(1);
            if slot.dup_ack_count == 3 {
                let inflight = slot.tx_ring.inflight() as u32;
                let mss = slot.peer_mss as u32;
                slot.ssthresh = (inflight / 2).max(2 * mss).min(u16::MAX as u32) as u16;
                slot.cwnd = slot.ssthresh;
                slot.retrans_deadline_ms = now_ms.saturating_add(slot.rto_ms as u64);
                self.counters.fast_retransmits = self.counters.fast_retransmits.wrapping_add(1);
                let _ = self.retransmit_one_mss(slot_idx, tx);
            }
        } else if window_changed && self.slots[slot_idx].snd_wnd > 0 {
            // Peer reopened its receive window -> exit zero-window probing immediately!
            let was_probing = self.slots[slot_idx].flag(FLAG_ZERO_WND_PROBING);
            self.set_slot_flag(slot_idx, FLAG_ZERO_WND_PROBING, false);
            let clear_fin_sent = {
                let slot = &mut self.slots[slot_idx];
                slot.persist_count = 0;
                let mut clear_fin = false;
                if was_probing {
                    // RA80-M02: Do NOT refresh `last_activity_ms` on `seg.ack == snd_una`
                    // zero-window reopen; only forward ACK (`seg.ack > snd_una`) or inbound
                    // payload proves real peer progress.
                    if slot.tx_ring.inflight() == 1 {
                        // The unacked 1-byte zero-window probe was rejected while wnd==0;
                        // roll back so full MSS transmission resumes cleanly at SND.UNA.
                        slot.snd_nxt = slot.snd_una;
                        slot.tx_ring.reset_sent();
                        // TCP-15-04: Clear FLAG_FIN_SENT if FIN was not yet ACKed.
                        if !slot.flag(FLAG_FIN_ACKED) {
                            clear_fin = true;
                        }
                    }
                }
                if slot.snd_una == slot.snd_nxt {
                    slot.retrans_deadline_ms = 0;
                }
                clear_fin
            };
            if clear_fin_sent {
                self.set_slot_flag(slot_idx, FLAG_FIN_SENT, false);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn maybe_arm_zero_wnd_probe(&mut self, slot_idx: usize, now_ms: u64) {
        if self.slots[slot_idx].snd_wnd == 0
            && self.slots[slot_idx].tx_ring.unsent() > 0
            && self.slots[slot_idx].tx_ring.inflight() == 0
            && !self.slots[slot_idx].flag(FLAG_ZERO_WND_PROBING)
        {
            self.set_slot_flag(slot_idx, FLAG_ZERO_WND_PROBING, true);
            let slot = &mut self.slots[slot_idx];
            slot.persist_count = 0;
            slot.retrans_deadline_ms =
                now_ms.saturating_add(self.config.persist_probe_ms as u64);
        }
    }

    /// Process ACK field, advance `SND.UNA`, update window/cwnd, handle dup-ACK fast retransmit.
    /// Returns `false` if the segment failed ACK sanity checks and should be dropped.
    #[inline(always)]
    fn process_ack<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        slot_idx: usize,
        seg: &ParsedTcp<'_>,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> bool {
        let snd_una = self.slots[slot_idx].snd_una;
        let snd_max = self.slots[slot_idx].snd_max;

        // ACK for unsent data or RFC 5961 §5.2 severely old ACK -> Challenge ACK & drop.
        if seq_gt(seg.ack, snd_max) || seq_lt(seg.ack, snd_una.wrapping_sub(u16::MAX as u32)) {
            self.send_challenge_ack(slot_idx, now_ms, tx);
            return false;
        }

        // TCP-15-02: RFC 9293 §3.10.7.4: Update peer advertised window ONLY when
        // `SND.UNA <= SEG.ACK <= SND.MAX`.
        let mut window_changed = false;
        if seq_ge(seg.ack, snd_una) {
            let slot = &mut self.slots[slot_idx];
            let fresher = seq_gt(seg.seq, slot.snd_wl1)
                || (seg.seq == slot.snd_wl1 && seq_ge(seg.ack, slot.snd_wl2));
            if fresher {
                if seg.window != slot.snd_wnd {
                    window_changed = true;
                }
                slot.snd_wnd = seg.window;
                slot.snd_wl1 = seg.seq;
                slot.snd_wl2 = seg.ack;
            }
        }

        if seq_gt(seg.ack, snd_una) {
            // New bytes (and/or FIN) acknowledged!
            let acked = seg.ack.wrapping_sub(snd_una);
            let tx_cap = self.slots[slot_idx].tx_cap as usize;
            let initial_rto = self.config.initial_rto_ms;
            let max_cwnd = tx_cap as u32;

            let (mark_fin_acked, had_fin_acked) = {
                let slot = &mut self.slots[slot_idx];
                let max_inflight_seq = slot.snd_max.wrapping_sub(snd_una);
                let fin_in_max =
                    u32::from(slot.flag(FLAG_FIN_EVER_SENT) && !slot.flag(FLAG_FIN_ACKED));
                let data_ever_sent = max_inflight_seq
                    .saturating_sub(fin_in_max)
                    .min(slot.tx_ring.len() as u32);
                let data_acked = acked.min(data_ever_sent) as usize;
                slot.tx_ring.ack(tx_cap, data_acked);

                let mark_fin = acked > data_ever_sent
                    && slot.flag(FLAG_FIN_EVER_SENT)
                    && !slot.flag(FLAG_FIN_ACKED);

                slot.snd_una = seg.ack;
                if seq_gt(seg.ack, slot.snd_nxt) {
                    slot.snd_nxt = seg.ack;
                }
                slot.dup_ack_count = 0;
                slot.retrans_count = 0;
                slot.persist_count = 0;
                slot.rto_ms = initial_rto;
                if slot.phase != SlotPhase::KeepAliveIdle || slot.tx_ring.is_empty() {
                    slot.last_activity_ms = now_ms;
                }

                // Congestion control (RFC 5681 Slow Start inline; Congestion Avoidance `divu` cold).
                let cwnd = slot.cwnd as u32;
                let inc = if slot.cwnd < slot.ssthresh {
                    acked
                } else {
                    Self::compute_cong_avoid_inc(slot.peer_mss as u32, cwnd)
                };
                slot.cwnd = cwnd.saturating_add(inc).min(max_cwnd) as u16;

                if slot.snd_una == slot.snd_max {
                    slot.retrans_deadline_ms = 0;
                } else {
                    slot.retrans_deadline_ms = now_ms.saturating_add(slot.rto_ms as u64);
                }

                (mark_fin, slot.flag(FLAG_FIN_ACKED))
            };

            if mark_fin_acked {
                self.set_slot_flag(slot_idx, FLAG_FIN_SENT | FLAG_FIN_ACKED, true);
            }
            if self.slots[slot_idx].flag(FLAG_ZERO_WND_PROBING) {
                self.set_slot_flag(slot_idx, FLAG_ZERO_WND_PROBING, false);
            }
            if mark_fin_acked || had_fin_acked {
                self.process_ack_fin_close::<P, T, H>(slot_idx, now_ms, tx, handler);
                if self.slots[slot_idx].state == TcpState::Closed
                    || self.slots[slot_idx].flag(FLAG_CLOSE_AFTER_ACK)
                {
                    return true;
                }
            }
        } else if seg.ack == snd_una
            && ((seg.payload.is_empty()
                && (seg.flags & TCP_FIN) == 0
                && self.slots[slot_idx].tx_ring.inflight() > 0)
                || (window_changed && self.slots[slot_idx].snd_wnd > 0))
        {
            self.process_dup_ack_or_wnd_reopen(slot_idx, seg, window_changed, now_ms, tx);
        }

        if self.slots[slot_idx].snd_wnd == 0 {
            self.maybe_arm_zero_wnd_probe(slot_idx, now_ms);
        }

        if self.slots[slot_idx].has_pending_tx() {
            self.mark_tx_ready(slot_idx);
        }
        true
    }

    /// Cold out-of-order, overlap, window-trimmed payload, and FIN teardown handler (`Neon #33 #3`).
    #[cold]
    #[inline(never)]
    fn process_rx_data_and_fin_slow<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        slot_idx: usize,
        seg: &ParsedTcp<'_>,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) {
        let mut payload = seg.payload;
        let mut has_fin = (seg.flags & TCP_FIN) != 0;
        if payload.is_empty() && !has_fin {
            return;
        }

        let rcv_nxt = self.slots[slot_idx].rcv_nxt;
        let rcv_wnd = self.slots[slot_idx].rcv_wnd(self.rx_buf_size);

        // Out-of-order future segment (`seg.seq > rcv_nxt`): drop & immediately send dup-ACK
        // so the sender triggers fast retransmit without stalling!
        if seq_gt(seg.seq, rcv_nxt) {
            let _ = self.emit_bare_ack::<P, T>(slot_idx, tx);
            return;
        }

        // Retransmitted / partially overlapping segment (`seg.seq < rcv_nxt`).
        if seq_lt(seg.seq, rcv_nxt) {
            let overlap = rcv_nxt.wrapping_sub(seg.seq) as usize;
            let Some(trimmed) = payload.get(overlap..) else {
                // Pure duplicate segment (including already-ACKed FIN): send immediate ACK!
                let _ = self.emit_bare_ack::<P, T>(slot_idx, tx);
                return;
            };
            payload = trimmed;
            if payload.is_empty() && !has_fin {
                // Pure duplicate payload: send immediate ACK!
                let _ = self.emit_bare_ack::<P, T>(slot_idx, tx);
                return;
            }
        }

        // Now segment starts at exact `rcv_nxt`! Trim to advertised `rcv_wnd`.
        if payload.len() > rcv_wnd as usize {
            payload = payload.get(..rcv_wnd as usize).unwrap_or(&[]);
            has_fin = false; // FIN lies past our receive window; peer will resend.
        }

        let accepted = payload.len();
        if accepted > 0 {
            let rx_empty = self.slots[slot_idx].rx_ring.is_empty();
            let consumed = if rx_empty {
                handler.on_rx_data(slot_idx, payload, now_ms).min(accepted)
            } else {
                0
            };
            if consumed < accepted {
                if let Some(tail) = payload.get(consumed..) {
                    let mut ring = self.slots[slot_idx].rx_ring;
                    let rx_slice = self.rx_buf_mut(slot_idx);
                    let _ = ring.write(rx_slice, tail);
                    self.slots[slot_idx].rx_ring = ring;
                }
            }
            if consumed > 0 {
                self.counters.rx_zero_copy_deliveries =
                    self.counters.rx_zero_copy_deliveries.wrapping_add(1);
            } else {
                self.counters.rx_buffered_deliveries =
                    self.counters.rx_buffered_deliveries.wrapping_add(1);
            }

            let slot = &mut self.slots[slot_idx];
            slot.rcv_nxt = slot.rcv_nxt.wrapping_add(accepted as u32);
            slot.last_activity_ms = now_ms;
            self.set_slot_flag(slot_idx, FLAG_ACK_NEEDED, true);
            self.mark_tx_ready(slot_idx);
        }

        if has_fin {
            let state = {
                let slot = &mut self.slots[slot_idx];
                slot.rcv_nxt = slot.rcv_nxt.wrapping_add(1);
                slot.last_activity_ms = now_ms;
                slot.state
            };
            self.set_slot_flag(slot_idx, FLAG_ACK_NEEDED, true);

            match state {
                TcpState::Established => {
                    self.clear_pre_ch(slot_idx);
                    let slot = &mut self.slots[slot_idx];
                    slot.state = TcpState::CloseWait;
                    slot.phase = SlotPhase::Closing;
                    slot.phase_entered_ms = now_ms;
                    self.mark_tx_ready(slot_idx);
                    handler.on_peer_fin(slot_idx, now_ms);
                }
                TcpState::FinWait1 => {
                    self.clear_pre_ch(slot_idx);
                    let slot = &mut self.slots[slot_idx];
                    slot.state = TcpState::Closing;
                    slot.phase = SlotPhase::Closing;
                    slot.phase_entered_ms = now_ms;
                    self.mark_tx_ready(slot_idx);
                }
                TcpState::FinWait2 => {
                    // TCP-08: Only release slot after final ACK actually transmits; defer on TxFull.
                    if self.emit_bare_ack::<P, T>(slot_idx, tx).is_ok() {
                        self.release_slot(slot_idx, now_ms, handler);
                    } else {
                        self.set_slot_flag(slot_idx, FLAG_ACK_NEEDED | FLAG_CLOSE_AFTER_ACK, true);
                        let slot = &mut self.slots[slot_idx];
                        slot.phase = SlotPhase::Closing;
                        slot.phase_entered_ms = now_ms;
                        self.mark_tx_ready(slot_idx);
                    }
                }
                _ => {}
            }
        }
    }

    /// Read buffered RX bytes from `slot_idx` (used when `on_rx_data` left unconsumed bytes).
    ///
    /// Automatically schedules an immediate window-update ACK if the receive window
    /// reopened from low/zero capacity.
    pub fn recv_slot(&mut self, idx: usize, out: &mut [u8], now_ms: u64) -> usize {
        self.read_rx_inner(idx, out, Some(now_ms))
    }

    /// Read buffered RX bytes from `idx` into `dst` (ergonomic helper for `bao-server`).
    ///
    /// Automatically schedules a window-update ACK if the receive window reopened past threshold.
    #[inline]
    pub fn rx_read_into(&mut self, idx: usize, dst: &mut [u8]) -> usize {
        self.read_rx_inner(idx, dst, None)
    }

    #[inline]
    fn maybe_ack_window_reopen(&mut self, idx: usize, old_wnd: u16) {
        let new_wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        let threshold = (self.slots[idx].peer_mss as usize).min(self.rx_buf_size / 2) as u16;
        if old_wnd < threshold && new_wnd >= threshold {
            self.set_slot_flag(idx, FLAG_ACK_NEEDED, true);
            self.mark_tx_ready(idx);
        }
    }

    fn read_rx_inner(&mut self, idx: usize, out: &mut [u8], now_ms: Option<u64>) -> usize {
        if idx >= self.slots.len() || out.is_empty() {
            return 0;
        }
        if self.slots[idx].rx_ring.is_empty() {
            return 0;
        }
        let old_wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        let start = self.rx_slot_offset(idx);
        let rx_slice = &self.rx_slab[start..start + self.rx_buf_size];
        let mut ring = self.slots[idx].rx_ring;
        let n = ring.read(rx_slice, out);
        self.slots[idx].rx_ring = ring;

        if n > 0 {
            if let Some(ts) = now_ms {
                self.slots[idx].last_activity_ms = ts;
            }
            self.maybe_ack_window_reopen(idx, old_wnd);
        }
        n
    }

    /// Zero-copy peek at buffered RX slices for `slot_idx`.
    pub fn peek_rx_slot(&self, idx: usize) -> (&[u8], &[u8]) {
        let Some(slot) = self.slots.get(idx) else {
            return (&[], &[]);
        };
        let start = self.rx_slot_offset(idx);
        slot.rx_ring
            .peek_slices(&self.rx_slab[start..start + self.rx_buf_size])
    }

    /// Consume `n` bytes previously inspected via [`Self::peek_rx_slot`].
    pub fn consume_rx_slot(&mut self, idx: usize, n: usize, now_ms: u64) {
        if idx >= self.slots.len() || n == 0 || self.slots[idx].rx_ring.is_empty() {
            return;
        }
        let old_wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.slots[idx].rx_ring.consume(self.rx_buf_size, n);
        self.slots[idx].last_activity_ms = now_ms;
        self.maybe_ack_window_reopen(idx, old_wnd);
    }

    /// Borrow the contiguous writable tail slice of `idx`'s TX ring buffer when at least
    /// `min_len` contiguous bytes are available before ring wrap (`Neon #39 #2`).
    ///
    /// Must be paired with [`Self::tx_commit`] after writing `written <= slice.len()` bytes.
    #[inline]
    pub fn tx_reserve_contiguous(&mut self, idx: usize, min_len: usize) -> Option<&mut [u8]> {
        if min_len == 0 || idx >= self.slots.len() {
            return None;
        }
        let slot = &self.slots[idx];
        if !matches!(slot.state, TcpState::Established | TcpState::CloseWait)
            || slot.flag(FLAG_FIN_QUEUED)
            || slot.flag(FLAG_RST_PENDING)
        {
            return None;
        }
        let start = slot.tx_offset as usize;
        let cap = slot.tx_cap as usize;
        let slice = slot
            .tx_ring
            .reserve_contiguous(&mut self.tx_slab[start..start + cap]);
        if slice.len() >= min_len {
            Some(slice)
        } else {
            None
        }
    }

    /// Commit `written` bytes written into the slice returned by [`Self::tx_reserve_contiguous`],
    /// updating `tx_ring`, zero-window probe state, `last_activity_ms`, and `tx_ready_mask`
    /// identically to [`Self::send_slot`] (`Neon #39 #2`).
    #[inline]
    pub fn tx_commit(&mut self, idx: usize, written: usize, now_ms: u64) -> usize {
        if idx >= self.slots.len() || written == 0 {
            return 0;
        }
        let slot = &self.slots[idx];
        if !matches!(slot.state, TcpState::Established | TcpState::CloseWait)
            || slot.flag(FLAG_FIN_QUEUED)
            || slot.flag(FLAG_RST_PENDING)
        {
            return 0;
        }
        let cap = slot.tx_cap as usize;
        let n = self.slots[idx].tx_ring.commit_contiguous(cap, written);
        if n > 0 {
            self.slots[idx].last_activity_ms = now_ms;
            if self.slots[idx].snd_wnd == 0 {
                self.maybe_arm_zero_wnd_probe(idx, now_ms);
            }
            self.mark_tx_ready(idx);
        }
        n
    }

    /// Enqueue `data` into `slot_idx`'s TX ring buffer, returning bytes accepted.
    ///
    /// Marks `slot_idx` in `tx_ready_mask` for immediate transmission on the next `poll_tx`.
    pub fn send_slot(&mut self, idx: usize, data: &[u8], now_ms: u64) -> usize {
        if idx >= self.slots.len() || data.is_empty() {
            return 0;
        }
        let slot = &self.slots[idx];
        if !matches!(slot.state, TcpState::Established | TcpState::CloseWait)
            || slot.flag(FLAG_FIN_QUEUED)
            || slot.flag(FLAG_RST_PENDING)
        {
            return 0;
        }
        let start = slot.tx_offset as usize;
        let cap = slot.tx_cap as usize;
        let tx_slice = &mut self.tx_slab[start..start + cap];
        let mut ring = self.slots[idx].tx_ring;
        let n = ring.push(tx_slice, data);
        self.slots[idx].tx_ring = ring;
        if n > 0 {
            self.slots[idx].last_activity_ms = now_ms;
            if self.slots[idx].snd_wnd == 0 {
                self.maybe_arm_zero_wnd_probe(idx, now_ms);
            }
            self.mark_tx_ready(idx);
        }
        n
    }

    /// Enqueue `data` into `slot_idx` AND immediately flush segments straight onto `tx`
    /// (single-pass fused fast path with ACK piggybacking and zero delayed-ACK stall).
    #[inline(always)]
    pub fn send_slot_direct<T: FrameTx>(
        &mut self,
        idx: usize,
        data: &[u8],
        now_ms: u64,
        tx: &mut T,
    ) -> usize {
        let written = self.send_slot(idx, data, now_ms);
        if written > 0 {
            let _ = self.flush_slot_tx_hot(idx, now_ms, tx, 16, true);
        }
        written
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::send_slot_direct`].
    #[cold]
    #[inline(never)]
    pub fn send_slot_direct_cold(
        &mut self,
        idx: usize,
        data: &[u8],
        now_ms: u64,
        tx: &mut dyn FrameTx,
    ) -> usize {
        let written = self.send_slot(idx, data, now_ms);
        if written > 0 {
            let _ = self.flush_slot_tx_cold(idx, now_ms, tx, 16, true);
        }
        written
    }

    /// Enqueue `data` into `idx`'s TX ring and immediately push ready segments onto `tx`
    /// (ergonomic `bao-server` wrapper combining enqueue + immediate flush).
    #[inline(always)]
    pub fn tx_send_slice(
        &mut self,
        idx: usize,
        data: &[u8],
        now_ms: u64,
        tx: &mut impl FrameTx,
    ) -> usize {
        self.send_slot_direct(idx, data, now_ms, tx)
    }

    /// Cold Pass 1a (`RA80-M01`): flush highest-priority `FLAG_RST_PENDING` and
    /// `FLAG_SYNACK_PENDING` frames without bloating `.sram_hot`. Returns `hit_tx_full`.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn poll_tx_urgent(
        &mut self,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
        max_frames: usize,
        n: usize,
        words: usize,
        total_sent: &mut usize,
        cursor: &mut usize,
    ) -> bool {
        let mut iter = TxReadyIter::new(*cursor, n, words);
        while *total_sent < max_frames && self.tx_urgent_count != 0 {
            let Some(idx) = iter.next_idx(&self.tx_ready_mask) else {
                break;
            };
            if self.slots[idx].flag(FLAG_RST_PENDING) {
                if self.emit_slot_rst_cold(idx, tx).is_ok() {
                    *total_sent += 1;
                    self.release_slot_cold(idx, now_ms, handler);
                    *cursor = if idx + 1 == n { 0 } else { idx + 1 };
                } else {
                    return true;
                }
            } else if self.slots[idx].state == TcpState::SynRcvd
                && self.slots[idx].flag(FLAG_SYNACK_PENDING)
            {
                let (sent, tx_full) = self.flush_slot_tx_cold(idx, now_ms, tx, 1, true);
                *total_sent += sent;
                if sent > 0 {
                    *cursor = if idx + 1 == n { 0 } else { idx + 1 };
                }
                if tx_full {
                    return true;
                }
            }
        }
        false
    }

    /// Transmit up to `max_frames` ready segments across all TX-ready slots in O(ready_slots).
    ///
    /// Flushes control frames (`FLAG_RST_PENDING`, `FLAG_SYNACK_PENDING`, bare ACKs) first,
    /// then streams data/FIN segments round-robin starting from `tx_rr_cursor` so bulk
    /// downloads on slots `0..16` can never starve interactive traffic on slots `16..127` (`LOW-03`).
    ///
    /// Uses direct `[u32; 8]` cyclic word scans with zero closures, zero 32-byte stack
    /// `memcpy` snapshots, and zero 64-bit shifts (`Neon #33 #2`).
    #[inline(never)]
    #[cfg_attr(
        all(feature = "sram-hot", target_arch = "riscv32"),
        unsafe(link_section = ".sram_hot.dp")
    )]
    pub fn poll_tx<T: FrameTx, H: FastTcpHandler>(
        &mut self,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
        max_frames: usize,
    ) -> usize {
        self.poll_tx_inner::<HotPath, T, H>(now_ms, tx, handler, max_frames)
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::poll_tx`]
    /// for low-rate secondary pools (e.g. Port-22 SSH), preventing `.sram_hot` duplication.
    #[inline(never)]
    pub fn poll_tx_cold(
        &mut self,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
        max_frames: usize,
    ) -> usize {
        let mut dtx = DynFrameTx(tx);
        let mut dh = DynHandler(handler);
        self.poll_tx_inner::<ColdPath, _, _>(now_ms, &mut dtx, &mut dh, max_frames)
    }

    #[inline(always)]
    fn maybe_release_after_ack<H: FastTcpHandler>(
        &mut self,
        idx: usize,
        tx_full: bool,
        now_ms: u64,
        handler: &mut H,
    ) {
        if !tx_full
            && self.slots[idx].flag(FLAG_CLOSE_AFTER_ACK)
            && !self.slots[idx].flag(FLAG_ACK_NEEDED)
        {
            self.release_slot(idx, now_ms, handler);
        }
    }

    #[inline(always)]
    fn advance_tx_seq(
        &mut self,
        idx: usize,
        seg_len: usize,
        fin: bool,
        now_ms: u64,
        refresh_activity: bool,
    ) {
        if fin {
            self.set_slot_flag(idx, FLAG_FIN_SENT | FLAG_FIN_EVER_SENT, true);
        }
        self.set_slot_flag(idx, FLAG_ACK_NEEDED, false);
        let slot = &mut self.slots[idx];
        if seg_len > 0 {
            slot.tx_ring.mark_sent(seg_len);
        }
        slot.snd_nxt = slot
            .snd_nxt
            .wrapping_add(seg_len as u32)
            .wrapping_add(u32::from(fin));
        let advanced_max = seq_gt(slot.snd_nxt, slot.snd_max);
        if advanced_max {
            slot.snd_max = slot.snd_nxt;
        }
        if refresh_activity && advanced_max {
            slot.last_activity_ms = now_ms;
        }
        if slot.retrans_deadline_ms == 0 {
            slot.retrans_deadline_ms = now_ms.saturating_add(slot.rto_ms as u64);
        }
    }

    #[inline(always)]
    fn poll_tx_inner<P: TxPath, T: FrameTx, H: FastTcpHandler>(
        &mut self,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
        max_frames: usize,
    ) -> usize {
        #[cfg(debug_assertions)]
        self.debug_assert_tx_counters();

        if self.tx_ready_count == 0 || max_frames == 0 {
            return 0;
        }
        let n = self.slots.len();
        if n == 0 {
            return 0;
        }
        let words = (n + 31) >> 5;
        let mut total_sent = 0usize;
        let mut cursor = if self.tx_rr_cursor >= n {
            0
        } else {
            self.tx_rr_cursor
        };
        let mut hit_tx_full = false;

        // Pass 1a (`RA80-M01`): Cold urgent RST / SYN-ACK retry pass.
        if self.tx_urgent_count != 0 {
            hit_tx_full = self.poll_tx_urgent(
                now_ms,
                tx,
                handler,
                max_frames,
                n,
                words,
                &mut total_sent,
                &mut cursor,
            );
            if hit_tx_full || total_sent >= max_frames || self.tx_ready_count == 0 {
                self.tx_rr_cursor = cursor;
                #[cfg(debug_assertions)]
                self.debug_assert_tx_counters();
                return total_sent;
            }
        }

        // Pass 1b (`RA80-M01`): Pure bare ACKs (`FLAG_ACK_NEEDED` with no unsent payload or
        // pending FIN), round-robin from `cursor` with zero closures and zero stack snapshots.
        if self.tx_ack_count != 0 {
            let mut iter = TxReadyIter::new(cursor, n, words);
            while total_sent < max_frames && self.tx_ack_count != 0 {
                let Some(idx) = iter.next_idx(&self.tx_ready_mask) else {
                    break;
                };
                if self.slots[idx].flag(FLAG_ACK_NEEDED)
                    && self.slots[idx].tx_ring.unsent() == 0
                    && !(self.slots[idx].flag(FLAG_FIN_QUEUED)
                        && !self.slots[idx].flag(FLAG_FIN_SENT))
                {
                    let (sent, tx_full) = P::flush_slot_tx(self, idx, now_ms, tx, 1, true);
                    total_sent += sent;
                    if sent > 0 {
                        cursor = if idx + 1 == n { 0 } else { idx + 1 };
                    }
                    self.maybe_release_after_ack(idx, tx_full, now_ms, handler);
                    if tx_full {
                        hit_tx_full = true;
                        break;
                    }
                }
            }
            if hit_tx_full || total_sent >= max_frames || self.tx_ready_count == 0 {
                self.tx_rr_cursor = cursor;
                #[cfg(debug_assertions)]
                self.debug_assert_tx_counters();
                return total_sent;
            }
        }

        // Pass 2: Round-robin data/FIN transmission across remaining TX-ready slots (`LOW-03`).
        while total_sent < max_frames {
            let ready_count = self.tx_ready_count as usize;
            if ready_count == 0 {
                break;
            }
            let rem = max_frames - total_sent;
            if ready_count == 1 {
                if let Some(idx) = mask_first_set(&self.tx_ready_mask)
                    && idx < n
                {
                    let (sent, tx_full) = P::flush_slot_tx(self, idx, now_ms, tx, rem, true);
                    total_sent += sent;
                    cursor = if idx + 1 >= n { 0 } else { idx + 1 };
                    self.maybe_release_after_ack(idx, tx_full, now_ms, handler);
                }
                break;
            }
            let per_slot_cap = match ready_count {
                2 => (rem >> 1).clamp(1, 12),
                3 => ((rem.min(24) * 11) >> 5).max(1),
                4 => (rem >> 2).clamp(1, 8),
                _ => {
                    let rc2 = ready_count << 1;
                    if rem < rc2 {
                        1
                    } else if rem < rc2 + ready_count {
                        2
                    } else if rem < (ready_count << 2) {
                        3
                    } else {
                        4
                    }
                }
            };
            let mut progress = false;
            let mut iter = TxReadyIter::new(cursor, n, words);
            while total_sent < max_frames {
                let Some(idx) = iter.next_idx(&self.tx_ready_mask) else {
                    break;
                };
                let budget = (max_frames - total_sent).min(per_slot_cap);
                let (sent, tx_full) = P::flush_slot_tx(self, idx, now_ms, tx, budget, true);
                total_sent += sent;
                if sent > 0 {
                    progress = true;
                }
                cursor = if idx + 1 == n { 0 } else { idx + 1 };
                self.maybe_release_after_ack(idx, tx_full, now_ms, handler);
                if tx_full {
                    hit_tx_full = true;
                    break;
                }
            }
            if hit_tx_full || !progress {
                break;
            }
        }
        self.tx_rr_cursor = cursor;
        #[cfg(debug_assertions)]
        self.debug_assert_tx_counters();
        total_sent
    }

    /// Flush ready TX segments for a single slot on the hot `.sram_hot` monomorphized path.
    /// Returns `(frames_sent, hit_tx_full)`.
    #[inline(never)]
    #[cfg_attr(
        all(feature = "sram-hot", target_arch = "riscv32"),
        unsafe(link_section = ".sram_hot.dp")
    )]
    fn flush_slot_tx_hot<T: FrameTx>(
        &mut self,
        idx: usize,
        now_ms: u64,
        tx: &mut T,
        max_frames: usize,
        refresh_activity: bool,
    ) -> (usize, bool) {
        self.flush_slot_tx_inner::<HotPath, T>(idx, now_ms, tx, max_frames, refresh_activity)
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) variant of [`Self::flush_slot_tx_hot`].
    #[inline(never)]
    fn flush_slot_tx_cold(
        &mut self,
        idx: usize,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        max_frames: usize,
        refresh_activity: bool,
    ) -> (usize, bool) {
        let mut dtx = DynFrameTx(tx);
        self.flush_slot_tx_inner::<ColdPath, _>(idx, now_ms, &mut dtx, max_frames, refresh_activity)
    }

    #[inline(always)]
    fn flush_slot_tx_inner<P: TxPath, T: FrameTx>(
        &mut self,
        idx: usize,
        now_ms: u64,
        tx: &mut T,
        max_frames: usize,
        refresh_activity: bool,
    ) -> (usize, bool) {
        let mut sent_frames = 0usize;
        if idx >= self.slots.len() || max_frames == 0 {
            return (0, false);
        }
        let state = self.slots[idx].state;
        if state == TcpState::Closed {
            self.clear_tx_ready(idx);
            return (0, false);
        }
        if state == TcpState::SynRcvd {
            if self.slots[idx].flag(FLAG_SYNACK_PENDING) {
                if self.emit_syn_ack::<P, T>(idx, tx).is_err() {
                    self.mark_tx_ready(idx);
                    return (0, true);
                }
                self.set_slot_flag(idx, FLAG_SYNACK_PENDING, false);
                let slot = &mut self.slots[idx];
                if refresh_activity {
                    slot.last_activity_ms = now_ms;
                }
                slot.retrans_deadline_ms = now_ms.saturating_add(slot.rto_ms as u64);
                if !slot.has_pending_tx() {
                    self.clear_tx_ready(idx);
                }
                return (1, false);
            }
            self.clear_tx_ready(idx);
            return (0, false);
        }

        // 1. Stream unsent payload segments up to min(snd_wnd, cwnd).
        let peer_mss = self.slots[idx].peer_mss as usize;
        let rcv_wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        while sent_frames < max_frames {
            let (unsent, inflight, eff_wnd, snd_nxt, fin_queued, fin_sent) = {
                let s = &self.slots[idx];
                (
                    s.tx_ring.unsent(),
                    s.tx_ring.inflight(),
                    (s.snd_wnd as usize).min(s.cwnd as usize),
                    s.snd_nxt,
                    s.flag(FLAG_FIN_QUEUED),
                    s.flag(FLAG_FIN_SENT),
                )
            };
            let can_send = eff_wnd.saturating_sub(inflight);
            if unsent == 0 || can_send == 0 {
                break;
            }
            let seg_len = unsent.min(can_send).min(peer_mss);
            let remaining_after = unsent - seg_len;
            let attach_fin = remaining_after == 0 && fin_queued && !fin_sent;
            let mut flags = TCP_ACK;
            if remaining_after == 0 {
                flags |= TCP_PSH;
            }
            if attach_fin {
                flags |= TCP_FIN;
            }

            if P::emit_slot_frame(
                self,
                idx,
                snd_nxt,
                flags,
                rcv_wnd,
                None,
                Some((inflight, seg_len)),
                tx,
            )
            .is_err()
            {
                self.mark_tx_ready(idx);
                return (sent_frames, true);
            }
            sent_frames += 1;
            self.advance_tx_seq(idx, seg_len, attach_fin, now_ms, refresh_activity);
        }

        // 2. Arm zero-window persist probe if peer window is 0 and we have unsent data.
        if self.slots[idx].snd_wnd == 0 {
            self.maybe_arm_zero_wnd_probe(idx, now_ms);
        }

        // 3. Standalone FIN|ACK if all data sent and FIN still queued (not while zero-window probing — `TCP-15-04`).
        if sent_frames < max_frames
            && self.slots[idx].tx_ring.unsent() == 0
            && self.slots[idx].flag(FLAG_FIN_QUEUED)
            && !self.slots[idx].flag(FLAG_FIN_SENT)
            && !self.slots[idx].flag(FLAG_ZERO_WND_PROBING)
        {
            if self.emit_fin_ack::<P, T>(idx, tx).is_err() {
                self.mark_tx_ready(idx);
                return (sent_frames, true);
            }
            sent_frames += 1;
            self.advance_tx_seq(idx, 0, true, now_ms, refresh_activity);
        }

        // 4. Immediate bare ACK if still needed (zero 200 ms delayed-ACK stall!).
        if sent_frames < max_frames && self.slots[idx].flag(FLAG_ACK_NEEDED) {
            if self.emit_bare_ack::<P, T>(idx, tx).is_err() {
                self.mark_tx_ready(idx);
                return (sent_frames, true);
            }
            sent_frames += 1;
            self.set_slot_flag(idx, FLAG_ACK_NEEDED, false);
        }

        if self.slots[idx].has_pending_tx() {
            self.mark_tx_ready(idx);
        } else {
            self.clear_tx_ready(idx);
        }
        (sent_frames, false)
    }

    /// Try to emit a wire RST and release `idx`; if `tx` is temporarily full (`Err`),
    /// arm `FLAG_RST_PENDING` so the next `poll_tx` flushes the RST (bounded by `closing_timeout_ms`,
    /// `Helium #65 MED-04`). Returns `true` if `idx` was released immediately.
    #[cold]
    #[inline(never)]
    fn rst_or_defer_slot(
        &mut self,
        idx: usize,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
    ) -> bool {
        if self.emit_slot_rst_cold(idx, tx).is_ok() {
            self.release_slot_cold(idx, now_ms, handler);
            true
        } else {
            self.clear_pre_ch(idx);
            self.set_slot_flag(idx, FLAG_RST_PENDING, true);
            let slot = &mut self.slots[idx];
            if slot.phase != SlotPhase::Closing {
                slot.phase = SlotPhase::Closing;
                slot.phase_entered_ms = now_ms;
            }
            self.mark_tx_ready(idx);
            false
        }
    }

    /// Lightweight >`lru_evict_pct` LRU eviction sweep of oldest `KeepAliveIdle` slots
    /// without running full wall-clock timeout or RTO scans (`Helium #65 MED-04`).
    #[inline(always)]
    pub fn evict_lru_keepalive<T: FrameTx, H: FastTcpHandler>(
        &mut self,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> HygieneSweepResult {
        self.evict_lru_keepalive_cold(now_ms, tx, handler)
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::evict_lru_keepalive`].
    #[cold]
    #[inline(never)]
    pub fn evict_lru_keepalive_cold(
        &mut self,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
    ) -> HygieneSweepResult {
        let mut res = HygieneSweepResult::default();
        self.evict_lru_keepalive_into(now_ms, tx, handler, &mut res);
        res
    }

    fn evict_lru_keepalive_into(
        &mut self,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
        res: &mut HygieneSweepResult,
    ) {
        let cap = self.slots.len();
        let target_active = (cap * self.config.hygiene.lru_evict_pct as usize) / 100;
        let mut effective_active = self.active_count as usize;
        self.for_each_active_slot(|idx| {
            if self.slots[idx].flag(FLAG_RST_PENDING) {
                effective_active = effective_active.saturating_sub(1);
            }
        });
        while effective_active > target_active {
            let mut oldest: Option<(usize, u64)> = None;
            self.for_each_active_slot(|idx| {
                let s = &self.slots[idx];
                if s.phase == SlotPhase::KeepAliveIdle && !s.flag(FLAG_RST_PENDING) {
                    match oldest {
                        None => oldest = Some((idx, s.last_activity_ms)),
                        Some((_, ts)) if s.last_activity_ms < ts => {
                            oldest = Some((idx, s.last_activity_ms))
                        }
                        _ => {}
                    }
                }
            });
            let Some((victim, _)) = oldest else {
                break;
            };
            if self.rst_or_defer_slot(victim, now_ms, tx, handler) {
                mask_set(&mut res.closed_mask, victim);
            }
            effective_active = effective_active.saturating_sub(1);
            res.lru_evictions += 1;
            self.counters.lru_evictions += 1;
        }
    }

    /// Drive RTO retransmissions, zero-window persist probes, slowloris/timeout reaping,
    /// and >85% utilization LRU keep-alive eviction.
    #[inline(always)]
    pub fn poll_hygiene<T: FrameTx, H: FastTcpHandler>(
        &mut self,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> HygieneSweepResult {
        self.poll_hygiene_cold(now_ms, tx, handler)
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::poll_hygiene`]
    /// for low-rate secondary pools (e.g. Port-22 SSH), preventing `.sram_hot` duplication.
    #[cold]
    #[inline(never)]
    pub fn poll_hygiene_cold(
        &mut self,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
    ) -> HygieneSweepResult {
        let mut res = HygieneSweepResult::default();
        let util_pct = self.utilization_pct();
        let hygiene = self.config.hygiene;
        // TCP-03 / RA73-L05: Match `TcpPool`'s `syn_rcvd_timeout` tightening condition so
        // low-utilization SYN floods drain 4.3× faster without collapsing tiny pools (`max_syn < 4`).
        let max_syn = hygiene.effective_max_syn_received(self.slots.len());
        let syn_under_pressure =
            self.syn_gate_active || (max_syn >= 4 && (self.syn_rcvd_count as usize) >= max_syn / 2);
        let syn_timeout = if syn_under_pressure
            && hygiene.syn_rcvd_timeout_high_ms > 0
            && hygiene.syn_rcvd_timeout_high_ms < hygiene.syn_rcvd_timeout_ms
        {
            hygiene.syn_rcvd_timeout_high_ms
        } else {
            hygiene.adaptive_syn_rcvd_timeout_ms(util_pct)
        };
        // TCP-15-01 / LOW-05: Tighten pre-ClientHello timeout under pre-CH flood pressure too.
        let max_pre_ch = hygiene.effective_max_pre_ch_slots(self.slots.len()).max(1);
        let pre_ch_pressure_pct =
            ((self.pre_ch_count as usize * 100) / max_pre_ch).min(100) as u8;
        let pre_ch_timeout =
            hygiene.adaptive_pre_clienthello_timeout_ms(util_pct.max(pre_ch_pressure_pct));
        let ka_timeout = hygiene.adaptive_keepalive_timeout_ms(util_pct);
        let close_timeout = hygiene.adaptive_closing_timeout_ms(util_pct);

        let active_snapshot = self.active_mask;
        let num_slots = self.slots.len();
        let active_words = (num_slots + 31) >> 5;
        for w in 0..active_words {
            let mut bits = active_snapshot[w];
            let base = w << 5;
            while bits != 0 {
                let idx = base + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if idx >= num_slots {
                    break;
                }
                let slot = self.slots[idx];
                if slot.state == TcpState::Closed {
                    continue;
                }

                // 1. Pending RST flush (retry on `TxFull` up to `close_timeout` — `Helium #65 MED-04`).
                if slot.flag(FLAG_RST_PENDING) {
                    let phase_elapsed = now_ms.saturating_sub(slot.phase_entered_ms);
                    if self.emit_slot_rst_cold(idx, tx).is_ok() || phase_elapsed >= close_timeout {
                        self.release_slot_cold(idx, now_ms, handler);
                        mask_set(&mut res.closed_mask, idx);
                    } else {
                        self.mark_tx_ready(idx);
                    }
                    continue;
                }

                // 2. Phase hygiene deadlines.
                let phase_elapsed = now_ms.saturating_sub(slot.phase_entered_ms);
                let idle_elapsed = now_ms.saturating_sub(slot.last_activity_ms);

                match slot.phase {
                    SlotPhase::SynReceived => {
                        if phase_elapsed >= syn_timeout {
                            self.release_slot_cold(idx, now_ms, handler);
                            mask_set(&mut res.closed_mask, idx);
                            res.reaped_syn_rcvd += 1;
                            self.counters.reaped_syn_rcvd += 1;
                            continue;
                        }
                    }
                    SlotPhase::Handshaking => {
                        // LOW-04: Measure `pre_ch_timeout` from 3WHS completion (`phase_entered_ms`)
                        // and overall `handshake_timeout_ms` from SYN arrival (`phase_entered_ms - syn_to_est_ms`).
                        let pre_ch_expired =
                            !slot.flag(FLAG_HS_STARTED) && phase_elapsed >= pre_ch_timeout;
                        let hs_elapsed = phase_elapsed.saturating_add(slot.syn_to_est_ms as u64);
                        let hs_expired = hs_elapsed >= hygiene.handshake_timeout_ms;
                        if pre_ch_expired || hs_expired {
                            if self.rst_or_defer_slot(idx, now_ms, tx, handler) {
                                mask_set(&mut res.closed_mask, idx);
                            }
                            res.reaped_handshakes += 1;
                            self.counters.reaped_handshakes += 1;
                            continue;
                        }
                    }
                    SlotPhase::Active => {
                        let hit_max_cap = hygiene.max_active_request_ms > 0
                            && phase_elapsed >= hygiene.max_active_request_ms;
                        let hit_stall = idle_elapsed >= hygiene.active_stall_timeout_ms;
                        if hit_max_cap || hit_stall {
                            if self.rst_or_defer_slot(idx, now_ms, tx, handler) {
                                mask_set(&mut res.closed_mask, idx);
                            }
                            res.reaped_stalled += 1;
                            self.counters.reaped_stalled += 1;
                            continue;
                        }
                    }
                    SlotPhase::KeepAliveIdle => {
                        if idle_elapsed >= ka_timeout {
                            // MED-04: At high utilization (`>= tighten_full_pct`), emit immediate RST
                            // (or defer via `FLAG_RST_PENDING` on `TxFull`) instead of graceful FIN.
                            if util_pct >= hygiene.tighten_full_pct {
                                if self.rst_or_defer_slot(idx, now_ms, tx, handler) {
                                    mask_set(&mut res.closed_mask, idx);
                                }
                            } else {
                                self.close_slot_at(idx, now_ms);
                            }
                            res.reaped_idle += 1;
                            self.counters.reaped_idle += 1;
                            continue;
                        }
                    }
                    SlotPhase::Closing => {
                        if phase_elapsed >= close_timeout {
                            if self.rst_or_defer_slot(idx, now_ms, tx, handler) {
                                mask_set(&mut res.closed_mask, idx);
                            }
                            res.reaped_closing += 1;
                            self.counters.reaped_closing += 1;
                            continue;
                        }
                    }
                    SlotPhase::Free => {}
                }

                // 3. Zero-window persist probing & RTO retransmission.
                let deadline = self.slots[idx].retrans_deadline_ms;
                if deadline != 0 && now_ms >= deadline {
                    if self.slots[idx].flag(FLAG_ZERO_WND_PROBING)
                        && self.slots[idx].snd_wnd == 0
                        && !self.slots[idx].tx_ring.is_empty()
                    {
                        if self.emit_zero_window_probe(idx, now_ms, tx).is_ok() {
                            res.zero_wnd_probes += 1;
                            self.counters.zero_wnd_probes += 1;
                        }
                        continue;
                    }

                    // Normal RTO timeout.
                    let next_retrans = self.slots[idx].retrans_count.saturating_add(1);
                    if next_retrans > self.config.max_retransmits {
                        if self.slots[idx].state == TcpState::SynRcvd {
                            self.release_slot_cold(idx, now_ms, handler);
                            mask_set(&mut res.closed_mask, idx);
                        } else if self.rst_or_defer_slot(idx, now_ms, tx, handler) {
                            mask_set(&mut res.closed_mask, idx);
                        }
                        res.rto_aborts += 1;
                        self.counters.rto_aborts += 1;
                        continue;
                    }

                    // TCP-12: Only advance `retrans_count`/`rto_ms` when TX actually succeeds.
                    if self.slots[idx].state == TcpState::SynRcvd {
                        if self.emit_syn_ack_cold(idx, tx).is_ok() {
                            self.set_slot_flag(idx, FLAG_SYNACK_PENDING, false);
                            let slot = &mut self.slots[idx];
                            slot.retrans_count = next_retrans;
                            slot.rto_ms = slot.rto_ms.saturating_mul(2).min(MAX_RTO_MS);
                            slot.retrans_deadline_ms = now_ms.saturating_add(slot.rto_ms as u64);
                            if !slot.has_pending_tx() {
                                self.clear_tx_ready(idx);
                            }
                            res.rto_retransmits += 1;
                            self.counters.rto_retransmits += 1;
                        }
                    } else {
                        let saved_snd_nxt = self.slots[idx].snd_nxt;
                        let saved_tx_ring = self.slots[idx].tx_ring;
                        let saved_flags = self.slots[idx].flags;
                        let saved_cwnd = self.slots[idx].cwnd;
                        let saved_ssthresh = self.slots[idx].ssthresh;
                        let saved_dup_ack = self.slots[idx].dup_ack_count;
                        let saved_persist_count = self.slots[idx].persist_count;
                        let saved_deadline = self.slots[idx].retrans_deadline_ms;

                        let clear_fin_sent = {
                            let slot = &mut self.slots[idx];
                            let inflight = slot.tx_ring.inflight() as u32;
                            let mss = slot.peer_mss as u32;
                            slot.ssthresh =
                                (inflight / 2).max(2 * mss).min(u16::MAX as u32) as u16;
                            slot.cwnd = slot.peer_mss;
                            slot.dup_ack_count = 0;
                            // Roll back SND.NXT -> SND.UNA so full unacked tail retransmits cleanly.
                            slot.snd_nxt = slot.snd_una;
                            slot.tx_ring.reset_sent();
                            !slot.flag(FLAG_FIN_ACKED)
                        };
                        if clear_fin_sent {
                            self.set_slot_flag(idx, FLAG_FIN_SENT, false);
                        }

                        // RA80-M02: `refresh_activity = false` on RTO retransmit so silent peers
                        // expire cleanly at `active_stall_timeout_ms`.
                        let (sent, tx_full) = self.flush_slot_tx_cold(idx, now_ms, tx, 1, false);
                        if !tx_full
                            && self.slots[idx].snd_wnd == 0
                            && self.slots[idx].flag(FLAG_ZERO_WND_PROBING)
                        {
                            // TCP-15-04 / MED-01 / RA80-M02: Peer shrank window to 0 while data was in
                            // flight; keep zero-window persist probing armed, AND still advance
                            // `retrans_count` / back off `rto_ms` so `win=0 <-> win=1` oscillation
                            // without forward ACK progress cannot pin a slot forever!
                            let slot = &mut self.slots[idx];
                            slot.retrans_count = next_retrans;
                            slot.rto_ms = slot.rto_ms.saturating_mul(2).min(MAX_RTO_MS);
                        } else if sent > 0 {
                            let slot = &mut self.slots[idx];
                            slot.retrans_count = next_retrans;
                            slot.rto_ms = slot.rto_ms.saturating_mul(2).min(MAX_RTO_MS);
                            slot.retrans_deadline_ms = now_ms.saturating_add(slot.rto_ms as u64);
                            res.rto_retransmits += 1;
                            self.counters.rto_retransmits += 1;
                        } else {
                            // True TxFull (or nothing sent): restore ALL saved pre-RTO fields
                            // including `flags` and `persist_count` so next poll retries cleanly.
                            self.replace_slot_flags(idx, saved_flags);
                            let slot = &mut self.slots[idx];
                            slot.snd_nxt = saved_snd_nxt;
                            slot.tx_ring = saved_tx_ring;
                            slot.cwnd = saved_cwnd;
                            slot.ssthresh = saved_ssthresh;
                            slot.dup_ack_count = saved_dup_ack;
                            slot.persist_count = saved_persist_count;
                            slot.retrans_deadline_ms = saved_deadline;
                        }
                    }
                }
            }
        }

        // 4. LRU eviction of oldest `KeepAliveIdle` slots when utilization >= `lru_evict_pct`.
        self.evict_lru_keepalive_into(now_ms, tx, handler, &mut res);

        #[cfg(debug_assertions)]
        self.debug_assert_tx_counters();

        res
    }

    // ---- Application lifecycle hooks (parity with `bao-sim-host::net_pool::TcpPool`) ----

    #[inline]
    fn clear_pre_ch(&mut self, idx: usize) {
        if idx < self.slots.len() && self.slots[idx].flag(FLAG_IN_PRE_CH) {
            self.set_slot_flag(idx, FLAG_IN_PRE_CH, false);
            self.pre_ch_count = self.pre_ch_count.saturating_sub(1);
        }
    }

    pub fn mark_handshake_started(&mut self, idx: usize) {
        if idx < self.slots.len() && self.slots[idx].state != TcpState::Closed {
            self.clear_pre_ch(idx);
            self.set_slot_flag(idx, FLAG_HS_STARTED, true);
        }
    }

    pub fn mark_handshake_done(&mut self, idx: usize, _resumed: bool, now_ms: u64) {
        if idx < self.slots.len() && self.slots[idx].state == TcpState::Established {
            self.clear_pre_ch(idx);
            self.set_slot_flag(idx, FLAG_HS_STARTED | FLAG_HS_DONE, true);
            let slot = &mut self.slots[idx];
            slot.phase = SlotPhase::Active;
            slot.phase_entered_ms = now_ms;
            slot.last_activity_ms = now_ms;
        }
    }

    pub fn mark_active(&mut self, idx: usize, now_ms: u64) {
        if idx < self.slots.len() && self.slots[idx].state == TcpState::Established {
            self.clear_pre_ch(idx);
            let slot = &mut self.slots[idx];
            if slot.phase != SlotPhase::Active {
                slot.phase_entered_ms = now_ms;
            }
            slot.phase = SlotPhase::Active;
            slot.last_activity_ms = now_ms;
        }
    }

    pub fn mark_keepalive_idle(&mut self, idx: usize, now_ms: u64) {
        if idx < self.slots.len() && self.slots[idx].state == TcpState::Established {
            self.clear_pre_ch(idx);
            let slot = &mut self.slots[idx];
            slot.phase = SlotPhase::KeepAliveIdle;
            slot.phase_entered_ms = now_ms;
            slot.last_activity_ms = now_ms;
        }
    }

    #[inline]
    pub fn record_request(&mut self) {
        self.counters.requests_served = self.counters.requests_served.wrapping_add(1);
    }

    /// Initiate graceful TCP `FIN` teardown on `slot_idx`.
    ///
    /// Any already-queued TX bytes drain first, with `FIN` piggybacked onto the last segment.
    pub fn close_slot_at(&mut self, idx: usize, now_ms: u64) {
        if idx >= self.slots.len() || self.slots[idx].flag(FLAG_RST_PENDING) {
            return;
        }
        let state = self.slots[idx].state;
        match state {
            TcpState::Established => {
                self.clear_pre_ch(idx);
                self.set_slot_flag(idx, FLAG_FIN_QUEUED, true);
                let slot = &mut self.slots[idx];
                slot.state = TcpState::FinWait1;
                slot.phase = SlotPhase::Closing;
                slot.phase_entered_ms = now_ms;
                self.mark_tx_ready(idx);
            }
            TcpState::CloseWait => {
                self.clear_pre_ch(idx);
                self.set_slot_flag(idx, FLAG_FIN_QUEUED, true);
                let slot = &mut self.slots[idx];
                slot.state = TcpState::LastAck;
                slot.phase = SlotPhase::Closing;
                slot.phase_entered_ms = now_ms;
                self.mark_tx_ready(idx);
            }
            TcpState::SynRcvd => {
                self.set_slot_flag(idx, FLAG_RST_PENDING, true);
                let slot = &mut self.slots[idx];
                slot.phase = SlotPhase::Closing;
                slot.phase_entered_ms = now_ms;
                self.mark_tx_ready(idx);
            }
            _ => {}
        }
    }

    /// Alias for [`Self::close_slot_at`] matching `TcpPool::finish_and_close`.
    #[inline]
    pub fn finish_and_close(&mut self, idx: usize, now_ms: u64) {
        self.close_slot_at(idx, now_ms);
    }

    /// Mark `slot_idx` for immediate `RST` transmission on the next `poll_tx` / `poll_hygiene`.
    pub fn abort_for_rst_at(&mut self, idx: usize, now_ms: u64) {
        if idx >= self.slots.len() {
            return;
        }
        if self.slots[idx].state != TcpState::Closed && !self.slots[idx].flag(FLAG_RST_PENDING) {
            self.clear_pre_ch(idx);
            self.set_slot_flag(idx, FLAG_RST_PENDING, true);
            let slot = &mut self.slots[idx];
            if slot.phase != SlotPhase::Closing {
                slot.phase = SlotPhase::Closing;
                slot.phase_entered_ms = now_ms;
            }
            self.mark_tx_ready(idx);
        }
    }

    /// Transmit `RST` and release `slot_idx`, or defer via `FLAG_RST_PENDING` on `TxFull`
    /// (`RA73-L04`). Returns `true` if `slot_idx` was released immediately.
    #[inline(always)]
    pub fn abort_for_rst_or_defer<T: FrameTx, H: FastTcpHandler>(
        &mut self,
        idx: usize,
        now_ms: u64,
        tx: &mut T,
        handler: &mut H,
    ) -> bool {
        self.abort_for_rst_or_defer_cold(idx, now_ms, tx, handler)
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::abort_for_rst_or_defer`].
    #[cold]
    #[inline(never)]
    pub fn abort_for_rst_or_defer_cold(
        &mut self,
        idx: usize,
        now_ms: u64,
        tx: &mut dyn FrameTx,
        handler: &mut dyn FastTcpHandler,
    ) -> bool {
        if idx >= self.slots.len() || self.slots[idx].state == TcpState::Closed {
            return false;
        }
        self.rst_or_defer_slot(idx, now_ms, tx, handler)
    }

    /// Silently release `slot_idx` without emitting a wire packet.
    #[inline(always)]
    pub fn abort_slot<H: FastTcpHandler>(&mut self, idx: usize, now_ms: u64, handler: &mut H) {
        self.abort_slot_cold(idx, now_ms, handler);
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::abort_slot`].
    #[cold]
    #[inline(never)]
    pub fn abort_slot_cold(
        &mut self,
        idx: usize,
        now_ms: u64,
        handler: &mut dyn FastTcpHandler,
    ) {
        if idx < self.slots.len() && self.slots[idx].state != TcpState::Closed {
            self.release_slot_cold(idx, now_ms, handler);
        }
    }

    // ---- Internal O(1) TX-counter, packet emission & slot management helpers ----

    #[inline(always)]
    fn mark_tx_ready(&mut self, idx: usize) {
        if idx < MAX_SLOTS {
            let word = &mut self.tx_ready_mask[idx >> 5];
            let bit = 1u32 << (idx & 31);
            if (*word & bit) == 0 {
                *word |= bit;
                self.tx_ready_count = self.tx_ready_count.saturating_add(1);
            }
        }
    }

    #[inline(always)]
    fn clear_tx_ready(&mut self, idx: usize) {
        if idx < MAX_SLOTS {
            let word = &mut self.tx_ready_mask[idx >> 5];
            let bit = 1u32 << (idx & 31);
            if (*word & bit) != 0 {
                *word &= !bit;
                self.tx_ready_count = self.tx_ready_count.saturating_sub(1);
            }
        }
    }

    #[inline(always)]
    fn set_slot_flag(&mut self, idx: usize, bit: u16, val: bool) {
        let old = self.slots[idx].flags;
        let new = if val { old | bit } else { old & !bit };
        self.update_slot_flags(idx, old, new);
    }

    #[inline(always)]
    fn replace_slot_flags(&mut self, idx: usize, new: u16) {
        let old = self.slots[idx].flags;
        self.update_slot_flags(idx, old, new);
    }

    #[inline(always)]
    fn update_slot_flags(&mut self, idx: usize, old: u16, new: u16) {
        self.slots[idx].flags = new;
        let was_urgent = (old & FLAG_TX_URGENT) != 0;
        let now_urgent = (new & FLAG_TX_URGENT) != 0;
        if was_urgent != now_urgent {
            if now_urgent {
                self.tx_urgent_count = self.tx_urgent_count.saturating_add(1);
            } else {
                self.tx_urgent_count = self.tx_urgent_count.saturating_sub(1);
            }
        }
        let was_ack = (old & FLAG_ACK_NEEDED) != 0;
        let now_ack = (new & FLAG_ACK_NEEDED) != 0;
        if was_ack != now_ack {
            if now_ack {
                self.tx_ack_count = self.tx_ack_count.saturating_add(1);
            } else {
                self.tx_ack_count = self.tx_ack_count.saturating_sub(1);
            }
        }
    }

    #[cfg(debug_assertions)]
    fn debug_assert_tx_counters(&self) {
        let mut expected_ready = 0u32;
        for &w in &self.tx_ready_mask {
            expected_ready += w.count_ones();
        }
        debug_assert_eq!(
            self.tx_ready_count, expected_ready as u16,
            "tx_ready_count drift"
        );

        let mut expected_urgent = 0u16;
        let mut expected_ack = 0u16;
        for s in self.slots.iter() {
            if s.state != TcpState::Closed {
                if s.flag(FLAG_TX_URGENT) {
                    expected_urgent += 1;
                }
                if s.flag(FLAG_ACK_NEEDED) {
                    expected_ack += 1;
                }
            } else {
                debug_assert_eq!(s.flags, 0, "closed slot must have zero flags");
            }
        }
        debug_assert_eq!(
            self.tx_urgent_count, expected_urgent,
            "tx_urgent_count drift"
        );
        debug_assert_eq!(self.tx_ack_count, expected_ack, "tx_ack_count drift");
    }

    #[inline(always)]
    const fn rx_slot_offset(&self, idx: usize) -> usize {
        if self.rx_buf_shift != 255 {
            idx << (self.rx_buf_shift as u32)
        } else {
            idx * self.rx_buf_size
        }
    }

    #[inline(always)]
    fn rx_buf_mut(&mut self, idx: usize) -> &mut [u8] {
        let start = self.rx_slot_offset(idx);
        &mut self.rx_slab[start..start + self.rx_buf_size]
    }

    #[inline(always)]
    fn next_stateless_ip_id(&mut self) -> u16 {
        let id = self.stateless_ip_id;
        self.stateless_ip_id = self.stateless_ip_id.wrapping_add(1);
        id
    }

    /// Unified slot TCP frame serializer (`Elegance #11` / `Neon #33 #1` / `Neon #39 #1`):
    /// streams headers + TX-ring slices straight into monomorphized direct-to-DMA
    /// `tx.send_tcp_frame_direct`, outlining the `AlignedTxBuf` fallback out of `.sram_hot`.
    #[inline(never)]
    #[cfg_attr(
        all(feature = "sram-hot", target_arch = "riscv32"),
        unsafe(link_section = ".sram_hot.dp")
    )]
    #[allow(clippy::too_many_arguments)]
    fn emit_slot_frame_hot<T: FrameTx>(
        &mut self,
        idx: usize,
        seq: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        tx_ring_range: Option<(usize, usize)>,
        tx: &mut T,
    ) -> Result<(), ()> {
        self.emit_slot_frame_inner(idx, seq, flags, window, mss_opt, tx_ring_range, tx)
    }

    /// Cold non-`.sram_hot` (RRAM `.text`) dynamic-dispatch variant of [`Self::emit_slot_frame_hot`].
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn emit_slot_frame_cold(
        &mut self,
        idx: usize,
        seq: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        tx_ring_range: Option<(usize, usize)>,
        tx: &mut dyn FrameTx,
    ) -> Result<(), ()> {
        let mut dtx = DynFrameTx(tx);
        self.emit_slot_frame_inner(idx, seq, flags, window, mss_opt, tx_ring_range, &mut dtx)
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn emit_slot_frame_inner<T: FrameTx>(
        &mut self,
        idx: usize,
        seq: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        tx_ring_range: Option<(usize, usize)>,
        tx: &mut T,
    ) -> Result<(), ()> {
        let ip_id = self.slots[idx].next_ip_id();
        let s = &self.slots[idx];
        let hdr = TcpTxHeader {
            dst_mac: s.peer_mac,
            dst_ip: s.peer_ip,
            dst_port: s.peer_port,
            seq,
            ack: s.rcv_nxt,
            flags,
            window,
            mss_opt,
            ip_id,
        };
        let (p1, p2) = match tx_ring_range {
            Some((offset, count)) => {
                let tx_start = s.tx_offset as usize;
                let tx_cap = s.tx_cap as usize;
                s.tx_ring
                    .slice_range(&self.tx_slab[tx_start..tx_start + tx_cap], offset, count)
            }
            None => (&[][..], &[][..]),
        };
        if let Some(direct) = build_tcp_direct_header(
            self.config.mac_addr,
            self.local_ip_u32,
            self.config.listen_port,
            &hdr,
            p1,
            p2,
        ) {
            match tx.send_tcp_frame_direct(
                direct.frame_len,
                &direct.hdr_words[..direct.hdr_word_count],
                direct.tcp_partial_sum,
                direct.rem_p1,
                direct.rem_p2,
            ) {
                Ok(true) => {
                    self.counters.tx_frames = self.counters.tx_frames.wrapping_add(1);
                    return Ok(());
                }
                Ok(false) => {}
                Err(()) => {
                    self.counters.tx_full_drops = self.counters.tx_full_drops.wrapping_add(1);
                    return Err(());
                }
            }
        }
        self.emit_slot_frame_fallback(idx, &hdr, tx_ring_range, tx)
    }

    /// Cold stack-scratch fallback when `tx.send_tcp_frame_direct` returns `Ok(false)`
    /// (`Neon #39 #1` & `#7`: trims hot `.sram_hot` `emit_slot_frame` and saves 1,540 B SRAM).
    #[cold]
    #[inline(never)]
    fn emit_slot_frame_fallback(
        &mut self,
        idx: usize,
        hdr: &TcpTxHeader,
        tx_ring_range: Option<(usize, usize)>,
        tx: &mut dyn FrameTx,
    ) -> Result<(), ()> {
        let s = &self.slots[idx];
        let (p1, p2) = match tx_ring_range {
            Some((offset, count)) => {
                let tx_start = s.tx_offset as usize;
                let tx_cap = s.tx_cap as usize;
                s.tx_ring
                    .slice_range(&self.tx_slab[tx_start..tx_start + tx_cap], offset, count)
            }
            None => (&[][..], &[][..]),
        };
        if !self.send_tcp_hdr_fallback(hdr, p1, p2, tx) {
            self.counters.tx_full_drops = self.counters.tx_full_drops.wrapping_add(1);
            return Err(());
        }
        self.counters.tx_frames = self.counters.tx_frames.wrapping_add(1);
        Ok(())
    }

    /// Cold stack-scratch TCP frame builder/sender shared by `emit_slot_frame_fallback` and
    /// `emit_stateless_rst` when `tx.send_tcp_frame_direct` is unavailable (`Ok(false)`).
    #[cold]
    #[inline(never)]
    fn send_tcp_hdr_fallback(
        &self,
        hdr: &TcpTxHeader,
        p1: &[u8],
        p2: &[u8],
        tx: &mut dyn FrameTx,
    ) -> bool {
        let mut tx_scratch = AlignedTxBuf::new();
        let len = build_tcp_frame_parts_direct(
            &mut tx_scratch,
            self.config.mac_addr,
            self.local_ip_u32,
            self.config.listen_port,
            hdr,
            p1,
            p2,
        );
        len > 0 && tx.send_frame(tx_scratch.frame(len)).is_ok()
    }

    /// Unified globally rate-limited stateless RST emitter (`LOW-06` / `Elegance #11` / `Neon #39 #7`).
    /// Routes through `build_tcp_direct_header` + `tx.send_tcp_frame_direct` (falling back only on `Ok(false)`).
    /// Returns `false` if suppressed by the global 200/s RST rate cap.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn emit_stateless_rst(
        &mut self,
        dst_mac: [u8; 6],
        dst_ip: u32,
        dst_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        ip_id: u16,
        now_ms: u64,
        tx: &mut dyn FrameTx,
    ) -> bool {
        if !Self::allow_global_rate(
            &mut self.stateless_rst_window_ms,
            &mut self.stateless_rst_window_count,
            GLOBAL_STATELESS_RST_CAP_PER_SEC,
            now_ms,
        ) {
            return false;
        }
        let hdr = TcpTxHeader {
            dst_mac,
            dst_ip,
            dst_port,
            seq,
            ack,
            flags,
            window: 0,
            mss_opt: None,
            ip_id,
        };
        let sent = if let Some(direct) = build_tcp_direct_header(
            self.config.mac_addr,
            self.local_ip_u32,
            self.config.listen_port,
            &hdr,
            &[],
            &[],
        ) {
            match tx.send_tcp_frame_direct(
                direct.frame_len,
                &direct.hdr_words[..direct.hdr_word_count],
                direct.tcp_partial_sum,
                direct.rem_p1,
                direct.rem_p2,
            ) {
                Ok(true) => true,
                Ok(false) => self.send_tcp_hdr_fallback(&hdr, &[], &[], tx),
                Err(()) => false,
            }
        } else {
            self.send_tcp_hdr_fallback(&hdr, &[], &[], tx)
        };
        if sent {
            self.stateless_rst_window_count = self.stateless_rst_window_count.saturating_add(1);
            self.counters.tx_frames = self.counters.tx_frames.wrapping_add(1);
        } else {
            self.counters.tx_full_drops = self.counters.tx_full_drops.wrapping_add(1);
        }
        true
    }

    #[inline(always)]
    fn emit_control_segment<P: TxPath, T: FrameTx>(
        &mut self,
        idx: usize,
        seq: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        tx: &mut T,
    ) -> Result<(), ()> {
        P::emit_slot_frame(self, idx, seq, flags, window, mss_opt, None, tx)
    }

    #[inline(always)]
    fn emit_syn_ack<P: TxPath, T: FrameTx>(&mut self, idx: usize, tx: &mut T) -> Result<(), ()> {
        let seq = self.slots[idx].snd_una;
        let wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.emit_control_segment::<P, T>(idx, seq, TCP_SYN | TCP_ACK, wnd, Some(DEFAULT_MSS), tx)
    }

    #[inline(always)]
    fn emit_bare_ack<P: TxPath, T: FrameTx>(&mut self, idx: usize, tx: &mut T) -> Result<(), ()> {
        let seq = self.slots[idx].snd_max;
        let wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.emit_control_segment::<P, T>(idx, seq, TCP_ACK, wnd, None, tx)
    }

    #[inline(always)]
    fn emit_fin_ack<P: TxPath, T: FrameTx>(&mut self, idx: usize, tx: &mut T) -> Result<(), ()> {
        let seq = self.slots[idx].snd_nxt;
        let wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.emit_control_segment::<P, T>(idx, seq, TCP_FIN | TCP_ACK, wnd, None, tx)
    }

    #[inline(always)]
    fn emit_syn_ack_cold(&mut self, idx: usize, tx: &mut dyn FrameTx) -> Result<(), ()> {
        let seq = self.slots[idx].snd_una;
        let wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.emit_slot_frame_cold(idx, seq, TCP_SYN | TCP_ACK, wnd, Some(DEFAULT_MSS), None, tx)
    }

    #[inline(always)]
    fn emit_bare_ack_cold(&mut self, idx: usize, tx: &mut dyn FrameTx) -> Result<(), ()> {
        let seq = self.slots[idx].snd_max;
        let wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.emit_slot_frame_cold(idx, seq, TCP_ACK, wnd, None, None, tx)
    }

    #[inline]
    fn allow_global_rate(window_start: &mut u64, count: &mut u16, cap: u16, now_ms: u64) -> bool {
        if *window_start == NO_CHALLENGE_ACK_YET || now_ms.saturating_sub(*window_start) >= 1_000 {
            *window_start = now_ms;
            *count = 0;
        }
        *count < cap
    }

    #[cold]
    #[inline(never)]
    fn send_challenge_ack(&mut self, idx: usize, now_ms: u64, tx: &mut dyn FrameTx) {
        let last = self.slots[idx].last_challenge_ack_ms;
        // TCP-10: Use `NO_CHALLENGE_ACK_YET` (`u64::MAX`) sentinel so `now_ms == 0` is rate-limited too.
        if last != NO_CHALLENGE_ACK_YET && now_ms.saturating_sub(last) < CHALLENGE_ACK_COOLDOWN_MS {
            return;
        }
        // LOW-06: Global 100/s Challenge-ACK rate cap across all slots.
        if !Self::allow_global_rate(
            &mut self.challenge_ack_window_ms,
            &mut self.challenge_ack_window_count,
            GLOBAL_CHALLENGE_ACK_CAP_PER_SEC,
            now_ms,
        ) {
            return;
        }
        // LOW-06: Only update `last_challenge_ack_ms` and global count when `emit_bare_ack_cold().is_ok()`.
        if self.emit_bare_ack_cold(idx, tx).is_ok() {
            self.slots[idx].last_challenge_ack_ms = now_ms;
            self.challenge_ack_window_count = self.challenge_ack_window_count.saturating_add(1);
            self.counters.rfc5961_challenge_acks =
                self.counters.rfc5961_challenge_acks.wrapping_add(1);
        }
    }

    #[inline(always)]
    fn emit_slot_rst_cold(&mut self, idx: usize, tx: &mut dyn FrameTx) -> Result<(), ()> {
        let seq = self.slots[idx].snd_max;
        self.emit_slot_frame_cold(idx, seq, TCP_RST | TCP_ACK, 0, None, None, tx)
    }

    #[cold]
    #[inline(never)]
    fn retransmit_one_mss(&mut self, idx: usize, tx: &mut dyn FrameTx) -> Result<(), ()> {
        let seg_len = self.slots[idx]
            .tx_ring
            .inflight()
            .min(self.slots[idx].peer_mss as usize);
        if seg_len == 0 {
            return Ok(());
        }
        let seq = self.slots[idx].snd_una;
        let wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.emit_slot_frame_cold(
            idx,
            seq,
            TCP_ACK | TCP_PSH,
            wnd,
            None,
            Some((0, seg_len)),
            tx,
        )
    }

    fn emit_zero_window_probe(
        &mut self,
        idx: usize,
        now_ms: u64,
        tx: &mut dyn FrameTx,
    ) -> Result<(), ()> {
        let seq = self.slots[idx].snd_una;
        let wnd = self.slots[idx].rcv_wnd(self.rx_buf_size);
        self.emit_slot_frame_cold(idx, seq, TCP_ACK, wnd, None, Some((0, 1)), tx)?;

        let slot = &mut self.slots[idx];
        if slot.tx_ring.inflight() == 0 {
            slot.tx_ring.mark_sent(1);
            slot.snd_nxt = slot.snd_una.wrapping_add(1);
            if seq_gt(slot.snd_nxt, slot.snd_max) {
                slot.snd_max = slot.snd_nxt;
            }
        }
        let shift = slot.persist_count.min(4);
        slot.persist_count = slot.persist_count.saturating_add(1);
        let backoff = self
            .config
            .persist_probe_ms
            .saturating_mul(1u16 << shift)
            .min(MAX_PERSIST_MS);
        slot.retrans_deadline_ms = now_ms.saturating_add(backoff as u64);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn release_slot<H: FastTcpHandler>(&mut self, idx: usize, now_ms: u64, handler: &mut H) {
        self.release_slot_inner(idx, now_ms, handler);
    }

    #[cold]
    #[inline(never)]
    fn release_slot_cold(&mut self, idx: usize, now_ms: u64, handler: &mut dyn FastTcpHandler) {
        let mut dh = DynHandler(handler);
        self.release_slot_inner(idx, now_ms, &mut dh);
    }

    #[inline(always)]
    fn release_slot_inner<H: FastTcpHandler>(&mut self, idx: usize, now_ms: u64, handler: &mut H) {
        let (was_closed, was_syn_rcvd, peer_ip, peer_port) = {
            let s = &self.slots[idx];
            (
                s.state == TcpState::Closed,
                s.state == TcpState::SynRcvd,
                s.peer_ip,
                s.peer_port,
            )
        };
        if was_closed {
            return;
        }

        if self.last_rx_slot as usize == idx {
            self.last_rx_slot = NO_LAST_RX_SLOT;
        }

        let slots_ref = &self.slots;
        let _ = self.table.remove(peer_ip, peer_port, idx, |other_idx| {
            let o = &slots_ref[other_idx];
            (o.peer_ip, o.peer_port)
        });

        if was_syn_rcvd {
            self.syn_rcvd_count = self.syn_rcvd_count.saturating_sub(1);
        }
        self.clear_pre_ch(idx);
        self.active_count = self.active_count.saturating_sub(1);
        mask_clear(&mut self.active_mask, idx);
        self.clear_tx_ready(idx);
        mask_set(&mut self.free_mask, idx);
        self.replace_slot_flags(idx, 0);

        let slot = &mut self.slots[idx];
        slot.state = TcpState::Closed;
        slot.phase = SlotPhase::Free;
        slot.syn_to_est_ms = 0;
        slot.rx_ring.reset();
        slot.tx_ring.reset();
        slot.retrans_deadline_ms = 0;
        slot.last_challenge_ack_ms = NO_CHALLENGE_ACK_YET;
        slot.last_dup_fin_ack_ms = NO_CHALLENGE_ACK_YET;
        slot.dup_ack_count = 0;
        slot.retrans_count = 0;
        slot.persist_count = 0;

        handler.on_closed(idx, now_ms);
    }
}

#[cfg(test)]
mod wave10e_tests {
    use alloc::vec::Vec;

    use super::*;
    use crate::wire::build_tcp_frame_parts;

    const SRV_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
    const CLI_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x02];
    const SRV_IP: [u8; 4] = [10, 0, 0, 2];
    const CLI_IP: [u8; 4] = [10, 0, 0, 10];

    struct VecTx {
        frames: Vec<Vec<u8>>,
        fail: bool,
    }

    impl VecTx {
        fn new() -> Self {
            Self {
                frames: Vec::new(),
                fail: false,
            }
        }
    }

    impl FrameTx for VecTx {
        fn send_frame(&mut self, frame: &[u8]) -> Result<(), ()> {
            if self.fail {
                return Err(());
            }
            self.frames.push(frame.to_vec());
            Ok(())
        }
    }

    fn build_cli_seg(
        cli_ip: [u8; 4],
        cli_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        payload: &[u8],
    ) -> Vec<u8> {
        let mut buf = AlignedTxBuf::new();
        let hdr = TcpTxHeader {
            dst_mac: SRV_MAC,
            dst_ip: ipv4_to_u32(SRV_IP),
            dst_port: 443,
            seq,
            ack,
            flags,
            window,
            mss_opt: if (flags & TCP_SYN) != 0 {
                Some(DEFAULT_MSS)
            } else {
                None
            },
            ip_id: 1,
        };
        let n = build_tcp_frame_parts(
            &mut buf,
            CLI_MAC,
            ipv4_to_u32(cli_ip),
            cli_port,
            &hdr,
            payload,
            &[],
            crate::checksum::rfc1071_sum_safe,
        );
        buf.frame(n).to_vec()
    }

    fn handshake_slot(
        pool: &mut FastTcpPool,
        tx: &mut VecTx,
        cli_port: u16,
        syn_ms: u64,
        ack_ms: u64,
    ) -> (usize, u32, u32) {
        let mut h = BufferingHandler;
        let cli_isn = 10_000 + cli_port as u32;
        let syn = build_cli_seg(CLI_IP, cli_port, cli_isn, 0, TCP_SYN, 32_768, &[]);
        let before = tx.frames.len();
        let out = pool.on_rx_frame(&syn, syn_ms, tx, &mut h);
        let RxOutcome::TcpSlot(idx) = out else {
            panic!("expected TcpSlot, got {out:?}");
        };
        assert_eq!(tx.frames.len(), before + 1);
        let syn_ack = &tx.frames[before];
        let srv_isn = u32::from_be_bytes([syn_ack[38], syn_ack[39], syn_ack[40], syn_ack[41]]);
        let ack = build_cli_seg(
            CLI_IP,
            cli_port,
            cli_isn + 1,
            srv_isn.wrapping_add(1),
            TCP_ACK,
            32_768,
            &[],
        );
        let out2 = pool.on_rx_frame(&ack, ack_ms, tx, &mut h);
        assert_eq!(out2, RxOutcome::TcpSlot(idx));
        assert_eq!(pool.slot(idx).unwrap().state(), TcpState::Established);
        (idx, cli_isn + 1, srv_isn.wrapping_add(1))
    }

    #[test]
    fn low02_syn_ack_tx_full_retried_immediately_on_next_poll_tx() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.random_seed = 0x10E2_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        tx.fail = true;
        let mut h = BufferingHandler;

        let syn = build_cli_seg(CLI_IP, 40_001, 1_000, 0, TCP_SYN, 16_384, &[]);
        let out = pool.on_rx_frame(&syn, 100, &mut tx, &mut h);
        let RxOutcome::TcpSlot(idx) = out else {
            panic!("expected TcpSlot");
        };
        assert_eq!(tx.frames.len(), 0);
        assert!(pool.slots[idx].flag(FLAG_SYNACK_PENDING));
        assert_ne!(pool.tx_ready_slots_mask()[0] & (1u64 << idx), 0);

        // 1 ms later (well before 200 ms RTO), TX becomes ready -> poll_tx retries SYN-ACK immediately!
        tx.fail = false;
        let sent = pool.poll_tx(101, &mut tx, &mut h, 4);
        assert_eq!(sent, 1);
        assert_eq!(tx.frames.len(), 1);
        assert!(!pool.slots[idx].flag(FLAG_SYNACK_PENDING));
        // Verify emitted frame is SYN|ACK.
        assert_eq!(tx.frames[0][47] & (TCP_SYN | TCP_ACK), TCP_SYN | TCP_ACK);
    }

    #[test]
    fn low03_tx_rr_cursor_prevents_bulk_starvation_of_high_slots() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 32;
        cfg.tx_buf_size = 16_384;
        cfg.random_seed = 0x10E3_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Occupy slots 0..=20 so slot 20 is in the upper range while slots 0..3 are bulk streams.
        let mut ports = [0u16; 21];
        for i in 0..=20 {
            let port = 50_000 + i as u16;
            let (idx, _, _) = handshake_slot(&mut pool, &mut tx, port, 100, 101);
            assert_eq!(idx, i);
            pool.mark_handshake_done(idx, false, 101);
            ports[i] = port;
        }
        tx.frames.clear();

        // Queue 8 KiB (~6 MSS) on bulk slots 0..3 and 100 B interactive response on slot 20.
        let bulk = [0xAAu8; 8_760];
        for i in 0..3 {
            assert_eq!(pool.send_slot(i, &bulk, 102), bulk.len());
        }
        assert_eq!(pool.send_slot(20, b"HTTP/1.1 200 OK\r\n\r\n", 102), 19);

        // Single poll_tx with budget=4 MUST serve slot 20 within the first round!
        let sent = pool.poll_tx(103, &mut tx, &mut h, 4);
        assert_eq!(sent, 4);
        let dst_ports: Vec<u16> = tx
            .frames
            .iter()
            .map(|f| u16::from_be_bytes([f[36], f[37]]))
            .collect();
        assert!(
            dst_ports.contains(&ports[20]),
            "LOW-03: interactive slot 20 must NOT be starved by bulk slots 0..3; sent ports={dst_ports:?}"
        );
        assert_eq!(pool.slot(20).unwrap().tx_unsent(), 0);
    }

    #[test]
    fn low04_handshake_timeout_measured_from_syn_arrival() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.random_seed = 0x10E4_0001;
        cfg.hygiene.handshake_timeout_ms = 3_000;
        cfg.hygiene.pre_clienthello_timeout_ms = 0;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // SYN arrives at t=1000, 3WHS ACK completes at t=2000 (1000 ms later).
        let (idx, _, _) = handshake_slot(&mut pool, &mut tx, 41_000, 1_000, 2_000);
        pool.mark_handshake_started(idx);

        // At t=3999 (2999 ms from SYN arrival): still alive!
        let r1 = pool.poll_hygiene(3_999, &mut tx, &mut h);
        assert_eq!(r1.reaped_handshakes, 0);
        assert_eq!(pool.slot(idx).unwrap().state(), TcpState::Established);

        // At t=4000 (3000 ms from SYN arrival, only 2000 ms from 3WHS ACK): reaped!
        let r2 = pool.poll_hygiene(4_000, &mut tx, &mut h);
        assert_eq!(r2.reaped_handshakes, 1);
        assert_eq!(pool.slot(idx).unwrap().state(), TcpState::Closed);
    }

    #[test]
    fn med04_keepalive_ack_gating_high_util_rst_and_hygiene_tx_full_defer() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 4;
        cfg.random_seed = 0x10E5_0001;
        cfg.hygiene.keepalive_idle_low_ms = 2_000;
        cfg.hygiene.keepalive_idle_high_ms = 500;
        cfg.hygiene.tighten_start_pct = 50;
        cfg.hygiene.tighten_full_pct = 75;
        cfg.hygiene.closing_timeout_ms = 300;
        cfg.hygiene.closing_timeout_high_ms = 300;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Fill 3 of 4 slots (75% == tighten_full_pct).
        let (s0, c_seq0, s_seq0) = handshake_slot(&mut pool, &mut tx, 42_000, 100, 100);
        let (s1, _, _) = handshake_slot(&mut pool, &mut tx, 42_001, 100, 100);
        let (s2, _, _) = handshake_slot(&mut pool, &mut tx, 42_002, 100, 100);
        pool.mark_handshake_done(s0, false, 100);
        pool.mark_handshake_done(s1, false, 100);
        pool.mark_handshake_done(s2, false, 100);

        // Queue 10 bytes on s0, flush them, mark KeepAliveIdle at t=100.
        assert_eq!(pool.send_slot(s0, b"0123456789", 100), 10);
        assert_eq!(pool.poll_tx(100, &mut tx, &mut h, 4), 1);
        pool.mark_keepalive_idle(s0, 100);

        // Trickle a 1-byte ACK at t=400 while 9 bytes remain in tx_ring -> MUST NOT refresh last_activity_ms!
        let partial_ack = build_cli_seg(CLI_IP, 42_000, c_seq0, s_seq0 + 1, TCP_ACK, 32_768, &[]);
        let _ = pool.on_rx_frame(&partial_ack, 400, &mut tx, &mut h);
        assert_eq!(pool.slots[s0].last_activity_ms, 100);

        // At t=600 (500 ms >= ka_timeout at 75% util >= tighten_full_pct) with TxFull:
        // MUST defer via FLAG_RST_PENDING instead of immediately dropping RST or sending FIN!
        tx.frames.clear();
        tx.fail = true;
        let r = pool.poll_hygiene(600, &mut tx, &mut h);
        assert_eq!(r.reaped_idle, 1);
        assert_eq!(pool.slot(s0).unwrap().state(), TcpState::Established);
        assert!(pool.slot(s0).unwrap().is_rst_pending());

        // HIGH-02: close_slot_at MUST be a no-op when FLAG_RST_PENDING is set.
        pool.close_slot_at(s0, 601);
        assert_eq!(pool.slot(s0).unwrap().state(), TcpState::Established);
        assert!(pool.slot(s0).unwrap().is_rst_pending());

        // When TX recovers at t=602, poll_tx flushes the deferred RST and releases s0!
        tx.fail = false;
        let sent = pool.poll_tx(602, &mut tx, &mut h, 4);
        assert_eq!(sent, 1);
        assert_eq!(tx.frames[0][47] & TCP_RST, TCP_RST);
        assert_eq!(pool.slot(s0).unwrap().state(), TcpState::Closed);

        // Also test bounded lifetime when TX stays permanently wedged on a deferred RST.
        pool.mark_keepalive_idle(s1, 700);
        pool.mark_keepalive_idle(s2, 700);
        pool.abort_for_rst_at(s1, 700);
        tx.fail = true;
        let _ = pool.poll_hygiene(800, &mut tx, &mut h);
        assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Established); // < 300 ms closing_timeout
        let _ = pool.poll_hygiene(1_000, &mut tx, &mut h);
        assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Closed); // >= 300 ms -> force-released!
    }

    #[test]
    fn p0_rto_rollback_snd_max_accepts_full_cumulative_ack_and_client_finished() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.tx_buf_size = 7_300;
        cfg.initial_rto_ms = 200;
        cfg.random_seed = 0x11D0_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        let cli_port = 44_001;
        let (idx, c_seq, s_seq0) = handshake_slot(&mut pool, &mut tx, cli_port, 1_000, 1_001);
        pool.mark_handshake_started(idx);
        tx.frames.clear();

        // Send a 3,729 B TLS 1.3 ServerHello+EE+Cert+CV+SF flight (3 TCP segments: 1460+1460+809).
        let flight = vec![0x5Au8; 3_729];
        assert_eq!(pool.send_slot(idx, &flight, 1_010), 3_729);
        assert_eq!(pool.poll_tx(1_010, &mut tx, &mut h, 8), 3);
        assert_eq!(pool.slot(idx).unwrap().snd_una(), s_seq0);
        assert_eq!(pool.slot(idx).unwrap().snd_nxt(), s_seq0.wrapping_add(3_729));
        assert_eq!(pool.slot(idx).unwrap().snd_max(), s_seq0.wrapping_add(3_729));
        tx.frames.clear();

        // Advance clock past initial_rto_ms (e.g., 319 ms WAN RTT > 200 ms): RTO fires,
        // rolls back snd_nxt and retransmits 1 MSS (`snd_nxt = s_seq0 + 1460 < snd_max`).
        let sw = pool.poll_hygiene(1_250, &mut tx, &mut h);
        assert_eq!(sw.rto_retransmits, 1);
        assert_eq!(pool.slot(idx).unwrap().snd_nxt(), s_seq0.wrapping_add(1_460));
        assert_eq!(pool.slot(idx).unwrap().snd_max(), s_seq0.wrapping_add(3_729));
        tx.frames.clear();

        // Now peer's cumulative ACK(s_seq0 + 3729) + ClientFinished payload arrives!
        let client_fin = b"TLS13_CLIENT_FINISHED_PAYLOAD";
        let ack_cf = build_cli_seg(
            CLI_IP,
            cli_port,
            c_seq,
            s_seq0.wrapping_add(3_729),
            TCP_ACK | TCP_PSH,
            32_768,
            client_fin,
        );
        let out = pool.on_rx_frame(&ack_cf, 1_319, &mut tx, &mut h);
        assert_eq!(out, RxOutcome::TcpSlot(idx));

        // Must ACCEPT the ACK, deliver ClientFinished cleanly, drain tx_ring, and emit 0 Challenge ACKs / 0 RSTs!
        assert_eq!(pool.counters().rfc5961_challenge_acks, 0);
        assert_eq!(tx.frames.len(), 0); // no immediate Challenge ACK or RST
        let s = pool.slot(idx).unwrap();
        assert_eq!(s.snd_una(), s_seq0.wrapping_add(3_729));
        assert_eq!(s.snd_nxt(), s_seq0.wrapping_add(3_729));
        assert_eq!(s.snd_max(), s_seq0.wrapping_add(3_729));
        assert_eq!(s.tx_queued(), 0);
        assert_eq!(s.retrans_deadline_ms, 0);

        let mut got = [0u8; 64];
        let n = pool.recv_slot(idx, &mut got, 1_320);
        assert_eq!(&got[..n], client_fin);
    }

    #[test]
    fn p0_rto_rollback_with_fin_and_partial_ack_recovery() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.tx_buf_size = 7_300;
        cfg.initial_rto_ms = 200;
        cfg.random_seed = 0x11D0_0002;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Case A: 2,000 B + FIN -> RTO rollback -> partial ACK past rolled-back snd_nxt (1800 > 1460)
        // -> remaining 200 B + FIN retransmits cleanly!
        let (s1, c1, srv1) = handshake_slot(&mut pool, &mut tx, 44_101, 100, 101);
        pool.mark_handshake_done(s1, false, 101);
        assert_eq!(pool.send_slot(s1, &[0xBBu8; 2_000], 102), 2_000);
        pool.close_slot_at(s1, 102);
        assert_eq!(pool.poll_tx(102, &mut tx, &mut h, 8), 2);
        assert_eq!(pool.slot(s1).unwrap().snd_max(), srv1.wrapping_add(2_001));
        assert_eq!(pool.poll_hygiene(350, &mut tx, &mut h).rto_retransmits, 1);
        assert_eq!(pool.slot(s1).unwrap().snd_nxt(), srv1.wrapping_add(1_460));
        tx.frames.clear();

        let partial = build_cli_seg(CLI_IP, 44_101, c1, srv1.wrapping_add(1_800), TCP_ACK, 32_768, &[]);
        pool.on_rx_frame(&partial, 360, &mut tx, &mut h);
        assert_eq!(pool.counters().rfc5961_challenge_acks, 0);
        assert_eq!(pool.slot(s1).unwrap().snd_una(), srv1.wrapping_add(1_800));
        assert_eq!(pool.slot(s1).unwrap().snd_nxt(), srv1.wrapping_add(1_800));
        assert_eq!(pool.slot(s1).unwrap().tx_queued(), 200);
        assert_eq!(pool.poll_tx(361, &mut tx, &mut h, 4), 1);
        assert_eq!(tx.frames[0][47] & TCP_FIN, TCP_FIN);
        assert_eq!(pool.slot(s1).unwrap().snd_nxt(), srv1.wrapping_add(2_001));
        // Complete Case A close cleanly before starting Case B.
        pool.on_rx_frame(
            &build_cli_seg(CLI_IP, 44_101, c1, srv1.wrapping_add(2_001), TCP_ACK | TCP_FIN, 32_768, &[]),
            362,
            &mut tx,
            &mut h,
        );
        assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Closed);

        // Case B: 2,000 B + FIN -> RTO rollback -> full cumulative ACK(2001) + peer FIN -> clean close!
        let (s2, c2, srv2) = handshake_slot(&mut pool, &mut tx, 44_102, 400, 401);
        pool.mark_handshake_done(s2, false, 401);
        assert_eq!(pool.send_slot(s2, &[0xCCu8; 2_000], 402), 2_000);
        pool.close_slot_at(s2, 402);
        assert_eq!(pool.poll_tx(402, &mut tx, &mut h, 8), 2);
        assert_eq!(pool.poll_hygiene(650, &mut tx, &mut h).rto_retransmits, 1);
        tx.frames.clear();

        let fin_ack = build_cli_seg(
            CLI_IP,
            44_102,
            c2,
            srv2.wrapping_add(2_001),
            TCP_ACK | TCP_FIN,
            32_768,
            &[],
        );
        pool.on_rx_frame(&fin_ack, 660, &mut tx, &mut h);
        assert_eq!(pool.counters().rfc5961_challenge_acks, 0);
        assert_eq!(pool.slot(s2).unwrap().state(), TcpState::Closed);
        assert_eq!(tx.frames.len(), 1);
        assert_eq!(tx.frames[0][47] & (TCP_ACK | TCP_RST), TCP_ACK);
    }

    #[test]
    fn wave10_c32_concurrent_churn_2560_conns_zero_unexpected_rsts() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 128;
        cfg.rx_buf_size = 2048;
        cfg.tx_buf_size = 7_300;
        cfg.tx_buf_fast_size = 17_520;
        cfg.fast_tx_slots = 16;
        cfg.initial_rto_ms = 200; // Deliberately aggressive to trigger real RTO rollbacks!
        cfg.random_seed = 0x11D0_C320;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        const C: usize = 32;
        const ROUNDS: usize = 80; // 32 * 80 = 2,560 full connections!
        let server_flight = vec![0x42u8; 3_729];
        let http_resp = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nOK";
        let mut now_ms = 1_000u64;
        let mut next_port = 10_000u16;
        let mut total_rsts = 0usize;
        let mut rto_waves = 0usize;

        for round in 0..ROUNDS {
            let mut conns = [(0usize, 0u16, 0u32, 0u32); C];
            // 1. 32 simultaneous SYNs -> SYN-ACKs -> 3WHS ACKs + ClientHello.
            for slot_rec in conns.iter_mut() {
                let port = next_port;
                next_port = next_port.wrapping_add(1);
                if next_port < 10_000 {
                    next_port = 10_000;
                }
                let (idx, c_seq, s_seq) = handshake_slot(&mut pool, &mut tx, port, now_ms, now_ms + 1);
                let ch = build_cli_seg(CLI_IP, port, c_seq, s_seq, TCP_ACK | TCP_PSH, 32_768, b"CLIENT_HELLO");
                pool.on_rx_frame(&ch, now_ms + 1, &mut tx, &mut h);
                pool.mark_handshake_started(idx);
                let mut drain = [0u8; 32];
                assert_eq!(pool.recv_slot(idx, &mut drain, now_ms + 1), 12);
                *slot_rec = (idx, port, c_seq.wrapping_add(12), s_seq);
            }
            now_ms += 2;

            // 2. Server sends 3,729 B TLS flight on all 32 conns.
            for &(idx, _, _, _) in &conns {
                assert_eq!(pool.send_slot(idx, &server_flight, now_ms), server_flight.len());
            }
            while pool.poll_tx(now_ms, &mut tx, &mut h, 32) > 0 {}

            // Every 8th round, simulate a 250 ms burst tail (> 200 ms RTO) triggering RTO rollbacks!
            if round % 8 == 0 {
                now_ms += 250;
                let sw = pool.poll_hygiene(now_ms, &mut tx, &mut h);
                assert!(sw.rto_retransmits > 0);
                rto_waves += 1;
            } else {
                now_ms += 10;
                let _ = pool.poll_hygiene(now_ms, &mut tx, &mut h);
            }

            // 3. All 32 clients ACK the full 3,729 B flight + send ClientFinished + GET.
            for &mut (idx, port, ref mut c_seq, ref mut s_seq) in &mut conns {
                *s_seq = s_seq.wrapping_add(server_flight.len() as u32);
                let req = b"GET /robots.txt HTTP/1.1\r\n\r\n";
                let pkt = build_cli_seg(CLI_IP, port, *c_seq, *s_seq, TCP_ACK | TCP_PSH, 32_768, req);
                pool.on_rx_frame(&pkt, now_ms, &mut tx, &mut h);
                *c_seq = c_seq.wrapping_add(req.len() as u32);
                let mut drain = [0u8; 64];
                assert_eq!(pool.recv_slot(idx, &mut drain, now_ms), req.len());
                pool.mark_handshake_done(idx, false, now_ms);
                assert_eq!(pool.send_slot(idx, http_resp, now_ms), http_resp.len());
                pool.finish_and_close(idx, now_ms);
            }
            while pool.poll_tx(now_ms, &mut tx, &mut h, 32) > 0 {}
            now_ms += 2;

            // 4. All 32 clients ACK response+FIN and send FIN -> clean close!
            for &mut (idx, port, c_seq, s_seq) in &mut conns {
                let ack_seq = s_seq.wrapping_add(http_resp.len() as u32 + 1);
                let fin_ack = build_cli_seg(CLI_IP, port, c_seq, ack_seq, TCP_ACK | TCP_FIN, 32_768, &[]);
                pool.on_rx_frame(&fin_ack, now_ms, &mut tx, &mut h);
                assert_eq!(pool.slot(idx).unwrap().state(), TcpState::Closed);
            }
            for f in tx.frames.drain(..) {
                if f.len() >= 54 && (f[47] & TCP_RST) != 0 {
                    total_rsts += 1;
                }
            }
            now_ms += 2;
        }

        assert!(rto_waves >= 10);
        assert_eq!(total_rsts, 0, "c=32 churn must emit 0 unexpected RSTs!");
        assert_eq!(pool.counters().rfc5961_challenge_acks, 0);
        assert_eq!(pool.counters().syn_dropped_overload, 0);
        assert_eq!(pool.counters().pre_ch_dropped_overload, 0);
        assert_eq!(pool.counters().handshakes_completed, (C * ROUNDS) as u64);
        assert_eq!(pool.active_conns(), 0);
    }

    #[test]
    fn per_slot_cap_bulk_burst_fills_12_mss_for_c1_c2_and_stays_fair_at_c8() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 16;
        cfg.tx_buf_size = 7_300;
        cfg.tx_buf_fast_size = 17_520; // 12 MSS
        cfg.fast_tx_slots = 4;
        cfg.random_seed = 0x11D0_B01F;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Open 2 fast bulk streams (slots 0 & 1) and open cwnd to full 12 MSS via 1st ACK.
        let (s0, c0, srv0) = handshake_slot(&mut pool, &mut tx, 45_000, 100, 101);
        let (s1, c1, srv1) = handshake_slot(&mut pool, &mut tx, 45_001, 100, 101);
        pool.mark_handshake_done(s0, false, 101);
        pool.mark_handshake_done(s1, false, 101);

        let warmup = vec![0x11u8; 2_920];
        pool.send_slot(s0, &warmup, 102);
        pool.send_slot(s1, &warmup, 102);
        pool.poll_tx(102, &mut tx, &mut h, 16);
        pool.on_rx_frame(
            &build_cli_seg(CLI_IP, 45_000, c0, srv0.wrapping_add(2_920), TCP_ACK, 65_535, &[]),
            103,
            &mut tx,
            &mut h,
        );
        pool.on_rx_frame(
            &build_cli_seg(CLI_IP, 45_001, c1, srv1.wrapping_add(2_920), TCP_ACK, 65_535, &[]),
            103,
            &mut tx,
            &mut h,
        );
        tx.frames.clear();

        // Queue full 12 MSS (17,520 B) on BOTH s0 and s1 (ready_count == 2).
        let bulk12 = vec![0x77u8; 17_520];
        assert_eq!(pool.send_slot(s0, &bulk12, 104), 17_520);
        assert_eq!(pool.send_slot(s1, &bulk12, 104), 17_520);

        // Single poll_tx with budget=24 MUST drain all 12 frames of s0 AND 12 frames of s1 in ONE pass!
        let sent = pool.poll_tx(104, &mut tx, &mut h, 24);
        assert_eq!(sent, 24);
        assert_eq!(pool.slot(s0).unwrap().tx_unsent(), 0);
        assert_eq!(pool.slot(s1).unwrap().tx_unsent(), 0);
        // Verify first 12 frames belong to s0 (full 12-MSS burst, NOT clamped to 4!).
        let first12_same = tx.frames[..12]
            .iter()
            .all(|f| u16::from_be_bytes([f[36], f[37]]) == 45_000);
        assert!(first12_same, "ready_count==2 must burst up to 12 MSS per slot");
    }

    #[test]
    fn ra73_l05_syn_rcvd_small_pool_guard_and_i01_empty_consume_rx_noop() {
        // RA73-L05: Small pool (num_sockets = 8 -> max_syn = 2 < 4) MUST NOT tighten
        // syn_rcvd_timeout at 2 SYNs (25% pool util < 75%) when syn_gate_active is false.
        let mut small_cfg = FastTcpConfig::default();
        small_cfg.num_sockets = 8;
        small_cfg.random_seed = 0x11D0_0005;
        let mut small = FastTcpPool::new(small_cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        let syn1 = build_cli_seg(CLI_IP, 46_001, 100, 0, TCP_SYN, 16_384, &[]);
        let syn2 = build_cli_seg(CLI_IP, 46_002, 200, 0, TCP_SYN, 16_384, &[]);
        small.on_rx_frame(&syn1, 1_000, &mut tx, &mut h);
        small.on_rx_frame(&syn2, 1_000, &mut tx, &mut h);
        assert_eq!(small.syn_rcvd_count(), 2);

        // At +400 ms (>= 350 ms high, < 1500 ms normal): MUST survive on small pool!
        let sw1 = small.poll_hygiene(1_400, &mut tx, &mut h);
        assert_eq!(sw1.reaped_syn_rcvd, 0);
        assert_eq!(small.syn_rcvd_count(), 2);

        // With syn_gate_active = true: tightens immediately to 350 ms and reaps both!
        small.set_syn_gate_active(true);
        let sw2 = small.poll_hygiene(1_401, &mut tx, &mut h);
        assert_eq!(sw2.reaped_syn_rcvd, 2);

        // Large pool (num_sockets = 32 -> max_syn = 8 >= 4): 4 SYNs (>= max_syn / 2) tightens!
        let mut large_cfg = FastTcpConfig::default();
        large_cfg.num_sockets = 32;
        large_cfg.random_seed = 0x11D0_0006;
        let mut large = FastTcpPool::new(large_cfg).unwrap();
        for i in 0..4u16 {
            let s = build_cli_seg(CLI_IP, 46_100 + i, 500 + i as u32, 0, TCP_SYN, 16_384, &[]);
            large.on_rx_frame(&s, 2_000, &mut tx, &mut h);
        }
        assert_eq!(large.syn_rcvd_count(), 4);
        assert_eq!(large.poll_hygiene(2_350, &mut tx, &mut h).reaped_syn_rcvd, 4);

        // RA73-I01: consume_rx_slot on empty rx_ring MUST NOT refresh last_activity_ms.
        let (idx, _, _) = handshake_slot(&mut large, &mut tx, 46_200, 3_000, 3_000);
        large.mark_handshake_done(idx, false, 3_000);
        assert_eq!(large.slots[idx].last_activity_ms, 3_000);
        large.consume_rx_slot(idx, 16, 4_500);
        assert_eq!(large.slots[idx].last_activity_ms, 3_000);
    }

    #[test]
    fn track12b_slowloris_pre_ch_full_evicts_oldest_zero_byte_slot_admits_20_legit() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 128;
        cfg.hygiene.max_pre_ch_slots = 32;
        cfg.random_seed = 0x12B0_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Slot 0: older pre-CH connection at t=995 that HAS sent partial bytes (non-empty rx_ring).
        let (partial_slot, c_partial, s_partial) =
            handshake_slot(&mut pool, &mut tx, 39_999, 994, 995);
        let partial_ch = build_cli_seg(CLI_IP, 39_999, c_partial, s_partial, TCP_ACK | TCP_PSH, 16_384, b"\x16\x03\x01\x02\x00");
        pool.on_rx_frame(&partial_ch, 996, &mut tx, &mut h);
        assert!(!pool.slots[partial_slot].rx_ring.is_empty());

        // Fill remaining 31 pre-CH slots with 0-byte Slowloris attackers at t=1000..1030.
        let mut slowloris_slots = Vec::new();
        let mut slowloris_ports = Vec::new();
        for i in 0..31u16 {
            let port = 40_000 + i;
            let (idx, _, _) = handshake_slot(&mut pool, &mut tx, port, 999, 1_000 + i as u64);
            assert!(pool.slots[idx].rx_ring.is_empty());
            slowloris_slots.push(idx);
            slowloris_ports.push(port);
        }
        assert_eq!(pool.pre_ch_count(), 32);
        tx.frames.clear();

        // Now complete 20 brand-new legit 3WHS connections at t=1100..1119:
        // ALL 20 MUST succeed with ZERO RSTs on any new visitor, evicting the 20 oldest
        // 0-byte Slowloris slots first (preserving the partial-byte slot)!
        let mut legit_ports = Vec::new();
        for i in 0..20u16 {
            let port = 50_000 + i;
            legit_ports.push(port);
            let (idx, _, _) = handshake_slot(&mut pool, &mut tx, port, 1_099, 1_100 + i as u64);
            assert_eq!(pool.slot(idx).unwrap().state(), TcpState::Established);
            assert_eq!(pool.slot(idx).unwrap().peer_port(), port);
        }
        assert_eq!(pool.pre_ch_count(), 32);
        // Partial-byte slot MUST have survived since 31 zero-byte Slowloris slots were available.
        assert_eq!(pool.slot(partial_slot).unwrap().state(), TcpState::Established);
        assert_eq!(pool.slot(partial_slot).unwrap().peer_port(), 39_999);

        // Verify emitted RSTs targeted ONLY the 20 oldest 0-byte Slowloris ports, NEVER a legit port!
        let rst_ports: Vec<u16> = tx
            .frames
            .iter()
            .filter(|f| f.len() >= 54 && (f[47] & TCP_RST) != 0)
            .map(|f| u16::from_be_bytes([f[36], f[37]]))
            .collect();
        assert_eq!(rst_ports.len(), 20);
        for &lp in &legit_ports {
            assert!(!rst_ports.contains(&lp), "legit port {lp} must NEVER receive RST");
        }
        assert_eq!(&rst_ports[..], &slowloris_ports[..20]);

        // Also verify stale SynRcvd eviction (>= 100 ms old) when max_syn_received is full.
        let mut syn_cfg = FastTcpConfig::default();
        syn_cfg.num_sockets = 16;
        syn_cfg.hygiene.max_syn_received = 4;
        syn_cfg.random_seed = 0x12B0_0002;
        let mut syn_pool = FastTcpPool::new(syn_cfg).unwrap();
        for i in 0..4u16 {
            let syn = build_cli_seg(CLI_IP, 60_000 + i, 100 + i as u32, 0, TCP_SYN, 16_384, &[]);
            assert!(matches!(
                syn_pool.on_rx_frame(&syn, 2_000 + i as u64, &mut tx, &mut h),
                RxOutcome::TcpSlot(_)
            ));
        }
        assert_eq!(syn_pool.syn_rcvd_count(), 4);
        // At t=2105 (>= 100 ms after all 4 stale SYNs), 4 fresh SYNs MUST all be accepted!
        for i in 0..4u16 {
            let syn = build_cli_seg(CLI_IP, 61_000 + i, 200 + i as u32, 0, TCP_SYN, 16_384, &[]);
            assert!(matches!(
                syn_pool.on_rx_frame(&syn, 2_105 + i as u64, &mut tx, &mut h),
                RxOutcome::TcpSlot(_)
            ));
        }
        assert_eq!(syn_pool.syn_rcvd_count(), 4);
        assert_eq!(syn_pool.counters().reaped_syn_rcvd, 4);
    }

    #[test]
    fn ra80_m01_poll_tx_pass1a_rst_synack_beats_bare_ack_and_persists_cursor() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 16;
        cfg.random_seed = 0x8001_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Open slots 0..16; keep slot 14 as SynRcvd+SYNACK_PENDING and slot 15 as RST_PENDING.
        let mut seqs = [(0u32, 0u32); 16];
        for i in 0..14usize {
            let (idx, c_seq, s_seq) = handshake_slot(&mut pool, &mut tx, 51_000 + i as u16, 100, 100);
            assert_eq!(idx, i);
            pool.mark_handshake_done(idx, false, 100);
            seqs[i] = (c_seq, s_seq);
        }
        // Slot 14: SYN received under TxFull -> FLAG_SYNACK_PENDING!
        tx.fail = true;
        let syn14 = build_cli_seg(CLI_IP, 51_014, 1_000, 0, TCP_SYN, 16_384, &[]);
        assert_eq!(
            pool.on_rx_frame(&syn14, 100, &mut tx, &mut h),
            RxOutcome::TcpSlot(14)
        );
        assert!(pool.slots[14].flag(FLAG_SYNACK_PENDING));
        tx.fail = false;
        // Slot 15: Established -> abort_for_rst_at -> FLAG_RST_PENDING!
        let (idx15, _, _) = handshake_slot(&mut pool, &mut tx, 51_015, 100, 100);
        assert_eq!(idx15, 15);
        pool.abort_for_rst_at(15, 101);

        // Queue pure bare ACKs on low slots 0..6 via inbound 1-byte data.
        for i in 0..6usize {
            let pkt = build_cli_seg(CLI_IP, 51_000 + i as u16, seqs[i].0, seqs[i].1, TCP_ACK | TCP_PSH, 16_384, b"x");
            pool.on_rx_frame(&pkt, 102, &mut tx, &mut h);
        }
        tx.frames.clear();

        // Budget = 2: Pass 1a MUST emit slot 14 SYN-ACK and slot 15 RST BEFORE any bare ACK on 0..6!
        assert_eq!(pool.poll_tx(103, &mut tx, &mut h, 2), 2);
        let p0 = u16::from_be_bytes([tx.frames[0][36], tx.frames[0][37]]);
        let p1 = u16::from_be_bytes([tx.frames[1][36], tx.frames[1][37]]);
        assert_eq!(p0, 51_014);
        assert_eq!(tx.frames[0][47] & (TCP_SYN | TCP_ACK), TCP_SYN | TCP_ACK);
        assert_eq!(p1, 51_015);
        assert_eq!(tx.frames[1][47] & TCP_RST, TCP_RST);
        assert_eq!(pool.tx_rr_cursor, 0);

        // Now budget = 2 on bare ACKs 0..6: Pass 1b MUST persist tx_rr_cursor across early returns!
        tx.frames.clear();
        assert_eq!(pool.poll_tx(104, &mut tx, &mut h, 2), 2);
        assert_eq!(pool.tx_rr_cursor, 2);
        assert_eq!(u16::from_be_bytes([tx.frames[0][36], tx.frames[0][37]]), 51_000);
        assert_eq!(u16::from_be_bytes([tx.frames[1][36], tx.frames[1][37]]), 51_001);

        tx.frames.clear();
        assert_eq!(pool.poll_tx(105, &mut tx, &mut h, 2), 2);
        assert_eq!(pool.tx_rr_cursor, 4);
        assert_eq!(u16::from_be_bytes([tx.frames[0][36], tx.frames[0][37]]), 51_002);
        assert_eq!(u16::from_be_bytes([tx.frames[1][36], tx.frames[1][37]]), 51_003);
    }

    #[test]
    fn ra80_m02_rto_and_zero_wnd_reopen_do_not_extend_stall_and_oscillation_aborts() {
        // Subcase A: RTO retransmissions must NOT refresh last_activity_ms (expires cleanly at 1500 ms).
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.initial_rto_ms = 200;
        cfg.max_retransmits = 10;
        cfg.hygiene.active_stall_timeout_ms = 1_500;
        cfg.random_seed = 0x8002_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        let (s0, _, _) = handshake_slot(&mut pool, &mut tx, 52_000, 1_000, 1_000);
        pool.mark_handshake_done(s0, false, 1_000);
        assert_eq!(pool.send_slot_direct(s0, b"SILENT_PEER_DATA", 1_000, &mut tx), 16);
        assert_eq!(pool.slots[s0].last_activity_ms, 1_000);

        // Trigger multiple RTOs: last_activity_ms MUST stay 1000!
        assert_eq!(pool.poll_hygiene(1_200, &mut tx, &mut h).rto_retransmits, 1);
        assert_eq!(pool.slots[s0].last_activity_ms, 1_000);
        assert_eq!(pool.poll_hygiene(1_600, &mut tx, &mut h).rto_retransmits, 1);
        assert_eq!(pool.slots[s0].last_activity_ms, 1_000);
        assert_eq!(pool.poll_hygiene(2_400, &mut tx, &mut h).rto_retransmits, 1);
        assert_eq!(pool.slots[s0].last_activity_ms, 1_000);

        // At t=2500 (exact active_stall_timeout_ms = 1500 ms), peer is reaped immediately!
        let sw = pool.poll_hygiene(2_500, &mut tx, &mut h);
        assert_eq!(sw.reaped_stalled, 1);
        assert_eq!(pool.slot(s0).unwrap().state(), TcpState::Closed);

        // Subcase B: win=0 <-> win=1 oscillation with seg.ack == snd_una must NOT refresh
        // last_activity_ms AND must advance retrans_count on RTO->zero-window until RTO abort!
        let mut cfg2 = FastTcpConfig::default();
        cfg2.num_sockets = 8;
        cfg2.initial_rto_ms = 200;
        cfg2.max_retransmits = 3;
        cfg2.hygiene.active_stall_timeout_ms = 60_000;
        cfg2.random_seed = 0x8002_0002;
        let mut pool2 = FastTcpPool::new(cfg2).unwrap();
        let (s1, c1, srv1) = handshake_slot(&mut pool2, &mut tx, 52_001, 1_000, 1_000);
        pool2.mark_handshake_done(s1, false, 1_000);
        assert_eq!(pool2.send_slot_direct(s1, b"OSCILLATE", 1_000, &mut tx), 9);

        let mut t = 1_000u64;
        for cycle in 1..=3u8 {
            // Peer shrinks window to 0 without ACKing.
            t += 10;
            let w0 = build_cli_seg(CLI_IP, 52_001, c1, srv1, TCP_ACK, 0, &[]);
            pool2.on_rx_frame(&w0, t, &mut tx, &mut h);
            // Advance past RTO deadline -> enters zero-window AND increments retrans_count!
            let dl = pool2.slots[s1].retrans_deadline_ms;
            t = dl;
            let sw = pool2.poll_hygiene(t, &mut tx, &mut h);
            assert_eq!(sw.rto_aborts, 0);
            assert_eq!(pool2.slots[s1].retrans_count, cycle);
            assert_eq!(pool2.slots[s1].last_activity_ms, 1_000);
            // Peer reopens win=1 without forward ACK -> MUST NOT refresh last_activity_ms!
            t += 10;
            let w1 = build_cli_seg(CLI_IP, 52_001, c1, srv1, TCP_ACK, 1, &[]);
            pool2.on_rx_frame(&w1, t, &mut tx, &mut h);
            assert_eq!(pool2.slots[s1].last_activity_ms, 1_000);
            let _ = pool2.poll_tx(t, &mut tx, &mut h, 4);
            assert_eq!(pool2.slots[s1].last_activity_ms, 1_000);
        }
        // 4th RTO exceeds max_retransmits=3 -> aborted cleanly!
        let final_dl = pool2.slots[s1].retrans_deadline_ms;
        let sw_abort = pool2.poll_hygiene(final_dl, &mut tx, &mut h);
        assert_eq!(sw_abort.rto_aborts, 1);
        assert_eq!(pool2.slot(s1).unwrap().state(), TcpState::Closed);
    }

    #[test]
    fn ra80_l03_closing_phase_entered_ms_preserved_on_deferred_rst_and_repeat_abort() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.hygiene.closing_timeout_ms = 500;
        cfg.random_seed = 0x8003_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        let (s0, _, _) = handshake_slot(&mut pool, &mut tx, 53_000, 1_000, 1_000);
        pool.mark_handshake_done(s0, false, 1_000);
        pool.close_slot_at(s0, 1_000);
        assert_eq!(pool.slots[s0].phase, SlotPhase::Closing);
        assert_eq!(pool.slots[s0].phase_entered_ms, 1_000);

        // abort_for_rst_at on already-Closing slot MUST preserve phase_entered_ms == 1_000!
        pool.abort_for_rst_at(s0, 1_250);
        assert!(pool.slots[s0].is_rst_pending());
        assert_eq!(pool.slots[s0].phase_entered_ms, 1_000);

        // Repeated abort_for_rst_at while FLAG_RST_PENDING is set MUST be a no-op!
        pool.abort_for_rst_at(s0, 1_450);
        assert_eq!(pool.slots[s0].phase_entered_ms, 1_000);

        // Slot 1: Closing -> rst_or_defer_slot under TxFull MUST preserve phase_entered_ms!
        let (s1, _, _) = handshake_slot(&mut pool, &mut tx, 53_001, 1_000, 1_000);
        pool.mark_handshake_done(s1, false, 1_000);
        pool.close_slot_at(s1, 1_000);
        tx.fail = true;
        assert!(!pool.abort_for_rst_or_defer(s1, 1_300, &mut tx, &mut h));
        assert!(pool.slots[s1].is_rst_pending());
        assert_eq!(pool.slots[s1].phase_entered_ms, 1_000);
    }

    #[test]
    fn wave13b_mru_last_rx_slot_hit_switch_invalidation_and_reuse() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.random_seed = 0x13B0_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        assert_eq!(pool.last_rx_slot, NO_LAST_RX_SLOT);

        // Connection 0: SYN populates last_rx_slot = 0, 3WHS ACK & data packets hit MRU cache!
        let (s0, c0, srv0) = handshake_slot(&mut pool, &mut tx, 54_000, 100, 101);
        assert_eq!(s0, 0);
        assert_eq!(pool.last_rx_slot, 0);

        let d0 = build_cli_seg(CLI_IP, 54_000, c0, srv0, TCP_ACK | TCP_PSH, 32_768, b"PING");
        assert_eq!(pool.on_rx_frame(&d0, 102, &mut tx, &mut h), RxOutcome::TcpSlot(0));
        assert_eq!(pool.last_rx_slot, 0);

        // Connection 1 switches MRU cache to slot 1.
        let (s1, c1, srv1) = handshake_slot(&mut pool, &mut tx, 54_001, 103, 104);
        assert_eq!(s1, 1);
        assert_eq!(pool.last_rx_slot, 1);

        // Traffic on slot 0 misses MRU cache (1), falls back to hash table, and updates cache to 0.
        let d0b = build_cli_seg(CLI_IP, 54_000, c0 + 4, srv0, TCP_ACK | TCP_PSH, 32_768, b"PONG");
        assert_eq!(pool.on_rx_frame(&d0b, 105, &mut tx, &mut h), RxOutcome::TcpSlot(0));
        assert_eq!(pool.last_rx_slot, 0);

        // Releasing slot 0 invalidates last_rx_slot to NO_LAST_RX_SLOT!
        pool.abort_slot(0, 106, &mut h);
        assert_eq!(pool.last_rx_slot, NO_LAST_RX_SLOT);

        // Old peer 54_000 must NOT hit stale slot 0; gets stateless RST instead.
        let stray = build_cli_seg(CLI_IP, 54_000, c0 + 8, srv0, TCP_ACK, 32_768, &[]);
        assert_eq!(pool.on_rx_frame(&stray, 107, &mut tx, &mut h), RxOutcome::StatelessRstSent);
        assert_eq!(pool.last_rx_slot, NO_LAST_RX_SLOT);

        // New peer reusing slot 0 works cleanly and updates last_rx_slot = 0, while slot 1 stays intact.
        let (s0_new, _, _) = handshake_slot(&mut pool, &mut tx, 54_002, 108, 109);
        assert_eq!(s0_new, 0);
        assert_eq!(pool.last_rx_slot, 0);
        let d1 = build_cli_seg(CLI_IP, 54_001, c1, srv1, TCP_ACK | TCP_PSH, 32_768, b"OK");
        assert_eq!(pool.on_rx_frame(&d1, 110, &mut tx, &mut h), RxOutcome::TcpSlot(1));
        assert_eq!(pool.last_rx_slot, 1);
    }

    #[test]
    fn wave13b_o1_tx_counters_invariants_and_zero_divu_caps() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 16;
        cfg.tx_buf_size = 8_192;
        cfg.random_seed = 0x13B0_0002;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Empty pool: O(1) early-out.
        assert_eq!(pool.tx_ready_count, 0);
        assert_eq!(pool.tx_urgent_count, 0);
        assert_eq!(pool.tx_ack_count, 0);
        assert_eq!(pool.poll_tx(100, &mut tx, &mut h, 16), 0);

        // 1. SynRcvd with TxFull -> FLAG_SYNACK_PENDING increments tx_urgent_count & tx_ready_count.
        tx.fail = true;
        let syn0 = build_cli_seg(CLI_IP, 55_000, 100, 0, TCP_SYN, 32_768, &[]);
        assert_eq!(pool.on_rx_frame(&syn0, 100, &mut tx, &mut h), RxOutcome::TcpSlot(0));
        assert_eq!(pool.tx_urgent_count, 1);
        assert_eq!(pool.tx_ready_count, 1);
        assert_eq!(pool.tx_ack_count, 0);

        // Calling close_slot_at on SynRcvd sets FLAG_RST_PENDING on the SAME slot -> tx_urgent_count stays 1 (no double-count!).
        pool.close_slot_at(0, 101);
        assert_eq!(pool.tx_urgent_count, 1);
        assert_eq!(pool.tx_ready_count, 1);

        // Flush RST -> releases slot 0 -> all counters return to 0!
        tx.fail = false;
        assert_eq!(pool.poll_tx(102, &mut tx, &mut h, 4), 1);
        assert_eq!(pool.tx_urgent_count, 0);
        assert_eq!(pool.tx_ready_count, 0);
        assert_eq!(pool.tx_ack_count, 0);

        // 2. Established slot with inbound data -> FLAG_ACK_NEEDED sets tx_ack_count = 1.
        let (s0, c0, srv0) = handshake_slot(&mut pool, &mut tx, 55_001, 200, 201);
        pool.mark_handshake_done(s0, false, 201);
        let req = build_cli_seg(CLI_IP, 55_001, c0, srv0, TCP_ACK | TCP_PSH, 32_768, b"GET /");
        pool.on_rx_frame(&req, 202, &mut tx, &mut h);
        assert_eq!(pool.tx_ack_count, 1);
        assert_eq!(pool.tx_ready_count, 1);
        assert_eq!(pool.tx_urgent_count, 0);

        // Sending response data piggybacks ACK and clears tx_ack_count & tx_ready_count cleanly!
        assert_eq!(pool.send_slot(s0, b"HTTP/1.1 200 OK\r\n\r\n", 203), 19);
        assert_eq!(pool.tx_ready_count, 1);
        assert_eq!(pool.tx_ack_count, 1);
        // Pass 1b skips s0 because unsent > 0, Pass 2 ready_count==1 fast path sends data+piggybacked ACK!
        assert_eq!(pool.poll_tx(203, &mut tx, &mut h, 8), 1);
        assert_eq!(pool.tx_ready_count, 0);
        assert_eq!(pool.tx_ack_count, 0);
        assert_eq!(pool.tx_urgent_count, 0);

        // 3. Verify zero-divu Pass 2 per_slot_cap formula matches `(rem / ready_count).clamp(1, cap)`
        //    identically for ALL ready_count in 2..=64 and rem in 1..=64!
        for ready_count in 2..=64usize {
            for rem in 1..=64usize {
                let got = match ready_count {
                    2 => (rem >> 1).clamp(1, 12),
                    3 => ((rem.min(24) * 11) >> 5).max(1),
                    4 => (rem >> 2).clamp(1, 8),
                    _ => {
                        let rc2 = ready_count << 1;
                        if rem < rc2 {
                            1
                        } else if rem < rc2 + ready_count {
                            2
                        } else if rem < (ready_count << 2) {
                            3
                        } else {
                            4
                        }
                    }
                };
                let expected = if ready_count == 2 {
                    (rem / 2).clamp(1, 12)
                } else if ready_count <= 4 {
                    (rem / ready_count).clamp(1, 8)
                } else {
                    (rem / ready_count).clamp(1, 4)
                };
                assert_eq!(got, expected, "ready_count={ready_count} rem={rem}");
            }
        }
    }

    #[test]
    fn wave13b_pre_ch_eviction_lexicographic_tiers_and_5b_threshold() {
        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 16;
        cfg.hygiene.max_pre_ch_slots = 4;
        cfg.random_seed = 0x13B0_0003;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        let mut tx = VecTx::new();
        let mut h = BufferingHandler;

        // Slot 0: old (t=1000) with 5 bytes (>= 5 B -> tier 1).
        let (s0, c0, srv0) = handshake_slot(&mut pool, &mut tx, 56_000, 999, 1_000);
        pool.on_rx_frame(
            &build_cli_seg(CLI_IP, 56_000, c0, srv0, TCP_ACK | TCP_PSH, 16_384, b"\x16\x03\x01\x00\x50"),
            1_000,
            &mut tx,
            &mut h,
        );
        // Slot 1: old (t=1005) with 4 bytes (< 5 B Slowloris drip -> tier 0, MUST be evicted first!).
        let (s1, c1, srv1) = handshake_slot(&mut pool, &mut tx, 56_001, 1_004, 1_005);
        pool.on_rx_frame(
            &build_cli_seg(CLI_IP, 56_001, c1, srv1, TCP_ACK | TCP_PSH, 16_384, b"\x16\x03\x01\x00"),
            1_005,
            &mut tx,
            &mut h,
        );
        // Slot 2: young (t=1090, age=10 ms) with 0 bytes (< 5 B -> tier 2).
        let (s2, _, _) = handshake_slot(&mut pool, &mut tx, 56_002, 1_089, 1_090);
        // Slot 3: young (t=1085, age=15 ms) with 5 bytes (>= 5 B -> tier 3).
        let (s3, c3, srv3) = handshake_slot(&mut pool, &mut tx, 56_003, 1_084, 1_085);
        pool.on_rx_frame(
            &build_cli_seg(CLI_IP, 56_003, c3, srv3, TCP_ACK | TCP_PSH, 16_384, b"\x16\x03\x01\x00\x50"),
            1_085,
            &mut tx,
            &mut h,
        );
        assert_eq!(pool.pre_ch_count(), 4);
        tx.frames.clear();

        // At t=1100: new visitor MUST evict s1 (tier 0: old + 4B < 5B) ahead of older s0 (tier 1: old + 5B)!
        let _ = handshake_slot(&mut pool, &mut tx, 56_010, 1_099, 1_100);
        assert_eq!(pool.slot(s1).unwrap().peer_port(), 56_001); // closed slot retains old port or released
        assert_eq!(pool.slot(s1).unwrap().state(), TcpState::Closed);
        assert_eq!(pool.slot(s0).unwrap().state(), TcpState::Established);

        // Next visitor at t=1100 MUST evict s0 (tier 1: old + 5B) ahead of s2 (tier 2: young + 0B)!
        let _ = handshake_slot(&mut pool, &mut tx, 56_011, 1_099, 1_100);
        assert_eq!(pool.slot(s0).unwrap().state(), TcpState::Closed);
        assert_eq!(pool.slot(s2).unwrap().state(), TcpState::Established);

        // Next visitor at t=1100 MUST evict s2 (tier 2: young + 0B) ahead of s3 (tier 3: young + 5B)!
        let _ = handshake_slot(&mut pool, &mut tx, 56_012, 1_099, 1_100);
        assert_eq!(pool.slot(s2).unwrap().state(), TcpState::Closed);
        assert_eq!(pool.slot(s3).unwrap().state(), TcpState::Established);
    }

    #[test]
    fn wave19b_slot_128b_tx_slab_2mod4_alignment_and_zero_copy_reserve_commit() {
        // Rank 5: FastTcpSlot exact power-of-2 128 B stride.
        assert_eq!(size_of::<FastTcpSlot>(), 128);

        let mut cfg = FastTcpConfig::default();
        cfg.num_sockets = 8;
        cfg.rx_buf_size = 2048;
        cfg.tx_buf_size = 7_300;
        cfg.tx_buf_fast_size = 23_360;
        cfg.fast_tx_slots = 2;
        cfg.random_seed = 0x19B0_0001;
        let mut pool = FastTcpPool::new(cfg).unwrap();
        assert_eq!(pool.rx_buf_shift, 11);
        assert_eq!(pool.memory_breakdown().tx_scratch_bytes, 0);
        assert_eq!(pool.memory_breakdown().tx_slab_bytes, 2 * 23_360 + 6 * 7_300);

        // Rank 2: Every slot's TX slice base starts at `addr % 4 == 2`, so peeling 2 bytes into
        // `DirectTcpHeader` makes `rem_p1` 4-byte aligned (`0 mod 4`) on 100% of full-MTU segments!
        for i in 0..8usize {
            let s = &pool.slots[i];
            let base_ptr = pool.tx_slab[s.tx_offset as usize..].as_ptr() as usize;
            assert_eq!(base_ptr & 3, 2, "slot {i} tx_slab base must be 2 mod 4");
            assert_eq!(s.tx_cap as usize % 4, 0);
        }

        // Establish slot 0 and verify `tx_reserve_contiguous` + `tx_commit` + direct-TX alignment!
        struct DirectCaptureTx {
            direct_frames: Vec<(usize, usize, usize)>, // (frame_len, rem_p1_ptr, rem_p1_len)
        }
        impl FrameTx for DirectCaptureTx {
            fn send_frame(&mut self, _frame: &[u8]) -> Result<(), ()> {
                panic!("direct TX should handle all TCP frames including stateless RST");
            }
            fn send_tcp_frame_direct(
                &mut self,
                frame_len: usize,
                _hdr_words: &[u32],
                _tcp_partial_sum: u32,
                p1: &[u8],
                _p2: &[u8],
            ) -> Result<bool, ()> {
                self.direct_frames.push((frame_len, p1.as_ptr() as usize, p1.len()));
                Ok(true)
            }
        }

        let mut tx = VecTx::new();
        let mut h = BufferingHandler;
        let (s0, _c0, _srv0) = handshake_slot(&mut pool, &mut tx, 57_000, 100, 101);
        pool.mark_handshake_done(s0, false, 101);

        // Reserve contiguous tail, write 2 * 1460 B directly, commit, and verify direct TX `rem_p1 % 4 == 0`!
        let dst = pool.tx_reserve_contiguous(s0, 2_920).expect("contiguous space");
        assert_eq!(dst.len(), 23_360);
        assert_eq!(dst.as_ptr() as usize & 3, 2);
        for (i, b) in dst[..2_920].iter_mut().enumerate() {
            *b = (i & 0xff) as u8;
        }
        assert_eq!(pool.tx_commit(s0, 2_920, 102), 2_920);
        assert_eq!(pool.slot(s0).unwrap().tx_queued(), 2_920);
        assert!(pool.has_tx_ready());

        let mut dtx = DirectCaptureTx {
            direct_frames: Vec::new(),
        };
        assert_eq!(pool.poll_tx(102, &mut dtx, &mut h, 4), 2);
        assert_eq!(dtx.direct_frames.len(), 2);
        for &(flen, ptr, plen) in &dtx.direct_frames {
            assert_eq!(flen, 54 + 1_460);
            assert_eq!(plen, 1_458);
            assert_eq!(ptr & 3, 0, "rem_p1 MUST be 4-byte aligned (0 mod 4)");
        }

        // Rank 7: Stateless RST also routes through `send_tcp_frame_direct`!
        let stray = build_cli_seg(CLI_IP, 57_999, 1234, 5678, TCP_ACK, 16_384, &[]);
        assert_eq!(
            pool.on_rx_frame(&stray, 103, &mut dtx, &mut h),
            RxOutcome::StatelessRstSent
        );
        assert_eq!(dtx.direct_frames.len(), 3);
        assert_eq!(dtx.direct_frames[2].0, 54);
    }
}
