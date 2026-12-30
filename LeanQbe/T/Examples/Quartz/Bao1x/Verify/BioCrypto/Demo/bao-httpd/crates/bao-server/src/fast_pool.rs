//! Drop-in `bao-tcp-fast` adapter (`FastHttpsPool`) for [`crate::BaoWebServer`].
//!
//! Enabled behind `--features fast-tcp` (and `--features fast-tcp-sram-hot` on RV32).
//! Mirrors the exact ergonomic method surface and Hacker-News overload hygiene
//! semantics of `bao_sim_host::net_pool::TcpPool` while driving [`bao_tcp_fast::FastTcpPool`]
//! directly over [`bao_traits::NetDevice`] with zero `smoltcp` overhead, zero double copies,
//! and `#![forbid(unsafe_code)]`.

use alloc::boxed::Box;
use alloc::vec;

use bao_tcp_fast::{
    ConfigError, FastTcpConfig, FastTcpCounters, FastTcpHandler, FastTcpPool, FrameTx,
    HygieneConfig as FastHygieneConfig, PoolMemoryBreakdown, RxOutcome,
    SlotPhase as FastSlotPhase, TcpState,
};
use bao_traits::{AllocStats, NetDevice, ServerMetrics};

use crate::config::{HygieneSweepResult, PoolConfig, SlotPhase};

const MASK_CAP: usize = bao_tcp_fast::MAX_SLOTS;

const _: () = assert!(core::mem::size_of::<bao_tcp_fast::FastTcpSlot>() == 128);

/// Deterministic non-zero fallback seed used only by host test helpers when `PoolConfig::random_seed == 0`.
/// Never compiled on bare-metal `target_os = "none"` (`Helium #65 LOW-01` / `RA80-L04`).
#[cfg(not(target_os = "none"))]
const FALLBACK_TEST_SEED: u64 = 0x5445_5354_5345_4544;

#[inline(always)]
const fn mask_get(mask: &[u32; 8], idx: usize) -> bool {
    idx < MASK_CAP && (mask[idx >> 5] & (1u32 << (idx & 31))) != 0
}

#[inline(always)]
fn mask_set(mask: &mut [u32; 8], idx: usize) {
    if idx < MASK_CAP {
        mask[idx >> 5] |= 1u32 << (idx & 31);
    }
}

#[inline(always)]
fn mask_clear(mask: &mut [u32; 8], idx: usize) {
    if idx < MASK_CAP {
        mask[idx >> 5] &= !(1u32 << (idx & 31));
    }
}

#[inline(always)]
const fn mask_count_ones_u32(mask: &[u32; 8]) -> usize {
    (mask[0].count_ones()
        + mask[1].count_ones()
        + mask[2].count_ones()
        + mask[3].count_ones()
        + mask[4].count_ones()
        + mask[5].count_ones()
        + mask[6].count_ones()
        + mask[7].count_ones()) as usize
}

#[inline(always)]
fn update_oldest_age(best: &mut Option<(usize, u64)>, idx: usize, age_ms: u64) {
    if best.is_none_or(|(_, prev_age)| age_ms > prev_age) {
        *best = Some((idx, age_ms));
    }
}

#[inline(always)]
const fn map_phase(phase: FastSlotPhase) -> SlotPhase {
    match phase {
        FastSlotPhase::Free => SlotPhase::Listening,
        FastSlotPhase::SynReceived => SlotPhase::SynReceived,
        FastSlotPhase::Handshaking => SlotPhase::Handshaking,
        FastSlotPhase::Active => SlotPhase::Active,
        FastSlotPhase::KeepAliveIdle => SlotPhase::KeepAliveIdle,
        FastSlotPhase::Closing => SlotPhase::Closing,
    }
}

/// Zero-heap computed snapshot of a `FastTcpPool` slot's hygiene state (never stored in RAM).
#[derive(Debug, Clone, Copy)]
pub struct FastSlotView {
    pub phase: SlotPhase,
    pub conn_gen: u32,
    pub established_at_ms: u64,
    pub closing_entered_ms: u64,
    pub handshake_started: bool,
    pub handshake_done: bool,
    pending_rst: bool,
}

impl FastSlotView {
    #[inline(always)]
    pub const fn is_pending_rst(&self) -> bool {
        self.pending_rst
    }
}

/// Zero-overhead borrowed view of a `FastTcpPool` slot matching the `smoltcp::socket::tcp::Socket`
/// inspection methods used by `BaoWebServer`.
#[derive(Clone, Copy)]
pub struct FastSocketView<'a> {
    pool: &'a FastTcpPool,
    idx: usize,
    pending_rst: bool,
}

impl FastSocketView<'_> {
    #[inline]
    pub fn state(&self) -> TcpState {
        if self.pending_rst {
            return TcpState::Closed;
        }
        self.pool
            .slot(self.idx)
            .map_or(TcpState::Closed, |s| s.state())
    }

    #[inline]
    pub fn can_recv(&self) -> bool {
        !self.pending_rst && self.pool.can_recv(self.idx)
    }

    #[inline]
    pub fn can_send(&self) -> bool {
        !self.pending_rst && self.pool.can_send(self.idx)
    }

    #[inline]
    pub fn recv_queue(&self) -> usize {
        if self.pending_rst {
            0
        } else {
            self.pool.rx_available(self.idx)
        }
    }

    #[inline]
    pub fn recv_capacity(&self) -> usize {
        self.pool.config().rx_buf_size
    }

    #[inline]
    pub fn send_queue(&self) -> usize {
        if self.pending_rst {
            0
        } else {
            self.pool.slot(self.idx).map_or(0, |s| s.tx_queued())
        }
    }

    #[inline]
    pub fn send_capacity(&self) -> usize {
        self.pool.slot_tx_capacity(self.idx)
    }

    #[inline]
    pub fn peek_slice(&self, out: &mut [u8]) -> Result<usize, ()> {
        if self.pending_rst || out.is_empty() {
            return Ok(0);
        }
        let (s1, s2) = self.pool.peek_rx_slot(self.idx);
        let n1 = s1.len().min(out.len());
        if n1 > 0 {
            out[..n1].copy_from_slice(&s1[..n1]);
        }
        let rem = out.len() - n1;
        let n2 = s2.len().min(rem);
        if n2 > 0 {
            out[n1..n1 + n2].copy_from_slice(&s2[..n2]);
        }
        Ok(n1 + n2)
    }
}

/// Zero-copy [`FrameTx`] adapter directly feeding [`NetDevice::send_frame`].
struct NetFrameTx<'a, N: NetDevice> {
    net: &'a mut N,
    tx_full: bool,
}

impl<N: NetDevice> FrameTx for NetFrameTx<'_, N> {
    #[inline]
    fn send_frame(&mut self, frame: &[u8]) -> Result<(), ()> {
        match self.net.send_frame(frame) {
            Ok(()) => Ok(()),
            Err(_) => {
                // `Audit #84 MED-03`: latch sticky `tx_full` across the entire `on_rx_frame` call.
                self.tx_full = true;
                Err(())
            }
        }
    }

    #[inline]
    fn send_tcp_frame_direct(
        &mut self,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<bool, ()> {
        match self
            .net
            .send_tcp_frame_direct(frame_len, hdr_words, tcp_partial_sum, p1, p2)
        {
            Ok(sent) => Ok(sent),
            Err(_) => {
                // `Audit #84 MED-03`: latch sticky `tx_full` across the entire `on_rx_frame` call.
                self.tx_full = true;
                Err(())
            }
        }
    }
}

/// Zero-overhead per-slot phase-entry timestamp and `pending_rst`/`closing`/`syn_rcvd` bitmask tracker.
struct SlotPhaseTracker {
    /// Low-32-bit monotonic ms timestamp when each slot entered its current phase
    /// (`SynReceived`, `Handshaking`, or `Closing`): 4 B/slot vs 40 B `FastSlotMeta` (-4,608 B on 128 slots).
    phase_entered_ms: Box<[u32]>,
    pending_rst_mask: [u32; 8],
    closing_mask: [u32; 8],
    syn_rcvd_mask: [u32; 8],
    pending_rst_count: u16,
}

impl SlotPhaseTracker {
    fn new(num_sockets: usize) -> Self {
        Self {
            phase_entered_ms: vec![0u32; num_sockets].into_boxed_slice(),
            pending_rst_mask: [0u32; 8],
            closing_mask: [0u32; 8],
            syn_rcvd_mask: [0u32; 8],
            pending_rst_count: 0,
        }
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.phase_entered_ms.len()
    }

    #[inline(always)]
    fn phase_age_ms(&self, idx: usize, now_ms: u64) -> u64 {
        (now_ms as u32).wrapping_sub(self.phase_entered_ms[idx]) as u64
    }

    #[inline(always)]
    fn clear_slot(&mut self, idx: usize, phase_ts: u32) {
        if let Some(ts) = self.phase_entered_ms.get_mut(idx) {
            if mask_get(&self.pending_rst_mask, idx) {
                mask_clear(&mut self.pending_rst_mask, idx);
                self.pending_rst_count = self.pending_rst_count.saturating_sub(1);
            }
            mask_clear(&mut self.closing_mask, idx);
            mask_clear(&mut self.syn_rcvd_mask, idx);
            *ts = phase_ts;
        }
    }

    #[inline(always)]
    fn mark_closing(&mut self, idx: usize, now_ms: u64) {
        if let Some(ts) = self.phase_entered_ms.get_mut(idx) {
            if !mask_get(&self.closing_mask, idx) {
                mask_set(&mut self.closing_mask, idx);
                *ts = now_ms as u32;
            }
            mask_clear(&mut self.syn_rcvd_mask, idx);
        }
    }

    #[inline(always)]
    fn mark_pending_rst(&mut self, idx: usize, now_ms: u64) -> bool {
        if idx >= self.phase_entered_ms.len() {
            return false;
        }
        if !mask_get(&self.pending_rst_mask, idx) {
            self.mark_closing(idx, now_ms);
            mask_set(&mut self.pending_rst_mask, idx);
            self.pending_rst_count = self.pending_rst_count.saturating_add(1);
        }
        true
    }

    #[inline(always)]
    fn mark_syn_rcvd(&mut self, idx: usize, now_ms: u64) -> bool {
        if idx < self.phase_entered_ms.len() && !mask_get(&self.syn_rcvd_mask, idx) {
            mask_set(&mut self.syn_rcvd_mask, idx);
            mask_clear(&mut self.closing_mask, idx);
            self.phase_entered_ms[idx] = now_ms as u32;
            return true;
        }
        false
    }

    #[inline(always)]
    fn debug_assert_invariants(&self) {
        #[cfg(debug_assertions)]
        debug_assert_eq!(
            self.pending_rst_count as usize,
            mask_count_ones_u32(&self.pending_rst_mask)
        );
    }
}

/// Internal [`FastTcpHandler`] synchronizing per-slot phase-entry timestamps and `pending_rst`
/// accounting in O(1) on every 3WHS accept, peer FIN, and slot release.
struct PoolEventHandler<'a> {
    tracker: &'a mut SlotPhaseTracker,
    state_changed: bool,
}

impl FastTcpHandler for PoolEventHandler<'_> {
    #[inline]
    fn on_accept(&mut self, slot_idx: usize, now_ms: u64) {
        self.state_changed = true;
        self.tracker.clear_slot(slot_idx, now_ms as u32);
    }

    #[inline]
    fn on_rx_data(&mut self, _slot_idx: usize, _payload: &[u8], _now_ms: u64) -> usize {
        // Buffer into per-slot RX ring for BaoWebServer's TLS deframer / decryptor.
        0
    }

    #[inline]
    fn on_peer_fin(&mut self, slot_idx: usize, now_ms: u64) {
        self.state_changed = true;
        self.tracker.mark_closing(slot_idx, now_ms);
    }

    #[inline]
    fn on_closed(&mut self, slot_idx: usize, _now_ms: u64) {
        self.state_changed = true;
        self.tracker.clear_slot(slot_idx, 0);
    }
}

/// Drop-in HTTPS TCP pool backed by [`bao_tcp_fast::FastTcpPool`].
pub struct FastHttpsPool {
    inner: FastTcpPool,
    tracker: SlotPhaseTracker,
    boot_ms: u64,
    last_now_ms: u64,
    egress_pending: bool,
    // ServerMetrics counters (1:1 parity with `bao_sim_host::net_pool::TcpPool`).
    handshakes_full: u64,
    handshakes_resumed: u64,
    handshakes_shed: u64,
    handshakes_timed_out: u64,
    conns_evicted_lru: u64,
    requests_total: u64,
    bytes_tx_total: u64,
}

impl FastHttpsPool {
    /// Fallibly construct a pre-allocated [`FastHttpsPool`] directly from `bao-server`'s
    /// [`PoolConfig`]. Fails closed with [`ConfigError::ZeroRandomSeed`] when `config.random_seed == 0`
    /// (`Helium #65 LOW-01`).
    pub fn try_new(config: PoolConfig, now_ms: u64) -> Result<Self, ConfigError> {
        let hyg = config.hygiene;
        // Track 12B P0: Give large HTTPS pools (e.g., 128 slots) generous pre-CH headroom
        // (`cap / 2 = 64`, reserving the other half for established/keep-alive connections)
        // and `3/8` SYN_RCVD headroom (`48` on 128 slots) so `c=32` bursts never trip caps.
        let max_pre_ch_slots = if hyg.max_pre_ch_slots == 0 && config.num_sockets >= 16 {
            config.num_sockets / 2
        } else if config.num_sockets >= 64 && hyg.max_pre_ch_slots == config.num_sockets / 4 {
            config.num_sockets / 2
        } else {
            hyg.max_pre_ch_slots
        };
        let max_syn_received = if hyg.max_syn_received == 0 && config.num_sockets >= 64 {
            (config.num_sockets * 3) / 8
        } else {
            hyg.max_syn_received
        };
        let fast_hygiene = FastHygieneConfig {
            handshake_timeout_ms: hyg.handshake_timeout_ms,
            pre_clienthello_timeout_ms: hyg.pre_clienthello_timeout_ms,
            pre_clienthello_timeout_high_ms: hyg.pre_clienthello_timeout_high_ms,
            max_pre_ch_slots,
            syn_rcvd_timeout_ms: hyg.syn_rcvd_timeout_ms,
            syn_rcvd_timeout_high_ms: hyg.syn_rcvd_timeout_high_ms,
            max_syn_received,
            keepalive_idle_low_ms: hyg.keepalive_idle_low_ms,
            keepalive_idle_high_ms: hyg.keepalive_idle_high_ms,
            tighten_start_pct: hyg.tighten_start_pct,
            tighten_full_pct: hyg.tighten_full_pct,
            lru_evict_pct: hyg.lru_evict_pct,
            closing_timeout_ms: hyg.closing_timeout_ms,
            closing_timeout_high_ms: hyg.closing_timeout_high_ms,
            active_stall_timeout_ms: hyg.active_stall_timeout_ms,
            max_active_request_ms: hyg.max_active_request_ms,
        };
        let fast_cfg = FastTcpConfig {
            num_sockets: config.num_sockets,
            rx_buf_size: config.rx_buf_size,
            tx_buf_size: config.tx_buf_size,
            tx_buf_fast_size: config.tx_buf_fast_bytes,
            fast_tx_slots: config.fast_tx_slots,
            listen_port: config.listen_port,
            local_ip: config.local_ip,
            prefix_len: config.prefix_len,
            mac_addr: config.mac_addr,
            random_seed: config.random_seed,
            // 500 ms initial RTO avoids spurious RTOs on 100–400 ms real-world WAN RTTs.
            initial_rto_ms: 500,
            hygiene: fast_hygiene,
            ..FastTcpConfig::default()
        };
        let inner = FastTcpPool::new(fast_cfg)?;
        let tracker = SlotPhaseTracker::new(inner.num_sockets());
        Ok(Self {
            inner,
            tracker,
            boot_ms: now_ms,
            last_now_ms: now_ms,
            egress_pending: false,
            handshakes_full: 0,
            handshakes_resumed: 0,
            handshakes_shed: 0,
            handshakes_timed_out: 0,
            conns_evicted_lru: 0,
            requests_total: 0,
            bytes_tx_total: 0,
        })
    }

    /// Host-test convenience constructor substituting a deterministic non-zero seed when
    /// `config.random_seed == 0`. Never compiled on bare-metal `target_os = "none"`
    /// (`Helium #65 LOW-01` / `RA80-L04`).
    #[cfg(not(target_os = "none"))]
    #[doc(hidden)]
    pub fn new_for_test(mut config: PoolConfig, now_ms: u64) -> Self {
        if config.random_seed == 0 {
            config.random_seed = FALLBACK_TEST_SEED;
        }
        match Self::try_new(config, now_ms) {
            Ok(pool) => pool,
            Err(_) => unreachable!("non-zero test seed is always valid"),
        }
    }

    /// Construct a pre-allocated [`FastHttpsPool`] directly from `bao-server`'s [`PoolConfig`].
    ///
    /// Fails closed (panics) in non-test builds and on bare-metal `target_os = "none"` if
    /// `config.random_seed == 0` (`Helium #65 LOW-01` / `RA80-L04`).
    pub fn new(config: PoolConfig, now_ms: u64) -> Self {
        #[cfg(all(test, not(target_os = "none")))]
        {
            Self::new_for_test(config, now_ms)
        }
        #[cfg(not(all(test, not(target_os = "none"))))]
        {
            Self::try_new(config, now_ms)
                .expect("FastHttpsPool::new requires non-zero TRNG random_seed")
        }
    }

    #[inline]
    pub fn inner(&self) -> &FastTcpPool {
        &self.inner
    }

    #[inline]
    pub fn memory_breakdown(&self) -> PoolMemoryBreakdown {
        self.inner.memory_breakdown()
    }

    #[inline]
    pub fn counters(&self) -> FastTcpCounters {
        self.inner.counters()
    }

    #[inline]
    pub fn num_sockets(&self) -> usize {
        self.inner.num_sockets()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.inner.num_sockets()
    }

    #[inline(always)]
    fn slot_phase_age_ms(&self, idx: usize, now_ms: u64) -> u64 {
        self.tracker.phase_age_ms(idx, now_ms)
    }

    #[inline(always)]
    fn slot_phase_entered_ms(&self, idx: usize) -> u64 {
        let age = self.slot_phase_age_ms(idx, self.last_now_ms);
        self.last_now_ms.saturating_sub(age)
    }

    #[inline(always)]
    fn is_slot_unavailable(&self, idx: usize) -> bool {
        self.inner.slot(idx).is_none_or(|s| s.is_rst_pending())
    }

    #[inline]
    pub fn slot(&self, idx: usize) -> Option<FastSlotView> {
        let s = self.inner.slot(idx)?;
        let pending_rst = s.is_rst_pending();
        let phase = if pending_rst {
            SlotPhase::Closing
        } else {
            map_phase(s.phase())
        };
        let ts = self.slot_phase_entered_ms(idx);
        Some(FastSlotView {
            phase,
            conn_gen: s.generation(),
            established_at_ms: if phase == SlotPhase::Handshaking { ts } else { 0 },
            closing_entered_ms: if phase == SlotPhase::Closing { ts } else { 0 },
            handshake_started: !pending_rst && s.handshake_started(),
            handshake_done: !pending_rst && s.handshake_done(),
            pending_rst,
        })
    }

    #[inline]
    pub fn socket(&self, idx: usize) -> Option<FastSocketView<'_>> {
        let s = self.inner.slot(idx)?;
        Some(FastSocketView {
            pool: &self.inner,
            idx,
            pending_rst: s.is_rst_pending(),
        })
    }

    #[inline]
    pub fn socket_mut(&mut self, idx: usize) -> Option<FastSocketView<'_>> {
        self.socket(idx)
    }

    #[inline]
    pub fn is_listening(&self, idx: usize) -> bool {
        self.inner
            .slot(idx)
            .is_some_and(|s| s.phase() == FastSlotPhase::Free && !s.is_rst_pending())
    }

    #[inline]
    pub fn is_handshaking(&self, idx: usize) -> bool {
        self.inner
            .slot(idx)
            .is_some_and(|s| s.phase() == FastSlotPhase::Handshaking && !s.is_rst_pending())
    }

    #[inline]
    pub fn is_close_wait(&self, idx: usize) -> bool {
        self.inner
            .slot(idx)
            .is_some_and(|s| !s.is_rst_pending() && s.state() == TcpState::CloseWait)
    }

    #[inline]
    pub fn is_active(&self, idx: usize) -> bool {
        self.inner
            .slot(idx)
            .is_some_and(|s| s.phase() != FastSlotPhase::Free && !s.is_rst_pending())
    }

    #[inline]
    pub fn may_send(&self, idx: usize) -> bool {
        self.inner.slot(idx).is_some_and(|s| {
            !s.is_rst_pending() && matches!(s.state(), TcpState::Established | TcpState::CloseWait)
        })
    }

    #[inline]
    pub fn may_recv(&self, idx: usize) -> bool {
        self.inner.slot(idx).is_some_and(|s| {
            !s.is_rst_pending()
                && (matches!(
                    s.state(),
                    TcpState::Established | TcpState::FinWait1 | TcpState::FinWait2
                ) || s.rx_buffered() > 0)
        })
    }

    #[inline]
    pub fn rx_available(&self, idx: usize) -> usize {
        if self.is_slot_unavailable(idx) {
            0
        } else {
            self.inner.rx_available(idx)
        }
    }

    #[inline]
    pub fn rx_peek_slice(&self, idx: usize) -> &[u8] {
        if self.is_slot_unavailable(idx) {
            &[]
        } else {
            self.inner.rx_peek_slice(idx)
        }
    }

    /// Zero-copy peek at both contiguous RX ring segments `(s1, s2)` for `idx` (`Neon #33 #4`).
    #[inline]
    pub fn peek_rx_slot(&self, idx: usize) -> (&[u8], &[u8]) {
        if self.is_slot_unavailable(idx) {
            (&[], &[])
        } else {
            self.inner.peek_rx_slot(idx)
        }
    }

    #[inline]
    pub fn rx_read_into(&mut self, idx: usize, dst: &mut [u8]) -> usize {
        if self.is_slot_unavailable(idx) {
            return 0;
        }
        self.inner.rx_read_into(idx, dst)
    }

    #[inline]
    pub fn tx_free_space(&self, idx: usize) -> usize {
        if self.is_slot_unavailable(idx) {
            0
        } else {
            self.inner.tx_free_space(idx)
        }
    }

    #[inline]
    pub fn egress_pending(&self) -> bool {
        self.egress_pending || self.tracker.pending_rst_count > 0 || self.inner.has_tx_ready()
    }

    #[inline]
    pub fn mark_egress_pending(&mut self) {
        self.egress_pending = true;
    }

    #[inline]
    pub fn effective_max_syn_received(&self) -> usize {
        self.inner
            .config()
            .hygiene
            .effective_max_syn_received(self.inner.num_sockets())
    }

    #[inline]
    pub fn set_syn_gate_active(&mut self, active: bool) {
        self.inner.set_syn_gate_active(active);
    }

    #[inline]
    pub fn active_slots_mask(&self) -> [u64; 4] {
        self.inner.active_slots_mask()
    }

    /// Native 32-bit active slot bitmask (`[u32; 8]`, zero `__ashldi3` on RV32IMAC).
    #[inline(always)]
    pub const fn active_slots_mask_u32(&self) -> [u32; 8] {
        self.inner.active_slots_mask_u32()
    }

    #[inline]
    pub fn for_each_occupied_slot(&self, f: impl FnMut(usize)) {
        self.inner.for_each_active_slot(f);
    }

    /// Count currently active (non-listening, non-`pending_rst`) connections in O(1).
    #[inline]
    pub fn active_conns(&self) -> u16 {
        self.inner
            .active_conns()
            .saturating_sub(self.tracker.pending_rst_count)
    }

    #[inline]
    pub fn active_conns_count(&self) -> u16 {
        self.active_conns()
    }

    #[inline]
    pub fn syn_rcvd_count(&self) -> usize {
        self.inner.syn_rcvd_count()
    }

    #[inline]
    pub fn idle_keepalive_conns(&self) -> u16 {
        self.inner.idle_keepalive_conns()
    }

    #[inline]
    pub fn utilization_pct(&self) -> u8 {
        let cap = self.inner.num_sockets();
        if cap == 0 {
            return 0;
        }
        let active = self.active_conns() as usize;
        // `Neon #33 #6`: power-of-2 fast path eliminates hardware `divu` on 128-slot pools.
        let pct = if cap.is_power_of_two() {
            (active * 100) >> cap.trailing_zeros()
        } else {
            (active * 100) / cap
        };
        pct.min(100) as u8
    }

    /// Snapshot live [`ServerMetrics`] (1:1 parity with `TcpPool::metrics`).
    pub fn metrics(
        &self,
        now_ms: u64,
        bio_queue_depth: u16,
        heap: Option<AllocStats>,
    ) -> ServerMetrics {
        let h = heap.unwrap_or_default();
        ServerMetrics {
            uptime_ms: now_ms.saturating_sub(self.boot_ms),
            active_conns: self.active_conns(),
            max_conns: self.inner.num_sockets() as u16,
            inflight_handshakes: self
                .inner
                .inflight_handshakes()
                .saturating_add(self.inner.syn_rcvd_count() as u16),
            bio_queue_depth,
            handshakes_full: self.handshakes_full,
            handshakes_resumed: self.handshakes_resumed,
            handshakes_shed: self
                .handshakes_shed
                .saturating_add(self.inner.counters().pre_ch_dropped_overload),
            handshakes_timed_out: self.handshakes_timed_out,
            conns_evicted_lru: self.conns_evicted_lru,
            requests_total: self.requests_total,
            bytes_tx_total: self.bytes_tx_total,
            heap_used_bytes: h.live_bytes as u32,
            heap_peak_bytes: h.peak_bytes as u32,
            heap_limit_bytes: h.limit_bytes as u32,
            cert_expires_unix: 0,
        }
    }

    /// Synchronize phase-entry tracking after [`FastTcpPool::on_rx_frame`] touches `idx`.
    /// Returns `true` if `idx` entered a new TCP connection state requiring reconciliation.
    #[inline]
    fn sync_slot_after_rx(&mut self, idx: usize, now_ms: u64) -> bool {
        let Some(slot) = self.inner.slot(idx) else {
            return false;
        };
        // Helium #65 HIGH-02: Never mutate a doomed `pending_rst` slot (and never clear
        // `pending_rst` without updating `pending_rst_mask`/`pending_rst_count`).
        if slot.is_rst_pending() {
            return false;
        }
        let state = slot.state();
        let rx_avail = slot.rx_buffered();
        let fast_phase = slot.phase();

        match state {
            TcpState::Closed => false,
            TcpState::SynRcvd => self.tracker.mark_syn_rcvd(idx, now_ms),
            TcpState::Established => {
                if fast_phase == FastSlotPhase::KeepAliveIdle && rx_avail > 0 {
                    self.inner.mark_active(idx, now_ms);
                }
                false
            }
            TcpState::CloseWait
            | TcpState::FinWait1
            | TcpState::FinWait2
            | TcpState::Closing
            | TcpState::LastAck => {
                // Helium #65 MED-02: Preserve buffered `rx_tls`/`rx_http`/`raw_tx`/`tx_stream` in
                // `BaoWebServer`; do NOT eagerly call `close_slot_at` here.
                self.tracker.mark_closing(idx, now_ms);
                false
            }
        }
    }

    /// Run an operation against `self.inner` with a borrowed [`PoolEventHandler`] (`Elegance #11`),
    /// returning `(result, handler.state_changed)`.
    #[inline(always)]
    fn with_event_handler<R>(
        &mut self,
        f: impl FnOnce(&mut FastTcpPool, &mut PoolEventHandler<'_>) -> R,
    ) -> (R, bool) {
        let mut handler = PoolEventHandler {
            tracker: &mut self.tracker,
            state_changed: false,
        };
        let res = f(&mut self.inner, &mut handler);
        (res, handler.state_changed)
    }

    /// Record a deferred `FLAG_RST_PENDING` slot in `pending_rst_mask`/`pending_rst_count`
    /// immediately so `active_conns()` and eviction scans stay exact.
    /// Verifies the inner slot actually holds `FLAG_RST_PENDING` (`RA80-L05`).
    #[inline]
    fn mark_pending_rst_tracked(&mut self, idx: usize, now_ms: u64) {
        if self.inner.slot(idx).is_some_and(|s| s.is_rst_pending())
            && self.tracker.mark_pending_rst(idx, now_ms)
        {
            self.egress_pending = true;
        }
    }

    /// Process a single raw L2 Ethernet frame directly over `net` (used by dual-port demux).
    /// Returns `(outcome, state_changed)`.
    pub fn on_rx_frame_direct<N: NetDevice>(
        &mut self,
        net: &mut N,
        frame: &[u8],
        now_ms: u64,
    ) -> (RxOutcome, bool) {
        self.last_now_ms = now_ms;
        let mut tx = NetFrameTx {
            net,
            tx_full: false,
        };
        let (outcome, mut state_changed) =
            self.with_event_handler(|inner, h| inner.on_rx_frame(frame, now_ms, &mut tx, h));
        let tx_full = tx.tx_full;
        if let RxOutcome::TcpSlot(idx) = outcome {
            if self.sync_slot_after_rx(idx, now_ms) {
                state_changed = true;
            }
            if tx_full {
                // `Neon #32 MED-01`: Only run full `sync_meta_after_hygiene` on `RxOutcome::TcpSlot(_)`
                // (never on ARP/ICMP/StatelessRst `TxFull`) so floods cannot force O(active) scans.
                self.sync_meta_after_hygiene(now_ms, true);
            } else if self.inner.has_tx_ready() {
                self.egress_pending = true;
            }
        } else if self.inner.has_tx_ready() {
            self.egress_pending = true;
        }
        (outcome, state_changed)
    }

    /// Drain up to `max_frames` incoming L2 frames straight from `net` into [`FastTcpPool`],
    /// accounting SYN-gate overload drops against a separate `max_syn_drops` budget so SYN
    /// floods can never starve established traffic.
    ///
    /// Returns `(any_rx_processed, state_changed)`.
    pub fn poll_ingress_direct<N: NetDevice>(
        &mut self,
        net: &mut N,
        rx_buf: &mut [u8],
        now_ms: u64,
        max_frames: usize,
        max_syn_drops: usize,
        frames_rx_out: &mut u32,
    ) -> (bool, bool) {
        self.last_now_ms = now_ms;
        let mut rx_remaining = max_frames;
        let mut syn_drops_remaining = max_syn_drops;
        let mut any_rx = false;
        let mut state_changed = false;

        while rx_remaining > 0 {
            let Some(frame_len) = net.recv_frame(rx_buf) else {
                break;
            };
            // Helium #65 MED-01: Skip empty/oversized frames without aborting the entire RX burst.
            if frame_len == 0 || frame_len > rx_buf.len() {
                rx_remaining -= 1;
                continue;
            }
            *frames_rx_out = frames_rx_out.saturating_add(1);
            // Helium #65 MED-01: Pre-checksum L2 SYN gate matching `DirectNetDevice` &
            // `poll_dual_port_ingress`, so bad-checksum SYN floods cannot starve established peers.
            if self.inner.syn_gate_active()
                && crate::demux::is_pure_tcp_syn(
                    &rx_buf[..frame_len],
                    self.inner.config().listen_port,
                )
            {
                if syn_drops_remaining > 0 {
                    syn_drops_remaining -= 1;
                    continue;
                }
                break;
            }
            let (outcome, sc) = self.on_rx_frame_direct(net, &rx_buf[..frame_len], now_ms);
            if sc {
                state_changed = true;
            }
            if matches!(outcome, RxOutcome::SynDroppedOverload) {
                if syn_drops_remaining > 0 {
                    syn_drops_remaining -= 1;
                    continue;
                }
                break;
            }
            rx_remaining -= 1;
            any_rx = true;
        }

        (any_rx, state_changed)
    }

    /// Flush up to `max_frames` ready TCP segments (data, piggybacked ACKs, bare ACKs, FINs, RSTs)
    /// straight into `net` (packing into USB-NCM TX NTBs with zero intermediate copies).
    pub fn poll_egress_direct<N: NetDevice>(
        &mut self,
        net: &mut N,
        now_ms: u64,
        max_frames: usize,
    ) -> bool {
        self.last_now_ms = now_ms;
        if max_frames == 0 {
            return false;
        }
        let mut tx = NetFrameTx {
            net,
            tx_full: false,
        };
        let (sent, state_changed) =
            self.with_event_handler(|inner, h| inner.poll_tx(now_ms, &mut tx, h, max_frames));
        let tx_full = tx.tx_full;
        self.egress_pending = tx_full || self.inner.has_tx_ready();
        sent > 0 || state_changed
    }

    /// Sync any newly `FLAG_RST_PENDING` or `Closing` slots from `self.inner` into
    /// `tracker` (`HIGH-02`/`MED-04`).
    fn sync_meta_after_hygiene(&mut self, now_ms: u64, force_egress: bool) {
        let tracker = &mut self.tracker;
        let mut need_egress = force_egress;
        self.inner.for_each_active_slot(|idx| {
            if let Some(s) = self.inner.slot(idx) {
                if s.is_rst_pending() {
                    tracker.mark_pending_rst(idx, now_ms);
                    need_egress = true;
                } else if s.phase() == FastSlotPhase::Closing {
                    tracker.mark_closing(idx, now_ms);
                }
            }
        });
        if need_egress {
            self.egress_pending = true;
        }
    }

    /// Shared post-hygiene / post-LRU-eviction tail: sync deferred metadata, run non-idle
    /// overload eviction if still above `lru_evict_pct`, update `egress_pending`, and verify invariants.
    fn finish_hygiene_sweep<T: FrameTx>(
        &mut self,
        tx: &mut T,
        now_ms: u64,
        force_egress: bool,
        out: &mut HygieneSweepResult,
    ) {
        self.sync_meta_after_hygiene(now_ms, force_egress);

        // Parity with `TcpPool::evict_lru_over_threshold`: if utilization is STILL above
        // `lru_evict_pct` after all `KeepAliveIdle` slots were evicted, shed oldest stalled
        // pre-CH (>= 250 ms) -> `SynReceived` -> `Closing` -> emergency >= 95% young pre-CH.
        let cap = self.inner.num_sockets();
        let lru_threshold = self.inner.config().hygiene.lru_evict_pct as usize;
        if cap > 0 && (self.active_conns() as usize) * 100 > cap * lru_threshold {
            self.evict_non_idle_over_threshold(now_ms, cap, lru_threshold, tx, out);
        }

        if self.inner.has_tx_ready() {
            self.egress_pending = true;
        }
        self.tracker.debug_assert_invariants();
    }

    /// Unified hygiene sweep implementation shared by `poll_hygiene_direct` and host test shims
    /// (`Helium #65 LOW-04`).
    fn poll_hygiene_with_tx<T: FrameTx>(&mut self, tx: &mut T, now_ms: u64) -> HygieneSweepResult {
        self.last_now_ms = now_ms;
        let (r, _) = self.with_event_handler(|inner, h| inner.poll_hygiene(now_ms, tx, h));
        let closed_total = mask_count_ones_u32(&r.closed_mask);
        let reaped_total = r.total_reaped();
        let mut out = HygieneSweepResult {
            reaped_syn_rcvd: r.reaped_syn_rcvd as u32,
            reaped_handshake_timeout: r.reaped_handshakes as u32,
            reaped_keepalive_idle: r.reaped_idle as u32,
            reaped_closing_stuck: (r.reaped_closing + r.rto_aborts) as u32,
            reaped_active_stalled: r.reaped_stalled as u32,
            evicted_lru: r.lru_evictions as u32,
            recycled_closed: closed_total.saturating_sub(reaped_total) as u32,
        };
        self.handshakes_timed_out = self
            .handshakes_timed_out
            .saturating_add((r.reaped_syn_rcvd + r.reaped_handshakes) as u64);
        self.conns_evicted_lru = self
            .conns_evicted_lru
            .saturating_add(r.lru_evictions as u64);

        self.finish_hygiene_sweep(tx, now_ms, r.reaped_idle > 0, &mut out);
        out
    }

    /// Run 1-ms-gated HN survival hygiene, RTO retransmissions, zero-window persist probes,
    /// and >85% LRU overload eviction directly over `net`.
    #[cold]
    #[inline(never)]
    pub fn poll_hygiene_direct<N: NetDevice>(
        &mut self,
        net: &mut N,
        now_ms: u64,
    ) -> HygieneSweepResult {
        let mut tx = NetFrameTx {
            net,
            tx_full: false,
        };
        let out = self.poll_hygiene_with_tx(&mut tx, now_ms);
        if tx.tx_full {
            self.egress_pending = true;
        }
        out
    }

    /// Immediate lightweight same-ms LRU eviction sweep when utilization spikes above
    /// `lru_evict_pct` between 1-ms hygiene ticks (`Helium #65 MED-04`).
    #[cold]
    #[inline(never)]
    pub fn evict_lru_over_threshold_direct<N: NetDevice>(
        &mut self,
        net: &mut N,
        now_ms: u64,
    ) -> HygieneSweepResult {
        self.last_now_ms = now_ms;
        let mut tx = NetFrameTx {
            net,
            tx_full: false,
        };
        let (r, _) =
            self.with_event_handler(|inner, h| inner.evict_lru_keepalive(now_ms, &mut tx, h));
        let mut out = HygieneSweepResult {
            evicted_lru: r.lru_evictions as u32,
            ..HygieneSweepResult::default()
        };
        self.conns_evicted_lru = self
            .conns_evicted_lru
            .saturating_add(r.lru_evictions as u64);

        self.finish_hygiene_sweep(&mut tx, now_ms, false, &mut out);
        if tx.tx_full {
            self.egress_pending = true;
        }
        out
    }

    #[inline]
    fn abort_rst_or_track<T: FrameTx>(&mut self, victim: usize, now_ms: u64, tx: &mut T) {
        let (released, _) =
            self.with_event_handler(|inner, h| inner.abort_for_rst_or_defer(victim, now_ms, tx, h));
        if !released {
            self.mark_pending_rst_tracked(victim, now_ms);
        }
    }

    #[cold]
    #[inline(never)]
    fn evict_non_idle_over_threshold<T: FrameTx>(
        &mut self,
        now_ms: u64,
        cap: usize,
        lru_threshold: usize,
        tx: &mut T,
        out: &mut HygieneSweepResult,
    ) {
        while (self.active_conns() as usize) * 100 > cap * lru_threshold {
            let mut oldest_pre_ch: Option<(usize, u64)> = None;
            let mut oldest_young_pre_ch: Option<(usize, u64)> = None;
            let mut oldest_syn: Option<(usize, u64)> = None;
            let mut oldest_closing: Option<(usize, u64)> = None;

            self.inner.for_each_active_slot(|idx| {
                let Some(s) = self.inner.slot(idx) else {
                    return;
                };
                if s.is_rst_pending() {
                    return;
                }
                let age_ms = self.slot_phase_age_ms(idx, now_ms);
                match s.phase() {
                    FastSlotPhase::Handshaking
                        if !s.handshake_done() && !s.handshake_started() =>
                    {
                        if age_ms >= 250 {
                            update_oldest_age(&mut oldest_pre_ch, idx, age_ms);
                        } else {
                            update_oldest_age(&mut oldest_young_pre_ch, idx, age_ms);
                        }
                    }
                    FastSlotPhase::SynReceived => {
                        update_oldest_age(&mut oldest_syn, idx, age_ms);
                    }
                    FastSlotPhase::Closing => {
                        update_oldest_age(&mut oldest_closing, idx, age_ms);
                    }
                    _ => {}
                }
            });

            let cur_active = self.active_conns() as usize;
            if let Some((victim, _)) = oldest_pre_ch {
                self.abort_rst_or_track(victim, now_ms, tx);
                self.handshakes_timed_out = self.handshakes_timed_out.saturating_add(1);
                out.reaped_handshake_timeout += 1;
            } else if let Some((victim, _)) = oldest_syn {
                let _ = self.with_event_handler(|inner, h| inner.abort_slot(victim, now_ms, h));
                self.handshakes_timed_out = self.handshakes_timed_out.saturating_add(1);
                out.reaped_syn_rcvd += 1;
            } else if let Some((victim, _)) = oldest_closing {
                self.abort_rst_or_track(victim, now_ms, tx);
                out.reaped_closing_stuck += 1;
            } else if cur_active * 100 >= cap * 95 {
                if let Some((victim, _)) = oldest_young_pre_ch {
                    self.abort_rst_or_track(victim, now_ms, tx);
                    self.handshakes_timed_out = self.handshakes_timed_out.saturating_add(1);
                    out.reaped_handshake_timeout += 1;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        self.sync_meta_after_hygiene(now_ms, false);
    }

    /// Read up to `out.len()` buffered RX bytes from `idx`, transitioning
    /// `KeepAliveIdle -> Active` on data consumption (matching `TcpPool::recv_slot`).
    pub fn recv_slot(&mut self, idx: usize, out: &mut [u8], now_ms: u64) -> usize {
        self.last_now_ms = now_ms;
        if self.is_slot_unavailable(idx) {
            return 0;
        }
        let n = self.inner.recv_slot(idx, out, now_ms);
        if n > 0 {
            if self
                .inner
                .slot(idx)
                .is_some_and(|s| s.phase() == FastSlotPhase::KeepAliveIdle)
            {
                self.inner.mark_active(idx, now_ms);
            }
            if self.inner.has_tx_ready() {
                self.egress_pending = true;
            }
        }
        n
    }

    /// Zero-copy consume `n` already-peeked RX bytes from `idx` (`Helium #65 LOW-05`),
    /// avoiding a redundant `memcpy` through `io_scratch` after `decrypt_record`.
    #[inline]
    pub fn consume_rx_slot(&mut self, idx: usize, n: usize, now_ms: u64) {
        self.last_now_ms = now_ms;
        if n == 0 || self.is_slot_unavailable(idx) || self.inner.rx_available(idx) == 0 {
            return;
        }
        self.inner.consume_rx_slot(idx, n, now_ms);
        if self
            .inner
            .slot(idx)
            .is_some_and(|s| s.phase() == FastSlotPhase::KeepAliveIdle)
        {
            self.inner.mark_active(idx, now_ms);
        }
        if self.inner.has_tx_ready() {
            self.egress_pending = true;
        }
    }

    /// Borrow the contiguous writable tail slice of `idx`'s TX ring buffer when at least
    /// `min_len` contiguous bytes are available before ring wrap (`Neon #39 #2`).
    #[inline]
    pub fn tx_reserve_contiguous(&mut self, idx: usize, min_len: usize) -> Option<&mut [u8]> {
        if self.is_slot_unavailable(idx) {
            return None;
        }
        self.inner.tx_reserve_contiguous(idx, min_len)
    }

    /// Commit `written` bytes written into the slice returned by [`Self::tx_reserve_contiguous`],
    /// updating `bytes_tx_total` and `egress_pending` identically to [`Self::send_slot`] (`Neon #39 #2`).
    #[inline]
    pub fn tx_commit(&mut self, idx: usize, written: usize, now_ms: u64) -> usize {
        self.last_now_ms = now_ms;
        if written == 0 || self.is_slot_unavailable(idx) {
            return 0;
        }
        let n = self.inner.tx_commit(idx, written, now_ms);
        if n > 0 {
            self.bytes_tx_total = self.bytes_tx_total.saturating_add(n as u64);
            self.egress_pending = true;
        }
        n
    }

    /// Enqueue `data` into `idx`'s TX ring buffer, updating `bytes_tx_total` and `egress_pending`.
    pub fn send_slot(&mut self, idx: usize, data: &[u8], now_ms: u64) -> usize {
        self.last_now_ms = now_ms;
        if data.is_empty() || self.is_slot_unavailable(idx) {
            return 0;
        }
        let n = self.inner.send_slot(idx, data, now_ms);
        if n > 0 {
            self.bytes_tx_total = self.bytes_tx_total.saturating_add(n as u64);
            self.egress_pending = true;
        }
        n
    }

    /// Enqueue `data` into `idx`'s TX ring and immediately flush ready segments onto `net`.
    pub fn tx_send_slice<N: NetDevice>(
        &mut self,
        idx: usize,
        data: &[u8],
        now_ms: u64,
        net: &mut N,
    ) -> usize {
        self.last_now_ms = now_ms;
        if data.is_empty() || self.is_slot_unavailable(idx) {
            return 0;
        }
        let mut tx = NetFrameTx {
            net,
            tx_full: false,
        };
        let n = self.inner.tx_send_slice(idx, data, now_ms, &mut tx);
        if n > 0 {
            self.bytes_tx_total = self.bytes_tx_total.saturating_add(n as u64);
            if tx.tx_full || self.inner.has_tx_ready() {
                self.egress_pending = true;
            }
        }
        n
    }

    /// Mark that a complete `ClientHello` was received and promoted to a TLS `HandshakeSlot`.
    pub fn mark_handshake_started(&mut self, idx: usize) {
        if self.inner.slot(idx).is_some_and(|s| !s.is_rst_pending()) {
            self.inner.mark_handshake_started(idx);
        }
    }

    /// Mark that the TLS 1.3 handshake completed on `idx`.
    pub fn mark_handshake_done(&mut self, idx: usize, resumed: bool, now_ms: u64) {
        self.last_now_ms = now_ms;
        if self
            .inner
            .slot(idx)
            .is_some_and(|s| !s.is_rst_pending() && !s.handshake_done())
        {
            self.inner.mark_handshake_done(idx, resumed, now_ms);
            if resumed {
                self.handshakes_resumed = self.handshakes_resumed.saturating_add(1);
            } else {
                self.handshakes_full = self.handshakes_full.saturating_add(1);
            }
        }
    }

    /// Transition a `KeepAliveIdle` slot back to `Active` (e.g. pipelined HTTP dispatch).
    pub fn mark_active(&mut self, idx: usize, now_ms: u64) {
        self.last_now_ms = now_ms;
        if self
            .inner
            .slot(idx)
            .is_some_and(|s| !s.is_rst_pending() && s.phase() == FastSlotPhase::KeepAliveIdle)
        {
            self.inner.mark_active(idx, now_ms);
        }
    }

    /// Count a completed HTTP request without transitioning to `KeepAliveIdle`.
    #[inline]
    pub fn record_request(&mut self) {
        self.requests_total = self.requests_total.saturating_add(1);
        self.inner.record_request();
    }

    /// Mark an established slot as `KeepAliveIdle` and count a completed HTTP request.
    pub fn mark_keepalive_idle(&mut self, idx: usize, now_ms: u64) {
        self.last_now_ms = now_ms;
        let can_mark = self.inner.slot(idx).is_some_and(|s| {
            !s.is_rst_pending()
                && !matches!(s.phase(), FastSlotPhase::Closing | FastSlotPhase::Free)
                && s.state() == TcpState::Established
        });
        if can_mark {
            self.inner.mark_keepalive_idle(idx, now_ms);
            self.requests_total = self.requests_total.saturating_add(1);
            self.inner.record_request();
        }
    }

    /// Initiate graceful TCP `FIN` teardown on `idx`.
    pub fn close_slot_at(&mut self, idx: usize, now_ms: u64) {
        self.last_now_ms = now_ms;
        let Some(slot) = self.inner.slot(idx) else {
            return;
        };
        let state = slot.state();
        if state == TcpState::Closed || slot.is_rst_pending() {
            return;
        }
        self.inner.close_slot_at(idx, now_ms);
        if state == TcpState::SynRcvd {
            // `FastTcpPool::close_slot_at` queues RST on SynRcvd.
            self.tracker.mark_pending_rst(idx, now_ms);
        } else {
            self.tracker.mark_closing(idx, now_ms);
        }
        self.egress_pending = true;
    }

    /// Count a completed non-keep-alive HTTP request and initiate graceful TCP `FIN` close.
    pub fn finish_and_close(&mut self, idx: usize, now_ms: u64) {
        self.last_now_ms = now_ms;
        if self
            .inner
            .slot(idx)
            .is_some_and(|s| !s.is_rst_pending() && s.phase() != FastSlotPhase::Free)
        {
            self.requests_total = self.requests_total.saturating_add(1);
            self.inner.record_request();
            self.close_slot_at(idx, now_ms);
        }
    }

    /// Shed a connection early (handshake/crypto queue full) with a wire TCP `RST`.
    pub fn shed_slot_at(&mut self, idx: usize, now_ms: u64) {
        if idx < self.tracker.len() {
            self.handshakes_shed = self.handshakes_shed.saturating_add(1);
            self.abort_for_rst_at(idx, now_ms);
        }
    }

    /// Queue immediate wire TCP `RST` emission for `idx` on the next egress flush.
    pub fn abort_for_rst_at(&mut self, idx: usize, now_ms: u64) {
        self.last_now_ms = now_ms;
        let Some(slot) = self.inner.slot(idx) else {
            return;
        };
        if slot.state() == TcpState::Closed || slot.is_rst_pending() {
            return;
        }
        self.inner.abort_for_rst_at(idx, now_ms);
        self.mark_pending_rst_tracked(idx, now_ms);
    }

    /// Silently abort `idx` and return it immediately to the free pool without emitting wire packets.
    pub fn abort_and_relisten(&mut self, idx: usize) {
        if idx >= self.tracker.len() {
            return;
        }
        let now_ms = self.last_now_ms;
        let _ = self.with_event_handler(|inner, h| inner.abort_slot(idx, now_ms, h));
        // Defensive: ensure tracking masks are cleared even if slot was already Closed.
        self.tracker.clear_slot(idx, 0);
    }
}

// ---------------------------------------------------------------------------
// Test-only `smoltcp::phy::Device` shim so existing `bao-server` unit tests
// that drive `server.https_pool.{poll_ingress, poll_hygiene, poll_egress_burst}`
// directly run unchanged under `--features fast-tcp`.
// ---------------------------------------------------------------------------
#[cfg(test)]
mod test_device_shim {
    use super::*;
    use smoltcp::phy::{Device, RxToken, TxToken};
    use smoltcp::time::Instant;

    struct DeviceFrameTx<'a, D: Device> {
        dev: &'a mut D,
        ts: Instant,
        tx_full: bool,
    }

    impl<D: Device> FrameTx for DeviceFrameTx<'_, D> {
        fn send_frame(&mut self, frame: &[u8]) -> Result<(), ()> {
            match self.dev.transmit(self.ts) {
                Some(tok) => {
                    tok.consume(frame.len(), |buf| buf.copy_from_slice(frame));
                    Ok(())
                }
                None => {
                    // `Audit #84 MED-03`: latch sticky `tx_full` across the entire `on_rx_frame` call.
                    self.tx_full = true;
                    Err(())
                }
            }
        }
    }

    struct NullFrameTx;
    impl FrameTx for NullFrameTx {
        fn send_frame(&mut self, _frame: &[u8]) -> Result<(), ()> {
            Ok(())
        }
    }

    impl FastHttpsPool {
        pub fn poll_ingress<D: Device>(&mut self, dev: &mut D, now_ms: u64) -> (bool, bool) {
            self.last_now_ms = now_ms;
            let ts = Instant::from_millis(now_ms as i64);
            let mut any = false;
            let mut state_changed = false;
            let mut frame_copy = [0u8; crate::MAX_FRAME_LEN];
            loop {
                let Some(len) = dev.receive(ts).map(|(rx_tok, _tx_tok)| {
                    rx_tok.consume(|raw| {
                        let n = raw.len().min(frame_copy.len());
                        frame_copy[..n].copy_from_slice(&raw[..n]);
                        n
                    })
                }) else {
                    break;
                };
                let mut tx = DeviceFrameTx {
                    dev,
                    ts,
                    tx_full: false,
                };
                let (outcome, sc) = self.with_event_handler(|inner, h| {
                    inner.on_rx_frame(&frame_copy[..len], now_ms, &mut tx, h)
                });
                if sc {
                    state_changed = true;
                }
                if let RxOutcome::TcpSlot(idx) = outcome {
                    if self.sync_slot_after_rx(idx, now_ms) {
                        state_changed = true;
                    }
                    if tx.tx_full {
                        self.sync_meta_after_hygiene(now_ms, true);
                    } else if self.inner.has_tx_ready() {
                        self.egress_pending = true;
                    }
                } else if self.inner.has_tx_ready() {
                    self.egress_pending = true;
                }
                any = true;
            }
            (any, state_changed)
        }

        pub fn poll_hygiene(&mut self, now_ms: u64) -> HygieneSweepResult {
            let mut tx = NullFrameTx;
            self.poll_hygiene_with_tx(&mut tx, now_ms)
        }

        pub fn poll_egress_burst<D: Device>(
            &mut self,
            dev: &mut D,
            now_ms: u64,
            max_iters: usize,
        ) -> bool {
            self.last_now_ms = now_ms;
            let ts = Instant::from_millis(now_ms as i64);
            let mut tx = DeviceFrameTx {
                dev,
                ts,
                tx_full: false,
            };
            let (sent, state_changed) = self.with_event_handler(|inner, h| {
                inner.poll_tx(now_ms, &mut tx, h, max_iters.saturating_mul(4))
            });
            self.egress_pending = tx.tx_full || self.inner.has_tx_ready();
            sent > 0 || state_changed
        }
    }
}

#[cfg(test)]
mod wave10e_fast_pool_tests {
    use alloc::collections::VecDeque;
    use alloc::vec::Vec;

    use bao_tcp_fast::wire::{
        AlignedTxBuf, DEFAULT_MSS, TCP_ACK, TCP_FIN, TCP_PSH, TCP_RST, TCP_SYN, TcpTxHeader,
        build_tcp_frame_parts, ipv4_to_u32,
    };
    use bao_traits::{NetDevice, NetError};

    use super::*;

    const SRV_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
    const CLI_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x02];
    const SRV_IP: [u8; 4] = [10, 0, 0, 2];
    const CLI_IP: [u8; 4] = [10, 0, 0, 10];

    struct MockNet {
        rx_q: VecDeque<Vec<u8>>,
        tx_q: Vec<Vec<u8>>,
        tx_full: bool,
    }

    impl MockNet {
        fn new() -> Self {
            Self {
                rx_q: VecDeque::new(),
                tx_q: Vec::new(),
                tx_full: false,
            }
        }
    }

    impl NetDevice for MockNet {
        fn mac_addr(&self) -> [u8; 6] {
            SRV_MAC
        }

        fn tx_ready(&self) -> bool {
            !self.tx_full
        }

        fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
            if self.tx_full {
                return Err(NetError::TxFull);
            }
            self.tx_q.push(frame.to_vec());
            Ok(())
        }

        fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
            let f = self.rx_q.pop_front()?;
            let n = f.len();
            if n <= buf.len() {
                buf[..n].copy_from_slice(&f);
            }
            Some(n)
        }
    }

    fn test_pool_cfg(num_sockets: usize) -> PoolConfig {
        let mut cfg = PoolConfig::with_capacity(num_sockets, 2048, 4096);
        cfg.mac_addr = SRV_MAC;
        cfg.local_ip = SRV_IP;
        cfg.listen_port = 443;
        cfg.random_seed = 0xBA01_10E5_CAFE_0001;
        cfg
    }

    fn build_cli_frame(
        cli_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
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
            window: 32_768,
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
            ipv4_to_u32(CLI_IP),
            cli_port,
            &hdr,
            payload,
            &[],
            bao_tcp_fast::rfc1071_sum_safe,
        );
        buf.frame(n).to_vec()
    }

    fn establish(
        pool: &mut FastHttpsPool,
        net: &mut MockNet,
        cli_port: u16,
        now_ms: u64,
    ) -> (usize, u32, u32) {
        let cli_isn = 50_000 + cli_port as u32;
        let syn = build_cli_frame(cli_port, cli_isn, 0, TCP_SYN, &[]);
        let before = net.tx_q.len();
        let (out, _) = pool.on_rx_frame_direct(net, &syn, now_ms);
        let RxOutcome::TcpSlot(idx) = out else {
            panic!("expected TcpSlot");
        };
        assert_eq!(net.tx_q.len(), before + 1);
        let sa = &net.tx_q[before];
        let srv_isn = u32::from_be_bytes([sa[38], sa[39], sa[40], sa[41]]);
        let ack = build_cli_frame(cli_port, cli_isn + 1, srv_isn.wrapping_add(1), TCP_ACK, &[]);
        let (out2, _) = pool.on_rx_frame_direct(net, &ack, now_ms);
        assert_eq!(out2, RxOutcome::TcpSlot(idx));
        (idx, cli_isn + 1, srv_isn.wrapping_add(1))
    }

    #[test]
    fn high01_med02_half_close_close_wait_delivers_full_response_without_premature_fin() {
        let mut pool = FastHttpsPool::try_new(test_pool_cfg(8), 100).unwrap();
        let mut net = MockNet::new();
        let (idx, c_seq, s_seq) = establish(&mut pool, &mut net, 51_000, 100);
        pool.mark_handshake_done(idx, false, 100);
        net.tx_q.clear();

        // Client sends request payload + immediate TCP FIN (half-close -> CloseWait).
        let req = b"GET / HTTP/1.1\r\nHost: bao\r\nConnection: close\r\n\r\n";
        let req_fin = build_cli_frame(51_000, c_seq, s_seq, TCP_ACK | TCP_PSH | TCP_FIN, req);
        let _ = pool.on_rx_frame_direct(&mut net, &req_fin, 101);
        assert!(pool.is_close_wait(idx));
        assert_eq!(pool.rx_available(idx), req.len());

        // Drain the ENTIRE RX buffer via recv_slot (HIGH-01) -> MUST NOT prematurely queue FIN!
        let mut out_buf = [0u8; 128];
        let got = pool.recv_slot(idx, &mut out_buf, 102);
        assert_eq!(got, req.len());
        assert_eq!(&out_buf[..got], req);
        assert!(
            pool.is_close_wait(idx),
            "HIGH-01: recv_slot must NOT prematurely transition CloseWait -> LastAck!"
        );
        assert!(pool.may_send(idx));

        // Now send the HTTP response -> ALL bytes must be accepted and flushed!
        let resp = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nOK";
        let sent = pool.send_slot(idx, resp, 103);
        assert_eq!(sent, resp.len(), "HIGH-01: response must not be dropped!");

        // Explicitly finish & close after writing response -> flushes response + FIN cleanly.
        pool.finish_and_close(idx, 104);
        assert!(pool.poll_egress_direct(&mut net, 104, 8));
        let mut wire_payload = Vec::new();
        let mut saw_fin = false;
        for f in &net.tx_q {
            if f.len() >= 54 {
                if (f[47] & TCP_FIN) != 0 {
                    saw_fin = true;
                }
                wire_payload.extend_from_slice(&f[54..]);
            }
        }
        assert_eq!(wire_payload, resp);
        assert!(saw_fin, "explicit finish_and_close must emit FIN");
    }

    #[test]
    fn high02_syn_rcvd_tx_full_pending_rst_invariant_preserved() {
        let mut pool = FastHttpsPool::try_new(test_pool_cfg(8), 100).unwrap();
        let mut net = MockNet::new();

        // Slot 0 enters SynRcvd.
        let syn = build_cli_frame(52_000, 9_000, 0, TCP_SYN, &[]);
        let (out, _) = pool.on_rx_frame_direct(&mut net, &syn, 100);
        let RxOutcome::TcpSlot(idx) = out else {
            panic!("expected TcpSlot");
        };
        assert_eq!(pool.slot(idx).unwrap().phase, SlotPhase::SynReceived);

        // Close SynRcvd -> queues FLAG_RST_PENDING and increments pending_rst_count to 1.
        pool.close_slot_at(idx, 101);
        assert!(pool.slot(idx).unwrap().is_pending_rst());
        assert_eq!(pool.tracker.pending_rst_count, 1);
        assert_eq!(mask_count_ones_u32(&pool.tracker.pending_rst_mask), 1);

        // Now TX is full and peer retransmits SYN -> `sync_slot_after_rx` MUST NOT overwrite
        // `pending_rst = false` or desynchronize `pending_rst_count`/`pending_rst_mask`!
        net.tx_full = true;
        let _ = pool.on_rx_frame_direct(&mut net, &syn, 102);
        assert!(pool.slot(idx).unwrap().is_pending_rst());
        assert_eq!(pool.tracker.pending_rst_count, 1);
        assert_eq!(mask_count_ones_u32(&pool.tracker.pending_rst_mask), 1);

        // poll_hygiene_direct runs `debug_assert_eq!(pending_rst_count, mask_count_ones)` and preserves slot while TxFull.
        let _ = pool.poll_hygiene_direct(&mut net, 105);
        assert!(pool.slot(idx).unwrap().is_pending_rst());
        assert_eq!(pool.tracker.pending_rst_count, 1);

        // Once TX clears, poll_egress_direct emits RST and cleans up count + mask to 0!
        net.tx_full = false;
        net.tx_q.clear();
        assert!(pool.poll_egress_direct(&mut net, 106, 4));
        assert_eq!(pool.tracker.pending_rst_count, 0);
        assert_eq!(mask_count_ones_u32(&pool.tracker.pending_rst_mask), 0);
        assert!(!pool.slot(idx).unwrap().is_pending_rst());
        assert_eq!(net.tx_q.len(), 1);
        assert_eq!(net.tx_q[0][47] & TCP_RST, TCP_RST);
    }

    #[test]
    fn med01_bad_checksum_syn_flood_and_zero_len_frame_under_syn_gate_never_starve_established() {
        let mut pool = FastHttpsPool::try_new(test_pool_cfg(8), 100).unwrap();
        let mut net = MockNet::new();
        let (idx, c_seq, s_seq) = establish(&mut pool, &mut net, 53_000, 100);
        pool.mark_handshake_done(idx, false, 100);
        pool.set_syn_gate_active(true);

        // 1. Inject a zero-length frame (must skip, not break!)
        net.rx_q.push_back(Vec::new());
        // 2. Inject 64 bad-checksum pure SYN frames to port 443 (must charge syn_drops_remaining, NOT rx_remaining!)
        for i in 0..64u16 {
            let mut bad_syn = build_cli_frame(60_000 + i, 1_000 + i as u32, 0, TCP_SYN, &[]);
            bad_syn[50] ^= 0xFF; // corrupt TCP checksum!
            net.rx_q.push_back(bad_syn);
        }
        // 3. Inject 1 valid established data frame behind the flood.
        let data_frame = build_cli_frame(53_000, c_seq, s_seq, TCP_ACK | TCP_PSH, b"HELLO_FAST");
        net.rx_q.push_back(data_frame);

        let mut rx_buf = [0u8; crate::MAX_FRAME_LEN];
        let mut frames_rx = 0u32;
        let (any_rx, _) = pool.poll_ingress_direct(&mut net, &mut rx_buf, 101, 8, 128, &mut frames_rx);
        assert!(any_rx);
        assert_eq!(frames_rx, 65);
        assert_eq!(pool.rx_available(idx), 10);
        assert_eq!(pool.rx_peek_slice(idx), b"HELLO_FAST");
        // Verify LOW-05 consume_rx_slot works cleanly too.
        pool.consume_rx_slot(idx, 10, 102);
        assert_eq!(pool.rx_available(idx), 0);
    }

    #[test]
    fn low01_try_new_rejects_zero_seed_and_med04_closing_orders_by_closing_entered_ms() {
        // LOW-01: try_new MUST fail closed on random_seed == 0.
        let mut zero_cfg = test_pool_cfg(4);
        zero_cfg.random_seed = 0;
        assert_eq!(
            FastHttpsPool::try_new(zero_cfg, 100).err(),
            Some(ConfigError::ZeroRandomSeed)
        );

        // MED-04: evict_non_idle_over_threshold orders Closing slots by `closing_entered_ms`,
        // NOT `connected_at_ms`!
        let mut cfg = test_pool_cfg(4);
        cfg.hygiene.lru_evict_pct = 75; // 4 * 75% = 3 allowed -> 4 active triggers 1 eviction.
        let mut pool = FastHttpsPool::try_new(cfg, 100).unwrap();
        let mut net = MockNet::new();

        // Slot 0 connected earliest (t=100), enters Closing LATE (t=500).
        let (s0, _, _) = establish(&mut pool, &mut net, 54_000, 100);
        // Slot 1 connected LATER (t=200), enters Closing EARLIER (t=300) -> MUST be evicted first!
        let (s1, _, _) = establish(&mut pool, &mut net, 54_001, 200);
        let (s2, _, _) = establish(&mut pool, &mut net, 54_002, 250);
        let (s3, _, _) = establish(&mut pool, &mut net, 54_003, 260);
        pool.mark_handshake_done(s0, false, 100);
        pool.mark_handshake_done(s1, false, 200);
        pool.mark_handshake_done(s2, false, 250);
        pool.mark_handshake_done(s3, false, 260);

        pool.close_slot_at(s1, 300);
        pool.close_slot_at(s0, 500);
        assert_eq!(pool.slot(s1).unwrap().closing_entered_ms, 300);
        assert_eq!(pool.slot(s0).unwrap().closing_entered_ms, 500);

        // Trigger overload eviction at t=550 (4/4 = 100% > 75% -> 1 victim evicted).
        let res = pool.evict_lru_over_threshold_direct(&mut net, 550);
        assert_eq!(res.reaped_closing_stuck, 1);
        assert_eq!(
            pool.slot(s1).unwrap().phase,
            SlotPhase::Listening,
            "MED-04: slot 1 (oldest closing_entered_ms=300) MUST be evicted before slot 0 (closing_entered_ms=500)"
        );
        assert_eq!(pool.slot(s0).unwrap().phase, SlotPhase::Closing);
    }

    #[test]
    fn ra73_l04_i03_and_wan_rto_500ms() {
        let mut cfg = test_pool_cfg(4);
        cfg.hygiene.lru_evict_pct = 75; // 4 * 75% = 3 allowed -> 4 active triggers 1 eviction.
        let mut pool = FastHttpsPool::try_new(cfg, 100).unwrap();
        // WAN RTO default raised to 500 ms in FastHttpsPool::try_new.
        assert_eq!(pool.inner().config().initial_rto_ms, 500);

        let mut net = MockNet::new();
        let (s0, c0, srv0) = establish(&mut pool, &mut net, 55_000, 100);
        let (s1, _, _) = establish(&mut pool, &mut net, 55_001, 110);
        let (s2, _, _) = establish(&mut pool, &mut net, 55_002, 120);
        let (s3, _, _) = establish(&mut pool, &mut net, 55_003, 130);
        pool.mark_handshake_done(s0, false, 100);
        pool.mark_handshake_done(s1, false, 110);
        pool.mark_handshake_done(s2, false, 120);
        pool.mark_handshake_done(s3, false, 130);

        // Put s0 into CloseWait via peer FIN, verify RA73-I03 (`is_close_wait` gates on `!pending_rst`).
        let peer_fin = build_cli_frame(55_000, c0, srv0, TCP_ACK | TCP_FIN, &[]);
        let _ = pool.on_rx_frame_direct(&mut net, &peer_fin, 140);
        assert!(pool.is_close_wait(s0));

        // RA73-L04: Trigger evict_non_idle_over_threshold under TxFull -> MUST defer RST via
        // FLAG_RST_PENDING instead of dropping RST or looping forever, and keep invariants exact!
        net.tx_q.clear();
        net.tx_full = true;
        let res = pool.evict_lru_over_threshold_direct(&mut net, 200);
        assert_eq!(res.reaped_closing_stuck, 1);
        assert!(pool.slot(s0).unwrap().is_pending_rst());
        assert_eq!(pool.tracker.pending_rst_count, 1);
        assert_eq!(mask_count_ones_u32(&pool.tracker.pending_rst_mask), 1);
        assert_eq!(pool.active_conns(), 3);
        // RA73-I03: Once s0 is pending_rst, `is_close_wait(s0)` MUST return false!
        assert!(!pool.is_close_wait(s0));

        // Once TX recovers, poll_egress_direct flushes the deferred wire RST and releases s0!
        net.tx_full = false;
        assert!(pool.poll_egress_direct(&mut net, 201, 4));
        assert_eq!(pool.tracker.pending_rst_count, 0);
        assert_eq!(mask_count_ones_u32(&pool.tracker.pending_rst_mask), 0);
        assert_eq!(pool.slot(s0).unwrap().phase, SlotPhase::Listening);
        assert_eq!(net.tx_q.len(), 1);
        assert_eq!(net.tx_q[0][47] & TCP_RST, TCP_RST);
    }

    #[test]
    fn track12b_ra80_l02_l05_and_128_slot_pre_ch_syn_caps() {
        // 1. 128-slot FastHttpsPool raises auto/legacy cap/4 pre-CH to 64 and SYN cap to 48.
        let cfg128 = test_pool_cfg(128);
        let pool128 = FastHttpsPool::try_new(cfg128, 100).unwrap();
        assert_eq!(
            pool128.inner().config().hygiene.effective_max_pre_ch_slots(128),
            64
        );
        assert_eq!(
            pool128.inner().config().hygiene.effective_max_syn_received(128),
            48
        );
        let mut legacy128 = test_pool_cfg(128);
        legacy128.hygiene.max_pre_ch_slots = 32;
        let pool_legacy = FastHttpsPool::try_new(legacy128, 100).unwrap();
        assert_eq!(
            pool_legacy
                .inner()
                .config()
                .hygiene
                .effective_max_pre_ch_slots(128),
            64
        );

        // 2. RA80-L02: consume_rx_slot with rx_available == 0 must NOT wake KeepAliveIdle!
        let mut pool = FastHttpsPool::try_new(test_pool_cfg(8), 100).unwrap();
        let mut net = MockNet::new();
        let (s0, _, _) = establish(&mut pool, &mut net, 56_000, 100);
        pool.mark_handshake_done(s0, false, 100);
        pool.mark_keepalive_idle(s0, 200);
        assert_eq!(pool.rx_available(s0), 0);
        pool.consume_rx_slot(s0, 32, 300);
        assert_eq!(pool.slot(s0).unwrap().phase, SlotPhase::KeepAliveIdle);

        // 3. RA80-L05: mark_pending_rst_tracked must ignore slots whose inner FLAG_RST_PENDING is false.
        pool.mark_pending_rst_tracked(s0, 350);
        assert!(!pool.slot(s0).unwrap().is_pending_rst());
        assert_eq!(pool.tracker.pending_rst_count, 0);
        assert_eq!(mask_count_ones_u32(&pool.tracker.pending_rst_mask), 0);

        // 4. Pre-CH Slowloris victim eviction under TxFull immediately syncs pending_rst metadata!
        let mut ev_cfg = test_pool_cfg(16);
        ev_cfg.hygiene.max_pre_ch_slots = 2;
        let mut ev_pool = FastHttpsPool::try_new(ev_cfg, 100).unwrap();
        let mut ev_net = MockNet::new();
        let (v0, _, _) = establish(&mut ev_pool, &mut ev_net, 57_000, 100);
        let (_v1, _, _) = establish(&mut ev_pool, &mut ev_net, 57_001, 105);
        // 3rd connection: SYN succeeds, then TX becomes full before 3WHS ACK evicts v0 at t=150!
        let syn3 = build_cli_frame(57_002, 70_000, 0, TCP_SYN, &[]);
        let before = ev_net.tx_q.len();
        let (RxOutcome::TcpSlot(s3), _) = ev_pool.on_rx_frame_direct(&mut ev_net, &syn3, 149) else {
            panic!("expected TcpSlot");
        };
        let sa3 = &ev_net.tx_q[before];
        let srv3 = u32::from_be_bytes([sa3[38], sa3[39], sa3[40], sa3[41]]);
        ev_net.tx_full = true;
        let ack3 = build_cli_frame(57_002, 70_001, srv3.wrapping_add(1), TCP_ACK, &[]);
        let _ = ev_pool.on_rx_frame_direct(&mut ev_net, &ack3, 150);
        assert_eq!(ev_pool.slot(s3).unwrap().phase, SlotPhase::Handshaking);
        assert!(ev_pool.slot(v0).unwrap().is_pending_rst());
        assert_eq!(ev_pool.tracker.pending_rst_count, 1);
        assert_eq!(mask_count_ones_u32(&ev_pool.tracker.pending_rst_mask), 1);
    }
}
