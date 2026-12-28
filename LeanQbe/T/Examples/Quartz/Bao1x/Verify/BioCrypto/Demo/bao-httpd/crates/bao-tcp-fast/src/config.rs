//! Configuration, lifecycle phases, counters, and memory accounting for [`crate::FastTcpPool`].

/// Configuration validation error returned by [`crate::FastTcpPool::new`] (`TCP-04`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConfigError {
    /// `FastTcpConfig::random_seed` was `0`; production firmware must supply hardware TRNG entropy
    /// to key both the HalfSipHash-1-3 connection table and RFC 6528 SipHash-2-4 ISNs.
    ZeroRandomSeed,
}

/// Hacker-News survival hygiene timeouts and utilization thresholds.
///
/// Mirrors `bao_sim_host::net_pool::HygieneConfig` for seamless drop-in parity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HygieneConfig {
    /// Hard wall-clock deadline (ms) for TLS handshake + initial HTTP request
    /// completion (`!handshake_done`). Defeats slowloris trickling. Default: `3_000 ms`.
    pub handshake_timeout_ms: u64,
    /// Faster pre-`ClientHello` deadline (ms) for newly accepted TCP connections that have
    /// not yet presented a complete TLS `ClientHello`. `0` inherits `handshake_timeout_ms`.
    pub pre_clienthello_timeout_ms: u64,
    /// Tightened pre-`ClientHello` deadline (ms) at `>= tighten_full_pct`. Default: `400 ms`.
    pub pre_clienthello_timeout_high_ms: u64,
    /// Hard cap on concurrent pre-`ClientHello` `Handshaking` slots (`0` -> auto `num_sockets / 4`).
    pub max_pre_ch_slots: usize,
    /// Fast half-open `SYN_RCVD` timeout (ms) at normal utilization. Default: `1_500 ms`.
    pub syn_rcvd_timeout_ms: u64,
    /// Tightened `SYN_RCVD` timeout (ms) at `>= tighten_full_pct`. Default: `350 ms`.
    pub syn_rcvd_timeout_high_ms: u64,
    /// Hard cap on concurrent half-open `SynReceived` slots (`0` -> auto `num_sockets / 4`).
    pub max_syn_received: usize,
    /// Keep-alive idle timeout (ms) below `tighten_start_pct`. Default: `8_000 ms`.
    pub keepalive_idle_low_ms: u64,
    /// Keep-alive idle timeout (ms) at/above `tighten_full_pct`. Default: `1_500 ms`.
    pub keepalive_idle_high_ms: u64,
    /// Utilization % where keep-alive idle timeout begins tightening. Default: `50`.
    pub tighten_start_pct: u8,
    /// Utilization % where keep-alive idle timeout reaches `keepalive_idle_high_ms`. Default: `75`.
    pub tighten_full_pct: u8,
    /// Utilization % above which oldest idle keep-alive sockets are LRU-evicted. Default: `85`.
    pub lru_evict_pct: u8,
    /// Maximum time (ms) a slot may linger in `Closing` before forced abort. Default: `1_000 ms`.
    pub closing_timeout_ms: u64,
    /// Tightened `Closing` timeout (ms) at `>= tighten_full_pct`. Default: `200 ms`.
    pub closing_timeout_high_ms: u64,
    /// Maximum time (ms) an established `Active` slot may stall with zero RX/TX progress. Default: `5_000 ms`.
    pub active_stall_timeout_ms: u64,
    /// Hard non-resettable wall-clock cap (ms) on continuous `Active` residence (`0` disables).
    /// Default: `95_000 ms`.
    pub max_active_request_ms: u64,
}

impl Default for HygieneConfig {
    fn default() -> Self {
        Self {
            handshake_timeout_ms: 3_000,
            pre_clienthello_timeout_ms: 1_000,
            pre_clienthello_timeout_high_ms: 400,
            max_pre_ch_slots: 0,
            syn_rcvd_timeout_ms: 1_500,
            syn_rcvd_timeout_high_ms: 350,
            max_syn_received: 0,
            keepalive_idle_low_ms: 8_000,
            keepalive_idle_high_ms: 1_500,
            tighten_start_pct: 50,
            tighten_full_pct: 75,
            lru_evict_pct: 85,
            closing_timeout_ms: 1_000,
            closing_timeout_high_ms: 200,
            active_stall_timeout_ms: 5_000,
            max_active_request_ms: 95_000,
        }
    }
}

impl HygieneConfig {
    /// Adaptive keep-alive idle timeout (ms) for current pool utilization (`0..=100`).
    #[inline]
    pub const fn adaptive_keepalive_timeout_ms(&self, utilization_pct: u8) -> u64 {
        if utilization_pct < self.tighten_start_pct {
            return self.keepalive_idle_low_ms;
        }
        if utilization_pct >= self.tighten_full_pct
            || self.tighten_full_pct <= self.tighten_start_pct
        {
            return self.keepalive_idle_high_ms;
        }
        let span_pct = (self.tighten_full_pct - self.tighten_start_pct) as u64;
        let offset_pct = (utilization_pct - self.tighten_start_pct) as u64;
        let delta_ms = self
            .keepalive_idle_low_ms
            .saturating_sub(self.keepalive_idle_high_ms);
        // Overflow-free exact `floor(delta_ms * offset_pct / span_pct)` in pure `u64`
        // (zero `__udivti3` hazard; `offset_pct < span_pct <= 255`).
        let reduction = (delta_ms / span_pct) * offset_pct
            + ((delta_ms % span_pct) * offset_pct) / span_pct;
        self.keepalive_idle_low_ms.saturating_sub(reduction)
    }

    /// Effective concurrent `SynReceived` cap for `num_sockets`.
    #[inline]
    pub const fn effective_max_syn_received(&self, num_sockets: usize) -> usize {
        if num_sockets == 0 {
            return 0;
        }
        let auto_cap = if num_sockets >= 4 {
            num_sockets / 4
        } else {
            1
        };
        let cap = if self.max_syn_received == 0 {
            auto_cap
        } else {
            self.max_syn_received
        };
        if cap > num_sockets {
            num_sockets
        } else {
            cap
        }
    }

    /// Adaptive `SYN_RCVD` timeout tightened under high utilization.
    #[inline]
    pub const fn adaptive_syn_rcvd_timeout_ms(&self, utilization_pct: u8) -> u64 {
        if utilization_pct >= self.tighten_full_pct
            && self.syn_rcvd_timeout_high_ms > 0
            && self.syn_rcvd_timeout_high_ms < self.syn_rcvd_timeout_ms
        {
            self.syn_rcvd_timeout_high_ms
        } else {
            self.syn_rcvd_timeout_ms
        }
    }

    /// Adaptive pre-`ClientHello` timeout.
    #[inline]
    pub const fn adaptive_pre_clienthello_timeout_ms(&self, utilization_pct: u8) -> u64 {
        if self.pre_clienthello_timeout_ms == 0 {
            return self.handshake_timeout_ms;
        }
        if utilization_pct >= self.tighten_full_pct
            && self.pre_clienthello_timeout_high_ms > 0
            && self.pre_clienthello_timeout_high_ms < self.pre_clienthello_timeout_ms
        {
            self.pre_clienthello_timeout_high_ms
        } else {
            self.pre_clienthello_timeout_ms
        }
    }

    /// Effective concurrent pre-`ClientHello` cap.
    #[inline]
    pub const fn effective_max_pre_ch_slots(&self, num_sockets: usize) -> usize {
        if num_sockets == 0 {
            return 0;
        }
        let cap = if self.max_pre_ch_slots == 0 {
            if num_sockets >= 16 {
                num_sockets / 4
            } else {
                num_sockets
            }
        } else {
            self.max_pre_ch_slots
        };
        if cap > num_sockets {
            num_sockets
        } else {
            cap
        }
    }

    /// Adaptive `Closing` recycle timeout.
    #[inline]
    pub const fn adaptive_closing_timeout_ms(&self, utilization_pct: u8) -> u64 {
        if utilization_pct >= self.tighten_full_pct
            && self.closing_timeout_high_ms > 0
            && self.closing_timeout_high_ms < self.closing_timeout_ms
        {
            self.closing_timeout_high_ms
        } else {
            self.closing_timeout_ms
        }
    }
}

/// Configuration for [`crate::FastTcpPool`].
#[derive(Debug, Clone, Copy)]
pub struct FastTcpConfig {
    /// Pre-allocated TCP slot count (e.g. `128`, max `256` for O(1) 256-bit bitmasks).
    pub num_sockets: usize,
    /// Per-slot RX ring buffer capacity in bytes (max `65535`, default `2048`).
    pub rx_buf_size: usize,
    /// Per-slot TX ring buffer capacity in bytes (max `65535`, default `4096` or `7300`).
    pub tx_buf_size: usize,
    /// Optional larger TX ring buffer capacity in bytes for the lowest-index `fast_tx_slots`
    /// slots (e.g. `17_520` B = 12 MSS for single-connection bulk throughput). `0` = disabled.
    pub tx_buf_fast_size: usize,
    /// Number of lowest-index slots (`0..fast_tx_slots`) allocated with `tx_buf_fast_size`
    /// when `tx_buf_fast_size > tx_buf_size`. `0` = disabled.
    pub fast_tx_slots: usize,
    /// Local TCP listening port (e.g. `443`).
    pub listen_port: u16,
    /// Local IPv4 address.
    pub local_ip: [u8; 4],
    /// IPv4 CIDR prefix length (e.g. `24`).
    pub prefix_len: u8,
    /// Local Ethernet MAC address.
    pub mac_addr: [u8; 6],
    /// Per-boot 64-bit TRNG random seed (keys connection hash table + RFC 6528 ISN PRF).
    pub random_seed: u64,
    /// Optional caller-supplied TRNG ISN callback (overrides built-in SipHash-2-4 ISN when `Some`).
    pub isn_fn: Option<fn() -> u32>,
    /// Enable ICMPv4 Echo Reply (`ping`) responses. Default: `true`.
    pub enable_icmp_echo: bool,
    /// Initial retransmission timeout (ms). Default: `200`.
    pub initial_rto_ms: u16,
    /// Maximum consecutive RTO retransmits before sending RST and closing. Default: `5`.
    pub max_retransmits: u8,
    /// Initial zero-window persist probe interval (ms). Default: `200`.
    pub persist_probe_ms: u16,
    /// Survival hygiene configuration.
    pub hygiene: HygieneConfig,
}

impl Default for FastTcpConfig {
    fn default() -> Self {
        Self {
            num_sockets: 128,
            rx_buf_size: 2048,
            tx_buf_size: 4096,
            tx_buf_fast_size: 0,
            fast_tx_slots: 0,
            listen_port: 443,
            local_ip: [10, 0, 0, 2],
            prefix_len: 24,
            mac_addr: [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01],
            random_seed: 0,
            isn_fn: None,
            enable_icmp_echo: true,
            initial_rto_ms: 200,
            max_retransmits: 5,
            persist_probe_ms: 200,
            hygiene: HygieneConfig::default(),
        }
    }
}

impl FastTcpConfig {
    /// Effective number of lowest-index slots configured with a larger tiered `tx_buf_fast_size`.
    #[inline]
    pub const fn effective_fast_tx_slots(&self) -> usize {
        if self.fast_tx_slots > 0 && self.tx_buf_fast_size > self.tx_buf_size {
            if self.fast_tx_slots < self.num_sockets {
                self.fast_tx_slots
            } else {
                self.num_sockets
            }
        } else {
            0
        }
    }
}

/// RFC 9293 server TCP state for a slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum TcpState {
    Closed = 0,
    SynRcvd = 1,
    Established = 2,
    CloseWait = 3,
    FinWait1 = 4,
    FinWait2 = 5,
    Closing = 6,
    LastAck = 7,
}

impl TcpState {
    #[inline(always)]
    pub const fn is_closing(self) -> bool {
        matches!(
            self,
            Self::CloseWait | Self::FinWait1 | Self::FinWait2 | Self::Closing | Self::LastAck
        )
    }
}

/// Application-level lifecycle phase of a TCP slot (parity with `bao-server` hygiene).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum SlotPhase {
    Free = 0,
    SynReceived = 1,
    Handshaking = 2,
    Active = 3,
    KeepAliveIdle = 4,
    Closing = 5,
}

/// Counters tracking fast-path RX/TX, drops, retransmissions, and hygiene actions.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FastTcpCounters {
    pub rx_frames: u64,
    pub rx_tcp_valid: u64,
    pub rx_zero_copy_deliveries: u64,
    pub rx_buffered_deliveries: u64,
    pub rx_dropped_invalid: u64,
    pub rx_dropped_bad_checksum: u64,
    pub rx_dropped_fragment: u64,
    pub rx_dropped_bad_src_ip: u64,
    pub rx_arp_replies: u64,
    pub rx_icmp_replies: u64,
    pub syn_accepted: u64,
    pub syn_dropped_overload: u64,
    pub pre_ch_dropped_overload: u64,
    pub handshakes_completed: u64,
    pub rfc5961_challenge_acks: u64,
    pub rfc5961_rst_rejected: u64,
    pub rx_dropped_unacceptable_seq: u64,
    pub tx_frames: u64,
    pub tx_full_drops: u64,
    pub fast_retransmits: u64,
    pub rto_retransmits: u64,
    pub rto_aborts: u64,
    pub zero_wnd_probes: u64,
    pub reaped_syn_rcvd: u64,
    pub reaped_handshakes: u64,
    pub reaped_idle: u64,
    pub reaped_closing: u64,
    pub reaped_stalled: u64,
    pub lru_evictions: u64,
    pub requests_served: u64,
}

/// Summary of actions performed during a single [`crate::FastTcpPool::poll_hygiene`] sweep.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct HygieneSweepResult {
    pub reaped_syn_rcvd: usize,
    pub reaped_handshakes: usize,
    pub reaped_idle: usize,
    pub reaped_closing: usize,
    pub reaped_stalled: usize,
    pub lru_evictions: usize,
    pub rto_retransmits: usize,
    pub rto_aborts: usize,
    pub zero_wnd_probes: usize,
    /// 256-bit mask of every slot transitioned to `Closed` during this sweep (`[u32; 8]` for zero `__ashldi3`).
    pub closed_mask: [u32; 8],
}

impl HygieneSweepResult {
    #[inline]
    pub const fn total_reaped(&self) -> usize {
        self.reaped_syn_rcvd
            + self.reaped_handshakes
            + self.reaped_idle
            + self.reaped_closing
            + self.reaped_stalled
            + self.lru_evictions
            + self.rto_aborts
    }
}

/// Exact heap/RAM footprint breakdown of a [`crate::FastTcpPool`] instance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PoolMemoryBreakdown {
    pub num_sockets: usize,
    pub slot_struct_bytes: usize,
    pub slots_total_bytes: usize,
    pub hash_table_bytes: usize,
    pub rx_slab_bytes: usize,
    pub tx_slab_bytes: usize,
    pub tx_scratch_bytes: usize,
    pub total_bytes: usize,
}

#[cfg(test)]
mod wave13b_config_tests {
    use super::*;

    #[test]
    fn adaptive_keepalive_u64_math_matches_u128_without_overflow() {
        let cases = [
            (8_000u64, 1_500u64, 50u8, 75u8),
            (u64::MAX, 0u64, 10u8, 97u8),
            (u64::MAX - 17, 123_456_789u64, 0u8, 100u8),
            (1_000_000_000_000_000_007u64, 13u64, 23u8, 89u8),
            (5_000u64, 5_000u64, 50u8, 75u8),
            (1_000u64, 5_000u64, 50u8, 75u8),
        ];
        for (low, high, start, full) in cases {
            let mut h = HygieneConfig::default();
            h.keepalive_idle_low_ms = low;
            h.keepalive_idle_high_ms = high;
            h.tighten_start_pct = start;
            h.tighten_full_pct = full;
            for pct in 0..=100u8 {
                let got = h.adaptive_keepalive_timeout_ms(pct);
                let expected = if pct < start {
                    low
                } else if pct >= full || full <= start {
                    high
                } else {
                    let span = (full - start) as u128;
                    let off = (pct - start) as u128;
                    let delta = low.saturating_sub(high) as u128;
                    low.saturating_sub(((delta * off) / span) as u64)
                };
                assert_eq!(got, expected, "low={low} high={high} start={start} full={full} pct={pct}");
            }
        }
    }
}
