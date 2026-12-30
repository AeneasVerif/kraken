//! Configuration and telemetry types for [`crate::BaoWebServer`].

use acme_min::RenewalPolicy;
pub use bao_tcp_fast::HygieneConfig;
use http_core::AppConfig;

/// Application-level lifecycle phase of a TCP slot in [`crate::FastHttpsPool`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotPhase {
    Listening,
    SynReceived,
    Handshaking,
    Active,
    KeepAliveIdle,
    Closing,
}

/// Configuration for [`crate::FastHttpsPool`].
#[derive(Debug, Clone, Copy)]
pub struct PoolConfig {
    pub num_sockets: usize,
    pub rx_buf_size: usize,
    pub tx_buf_size: usize,
    pub tx_buf_fast_bytes: usize,
    pub fast_tx_slots: usize,
    pub listen_port: u16,
    pub local_ip: [u8; 4],
    pub prefix_len: u8,
    pub gateway_ip: Option<[u8; 4]>,
    pub mac_addr: [u8; 6],
    pub random_seed: u64,
    pub hygiene: HygieneConfig,
}

impl PoolConfig {
    pub fn with_capacity(num_sockets: usize, rx_buf_size: usize, tx_buf_size: usize) -> Self {
        Self {
            num_sockets,
            rx_buf_size,
            tx_buf_size,
            tx_buf_fast_bytes: 0,
            fast_tx_slots: 0,
            listen_port: 443,
            local_ip: [10, 0, 0, 2],
            prefix_len: 24,
            gateway_ip: None,
            mac_addr: [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01],
            random_seed: 0,
            hygiene: HygieneConfig::default(),
        }
    }
}

/// Summary returned by each [`crate::FastHttpsPool`] hygiene sweep.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct HygieneSweepResult {
    pub reaped_syn_rcvd: u32,
    pub reaped_handshake_timeout: u32,
    pub reaped_keepalive_idle: u32,
    pub reaped_closing_stuck: u32,
    pub reaped_active_stalled: u32,
    pub evicted_lru: u32,
    pub recycled_closed: u32,
}

impl HygieneSweepResult {
    #[inline]
    pub const fn total_reaped(&self) -> u32 {
        self.reaped_syn_rcvd
            + self.reaped_handshake_timeout
            + self.reaped_keepalive_idle
            + self.reaped_closing_stuck
            + self.reaped_active_stalled
            + self.evicted_lru
    }
}

/// Default maximum concurrent HTTPS (Port 443) connections.
pub const DEFAULT_MAX_HTTPS_CONNS: usize = 128;
/// Default maximum concurrent in-flight TLS 1.3 handshakes (bounded `HandshakeSlot` pool).
pub const DEFAULT_MAX_HANDSHAKES: usize = 16;
/// Default per-socket HTTPS TCP RX ring buffer size (2 KiB).
pub const DEFAULT_HTTPS_RX_BUF: usize = 2048;
/// Default per-socket HTTPS TCP TX ring buffer size (4 KiB).
pub const DEFAULT_HTTPS_TX_BUF: usize = 4096;
/// Default stateless TLS 1.3 session ticket validity window (1 hour).
pub const DEFAULT_TICKET_LIFETIME_SECS: u32 = 3600;
/// Default automatic dual-key session ticket rotation interval (1 hour, `XAUD-03-02` / `DIFF-5-04`).
pub const DEFAULT_TICKET_KEY_ROTATION_SECS: u64 = 3600;
/// Default SNTP resync interval (6 hours).
pub const DEFAULT_SNTP_INTERVAL_MS: u64 = 6 * 3_600_000;
/// Default Baochip-1x heap budget reported in `ServerMetrics::heap_limit_bytes` (1.2 MiB).
pub const DEFAULT_HEAP_LIMIT_BYTES: u32 = bao_traits::DEFAULT_HEAP_LIMIT_BYTES as u32;
/// Non-resettable post-TLS HTTP request header deadline at low utilization (`F-05`: 3 s).
pub const DEFAULT_REQUEST_HEADER_TIMEOUT_MS: u64 = 3_000;
/// Tightened post-TLS HTTP request header deadline at high (`>= 75%`) utilization (`OPT-1.2`: 1 s).
pub const DEFAULT_REQUEST_HEADER_TIMEOUT_HIGH_MS: u64 = 1_000;
/// Maximum consecutive 0-byte TLS `AppData` records allowed on an established socket (`F-05`).
pub const MAX_CONSECUTIVE_EMPTY_TLS_RECORDS: u8 = 4;
/// Payload size threshold (8 KiB, `SEC-W3-01`) above which a response is classified as a bulk/large
/// stream (`SH-01`/`SH-02`), closing the 8..16 KiB slow-reader gap above `HTTPS_TX_BUF`.
pub const LARGE_STREAM_THRESHOLD: usize = 8 * 1024;
/// Non-resettable wall-clock hard deadline (ms) for ALL active non-large (`< 8 KiB`) TX streams
/// (`SEC-W3-01`: 5 s). Prevents slow-read pinning on small/medium assets.
pub const DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS: u64 = 5_000;
/// Default maximum concurrent large TX streams (`SH-01`: 5th returns prebaked `503 Retry-After: 5`).
pub const DEFAULT_MAX_CONCURRENT_LARGE_STREAMS: usize = 4;
/// Default non-resettable wall-clock hard deadline (ms) for a large TX stream (`SEC-W3-03`/`OPT-4A`:
/// 90 s so genuine global WAN visitors at 200-400 ms RTT finish `/src.tar.gz`, while slowloris
/// tricklers are still killed at 3 s by `DEFAULT_LARGE_STREAM_MIN_BPS`).
pub const DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS: u64 = 90_000;
/// Default minimum sustained drain rate (B/s) for a large TX stream after grace (`SEC-W3-03`: 6 KiB/s).
pub const DEFAULT_LARGE_STREAM_MIN_BPS: u64 = 6 * 1024;
/// Default grace period (ms) before evaluating `large_stream_min_bps` (`SH-01`: 3 s).
pub const DEFAULT_LARGE_STREAM_GRACE_MS: u64 = 3_000;
/// Default aggregate per-tick bulk TX encryption budget (32 KiB/tick, `SH-02` / `OPT-1C`).
pub const DEFAULT_MAX_BULK_TX_BYTES_PER_TICK: usize = 32 * 1024;

/// Decision returned by an incoming raw TLS `ClientHello` record inspection hook.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClientHelloAction {
    /// Proceed with the normal `tls-slim` TLS 1.3 handshake.
    Continue,
    /// Immediately close the TCP connection with zero asymmetric crypto
    /// (e.g. `bao1x-acme-net`'s `OnDemandSniGuard` `acme-tls/1` self-check probe).
    CloseImmediate,
}

/// Full configuration for [`crate::BaoWebServer`].
/// Implements custom [`core::fmt::Debug`] (redacting secrets) and [`Drop`] zeroization (`DIFF-5-07`).
#[derive(Clone)]
pub struct BaoServerConfig {
    /// Local IPv4 address bound on the `smoltcp` Ethernet interface.
    pub local_ip: [u8; 4],
    /// IPv4 CIDR prefix length (e.g. `24`).
    pub prefix_len: u8,
    /// Optional default IPv4 gateway (required for public/routed traffic).
    pub gateway_ip: Option<[u8; 4]>,
    /// Local Ethernet MAC address.
    pub mac_addr: [u8; 6],
    /// 64-bit TRNG seed passed to `smoltcp` for unpredictable TCP ISNs (`NET-01`).
    pub random_seed: u64,
    /// HTTPS listen port (default `443`).
    pub https_port: u16,
    /// Fixed pool size for HTTPS sockets (`Option<EstablishedConn>`).
    pub max_https_conns: usize,
    /// Bounded pool size for transient `HandshakeSlot`s (each ~4.5 KiB).
    pub max_handshakes: usize,
    /// Per-socket HTTPS TCP receive buffer bytes.
    pub https_rx_buf: usize,
    /// Per-socket HTTPS TCP transmit buffer bytes.
    pub https_tx_buf: usize,
    /// Optional larger TX ring buffer bytes for the lowest-index `https_fast_tx_slots`
    /// HTTPS sockets (e.g. `14_600` B = 10 MSS). `0` = disabled.
    pub https_tx_buf_fast: usize,
    /// Number of lowest-index HTTPS sockets (`0..https_fast_tx_slots`) using `https_tx_buf_fast`.
    /// `0` = disabled.
    pub https_fast_tx_slots: usize,
    /// HN overload survival hygiene timeouts & thresholds.
    pub hygiene: HygieneConfig,
    /// Application router & RRAM endurance batching config (`POST /ping`).
    pub app_config: AppConfig,
    /// Optional 16-byte AES-128-GCM key for stateless TLS 1.3 session tickets.
    pub ticket_key: Option<[u8; 16]>,
    /// Stateless TLS 1.3 ticket lifetime in seconds.
    pub ticket_lifetime_secs: u32,
    /// ACME automatic certificate renewal thresholds and exponential failure backoff.
    pub renewal_policy: RenewalPolicy,
    /// Periodic SNTP wall-clock sync interval in milliseconds.
    pub sntp_interval_ms: u64,
    /// SNTP retry interval in milliseconds while wall-clock is still unsynced.
    pub sntp_retry_ms: u64,
    /// Heap cap reported in `/stats` when no allocator stats are supplied.
    pub heap_limit_bytes: u32,
    /// Non-resettable per-request header deadline (ms) on established sockets (`F-05`).
    pub request_header_timeout_ms: u64,
    /// Maximum concurrent large (`>= LARGE_STREAM_THRESHOLD`, 8 KiB) TX streams (`SH-01`, default `4`).
    pub max_concurrent_large_streams: usize,
    /// Non-resettable hard transfer deadline (ms) for large TX streams (`SH-01`/`OPT-4A`, default `90_000`).
    pub large_stream_hard_deadline_ms: u64,
    /// Minimum average drain rate (B/s) on large TX streams after grace (`SH-01`/`SEC-W3-03`, default `6_144`).
    pub large_stream_min_bps: u64,
    /// Grace window (ms) before enforcing `large_stream_min_bps` (`SH-01`/`SEC-W3-03`, default `3_000`).
    pub large_stream_grace_ms: u64,
    /// Per-tick aggregate plaintext encryption budget for large TX streams (`SH-02`, default `32_768`).
    pub max_bulk_tx_bytes_per_tick: usize,
}

impl Default for BaoServerConfig {
    fn default() -> Self {
        let mut hygiene = HygieneConfig::default();
        hygiene.pre_clienthello_timeout_ms = 750;
        Self {
            local_ip: [10, 0, 0, 2],
            prefix_len: 24,
            gateway_ip: None,
            mac_addr: [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01],
            random_seed: 0,
            https_port: 443,
            max_https_conns: DEFAULT_MAX_HTTPS_CONNS,
            max_handshakes: DEFAULT_MAX_HANDSHAKES,
            https_rx_buf: DEFAULT_HTTPS_RX_BUF,
            https_tx_buf: DEFAULT_HTTPS_TX_BUF,
            https_tx_buf_fast: 0,
            https_fast_tx_slots: 0,
            hygiene,
            app_config: AppConfig::default(),
            ticket_key: None,
            ticket_lifetime_secs: DEFAULT_TICKET_LIFETIME_SECS,
            renewal_policy: RenewalPolicy::default(),
            sntp_interval_ms: DEFAULT_SNTP_INTERVAL_MS,
            sntp_retry_ms: 5_000,
            heap_limit_bytes: DEFAULT_HEAP_LIMIT_BYTES,
            request_header_timeout_ms: DEFAULT_REQUEST_HEADER_TIMEOUT_MS,
            max_concurrent_large_streams: DEFAULT_MAX_CONCURRENT_LARGE_STREAMS,
            large_stream_hard_deadline_ms: DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS,
            large_stream_min_bps: DEFAULT_LARGE_STREAM_MIN_BPS,
            large_stream_grace_ms: DEFAULT_LARGE_STREAM_GRACE_MS,
            max_bulk_tx_bytes_per_tick: DEFAULT_MAX_BULK_TX_BYTES_PER_TICK,
        }
    }
}

impl BaoServerConfig {
    /// Compute adaptive post-TLS HTTP request header deadline (ms) based on HTTPS pool
    /// utilization (`OPT-1.2`): `request_header_timeout_ms` (`3_000 ms`) below `50%`,
    /// ramping linearly down to `min(request_header_timeout_ms, 1_000 ms)` at `>= 75%`.
    #[inline]
    pub fn adaptive_request_header_timeout_ms(&self, utilization_pct: u8) -> u64 {
        let low = self.request_header_timeout_ms;
        let high = low.min(DEFAULT_REQUEST_HEADER_TIMEOUT_HIGH_MS);
        let start = self.hygiene.tighten_start_pct;
        let full = self.hygiene.tighten_full_pct;
        if utilization_pct < start || low <= high {
            return low;
        }
        if utilization_pct >= full || full <= start {
            return high;
        }
        let span = (full - start) as u64;
        let offset = (utilization_pct - start) as u64;
        low - ((low - high) * offset) / span
    }

    /// Build a [`PoolConfig`] for the HTTPS TCP pool.
    pub fn https_pool_config(&self) -> PoolConfig {
        let num_sockets = self.max_https_conns.max(1);
        let mut hygiene = self.hygiene;
        if hygiene.max_pre_ch_slots == 0 && num_sockets >= 16 {
            hygiene.max_pre_ch_slots = (num_sockets / 4).min(self.max_handshakes.max(1));
        }
        PoolConfig {
            num_sockets,
            rx_buf_size: self.https_rx_buf.max(512),
            tx_buf_size: self.https_tx_buf.max(512),
            tx_buf_fast_bytes: self.https_tx_buf_fast,
            fast_tx_slots: self.https_fast_tx_slots,
            listen_port: self.https_port,
            local_ip: self.local_ip,
            prefix_len: self.prefix_len,
            gateway_ip: self.gateway_ip,
            mac_addr: self.mac_addr,
            random_seed: self.random_seed,
            hygiene,
        }
    }
}

impl core::fmt::Debug for BaoServerConfig {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("BaoServerConfig")
            .field("local_ip", &self.local_ip)
            .field("prefix_len", &self.prefix_len)
            .field("gateway_ip", &self.gateway_ip)
            .field("mac_addr", &self.mac_addr)
            .field("random_seed", &"[REDACTED]")
            .field("https_port", &self.https_port)
            .field("max_https_conns", &self.max_https_conns)
            .field("max_handshakes", &self.max_handshakes)
            .field(
                "ticket_key",
                &if self.ticket_key.is_some() {
                    "Some([REDACTED])"
                } else {
                    "None"
                },
            )
            .field("ticket_lifetime_secs", &self.ticket_lifetime_secs)
            .finish_non_exhaustive()
    }
}

impl Drop for BaoServerConfig {
    fn drop(&mut self) {
        if let Some(ref mut key) = self.ticket_key {
            tls_slim::sha256::zeroize(key);
        }
        // `W2A-05` / `W2B-07`: volatile in-place zeroization of `self.random_seed`.
        tls_slim::sha256::zeroize_u64(&mut self.random_seed);
    }
}

/// Summary returned by each non-blocking [`crate::BaoWebServer::poll_step`] tick.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct StepSummary {
    /// Number of raw L2 Ethernet frames pulled from `NetDevice` during this tick.
    pub frames_rx: u32,
    /// Hygiene sweep actions performed on the HTTPS pool.
    pub https_hygiene: HygieneSweepResult,
    /// Number of abandoned handshake BIO jobs cancelled during this tick.
    pub bio_jobs_cancelled: u32,
    /// Number of handshakes shed due to full handshake pool or `CryptoError::QueueFull`.
    pub handshakes_shed_step: u32,
    /// Number of TLS handshakes completed during this tick.
    pub handshakes_completed_step: u32,
    /// Number of HTTP requests dispatched (Port 443 + Port 80) during this tick.
    pub requests_dispatched_step: u32,
    /// Number of established connections aborted for post-TLS slowloris or empty-record floods (`F-05`).
    pub slowloris_aborted_step: u32,
    /// Number of port-443 sockets closed immediately by the `ClientHello` hook (0 crypto).
    pub client_hello_closed_step: u32,
    /// Number of large-stream requests shed with prebaked `503 Service Unavailable` (`SH-01`).
    pub large_streams_rejected_503_step: u32,
    /// Number of large TX streams aborted for slow-reader throughput floor or hard deadline (`SH-01`).
    pub large_streams_aborted_slow_step: u32,
    /// True if any network, crypto, or application progress occurred during this tick.
    pub made_progress: bool,
}
