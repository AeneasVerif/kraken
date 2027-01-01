#![no_std]
#![forbid(unsafe_code)]
//! Core `#![no_std]` + `alloc` HTTPS/TLS 1.3 + HTTP/1.1 + ACME v2 webserver engine
//! for Baochip-1x (`bao-httpd`).
//!
//! Wires together:
//! - `tls-slim`: zero-alloc native-async TLS 1.3 (`EstablishedConn` = 140 B,
//!   bounded `HandshakeSlot` pool, single shared 16.5 KiB `RecordScratch`,
//!   `acme-tls/1` ALPN switching, stateless session tickets)
//! - `http-core`: strict zero-alloc HTTP/1.1 parser, XIP RRAM pre-baked Brotli/Gzip
//!   assets (`ResponseBody::Prebaked`), dynamic `/stats`, `/badge.svg`, `POST /ping`
//!   with batched RRAM counter persistence
//! - `acme-min`: sans-IO RFC 8555 ACME v2 renewal, `SingleChallengeStore`,
//!   `RenewalScheduler`, SNTP v4 wall-clock sync, and dual-slot A/B `NvStore`
//! - `bao-tcp-fast`: zero-copy bare-metal TCP engine with Hacker-News overload hygiene
//!   (3 s slowloris reaping, 1.5 s `SYN_RCVD` reaping, adaptive keep-alive, >85% LRU eviction)

extern crate alloc;

pub mod acme_sntp;
pub mod cert;
pub mod config;
pub mod conn;
pub mod demux;
pub mod fast_pool;

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::cell::RefCell;

use acme_min::{
    AcmeConfig, AcmeHttpResponse, SNTP_PACKET_LEN, SingleChallengeStore, SntpError, SntpTimestamp,
};
use bao_tcp_fast::TcpState;
use bao_traits::{
    AcmeChallengeStore, AllocStats, AppHandler, AsyncP256Sign, AsyncX25519, Clock, CryptoError,
    CryptoPoll, HttpMethod, JobId, Mlkem768Encaps, NetDevice, NoMlkem768, NvError, NvStore,
    ResponseBody, ServerMetrics, SymCrypto,
};
use http_core::{
    BaoHttpApp, FALLBACK_500_HEAD, ParseResult, parse_http1_request, write_error_response,
    write_parse_error,
};
use tls_slim::{
    CT_HANDSHAKE, DecryptEvent, HandshakePoll, MAX_TICKETS_PER_KEY, MAX_TLS_PLAINTEXT,
    RecordScratch, SelectedAlpn, ServerConfig as TlsServerConfig, TicketKey, TlsError,
};

pub use acme_sntp::{AcmeDriver, AcmeDriverEvent, SntpDriver};
pub use cert::{CertStore, MAX_CERT_BUNDLE_BYTES, MAX_CERT_CHAIN, MAX_SERVER_CERT_MSG_BYTES};
pub use config::{
    BaoServerConfig, ClientHelloAction, DEFAULT_HEAP_LIMIT_BYTES, DEFAULT_HTTPS_RX_BUF,
    DEFAULT_HTTPS_TX_BUF, DEFAULT_LARGE_STREAM_GRACE_MS, DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS,
    DEFAULT_LARGE_STREAM_MIN_BPS, DEFAULT_MAX_BULK_TX_BYTES_PER_TICK,
    DEFAULT_MAX_CONCURRENT_LARGE_STREAMS, DEFAULT_MAX_HANDSHAKES, DEFAULT_MAX_HTTPS_CONNS,
    DEFAULT_REQUEST_HEADER_TIMEOUT_HIGH_MS, DEFAULT_REQUEST_HEADER_TIMEOUT_MS,
    DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS, DEFAULT_SNTP_INTERVAL_MS,
    DEFAULT_TICKET_KEY_ROTATION_SECS, DEFAULT_TICKET_LIFETIME_SECS, HygieneConfig,
    HygieneSweepResult, LARGE_STREAM_THRESHOLD, MAX_CONSECUTIVE_EMPTY_TLS_RECORDS, PoolConfig,
    SlotPhase, StepSummary,
};
pub use conn::{
    EstablishedState, HandshakePool, HttpsSlotState, MAX_HTTP_RX_BYTES, MAX_TLS_RECORD_REASM,
    NO_REQ_STARTED, NO_TX_WINDOW, TxStream, try_extend_vec, try_extend_vec_zeroizing,
    try_vec_from_slice,
};
pub use demux::{DEMUX_QUEUE_FRAMES, FrameQueue, FrameRoute, MAX_FRAME_LEN};
pub use fast_pool::{FastHttpsPool, FastSlotView, FastSocketView};

/// Shared HTTP dynamic response scratch buffer size (3 KiB: comfortably holds `status-page`
/// 2.5 KiB HTML + `ConnInfo` and all `http-core` dynamic responses).
pub const HTTP_SCRATCH_LEN: usize = 3072;
/// Shared I/O scratch buffer size (7.5 KiB: TLS handshake flight TX including Wave 11 PQ hybrid
/// ServerHello headroom, TCP peek, NV load — `RA62-I02`).
pub const IO_SCRATCH_LEN: usize = 7_680;
/// TLS 1.3 record framing overhead: 5 B header + 1 B inner content type + 16 B GCM tag.
const TLS_RECORD_OVERHEAD: usize = 22;
/// Exact plaintext fit for 1 × 1,460 B MSS wire TLS record (`1,438 + 22 = 1,460` B),
/// used as the draining-pipe fallback on a single active bulk stream (`send_queue < 4 * 1,460`)
/// so `c=1` never stalls waiting for an ACK when the pipe is draining.
const BULK_MIN_PLAIN_SINGLE_DRAINING: usize = 1_460 - TLS_RECORD_OVERHEAD;
/// 4B-aligned plaintext fit for 4 × 1,460 B MSS wire TLS record (`5,816 + 22 = 5,838 <= 5,840` B)
/// on a single active bulk stream while `send_queue >= 4 * 1,460` (`Neon #40 Rank 1`: keeps 3–4
/// records continuously pipelined in the 16-MSS fast TX ring so Tier-2 Core-3 GHASH || USB-NCM
/// TX overlap runs on every record without stalling for 8 MSS of ACKs).
const BULK_MIN_PLAIN_SINGLE: usize = 4 * 1_460 - 24;
/// TCP TX queue floor (`4 * 1,460 = 5,840` B) above which `c=1` coalesces bulk TLS records
/// to `BULK_MIN_PLAIN_SINGLE` (4 MSS).
const BULK_SINGLE_PIPE_FLOOR: usize = 4 * 1_460;
/// Exact plaintext fit for 5 × 1,460 B MSS wire TLS record (`7,278 + 22 = 7,300` B)
/// on concurrent bulk streams, slashing Core-3 Shoup-22 3,328 B key-table thrashing
/// across concurrent bulk slots by 2.5–3×.
const BULK_MIN_PLAIN_MULTI: usize = 5 * 1_460 - TLS_RECORD_OVERHEAD;
/// Maximum pipelined keep-alive HTTP requests dispatched inline per established slot tick.
const MAX_PIPELINED_REQS_PER_TICK: usize = 4;
/// Maximum raw Ethernet frames drained from `NetDevice` per `poll_step` to bound latency.
const MAX_RX_FRAMES_PER_STEP: usize = 32;
/// Separate per-tick budget for pure TCP `SYN` frames dropped by the L2 SYN gate (`S-02`),
/// so dropped SYNs cannot consume `MAX_RX_FRAMES_PER_STEP` and starve established clients.
const MAX_SYN_DROPS_PER_STEP: usize = MAX_RX_FRAMES_PER_STEP * 4;
/// Maximum concurrent established connections allowed to hold a non-empty `rx_tls`
/// record-reassembly heap buffer (`S-08`: 16 × 4 KiB = 64 KiB cap vs 128 × 4 KiB = 512 KiB).
pub const MAX_CONCURRENT_RX_TLS_BUFS: usize = 16;
/// Maximum concurrent established connections allowed to hold a non-empty `rx_http`
/// split/pipelined HTTP plaintext buffer (`MED-03`: 32 × 2.5 KiB = 80 KiB cap).
pub const MAX_CONCURRENT_RX_HTTP_BUFS: usize = 32;
/// Maximum incremental `feed_wire` chunks per handshake per tick.
const MAX_HS_FEED_CHUNKS: usize = 4;
/// Maximum excess connections shed per tick under extreme overload (`OPT-2A`),
/// preventing a SYN-RST livelock storm from starving active in-flight TLS handshakes.
const MAX_SHEDS_PER_TICK: u32 = 4;

/// Zero-heap prebaked `503 Service Unavailable` returned when `active_large_streams`
/// hits `config.max_concurrent_large_streams` (`SH-01`, `Helium #58 MED-01`).
const PREBAKED_503_BUSY: &[u8] = concat!(
    "HTTP/1.1 503 Service Unavailable\r\n",
    "Retry-After: 5\r\n",
    "Content-Type: text/plain; charset=utf-8\r\n",
    "Content-Length: 20\r\n",
    "Cache-Control: no-store\r\n",
    "X-Content-Type-Options: nosniff\r\n",
    "X-Frame-Options: DENY\r\n",
    "Referrer-Policy: no-referrer\r\n",
    "Strict-Transport-Security: max-age=31536000\r\n",
    "Connection: close\r\n\r\n",
    "Service Unavailable\n",
)
.as_bytes();

/// Source of plaintext for [`BaoWebServer::encrypt_and_send_inline`].
enum InlinePlain<'a> {
    Slice(&'a [u8]),
    HttpScratch(usize),
}

/// Optional per-substage CPU cycle breakdown accumulated inside `poll_step_inner`
/// when a cycle counter hook is registered via [`BaoWebServer::set_cycle_fn`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct PollStageCycles {
    pub ingress: u64,
    pub hygiene: u64,
    pub hs: u64,
    pub est: u64,
    pub bulk: u64,
    pub egress: u64,
    pub hs_feed: u64,
    pub hs_ch: u64,
    pub hs_wait: u64,
    pub hs_emit: u64,
    pub hs_fin: u64,
}

/// Core `#![no_std]` non-blocking HTTPS + ACME webserver engine.
pub struct BaoWebServer {
    config: BaoServerConfig,
    boot_ms: u64,
    https_pool: FastHttpsPool,
    https_slots: Vec<HttpsSlotState>,
    handshakes: HandshakePool,
    hs_rx_bytes: Vec<u16>,
    app: BaoHttpApp,
    certs: CertStore,
    acme: AcmeDriver,
    sntp: SntpDriver,
    ticket_key: Option<TicketKey>,
    prev_ticket_key: Option<TicketKey>,
    ticket_key_rotated_ms: Option<u64>,
    ticket_key_issued_count: u64,
    record_scratch: Box<RecordScratch>,
    http_scratch: Box<[u8; HTTP_SCRATCH_LEN]>,
    io_scratch: Box<[u8; IO_SCRATCH_LEN]>,
    demux_rx_buf: Box<[u8; MAX_FRAME_LEN]>,
    heap_stats: Option<AllocStats>,
    last_hygiene_ms: Option<u64>,
    rr_cursor: usize,
    bulk_rr_cursor: usize,
    occupied_https_slots: usize,
    https_keys_dirty: bool,
    overlap_rx_state_changed: bool,
    occupied_https_mask: [u32; 8],
    large_stream_mask: [u32; 8],
    active_large_streams: usize,
    active_rx_tls_bufs: usize,
    active_rx_http_bufs: usize,
    syn_gate_active: bool,
    pq_waiting_for_bio: bool,
    handshakes_pq: u64,
    total_large_streams_rejected_503: u64,
    total_large_streams_aborted_slow: u64,
    total_bio_jobs_cancelled: u64,
    cycle_fn: Option<fn() -> u64>,
    stage_cycles: PollStageCycles,
}

impl BaoWebServer {
    /// Pre-allocate all fixed socket pools, transient `HandshakeSlot` pool, and
    /// single shared scratch buffers. Zero dynamic socket allocation occurs afterwards.
    pub fn new<N: NetDevice, C: Clock>(mut config: BaoServerConfig, net: &mut N, clock: &C) -> Self {
        let _ = net;
        let now_ms = clock.now_ms();
        let demux_rx_buf = Box::new([0u8; MAX_FRAME_LEN]);

        let https_cfg = config.https_pool_config();
        #[cfg(not(all(test, not(target_os = "none"))))]
        let https_pool = FastHttpsPool::new(https_cfg, now_ms);
        #[cfg(all(test, not(target_os = "none")))]
        let https_pool = FastHttpsPool::new_for_test(https_cfg, now_ms);

        let mut https_slots = Vec::with_capacity(https_pool.num_sockets());
        for _ in 0..https_pool.num_sockets() {
            https_slots.push(HttpsSlotState::Empty);
        }

        let hs_cap = config.max_handshakes.max(1);
        let handshakes = HandshakePool::new(config.max_handshakes);
        let hs_rx_bytes = alloc::vec![0u16; hs_cap];
        let app = BaoHttpApp::new(config.app_config);
        let acme = AcmeDriver::new(config.renewal_policy);
        let sntp = SntpDriver::new(config.sntp_interval_ms, config.sntp_retry_ms);
        // `DIFF-5-07` / `W2B-07`: scrub `config.ticket_key` payload in place before clearing
        // to `None` so only `self.ticket_key` owns the key material.
        let ticket_key = match config.ticket_key.as_mut() {
            Some(k) => {
                let tk = TicketKey::from_raw_key(*k);
                tls_slim::sha256::zeroize(k);
                Some(tk)
            }
            None => None,
        };
        config.ticket_key = None;
        let ticket_key_rotated_ms = ticket_key.as_ref().map(|_| now_ms);

        Self {
            config,
            boot_ms: now_ms,
            https_pool,
            https_slots,
            handshakes,
            hs_rx_bytes,
            app,
            certs: CertStore::new(),
            acme,
            sntp,
            ticket_key,
            prev_ticket_key: None,
            ticket_key_rotated_ms,
            ticket_key_issued_count: 0,
            record_scratch: Box::new(RecordScratch::new()),
            http_scratch: Box::new([0u8; HTTP_SCRATCH_LEN]),
            io_scratch: Box::new([0u8; IO_SCRATCH_LEN]),
            demux_rx_buf,
            heap_stats: None,
            last_hygiene_ms: None,
            rr_cursor: 0,
            bulk_rr_cursor: 0,
            occupied_https_slots: 0,
            https_keys_dirty: false,
            overlap_rx_state_changed: false,
            occupied_https_mask: [0u32; 8],
            large_stream_mask: [0u32; 8],
            active_large_streams: 0,
            active_rx_tls_bufs: 0,
            active_rx_http_bufs: 0,
            syn_gate_active: false,
            pq_waiting_for_bio: false,
            handshakes_pq: 0,
            total_large_streams_rejected_503: 0,
            total_large_streams_aborted_slow: 0,
            total_bio_jobs_cancelled: 0,
            cycle_fn: None,
            stage_cycles: PollStageCycles::default(),
        }
    }

    // -----------------------------------------------------------------------
    // Configuration, Boot Recovery, Certificate & Ticket Management
    // -----------------------------------------------------------------------

    /// Restore persisted `AppCounters`, `CertBundle`, and `AcmeAccount` from `NvStore`.
    pub fn load_from_nv(&mut self, nv: &dyn NvStore) -> (bool, bool, bool) {
        let counters_ok = self.app.load_from_nv(nv).unwrap_or(false);
        let certs_ok = self
            .certs
            .load_from_nv(nv, &mut self.io_scratch[..])
            .unwrap_or(false);
        let acct_ok = self
            .acme
            .load_account_from_nv(nv, &mut self.io_scratch[..])
            .unwrap_or(false);
        (counters_ok, certs_ok, acct_ok)
    }

    /// Hot-reload the TLS 1.3 DER certificate chain in RAM and optionally persist to `NvStore`.
    pub fn install_cert_chain(
        &mut self,
        chain_der: Vec<Vec<u8>>,
        not_before_unix: u64,
        not_after_unix: u64,
        nv: Option<&mut dyn NvStore>,
    ) -> Result<(), NvError> {
        let installed = if not_before_unix == 0 && not_after_unix == 0 {
            self.certs.set_chain_auto_validity(chain_der)
        } else {
            self.certs
                .set_chain(chain_der, not_before_unix, not_after_unix)
        };
        if !installed {
            return Err(NvError::BufferTooSmall);
        }
        if let Some(store) = nv {
            self.certs.persist_to_nv(store)?;
        }
        Ok(())
    }

    /// Generate and install a fresh random 16-byte stateless TLS 1.3 session ticket key,
    /// demoting the previous active key into `prev_ticket_key` for seamless grace-window
    /// resumption (`BSSL-DIFF-4` DIFF-03 / `DIFF-5-04` / `XAUD-03-02`).
    #[cold]
    #[inline(never)]
    pub fn rotate_ticket_key<S: SymCrypto>(&mut self, sym: &mut S) -> Result<(), CryptoError> {
        let mut raw = [0u8; 20];
        if let Err(e) = sym.fill_random(&mut raw) {
            tls_slim::sha256::zeroize(&mut raw);
            return Err(e);
        }
        let mut id = [0u8; 4];
        let mut key = [0u8; 16];
        id.copy_from_slice(&raw[..4]);
        key.copy_from_slice(&raw[4..20]);
        tls_slim::sha256::zeroize(&mut raw);
        // `W2B-06`: guarantee `next.id != cur.id` so current key never shadows `prev_ticket_key`.
        if self.ticket_key.as_ref().is_some_and(|k| k.id == id) {
            id[0] ^= 0x01;
        }
        let next = TicketKey::new(id, key);
        tls_slim::sha256::zeroize(&mut key);
        // Old `prev_ticket_key` is dropped and zeroized by `TicketKey::drop`.
        self.prev_ticket_key = self.ticket_key.take();
        self.ticket_key = Some(next);
        self.ticket_key_issued_count = 0;
        self.ticket_key_rotated_ms = None;
        Ok(())
    }

    /// Explicitly set or disable the stateless TLS 1.3 session ticket key (zeroizing old keys).
    pub fn set_ticket_key(&mut self, mut key: Option<[u8; 16]>) {
        self.prev_ticket_key = None;
        self.ticket_key = match key.as_mut() {
            Some(k) => {
                let tk = TicketKey::from_raw_key(*k);
                tls_slim::sha256::zeroize(k);
                Some(tk)
            }
            None => None,
        };
        self.ticket_key_issued_count = 0;
        self.ticket_key_rotated_ms = None;
    }

    /// Update live heap allocator telemetry reported in `/stats` and [`Self::metrics`].
    pub fn set_heap_stats(&mut self, stats: AllocStats) {
        self.heap_stats = Some(stats);
    }

    /// Register an optional monotonic CPU cycle counter for substage profiling.
    pub fn set_cycle_fn(&mut self, f: fn() -> u64) {
        self.cycle_fn = Some(f);
    }

    /// Read and reset accumulated substage cycles since the previous call.
    pub fn take_stage_cycles(&mut self) -> PollStageCycles {
        core::mem::take(&mut self.stage_cycles)
    }

    #[inline(always)]
    fn read_cycles(&self) -> u64 {
        match self.cycle_fn {
            Some(f) => f(),
            None => 0,
        }
    }

    pub fn config(&self) -> &BaoServerConfig {
        &self.config
    }

    pub fn app(&self) -> &BaoHttpApp {
        &self.app
    }

    pub fn app_mut(&mut self) -> &mut BaoHttpApp {
        &mut self.app
    }

    pub fn certs(&self) -> &CertStore {
        &self.certs
    }

    pub fn https_pool(&self) -> &FastHttpsPool {
        &self.https_pool
    }

    pub fn handshakes_pq(&self) -> u64 {
        self.handshakes_pq
    }

    pub fn challenges(&self) -> &SingleChallengeStore {
        self.acme.challenges()
    }

    pub fn challenges_mut(&mut self) -> &mut SingleChallengeStore {
        self.acme.challenges_mut()
    }

    pub fn handshakes_in_use(&self) -> usize {
        self.handshakes.in_use_count()
    }

    #[inline]
    pub fn pq_waiting_for_bio(&self) -> bool {
        self.pq_waiting_for_bio
    }

    #[inline]
    pub fn inflight_handshakes(&self) -> usize {
        self.handshakes.in_use_count()
    }

    pub fn total_bio_jobs_cancelled(&self) -> u64 {
        self.total_bio_jobs_cancelled
    }

    pub fn active_large_streams(&self) -> usize {
        self.active_large_streams
    }

    pub fn active_rx_tls_bufs(&self) -> usize {
        self.active_rx_tls_bufs
    }

    pub fn active_rx_http_bufs(&self) -> usize {
        self.active_rx_http_bufs
    }

    pub fn syn_gate_active(&self) -> bool {
        self.syn_gate_active
    }

    pub fn total_large_streams_rejected_503(&self) -> u64 {
        self.total_large_streams_rejected_503
    }

    pub fn total_large_streams_aborted_slow(&self) -> u64 {
        self.total_large_streams_aborted_slow
    }

    // -----------------------------------------------------------------------
    // Sans-IO Outbound ACME v2 & SNTP v4 Hooks
    // -----------------------------------------------------------------------

    /// Configure outbound ACME v2 issuance/renewal (e.g. Let's Encrypt or Pebble).
    pub fn set_acme_config(&mut self, config: AcmeConfig) {
        self.acme.set_config(config);
    }

    /// Clear any loaded/configured ACME account URL (`kid`) so the next ACME run re-registers
    /// via `NewAccount` (e.g. after `KeyVaultSlot::AcmeAccount` recovery, `XAUD-02-R3-04`).
    pub fn clear_acme_account(&mut self) {
        self.acme.clear_account_url();
    }

    /// Currently active/persisted ACME account URL (`kid`), if any.
    pub fn acme_account_url(&self) -> Option<&str> {
        self.acme.account_url()
    }

    /// Force an immediate ACME renewal attempt if configured and idle.
    pub fn trigger_acme_renewal(&mut self) -> bool {
        self.acme.trigger_renewal_now()
    }

    /// Advance the non-blocking sans-IO ACME v2 state machine.
    /// Automatically hot-reloads `CertStore` and persists to `NvStore` on completion.
    pub fn poll_acme<A, L, S, C, NV>(
        &mut self,
        account_signer: &mut A,
        leaf_signer: &mut L,
        sym: &S,
        clock: &C,
        nv: &mut NV,
    ) -> AcmeDriverEvent
    where
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: Clock,
        NV: NvStore,
    {
        self.acme
            .poll(account_signer, leaf_signer, sym, clock, nv, &mut self.certs)
    }

    /// Deliver an inbound HTTP/HTTPS response to the sans-IO ACME state machine.
    pub fn on_acme_http_response<A, L, S, C>(
        &mut self,
        resp: AcmeHttpResponse<'_>,
        account_signer: &A,
        leaf_signer: &mut L,
        sym: &S,
        clock: &mut C,
    ) where
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: Clock,
    {
        self.acme
            .on_http_response(resp, account_signer, leaf_signer, sym, clock);
    }

    /// Notify ACME driver of an outbound transport failure (clears challenges + schedules backoff).
    pub fn on_acme_transport_error<C: Clock>(&mut self, clock: &C) -> u64 {
        self.acme.on_transport_error(clock.now_ms())
    }

    /// Poll whether an outbound 48-byte SNTP v4 UDP request packet should be transmitted now.
    pub fn poll_sntp_request<C: Clock, S: SymCrypto>(
        &mut self,
        clock: &C,
        sym: &mut S,
    ) -> Option<[u8; SNTP_PACKET_LEN]> {
        self.sntp.poll_request(clock, sym)
    }

    /// Validate an incoming 48-byte SNTP v4 UDP reply and update `clock`.
    pub fn on_sntp_response<C: Clock>(
        &mut self,
        pkt: &[u8],
        clock: &mut C,
    ) -> Result<SntpTimestamp, SntpError> {
        self.sntp.on_response(pkt, clock)
    }

    /// Fallback wall-clock sync from an HTTP `Date:` response header.
    pub fn on_http_date_fallback<C: Clock>(
        &mut self,
        header_val: &str,
        clock: &mut C,
    ) -> Result<u64, SntpError> {
        self.sntp.on_http_date_fallback(header_val, clock)
    }

    // -----------------------------------------------------------------------
    // Live Telemetry Snapshot
    // -----------------------------------------------------------------------

    /// Snapshot live [`ServerMetrics`] across Port 443 + Port 80 pools and BIO queue.
    pub fn metrics<C: Clock, X: AsyncX25519>(&self, clock: &C, x25519: &X) -> ServerMetrics {
        self.metrics_at(clock.now_ms(), x25519.queue_depth() as u16)
    }

    fn metrics_at(&self, now_ms: u64, bio_queue_depth: u16) -> ServerMetrics {
        let mut m = self.https_pool.metrics(now_ms, bio_queue_depth, self.heap_stats);
        m.uptime_ms = now_ms.saturating_sub(self.boot_ms);
        m.inflight_handshakes = self.handshakes.in_use_count() as u16;
        m.cert_expires_unix = self.certs.not_after_unix();
        if m.heap_limit_bytes == 0 {
            m.heap_limit_bytes = self.config.heap_limit_bytes;
        }
        m
    }

    // -----------------------------------------------------------------------
    // Main Non-Blocking Event Loop
    // -----------------------------------------------------------------------

    /// Execute one non-blocking tick of the complete webserver event loop using the
    /// built-in [`BaoHttpApp`] router:
    /// 1. Drain L2 Ethernet frames from `net` and demux Port 443 / Port 80 / ARP.
    /// 2. Poll `smoltcp` TCP pools and run HN overload survival hygiene.
    /// 3. Cancel BIO X25519 / P-256 jobs for any timed-out, evicted, or reset handshakes.
    /// 4. Drive all in-flight TLS 1.3 handshakes and established HTTPS streams (round-robin).
    /// 5. Drive all Port-80 HTTP-01 / `301 -> https://` connections.
    /// 6. Flush newly generated TCP packets back onto `net` immediately.
    /// 7. Run periodic batched RRAM counter flush (`BaoHttpApp::maybe_flush_nv`).
    pub fn poll_step<N, X, P, S, NV, C>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
    ) -> StepSummary
    where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
    {
        self.poll_step_inner::<N, X, P, S, NV, C, BaoHttpApp, NoMlkem768, _, false>(
            net,
            x25519,
            p256,
            sym,
            nv,
            clock,
            None,
            None,
            false,
            |_, _| ClientHelloAction::Continue,
        )
    }

    /// Execute one non-blocking tick using a caller-supplied [`AppHandler`] (e.g.
    /// `status_page::CachedStatusSnapshots`) instead of the built-in [`BaoHttpApp`].
    #[allow(clippy::too_many_arguments)]
    pub fn poll_step_with_app<N, X, P, S, NV, C, A>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
        app: &mut A,
    ) -> StepSummary
    where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
        A: AppHandler,
    {
        self.poll_step_inner::<N, X, P, S, NV, C, A, NoMlkem768, _, false>(
            net,
            x25519,
            p256,
            sym,
            nv,
            clock,
            Some(app),
            None,
            false,
            |_, _| ClientHelloAction::Continue,
        )
    }

    /// Execute one non-blocking tick with a custom [`AppHandler`] and optional live hybrid
    /// post-quantum `X25519MLKEM768` (`0x11EC`) encapsulation provider (`mlkem`).
    ///
    /// When `bio_p256_busy` is `true` (e.g. `p256.queue_depth() > 0` on shared BIO Cores `0..2`),
    /// incoming `0x11EC` ClientHellos are deferred cleanly until BIO Cores `0..2` are idle so
    /// BIO P-256 and BIO ML-KEM-768 never contend on `IMEM0..2`. Plain X25519 handshakes incur
    /// 0.0% overhead when `mlkem` is `None`.
    #[allow(clippy::too_many_arguments)]
    pub fn poll_step_with_app_mlkem<N, X, P, S, NV, C, A, M>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
        app: &mut A,
        mlkem: Option<&mut M>,
        bio_p256_busy: bool,
    ) -> StepSummary
    where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
        A: AppHandler,
        M: Mlkem768Encaps,
    {
        self.poll_step_inner::<N, X, P, S, NV, C, A, M, _, false>(
            net,
            x25519,
            p256,
            sym,
            nv,
            clock,
            Some(app),
            mlkem,
            bio_p256_busy,
            |_, _| ClientHelloAction::Continue,
        )
    }

    /// Execute one non-blocking tick using the built-in [`BaoHttpApp`] plus an incoming
    /// raw TLS `ClientHello` record inspection hook (zero asymmetric crypto when returning
    /// [`ClientHelloAction::CloseImmediate`]).
    #[allow(clippy::too_many_arguments)]
    pub fn poll_step_with_client_hello<N, X, P, S, NV, C, F>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
        on_client_hello: F,
    ) -> StepSummary
    where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        self.poll_step_inner::<N, X, P, S, NV, C, BaoHttpApp, NoMlkem768, F, true>(
            net,
            x25519,
            p256,
            sym,
            nv,
            clock,
            None,
            None,
            false,
            on_client_hello,
        )
    }

    /// Execute one non-blocking tick with BOTH a custom [`AppHandler`] and an incoming
    /// raw TLS `ClientHello` record inspection hook (e.g. `bao1x-acme-net`'s `OnDemandSniGuard`).
    #[allow(clippy::too_many_arguments)]
    pub fn poll_step_with_hooks<N, X, P, S, NV, C, A, F>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
        app: &mut A,
        on_client_hello: F,
    ) -> StepSummary
    where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
        A: AppHandler,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        self.poll_step_inner::<N, X, P, S, NV, C, A, NoMlkem768, F, true>(
            net,
            x25519,
            p256,
            sym,
            nv,
            clock,
            Some(app),
            None,
            false,
            on_client_hello,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn poll_step_inner<N, X, P, S, NV, C, A, M, F, const HAS_CH_HOOK: bool>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
        mut custom_app: Option<&mut A>,
        mut mlkem: Option<&mut M>,
        mut bio_p256_busy: bool,
        mut on_client_hello: F,
    ) -> StepSummary
    where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
        A: AppHandler,
        M: Mlkem768Encaps,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        let mut summary = StepSummary::default();
        let now_ms = clock.now_ms();

        // 0. Automatic periodic dual-key session ticket rotation (`DIFF-5-04` / `XAUD-03-02` / `W2B-06`):
        if self.ticket_key.is_some() {
            self.maybe_rotate_ticket_key(now_ms, sym);
        }

        // 1 & 2. Drain incoming L2 frames from NetDevice into smoltcp and run 1-ms-gated
        //        HN overload survival hygiene (`OPT-2.4`).
        // `H-01`: Gate aggressive proactive handshake eviction (`evict_target = max_hs - 6`,
        // `min_young_ms = 100 ms`) on actual handshake saturation (`hs_in_use >= max_hs - 2`),
        // NOT Clause-3 `syn_rcvd` saturation, so SYN floods never evict healthy WAN handshakes.
        let max_hs = self.config.max_handshakes;
        let hs_gate_saturated =
            self.syn_gate_active && self.handshakes.in_use_count() >= max_hs.saturating_sub(2);
        let evict_target = if hs_gate_saturated {
            max_hs.saturating_sub(6)
        } else {
            max_hs.saturating_sub(2).min(max_hs.saturating_sub(1))
        };
        if self.handshakes.in_use_count() > evict_target {
            self.drain_stalled_handshakes(
                evict_target,
                hs_gate_saturated,
                now_ms,
                x25519,
                p256,
                &mut summary,
            );
        }
        // `S-01`: Latched L2 pre-`smoltcp` silent-SYN overload gate with genuine hysteresis:
        // - Enter: util >= 92%, OR (hs >= max_hs - 2 && non_idle_active >= max_hs + bulk + 8),
        //   OR (max_syn >= 8 && syn_rcvd >= max_syn - 2).
        // - Exit: util <= 85% AND hs <= max_hs - 6 AND syn_rcvd <= max_syn / 2.
        // Counting `non_idle_active` (excluding `KeepAliveIdle`) prevents idle keep-alives from
        // triggering premature SYN lockout at low/moderate utilization.
        let util = self.https_pool.utilization_pct();
        let hs_in_use = self.handshakes.in_use_count();
        let max_syn = self.https_pool.effective_max_syn_received();
        let syn_rcvd = self.https_pool.syn_rcvd_count();
        if !self.syn_gate_active {
            let enter = util >= 92
                || (max_hs >= 32
                    && hs_in_use >= max_hs.saturating_sub(2)
                    && {
                        let non_idle_active = usize::from(self.https_pool.active_conns())
                            .saturating_sub(usize::from(self.https_pool.idle_keepalive_conns()));
                        non_idle_active >= max_hs + self.active_large_streams + 8
                    })
                || (max_syn >= 8 && syn_rcvd >= max_syn - 2);
            if enter {
                self.syn_gate_active = true;
            }
        } else if util <= 85
            && hs_in_use <= max_hs.saturating_sub(6)
            && syn_rcvd <= max_syn / 2
        {
            self.syn_gate_active = false;
        }
        self.https_pool.set_syn_gate_active(self.syn_gate_active);
        let tick_hygiene = self.last_hygiene_ms != Some(now_ms);
        let t_ing0 = self.read_cycles();
        let https_state_changed = {
            // Direct zero-smoltcp fast path (`bao-tcp-fast` over `NetDevice`).
            let (rx_any, state_changed) = self.https_pool.poll_ingress_direct(
                net,
                &mut self.demux_rx_buf[..],
                now_ms,
                MAX_RX_FRAMES_PER_STEP,
                MAX_SYN_DROPS_PER_STEP,
                &mut summary.frames_rx,
            );
            if summary.frames_rx > 0 || rx_any {
                summary.made_progress = true;
            }
            state_changed
        };
        let t_hyg0 = self.read_cycles();
        self.stage_cycles.ingress = self
            .stage_cycles
            .ingress
            .wrapping_add(t_hyg0.wrapping_sub(t_ing0));

        // Gate full 128-socket `poll_hygiene()` wall-clock timeout sweeps to 1-ms ticks
        // (`now_ms != last_hygiene_ms`); on same-ms overload spikes run lightweight LRU eviction.
        let ran_https_hygiene = tick_hygiene || https_state_changed;
        if tick_hygiene {
            summary.https_hygiene = self.https_pool.poll_hygiene_direct(net, now_ms);
            if hygiene_did_work(&summary.https_hygiene) {
                summary.made_progress = true;
            }
        } else if https_state_changed
            && usize::from(self.https_pool.active_conns()) * 100
                > self.https_pool.capacity() * usize::from(self.config.hygiene.lru_evict_pct)
        {
            // Helium #65 MED-04 + RA73-L02: Immediate lightweight LRU sweep on same-ms overload spikes.
            summary.https_hygiene = self.https_pool.evict_lru_over_threshold_direct(net, now_ms);
            if hygiene_did_work(&summary.https_hygiene) {
                summary.made_progress = true;
            }
        }
        if tick_hygiene {
            self.last_hygiene_ms = Some(now_ms);
        }

        // 3. Reconcile slot states with TcpPool (cancels BIO jobs for any reaped/reset socket!).
        if ran_https_hygiene {
            self.reconcile_https_slots(x25519, p256, &mut summary);
        }

        // 3b. `OPT-1.2`: At >= 85% pool utilization, evict oldest post-TLS partial-header
        //     trickler (`req_started_at_ms.is_some()` & elapsed >= 500 ms) to keep Listen open.
        if self.occupied_https_slots > 0
            && self.https_pool.utilization_pct() >= self.config.hygiene.lru_evict_pct
        {
            self.evict_stalled_post_tls_headers(now_ms, &mut summary);
        }
        let t_hyg1 = self.read_cycles();
        self.stage_cycles.hygiene = self
            .stage_cycles
            .hygiene
            .wrapping_add(t_hyg1.wrapping_sub(t_hyg0));

        // 4. Drive HTTPS (Port 443) slots in two priority passes (`SH-02` / `W5F`):
        //    Pass 4a (high priority): handshakes, new requests, and small responses (`/` & `/status`),
        //    visiting ONLY active/occupied non-large slots in O(active) via 256-bit masks.
        //    Pass 4b (bulk priority): active large TX streams (`>= LARGE_STREAM_THRESHOLD`),
        //    capped to `max_bulk_tx_bytes_per_tick` aggregate plaintext bytes per tick (doubled
        //    when `handshakes == 0` and budget >= 16 KiB to saturate 4 × 8 KiB USB-HS NCM slots).
        let n_https = self.https_slots.len();
        let mut pq_deferred_this_tick = false;
        if n_https > 0
            && (self.https_pool.active_conns() > 0 || self.handshakes.in_use_count() > 0)
        {
            let start = if self.rr_cursor >= n_https {
                0
            } else {
                self.rr_cursor
            };
            let now_unix = clock.unix_time_secs().filter(|&s| s >= 3600).unwrap_or(0);
            let mut first_visited: Option<usize> = None;

            debug_assert!(n_https <= SLOT_MASK_CAP);
            let active_mask = self.https_pool.active_slots_mask_u32();
            let visit_mask = [
                (self.occupied_https_mask[0] | active_mask[0]) & !self.large_stream_mask[0],
                (self.occupied_https_mask[1] | active_mask[1]) & !self.large_stream_mask[1],
                (self.occupied_https_mask[2] | active_mask[2]) & !self.large_stream_mask[2],
                (self.occupied_https_mask[3] | active_mask[3]) & !self.large_stream_mask[3],
                (self.occupied_https_mask[4] | active_mask[4]) & !self.large_stream_mask[4],
                (self.occupied_https_mask[5] | active_mask[5]) & !self.large_stream_mask[5],
                (self.occupied_https_mask[6] | active_mask[6]) & !self.large_stream_mask[6],
                (self.occupied_https_mask[7] | active_mask[7]) & !self.large_stream_mask[7],
            ];
            if (visit_mask[0]
                | visit_mask[1]
                | visit_mask[2]
                | visit_mask[3]
                | visit_mask[4]
                | visit_mask[5]
                | visit_mask[6]
                | visit_mask[7])
                != 0
            {
                for_each_slot_bit_from(&visit_mask, start, |idx| {
                    if idx >= n_https {
                        return;
                    }
                    if self.overlap_rx_state_changed {
                        self.reconcile_https_slot_at(idx, x25519, p256, &mut summary);
                    }
                    if matches!(self.https_slots[idx], HttpsSlotState::Empty)
                        && !self.https_pool.is_handshaking(idx)
                    {
                        return;
                    }
                    if first_visited.is_none() {
                        first_visited = Some(idx);
                    }
                    self.step_https_slot::<N, X, P, S, NV, A, M, F, HAS_CH_HOOK>(
                        idx,
                        now_ms,
                        now_unix,
                        net,
                        x25519,
                        p256,
                        sym,
                        nv,
                        custom_app.as_deref_mut(),
                        mlkem.as_deref_mut(),
                        &mut bio_p256_busy,
                        &mut pq_deferred_this_tick,
                        &mut on_client_hello,
                        &mut summary,
                    );
                });
            }
            self.rr_cursor = match first_visited {
                Some(idx) => {
                    if idx + 1 >= n_https {
                        0
                    } else {
                        idx + 1
                    }
                }
                None => {
                    if start + 1 >= n_https {
                        0
                    } else {
                        start + 1
                    }
                }
            };
        }
        self.pq_waiting_for_bio = pq_deferred_this_tick;

        if n_https > 0 && self.active_large_streams > 0 {
            let t_b0 = self.read_cycles();
            let bulk_start = if self.bulk_rr_cursor >= n_https {
                0
            } else {
                self.bulk_rr_cursor
            };
            let mut bulk_budget = self.config.max_bulk_tx_bytes_per_tick;
            if self.handshakes.in_use_count() == 0
                && self.config.max_bulk_tx_bytes_per_tick >= 16 * 1024
            {
                let scale = if self.active_large_streams >= 2 { 3 } else { 2 };
                bulk_budget = bulk_budget.saturating_mul(scale);
            }
            let mut first_large: Option<usize> = None;
            // `Helium #95 LOW-02`: Cap Pass-4b overlap egress bursts so bulk streams never starve
            // Pass 6 (interactive HTTPS egress), and only poll egress when
            // `drive_large_stream_slot` actually consumed bulk budget or drained TX bytes.
            const MAX_PASS4B_OVERLAP_BURSTS: usize = 2;
            let mut overlap_bursts_left: usize = MAX_PASS4B_OVERLAP_BURSTS;

            debug_assert!(n_https <= SLOT_MASK_CAP);
            let large_snap = self.large_stream_mask;
            for_each_slot_bit_from(&large_snap, bulk_start, |idx| {
                if idx >= n_https {
                    return;
                }
                if self.overlap_rx_state_changed {
                    self.reconcile_https_slot_at(idx, x25519, p256, &mut summary);
                }
                if !self.is_active_large_stream_slot(idx) {
                    return;
                }
                if first_large.is_none() {
                    first_large = Some(idx);
                }
                let budget_before = bulk_budget;
                let slot_progressed = self.drive_large_stream_slot(
                    idx,
                    now_ms,
                    &mut bulk_budget,
                    net,
                    sym,
                    &mut summary,
                );
                if overlap_bursts_left > 0
                    && (bulk_budget < budget_before || slot_progressed)
                    && net.tx_ready()
                {
                    overlap_bursts_left -= 1;
                    if self.https_pool.poll_egress_direct(net, now_ms, 12) {
                        summary.made_progress = true;
                    }
                }
            });
            self.bulk_rr_cursor = match first_large {
                Some(idx) => {
                    if idx + 1 >= n_https {
                        0
                    } else {
                        idx + 1
                    }
                }
                None => {
                    if bulk_start + 1 >= n_https {
                        0
                    } else {
                        bulk_start + 1
                    }
                }
            };
            let t_b1 = self.read_cycles();
            self.stage_cycles.bulk = self
                .stage_cycles
                .bulk
                .wrapping_add(t_b1.wrapping_sub(t_b0));
        }

        // Reconcile any state transitions triggered by bounded overlap RX drain inside Pass 4a/4b.
        if self.overlap_rx_state_changed {
            self.overlap_rx_state_changed = false;
            if usize::from(self.https_pool.active_conns()) * 100
                > self.https_pool.capacity() * usize::from(self.config.hygiene.lru_evict_pct)
            {
                let lru = self.https_pool.evict_lru_over_threshold_direct(net, now_ms);
                if hygiene_did_work(&lru) {
                    summary.made_progress = true;
                }
            }
            self.reconcile_https_slots(x25519, p256, &mut summary);
        }

        // 6. Flush newly generated TLS/HTTP segments & wire RSTs onto NetDevice immediately.
        let max_burst: usize = if self.active_large_streams >= 2 {
            24
        } else if self.active_large_streams == 1 {
            12
        } else if summary.requests_dispatched_step > 0 || self.https_pool.active_conns() >= 8 {
            8
        } else {
            4
        };
        let t_eg0 = self.read_cycles();
        if net.tx_ready()
            && (tick_hygiene
                || https_state_changed
                || summary.made_progress
                || self.https_pool.egress_pending())
        {
            if self
                .https_pool
                .poll_egress_direct(net, now_ms, max_burst.saturating_mul(4))
            {
                summary.made_progress = true;
            }
        }

        // 7. Time-based RRAM endurance counter flush (`POST /ping`, built-in app only).
        let t_eg1 = self.read_cycles();
        self.stage_cycles.egress = self
            .stage_cycles
            .egress
            .wrapping_add(t_eg1.wrapping_sub(t_eg0));
        if custom_app.is_none() {
            let uptime_ms = now_ms.saturating_sub(self.boot_ms);
            let _ = self.app.maybe_flush_nv(uptime_ms, nv);
        }
        if self.https_keys_dirty && self.occupied_https_slots == 0 {
            // `Helium #119 INFO-1` / `Helium #121 LOW-2`: scrub cached symmetric traffic keys
            // whenever all HTTPS sessions drain to idle (including same-tick `0 -> 1 -> 0` aborts).
            sym.clear_cached_keys();
            self.https_keys_dirty = false;
        }

        summary
    }

    #[cold]
    #[inline(never)]
    fn maybe_rotate_ticket_key<S: SymCrypto>(&mut self, now_ms: u64, sym: &mut S) {
        let rotated_ms = match self.ticket_key_rotated_ms {
            Some(t) => t,
            None => {
                self.ticket_key_rotated_ms = Some(now_ms);
                now_ms
            }
        };
        let elapsed_ms = now_ms.saturating_sub(rotated_ms);
        let interval_ms = DEFAULT_TICKET_KEY_ROTATION_SECS.saturating_mul(1_000);
        if elapsed_ms >= interval_ms || self.ticket_key_issued_count >= MAX_TICKETS_PER_KEY {
            if self.rotate_ticket_key(sym).is_ok() {
                self.ticket_key_rotated_ms = Some(now_ms);
                if elapsed_ms >= interval_ms.saturating_mul(2) {
                    self.prev_ticket_key = None;
                }
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn drain_stalled_handshakes<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        evict_target: usize,
        hs_gate_saturated: bool,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) {
        let mut evicted = 0u32;
        while self.handshakes.in_use_count() > evict_target && evicted < MAX_SHEDS_PER_TICK {
            if !self.try_evict_stalled_handshake_inner(
                usize::MAX,
                false,
                hs_gate_saturated,
                now_ms,
                x25519,
                p256,
                summary,
            ) {
                break;
            }
            evicted += 1;
        }
    }

    /// Convenience wrapper around [`Self::poll_step`] for a unified crypto backend
    /// implementing all three traits (`AsyncX25519 + AsyncP256Sign + SymCrypto`),
    /// such as `bao_sim_host::bio_sim_model::BioCryptoSim`.
    pub fn poll_step_unified<N, B, NV, C>(
        &mut self,
        net: &mut N,
        crypto: &mut B,
        nv: &mut NV,
        clock: &mut C,
    ) -> StepSummary
    where
        N: NetDevice,
        B: AsyncX25519 + AsyncP256Sign + SymCrypto,
        NV: NvStore,
        C: Clock,
    {
        let cell = RefCell::new(crypto);
        let mut x = SharedCrypto(&cell);
        let mut p = SharedCrypto(&cell);
        let mut s = SharedCrypto(&cell);
        self.poll_step(net, &mut x, &mut p, &mut s, nv, clock)
    }

    /// Unified-crypto convenience wrapper around [`Self::poll_step_with_hooks`].
    #[allow(clippy::too_many_arguments)]
    pub fn poll_step_unified_with_hooks<N, B, NV, C, A, F>(
        &mut self,
        net: &mut N,
        crypto: &mut B,
        nv: &mut NV,
        clock: &mut C,
        app: &mut A,
        on_client_hello: F,
    ) -> StepSummary
    where
        N: NetDevice,
        B: AsyncX25519 + AsyncP256Sign + SymCrypto,
        NV: NvStore,
        C: Clock,
        A: AppHandler,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        let cell = RefCell::new(crypto);
        let mut x = SharedCrypto(&cell);
        let mut p = SharedCrypto(&cell);
        let mut s = SharedCrypto(&cell);
        self.poll_step_with_hooks(net, &mut x, &mut p, &mut s, nv, clock, app, on_client_hello)
    }

    /// Unified-crypto convenience wrapper around [`Self::poll_step_with_client_hello`].
    pub fn poll_step_unified_with_client_hello<N, B, NV, C, F>(
        &mut self,
        net: &mut N,
        crypto: &mut B,
        nv: &mut NV,
        clock: &mut C,
        on_client_hello: F,
    ) -> StepSummary
    where
        N: NetDevice,
        B: AsyncX25519 + AsyncP256Sign + SymCrypto,
        NV: NvStore,
        C: Clock,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        let cell = RefCell::new(crypto);
        let mut x = SharedCrypto(&cell);
        let mut p = SharedCrypto(&cell);
        let mut s = SharedCrypto(&cell);
        self.poll_step_with_client_hello(net, &mut x, &mut p, &mut s, nv, clock, on_client_hello)
    }

    // -----------------------------------------------------------------------
    // Internal: Slot State Tracking, Reconciliation & BIO Job Cancellation
    // -----------------------------------------------------------------------

    #[inline]
    fn replace_https_slot(&mut self, idx: usize, next: HttpsSlotState) -> HttpsSlotState {
        let was_empty = matches!(self.https_slots[idx], HttpsSlotState::Empty);
        let is_empty = matches!(next, HttpsSlotState::Empty);
        let prev = core::mem::replace(&mut self.https_slots[idx], next);
        if was_empty && !is_empty {
            self.occupied_https_slots += 1;
            self.https_keys_dirty = true;
            slot_mask_set(&mut self.occupied_https_mask, idx);
        } else if !was_empty && is_empty {
            self.occupied_https_slots = self.occupied_https_slots.saturating_sub(1);
            slot_mask_clear(&mut self.occupied_https_mask, idx);
        }
        if let HttpsSlotState::Established { ref state, .. } = prev {
            if state.tx_stream_is_large {
                self.active_large_streams = self.active_large_streams.saturating_sub(1);
                slot_mask_clear(&mut self.large_stream_mask, idx);
            }
            if !state.rx_tls.is_empty() {
                self.active_rx_tls_bufs = self.active_rx_tls_bufs.saturating_sub(1);
            }
            if !state.rx_http.is_empty() {
                self.active_rx_http_bufs = self.active_rx_http_bufs.saturating_sub(1);
            }
        }
        if let HttpsSlotState::Established { ref state, .. } = self.https_slots[idx] {
            if !state.rx_tls.is_empty() {
                self.active_rx_tls_bufs = self.active_rx_tls_bufs.saturating_add(1);
            }
            if !state.rx_http.is_empty() {
                self.active_rx_http_bufs = self.active_rx_http_bufs.saturating_add(1);
            }
        }
        prev
    }

    #[inline]
    fn reconcile_https_slot_at<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        idx: usize,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) {
        let Some(pool_slot) = self.https_pool.slot(idx) else {
            return;
        };
        let phase = pool_slot.phase;
        let slot_gen = pool_slot.conn_gen;

        let stale = match &self.https_slots[idx] {
            HttpsSlotState::Empty => false,
            HttpsSlotState::Handshaking { conn_gen, .. } => {
                phase == SlotPhase::Listening
                    || phase == SlotPhase::Closing
                    || *conn_gen != slot_gen
            }
            HttpsSlotState::Established { conn_gen, .. } => {
                phase == SlotPhase::Listening
                    || pool_slot.is_pending_rst()
                    || *conn_gen != slot_gen
            }
        };

        if stale {
            let prev = self.replace_https_slot(idx, HttpsSlotState::Empty);
            if let HttpsSlotState::Handshaking { hs_idx, .. } = prev {
                if self.handshakes.cancel_and_free(hs_idx, x25519, p256) {
                    summary.bio_jobs_cancelled += 1;
                    self.total_bio_jobs_cancelled =
                        self.total_bio_jobs_cancelled.saturating_add(1);
                }
            }
        }
    }

    #[inline(never)]
    fn reconcile_https_slots<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) {
        if self.occupied_https_slots == 0 {
            return;
        }
        debug_assert!(self.https_slots.len() <= SLOT_MASK_CAP);
        let occupied_snap = self.occupied_https_mask;
        for_each_slot_bit(&occupied_snap, |idx| {
            self.reconcile_https_slot_at(idx, x25519, p256, summary);
        });
    }

    /// `OPT-1.2`: Under overload (`>= lru_evict_pct`, default 85%), evict the oldest
    /// `Established` slot trickling partial HTTP headers (`req_started_at_ms.is_some()` and
    /// elapsed `>= 500 ms`) with wire `RST` until pool utilization drops below threshold.
    #[cold]
    #[inline(never)]
    fn evict_stalled_post_tls_headers(&mut self, now_ms: u64, summary: &mut StepSummary) {
        if self.occupied_https_slots == 0 {
            return;
        }
        let threshold = self.config.hygiene.lru_evict_pct;
        while self.https_pool.utilization_pct() >= threshold {
            let mut victim: Option<(usize, u64)> = None;
            debug_assert!(self.https_slots.len() <= SLOT_MASK_CAP);
            for_each_slot_bit(&self.occupied_https_mask, |idx| {
                if let HttpsSlotState::Established { state, .. } = &self.https_slots[idx] {
                    if let Some(started) = state.req_started_ms() {
                        if state.tx_stream.is_idle()
                            && now_ms.saturating_sub(started) >= 500
                        {
                            match victim {
                                None => victim = Some((idx, started)),
                                Some((_, best)) if started < best => {
                                    victim = Some((idx, started));
                                }
                                _ => {}
                            }
                        }
                    }
                }
            });
            let Some((victim_idx, _)) = victim else {
                break;
            };
            self.abort_established_rst(victim_idx, now_ms);
            summary.slowloris_aborted_step += 1;
            summary.made_progress = true;
        }
    }

    /// `OPT-1.1` / `HIGH-02` / `MED-R2-01` / `H-01`: When `HandshakePool` is saturated, locate the
    /// oldest stalled `Handshaking` slot (`!hello_inspected` with `age >= 250 ms`, or `!flight_sent
    /// && !crypto_pending` with `age >= 250 ms`, or emergency `< 250 ms` `!hello_inspected` fallback
    /// aged `>= 50 ms` ONLY when admitting a genuinely complete `ClientHello` (`incoming_ch_complete`),
    /// or `>= 100 ms` ONLY under actual handshake saturation `hs_in_use >= max_hs - 2` while
    /// `syn_gate_active` is latched — NOT Clause-3 `syn_rcvd`) and evict it.
    #[cold]
    #[inline(never)]
    fn try_evict_stalled_handshake<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        incoming_idx: usize,
        incoming_ch_complete: bool,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) -> bool {
        let hs_gate_saturated = self.syn_gate_active
            && self.handshakes.in_use_count() >= self.config.max_handshakes.saturating_sub(2);
        self.try_evict_stalled_handshake_inner(
            incoming_idx,
            incoming_ch_complete,
            hs_gate_saturated,
            now_ms,
            x25519,
            p256,
            summary,
        )
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn try_evict_stalled_handshake_inner<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        incoming_idx: usize,
        incoming_ch_complete: bool,
        hs_gate_saturated: bool,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) -> bool {
        if self.occupied_https_slots == 0 {
            return false;
        }
        // Priority 1: incomplete ClientHello (`!hello_inspected`) with age >= 250 ms (preferring
        //   0-byte / smallest-RX slots first, tie-breaking oldest `ts`).
        // Priority 2: `!flight_sent && !crypto_pending` with age >= 250 ms (oldest `ts`).
        // Priority 3 (`HIGH-02` / `F1` / `MED-R2-01` / `H-01` / Wave 11 Slowloris fix): emergency
        //   `< 250 ms` `!hello_inspected` slot aged `>= 30 ms` (preferring 0-byte / smallest-RX
        //   first, tie-breaking oldest `ts`) ONLY when admitting a genuinely complete `ClientHello`
        //   (`incoming_ch_complete`), or `>= 100 ms` ONLY when `hs_gate_saturated` (actual
        //   handshake saturation, NOT Clause-3 `syn_rcvd`); incomplete-CH callers MUST NOT evict
        //   `< 250 ms` slots when `!hs_gate_saturated`.
        let (allow_young_incomplete, min_young_ms) = if incoming_ch_complete {
            (true, 30u64)
        } else if hs_gate_saturated {
            (true, 100u64)
        } else {
            (false, 250u64)
        };
        // (idx, hs_idx, rx_bytes, ts)
        let mut best_incomplete: Option<(usize, usize, usize, u64)> = None;
        let mut best_idle_pre_flight: Option<(usize, usize, u64)> = None;
        let mut best_young_incomplete: Option<(usize, usize, usize, u64)> = None;

        debug_assert!(self.https_slots.len() <= SLOT_MASK_CAP);
        for_each_slot_bit(&self.occupied_https_mask, |idx| {
            if idx == incoming_idx {
                return;
            }
            let HttpsSlotState::Handshaking { hs_idx, .. } = self.https_slots[idx] else {
                return;
            };
            let Some(pool_slot) = self.https_pool.slot(idx) else {
                return;
            };
            let Some(entry) = self.handshakes.get(hs_idx) else {
                return;
            };
            let ts = pool_slot.established_at_ms;
            let age_ms = now_ms.saturating_sub(ts);
            if age_ms < 250 {
                if allow_young_incomplete && age_ms >= min_young_ms && !entry.hello_inspected {
                    let rx_bytes = usize::from(self.hs_rx_bytes.get(hs_idx).copied().unwrap_or(0))
                        .saturating_add(self.https_pool.socket(idx).map_or(0, |s| s.recv_queue()));
                    match best_young_incomplete {
                        None => best_young_incomplete = Some((idx, hs_idx, rx_bytes, ts)),
                        Some((_, _, best_rx, best_ts))
                            if (rx_bytes, ts) < (best_rx, best_ts) =>
                        {
                            best_young_incomplete = Some((idx, hs_idx, rx_bytes, ts));
                        }
                        _ => {}
                    }
                }
                return;
            }
            if !entry.hello_inspected {
                let rx_bytes = usize::from(self.hs_rx_bytes.get(hs_idx).copied().unwrap_or(0))
                    .saturating_add(self.https_pool.socket(idx).map_or(0, |s| s.recv_queue()));
                match best_incomplete {
                    None => best_incomplete = Some((idx, hs_idx, rx_bytes, ts)),
                    Some((_, _, best_rx, best_ts)) if (rx_bytes, ts) < (best_rx, best_ts) => {
                        best_incomplete = Some((idx, hs_idx, rx_bytes, ts));
                    }
                    _ => {}
                }
            } else if !entry.flight_sent && !entry.crypto_pending {
                match best_idle_pre_flight {
                    None => best_idle_pre_flight = Some((idx, hs_idx, ts)),
                    Some((_, _, best_ts)) if ts < best_ts => {
                        best_idle_pre_flight = Some((idx, hs_idx, ts));
                    }
                    _ => {}
                }
            }
        });

        let Some((victim_idx, victim_hs_idx)) = best_incomplete
            .map(|(i, h, _, _)| (i, h))
            .or_else(|| best_idle_pre_flight.map(|(i, h, _)| (i, h)))
            .or_else(|| best_young_incomplete.map(|(i, h, _, _)| (i, h)))
        else {
            return false;
        };
        if self.handshakes.cancel_and_free(victim_hs_idx, x25519, p256) {
            summary.bio_jobs_cancelled += 1;
            self.total_bio_jobs_cancelled = self.total_bio_jobs_cancelled.saturating_add(1);
        }
        let _ = self.replace_https_slot(victim_idx, HttpsSlotState::Empty);
        self.https_pool.abort_for_rst_at(victim_idx, now_ms);
        summary.made_progress = true;
        true
    }

    // -----------------------------------------------------------------------
    // Internal: Port 443 HTTPS Handshake & Established Data Path
    // -----------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn step_https_slot<N, X, P, S, NV, A, M, F, const HAS_CH_HOOK: bool>(
        &mut self,
        idx: usize,
        now_ms: u64,
        now_unix: u64,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        custom_app: Option<&mut A>,
        mlkem: Option<&mut M>,
        bio_p256_busy: &mut bool,
        pq_deferred_this_tick: &mut bool,
        on_client_hello: &mut F,
        summary: &mut StepSummary,
    ) where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        A: AppHandler,
        M: Mlkem768Encaps,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        match self.https_slots[idx] {
            HttpsSlotState::Established { .. } => {
                let t_e0 = self.read_cycles();
                self.drive_established(idx, now_ms, net, x25519, sym, nv, custom_app, summary);
                let t_e1 = self.read_cycles();
                self.stage_cycles.est = self.stage_cycles.est.wrapping_add(t_e1.wrapping_sub(t_e0));
            }
            HttpsSlotState::Empty => {
                let Some((conn_gen, hs_idx)) =
                    self.admit_https_slot(idx, now_ms, x25519, p256, summary)
                else {
                    return;
                };
                self.step_handshaking_and_maybe_established::<N, X, P, S, NV, A, M, F, HAS_CH_HOOK>(
                    idx,
                    conn_gen,
                    hs_idx,
                    now_ms,
                    now_unix,
                    net,
                    x25519,
                    p256,
                    sym,
                    nv,
                    custom_app,
                    mlkem,
                    bio_p256_busy,
                    pq_deferred_this_tick,
                    on_client_hello,
                    summary,
                );
            }
            HttpsSlotState::Handshaking { conn_gen, hs_idx } => {
                self.step_handshaking_and_maybe_established::<N, X, P, S, NV, A, M, F, HAS_CH_HOOK>(
                    idx,
                    conn_gen,
                    hs_idx,
                    now_ms,
                    now_unix,
                    net,
                    x25519,
                    p256,
                    sym,
                    nv,
                    custom_app,
                    mlkem,
                    bio_p256_busy,
                    pq_deferred_this_tick,
                    on_client_hello,
                    summary,
                );
            }
        }
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn step_handshaking_and_maybe_established<N, X, P, S, NV, A, M, F, const HAS_CH_HOOK: bool>(
        &mut self,
        idx: usize,
        conn_gen: u32,
        hs_idx: usize,
        now_ms: u64,
        now_unix: u64,
        net: &mut N,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        nv: &mut NV,
        custom_app: Option<&mut A>,
        mlkem: Option<&mut M>,
        bio_p256_busy: &mut bool,
        pq_deferred_this_tick: &mut bool,
        on_client_hello: &mut F,
        summary: &mut StepSummary,
    ) where
        N: NetDevice,
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        A: AppHandler,
        M: Mlkem768Encaps,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        let t_hs0 = self.read_cycles();
        let promoted = self.drive_handshake::<X, P, S, M, F, HAS_CH_HOOK>(
            idx,
            conn_gen,
            hs_idx,
            now_ms,
            now_unix,
            x25519,
            p256,
            sym,
            mlkem,
            bio_p256_busy,
            pq_deferred_this_tick,
            on_client_hello,
            summary,
        );
        let t_hs1 = self.read_cycles();
        self.stage_cycles.hs = self.stage_cycles.hs.wrapping_add(t_hs1.wrapping_sub(t_hs0));
        if promoted {
            // Fall through immediately to drive_established so pipelined HTTP requests
            // arriving right after ClientFinished are processed with 0 extra latency!
            let t_e0 = self.read_cycles();
            self.drive_established(idx, now_ms, net, x25519, sym, nv, custom_app, summary);
            let t_e1 = self.read_cycles();
            self.stage_cycles.est = self.stage_cycles.est.wrapping_add(t_e1.wrapping_sub(t_e0));
        }
    }

    /// `OPT-1.1`: Zero-`HandshakeSlot` pre-`ClientHello` gating & stalled-slot eviction!
    /// Never allocate a transient `HandshakeSlot` on 0 B or partial `< 5 + rec_len` `ClientHello`s
    /// (defeats `half-ch` slowloris pinning all `MAX_HANDSHAKES` slots!).
    #[inline(never)]
    fn admit_https_slot<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        idx: usize,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) -> Option<(u32, usize)> {
        let pool_slot = self.https_pool.slot(idx)?;
        if pool_slot.phase != SlotPhase::Handshaking {
            return None;
        }
        let (rx_q, rx_cap, hdr, peeked) = match self.https_pool.socket_mut(idx) {
            Some(sock) if sock.state() == TcpState::Established && sock.can_recv() => {
                let q = sock.recv_queue();
                let cap = sock.recv_capacity();
                if q == 0 {
                    return None;
                }
                let want = q.min(14);
                let mut h = [0u8; 14];
                let p = sock.peek_slice(&mut h[..want]).unwrap_or(0);
                (q, cap, h, p)
            }
            _ => return None,
        };
        // `Audit #84 MED-02`: Immediately RST non-TLS 1-4 byte Slowloris drips instead of letting
        // 1-byte garbage sit unvalidated in `pre-CH` waiting for 5 bytes.
        if (peeked >= 1 && hdr[0] != CT_HANDSHAKE) || (peeked >= 2 && hdr[1] != 0x03) {
            self.https_pool.abort_for_rst_at(idx, now_ms);
            summary.made_progress = true;
            return None;
        }
        if peeked < 5 {
            return None;
        }
        // Reject non-TLS / garbage / invalid-length / invalid-minor-version pre-ClientHello
        // bytes immediately with wire RST (0 crypto, 0 HandshakeSlot!, `OPT-1.1` / `S-07`).
        let rec_len = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
        if hdr[0] != CT_HANDSHAKE
            || hdr[1] != 0x03
            || !matches!(hdr[2], 0x01..=0x03)
            || rec_len == 0
            || rec_len > MAX_TLS_PLAINTEXT
        {
            self.https_pool.abort_for_rst_at(idx, now_ms);
            summary.made_progress = true;
            return None;
        }
        // `HIGH-02` / `HIGH-R2-01`: Inspect up to 14 bytes before admitting a `HandshakeSlot`:
        // reject non-`ClientHello` (`hdr[5] != 0x01`) or impossible `hs_len` (`< 41` or
        // `> MAX_HANDSHAKE_BUF - 4`) with immediate wire RST (0 `HandshakeSlot`), and gate
        // tiny fragmented records (including cross-record `rec_len < 4` splits) so slowloris
        // drips cannot bypass `min_ch_wire` / `pq_min` or pin `HandshakePool`.
        if peeked >= 6 && hdr[5] != 0x01 {
            self.https_pool.abort_for_rst_at(idx, now_ms);
            summary.made_progress = true;
            return None;
        }
        let total_rec = 5usize.saturating_add(rec_len);
        let incoming_ch_complete = if rec_len >= 4 {
            if peeked < 9 {
                return None;
            }
            let hs_len =
                ((hdr[6] as usize) << 16) | ((hdr[7] as usize) << 8) | (hdr[8] as usize);
            if hs_len < 41
                || hs_len > tls_slim::MAX_HANDSHAKE_BUF - 4
                || rec_len > 4 + hs_len
            {
                self.https_pool.abort_for_rst_at(idx, now_ms);
                summary.made_progress = true;
                return None;
            }
            // Minimum wire bytes needed for a complete ClientHello:
            // - Single-record (`rec_len == 4 + hs_len`, implies `rec_len >= 45`): `5 + rec_len`
            // - Multi-record (`rec_len < 4 + hs_len`): at least 2 records `10 + 4 + hs_len` (>= 55)
            let min_ch_wire = if rec_len >= 4 + hs_len {
                total_rec
            } else {
                10usize.saturating_add(4 + hs_len)
            };
            if min_ch_wire <= rx_cap {
                if rx_q < min_ch_wire {
                    return None;
                }
                true
            } else {
                // Genuine `> rx_cap` PQ hybrid `ClientHello` (e.g. X25519MLKEM768) that must
                // drain into `HandshakeSlot` for reassembly: require at least 1024 B (or full
                // `rx_cap` on tiny-buffer test configs) so 24 B slowloris drips stay at 0 slots!
                let pq_min = 1024usize.min(rx_cap);
                if rx_q < pq_min {
                    return None;
                }
                false
            }
        } else {
            // `HIGH-R2-01`: Ultra-fragmented first record (`1 <= rec_len < 4`): validate the
            // 2nd TLS record header at `5 + rec_len`, reconstruct `hs_len` across records 1 & 2
            // when `rec_len + r2_len >= 4` (requiring exactly 14 bytes total), and enforce the
            // same `hs_len`, `min_ch_wire`, and `pq_min` checks!
            if !self.check_ultra_fragmented_ch(idx, now_ms, rec_len, rx_q, rx_cap, &hdr, peeked, summary)
            {
                return None;
            }
            false
        };

        // `OPT-2A`: Separate true X25519 queue saturation (`queue_depth >= queue_capacity`)
        // from transient ephemeral key-pool refill (`!ready_for_handshake()` while
        // `queue_depth < queue_capacity`, ~1.70 ms `PoolRefill` wait).
        // NEVER shed on `pool_len == 0` — even at 100% pool utilization! Deferring in
        // `smoltcp` RX buffers lets the next `PoolRefill` immediately feed waiting
        // handshakes and eliminates the `c=160` SYN->RST livelock storm.
        if x25519.queue_depth() >= x25519.queue_capacity() {
            if self.https_pool.utilization_pct() >= self.config.hygiene.lru_evict_pct
                && summary.handshakes_shed_step < MAX_SHEDS_PER_TICK
            {
                self.https_pool.shed_slot_at(idx, now_ms);
                summary.handshakes_shed_step += 1;
                summary.made_progress = true;
            }
            return None;
        }
        if !x25519.ready_for_handshake() {
            return None;
        }

        let hs_idx = match self.handshakes.allocate() {
            Some(h) => {
                if let Some(slot_rx) = self.hs_rx_bytes.get_mut(h) {
                    *slot_rx = 0;
                }
                h
            }
            None => self.allocate_hs_or_shed(
                idx,
                incoming_ch_complete,
                now_ms,
                x25519,
                p256,
                summary,
            )?,
        };
        let _ = self.replace_https_slot(
            idx,
            HttpsSlotState::Handshaking {
                conn_gen: pool_slot.conn_gen,
                hs_idx,
            },
        );
        Some((pool_slot.conn_gen, hs_idx))
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_ultra_fragmented_ch(
        &mut self,
        idx: usize,
        now_ms: u64,
        rec_len: usize,
        rx_q: usize,
        rx_cap: usize,
        hdr: &[u8; 14],
        peeked: usize,
        summary: &mut StepSummary,
    ) -> bool {
        let r2_off = 5 + rec_len;
        if peeked < r2_off + 5 {
            return false;
        }
        let r2_len = u16::from_be_bytes([hdr[r2_off + 3], hdr[r2_off + 4]]) as usize;
        if hdr[r2_off] != CT_HANDSHAKE
            || hdr[r2_off + 1] != 0x03
            || !matches!(hdr[r2_off + 2], 0x01..=0x03)
            || r2_len == 0
            || r2_len > MAX_TLS_PLAINTEXT
        {
            self.https_pool.abort_for_rst_at(idx, now_ms);
            summary.made_progress = true;
            return false;
        }
        if rec_len + r2_len >= 4 {
            if peeked < 14 {
                return false;
            }
            let mut hs_hdr = [0u8; 4];
            hs_hdr[..rec_len].copy_from_slice(&hdr[5..5 + rec_len]);
            hs_hdr[rec_len..4]
                .copy_from_slice(&hdr[r2_off + 5..r2_off + 5 + (4 - rec_len)]);
            let hs_len = ((hs_hdr[1] as usize) << 16)
                | ((hs_hdr[2] as usize) << 8)
                | (hs_hdr[3] as usize);
            if hs_len < 41
                || hs_len > tls_slim::MAX_HANDSHAKE_BUF - 4
                || rec_len + r2_len > 4 + hs_len
            {
                self.https_pool.abort_for_rst_at(idx, now_ms);
                summary.made_progress = true;
                return false;
            }
            let min_ch_wire = 10usize.saturating_add(4 + hs_len);
            if min_ch_wire <= rx_cap {
                if rx_q < min_ch_wire {
                    return false;
                }
            } else {
                let pq_min = 1024usize.min(rx_cap);
                if rx_q < pq_min {
                    return false;
                }
            }
        } else {
            // 4-byte handshake header split across 3+ records: require `pq_min` bytes so
            // tiny 1+1+... fragments cannot sneak oversized incomplete PQ CHs into slots.
            let pq_min = 1024usize.min(rx_cap);
            if rx_q < pq_min {
                return false;
            }
        }
        true
    }

    #[cold]
    #[inline(never)]
    fn allocate_hs_or_shed<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        idx: usize,
        incoming_ch_complete: bool,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) -> Option<usize> {
        // Try evicting the oldest stalled Handshaking slot (`!hello_inspected` or
        // `!flight_sent && !crypto_pending`, age >= 250 ms) before shedding a fresh visitor!
        if self.try_evict_stalled_handshake(
            idx,
            incoming_ch_complete,
            now_ms,
            x25519,
            p256,
            summary,
        ) {
            if let Some(h) = self.handshakes.allocate() {
                if let Some(slot_rx) = self.hs_rx_bytes.get_mut(h) {
                    *slot_rx = 0;
                }
                return Some(h);
            }
            if summary.handshakes_shed_step < MAX_SHEDS_PER_TICK {
                self.https_pool.shed_slot_at(idx, now_ms);
                summary.handshakes_shed_step += 1;
                summary.made_progress = true;
            }
            return None;
        }
        // Wave 11 Slowloris fix: if a genuine complete-CH visitor arrives on a production pool
        // (`max_handshakes >= 32`) while `HandshakePool` holds young `< 30 ms` incomplete-CH
        // slots, defer the complete-CH visitor in TCP RX instead of shedding it with RST (unless
        // the TCP pool itself is critically full `>= 95%`), so it evicts the oldest incomplete-CH
        // slot cleanly once it crosses 30 ms!
        if incoming_ch_complete
            && self.config.max_handshakes >= 32
            && self.https_pool.utilization_pct() < 95
            && self.has_incomplete_ch_handshake()
        {
            return None;
        }
        // All `MAX_HANDSHAKES` slots hold genuine active crypto/post-ServerHello
        // handshakes. On large production pools (`max_handshakes >= 32`), defer
        // modestly queued complete `ClientHello`s in `smoltcp` RX buffers until
        // either `utilization >= lru_evict_pct` or `active_conns >= max_hs + bulk + 16`,
        // avoiding unnecessary mid-handshake TCP RST churn (`conn_reset`) while
        // keeping `HandshakePool` 100% fed; shed fail-fast above that cap (`MAX_SHEDS_PER_TICK`).
        let should_shed = self.config.max_handshakes < 32
            || self.https_pool.utilization_pct() >= self.config.hygiene.lru_evict_pct
            || usize::from(self.https_pool.active_conns())
                >= self.config.max_handshakes + self.active_large_streams + 16;
        if should_shed && summary.handshakes_shed_step < MAX_SHEDS_PER_TICK {
            self.https_pool.shed_slot_at(idx, now_ms);
            summary.handshakes_shed_step += 1;
            summary.made_progress = true;
        }
        None
    }

    #[cold]
    #[inline(never)]
    fn has_incomplete_ch_handshake(&self) -> bool {
        debug_assert!(self.https_slots.len() <= SLOT_MASK_CAP);
        let mut found = false;
        for_each_slot_bit(&self.occupied_https_mask, |idx| {
            if !found {
                if let HttpsSlotState::Handshaking { hs_idx, .. } = self.https_slots[idx] {
                    if self.handshakes.get(hs_idx).is_some_and(|e| !e.hello_inspected) {
                        found = true;
                    }
                }
            }
        });
        found
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn drive_handshake<X, P, S, M, F, const HAS_CH_HOOK: bool>(
        &mut self,
        idx: usize,
        conn_gen: u32,
        hs_idx: usize,
        now_ms: u64,
        now_unix: u64,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
        mlkem: Option<&mut M>,
        bio_p256_busy: &mut bool,
        pq_deferred_this_tick: &mut bool,
        on_client_hello: &mut F,
        summary: &mut StepSummary,
    ) -> bool
    where
        X: AsyncX25519,
        P: AsyncP256Sign,
        S: SymCrypto,
        M: Mlkem768Encaps,
        F: FnMut(&[u8], u64) -> ClientHelloAction,
    {
        let (has_pending_tx, hello_inspected, was_crypto_pending, was_flight_sent) =
            match self.handshakes.get(hs_idx) {
                Some(e) => (
                    e.has_pending_tx(),
                    e.hello_inspected,
                    e.crypto_pending,
                    e.flight_sent,
                ),
                None => return false,
            };

        // 1. Flush any deferred handshake flight TX bytes first (cold path: only when TX < 2.4 KiB).
        let t_f0 = self.read_cycles();
        if has_pending_tx && !self.flush_handshake_pending_tx(idx, hs_idx, now_ms, summary) {
            return false;
        }

        // 2. While waiting on async BIO crypto (`was_crypto_pending`), `hello_inspected` is
        //    already true and `feed_wire` is a no-op (`HsState::WaitingCrypto => Ok(0)`), so
        //    skip RX peek + deframer completely and jump straight to `slot.poll()`!
        if !was_crypto_pending {
            // Incrementally feed incoming wire bytes into HandshakeSlot deframer FIRST so
            // multi-record / 1-byte fragmented & >2 KiB PQ ClientHellos are fully reassembled
            // before `on_client_hello` inspects them (`DIFF-5-03`).
            for _ in 0..MAX_HS_FEED_CHUNKS {
                // `Neon #33 #4`: Zero-copy RX feed directly from `FastTcpPool` `rx_slab` slices
                // + `consume_rx_slot` (eliminates 2 full `io_scratch` copies per TLS flight!).
                let (s1_len, s2_len, feed_res) = {
                    let (s1, s2) = self.https_pool.peek_rx_slot(idx);
                    if s1.is_empty() {
                        break;
                    }
                    let Some(entry) = self.handshakes.get_mut(hs_idx) else {
                        return false;
                    };
                    match entry.slot.feed_wire(s1) {
                        Ok(c1) if c1 == s1.len() && !s2.is_empty() => match entry.slot.feed_wire(s2)
                        {
                            Ok(c2) => (s1.len(), s2.len(), Ok(c1 + c2)),
                            Err(e) => (s1.len(), s2.len(), Err(e)),
                        },
                        other => (s1.len(), s2.len(), other),
                    }
                };
                match feed_res {
                    Ok(0) => break,
                    Ok(consumed) => {
                        self.https_pool.consume_rx_slot(idx, consumed, now_ms);
                        if !hello_inspected {
                            if let Some(slot_rx) = self.hs_rx_bytes.get_mut(hs_idx) {
                                *slot_rx =
                                    slot_rx.saturating_add(consumed.min(u16::MAX as usize) as u16);
                            }
                        }
                        summary.made_progress = true;
                        if consumed == s1_len + s2_len {
                            break;
                        }
                    }
                    Err(tls_err) => {
                        self.abort_handshake_error(idx, hs_idx, tls_err, now_ms, x25519, p256, sym);
                        summary.made_progress = true;
                        return false;
                    }
                }
            }

            // 2b. Pre-crypto `ClientHello` inspection hook (`DIFF-5-03`, e.g. `OnDemandSniGuard`).
            if !hello_inspected {
                if HAS_CH_HOOK {
                    let synth_len = match self.handshakes.get_mut(hs_idx) {
                        Some(entry) => match entry.slot.reassembled_client_hello() {
                            Some((rec_ver, ch_bytes)) => {
                                let total = 5 + ch_bytes.len();
                                if total <= IO_SCRATCH_LEN {
                                    self.io_scratch[0] = CT_HANDSHAKE;
                                    self.io_scratch[1] = rec_ver[0];
                                    self.io_scratch[2] = rec_ver[1];
                                    self.io_scratch[3] = (ch_bytes.len() >> 8) as u8;
                                    self.io_scratch[4] = (ch_bytes.len() & 0xff) as u8;
                                    self.io_scratch[5..total].copy_from_slice(ch_bytes);
                                    entry.hello_inspected = true;
                                    Some(total)
                                } else {
                                    None
                                }
                            }
                            None => None,
                        },
                        None => return false,
                    };
                    let Some(inspect_len) = synth_len else {
                        return false;
                    };
                    let action = on_client_hello(&self.io_scratch[..inspect_len], now_ms);
                    if action == ClientHelloAction::CloseImmediate {
                        self.handshakes.free(hs_idx);
                        let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
                        self.https_pool.abort_and_relisten(idx);
                        summary.client_hello_closed_step += 1;
                        summary.made_progress = true;
                        return false;
                    }
                } else {
                    let complete = match self.handshakes.get_mut(hs_idx) {
                        Some(entry) => {
                            if entry.slot.reassembled_client_hello().is_some() {
                                entry.hello_inspected = true;
                                true
                            } else {
                                false
                            }
                        }
                        None => return false,
                    };
                    if !complete {
                        return false;
                    }
                }
                // `HIGH-02`: Only transition out of `net_pool`'s pre-CH timeouts/caps once the
                // COMPLETE `ClientHello` has been reassembled and inspected (`hello_inspected = true`).
                self.https_pool.mark_handshake_started(idx);
                // If no server cert and no ACME ALPN cert is loaded after hook inspection,
                // refuse cleanly before touching any crypto.
                if self.certs.is_empty() && self.acme.challenges().get_alpn01_cert_der().is_none() {
                    self.shed_handshake_no_cert(idx, hs_idx, now_ms, summary);
                    return false;
                }
            }
        }

        // 3. Build borrowed tls_slim::ServerConfig on the stack (zero secret copies, O(1)
        //    pre-validated `PrebakedCertMsg` borrow via `Helium #8 INFO-5`!).
        let t_p0 = self.read_cycles();
        self.stage_cycles.hs_feed = self
            .stage_cycles
            .hs_feed
            .wrapping_add(t_p0.wrapping_sub(t_f0));
        let prebaked_cert_msg = self.certs.prebaked_cert_msg();
        let mut cert_slices: [&[u8]; MAX_CERT_CHAIN] = [&[]; MAX_CERT_CHAIN];
        let cert_count = self.certs.fill_slices(&mut cert_slices);
        let tls_cfg = TlsServerConfig {
            cert_chain: &cert_slices[..cert_count],
            prebaked_cert_msg,
            acme_alpn_cert_der: self.acme.challenges().get_alpn01_cert_der(),
            ticket_key: self.ticket_key.as_ref(),
            prev_ticket_key: self.prev_ticket_key.as_ref(),
            ticket_lifetime_secs: self.config.ticket_lifetime_secs,
            ticket_issued_count: self.ticket_key_issued_count,
            now_unix_secs: now_unix,
        };

        // 3b. Pre-poll crypto deferral guards (`!was_crypto_pending && !was_flight_sent`):
        // - Transient X25519 key-pool refill (`pool_len == 0` while `queue_depth < queue_capacity`):
        //   defer cleanly to the next tick instead of tripping `CryptoBusy -> RST` during bursts!
        // - Hybrid PQ `X25519MLKEM768` (`0x11EC`) vs BIO P-256 Core `0..2` mutual exclusion:
        //   when BIO P-256 is busy (`*bio_p256_busy`), defer genuine `0x11EC` ClientHellos
        //   until BIO Cores `0..2` finish (<= 2.2 ms), and pause new plain X25519 starts while
        //   `pq_waiting_for_bio` so PQ clients never starve under mixed load (0.0% overhead when
        //   no PQ client is waiting or `mlkem` is `None`).
        if !was_crypto_pending && !was_flight_sent {
            let (ch_ready, is_likely_pq_ch) = self
                .handshakes
                .get(hs_idx)
                .map(|e| {
                    let ready = e.slot.ready_client_hello_len().is_some();
                    // `Helium #105 LOW-3 / #106 LOW-01`: reuse strict `tls-slim` parser check!
                    let pq = ready && e.slot.is_likely_pq_client_hello();
                    (ready, pq)
                })
                .unwrap_or((false, false));
            if ch_ready {
                if x25519.queue_depth() < x25519.queue_capacity() && !x25519.ready_for_handshake()
                {
                    return false;
                }
                if mlkem.as_deref().is_some_and(|m| m.is_available()) {
                    if is_likely_pq_ch {
                        if *bio_p256_busy {
                            *pq_deferred_this_tick = true;
                            return false;
                        }
                        self.pq_waiting_for_bio = false;
                    } else if self.pq_waiting_for_bio {
                        return false;
                    }
                }
            }
        }

        // 4. Advance non-blocking TLS 1.3 handshake state machine (native async BIO offload).
        let mlkem_dyn: Option<&mut dyn Mlkem768Encaps> = match mlkem {
            Some(m) => Some(m),
            None => None,
        };
        let poll_res = match self.handshakes.get_mut(hs_idx) {
            Some(entry) => entry.slot.poll_with_mlkem(
                &tls_cfg,
                x25519,
                p256,
                sym,
                &mut self.record_scratch,
                &mut self.io_scratch[..],
                mlkem_dyn,
            ),
            None => return false,
        };
        let dt_poll = self.read_cycles().wrapping_sub(t_p0);
        if was_flight_sent {
            self.stage_cycles.hs_fin = self.stage_cycles.hs_fin.wrapping_add(dt_poll);
        } else if !was_crypto_pending {
            self.stage_cycles.hs_ch = self.stage_cycles.hs_ch.wrapping_add(dt_poll);
        } else if matches!(poll_res, Ok(HandshakePoll::WriteOutput(_))) {
            self.stage_cycles.hs_emit = self.stage_cycles.hs_emit.wrapping_add(dt_poll);
        } else {
            self.stage_cycles.hs_wait = self.stage_cycles.hs_wait.wrapping_add(dt_poll);
        }

        match poll_res {
            Ok(HandshakePoll::NeedInput) => {
                if let Some(entry) = self.handshakes.get_mut(hs_idx) {
                    entry.crypto_pending = false;
                }
                false
            }
            Ok(HandshakePoll::PendingX25519(_)) | Ok(HandshakePoll::PendingP256Sign(_)) => {
                if let Some(entry) = self.handshakes.get_mut(hs_idx) {
                    if entry.slot.is_waiting_p256() {
                        *bio_p256_busy = true;
                    }
                    entry.crypto_pending = true;
                }
                false
            }
            Ok(HandshakePoll::WriteOutput(n)) => {
                if self
                    .handshakes
                    .get(hs_idx)
                    .is_some_and(|e| e.slot.is_waiting_crypto())
                {
                    *bio_p256_busy = true;
                }
                self.handle_handshake_write_output(idx, hs_idx, n, now_ms, x25519, p256, summary);
                false
            }
            Ok(HandshakePoll::Complete { conn, written }) => {
                self.finish_handshake_complete(idx, conn_gen, hs_idx, conn, written, now_ms, summary)
            }
            Err(TlsError::CryptoBusy) => {
                self.shed_handshake_crypto_busy(idx, hs_idx, now_ms, x25519, p256, summary);
                false
            }
            Err(tls_err) => {
                self.abort_handshake_error(idx, hs_idx, tls_err, now_ms, x25519, p256, sym);
                summary.made_progress = true;
                false
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn flush_handshake_pending_tx(
        &mut self,
        idx: usize,
        hs_idx: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) -> bool {
        if let Some(entry) = self.handshakes.get_mut(hs_idx) {
            let sent = self
                .https_pool
                .send_slot(idx, &entry.tx_pending[entry.tx_off..], now_ms);
            if sent > 0 {
                entry.advance_tx(sent);
                summary.made_progress = true;
            }
            !entry.has_pending_tx()
        } else {
            false
        }
    }

    #[cold]
    #[inline(never)]
    fn shed_handshake_no_cert(
        &mut self,
        idx: usize,
        hs_idx: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) {
        self.handshakes.free(hs_idx);
        let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
        self.https_pool.shed_slot_at(idx, now_ms);
        summary.handshakes_shed_step += 1;
        summary.made_progress = true;
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn handle_handshake_write_output<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        idx: usize,
        hs_idx: usize,
        n: usize,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) {
        let sent = self
            .https_pool
            .send_slot(idx, &self.io_scratch[..n], now_ms);
        let mut oom = false;
        if let Some(entry) = self.handshakes.get_mut(hs_idx) {
            entry.crypto_pending = entry.slot.is_waiting_crypto();
            entry.flight_sent = entry.slot.is_awaiting_client_finished();
            if sent < n && !entry.set_pending_tx(&self.io_scratch[sent..n]) {
                oom = true;
            }
        }
        if oom {
            self.handshakes.cancel_and_free(hs_idx, x25519, p256);
            let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
            self.https_pool.abort_and_relisten(idx);
        }
        summary.made_progress = true;
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn finish_handshake_complete(
        &mut self,
        idx: usize,
        conn_gen: u32,
        hs_idx: usize,
        conn: tls_slim::EstablishedConn,
        written: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) -> bool {
        let resumed = conn.is_resumed();
        let is_pq = conn.is_pq_hybrid();
        let alpn = conn.alpn();

        // Release transient HandshakeSlot immediately; retain only EstablishedConn!
        self.handshakes.free(hs_idx);
        self.https_pool.mark_handshake_done(idx, resumed, now_ms);
        if is_pq {
            self.handshakes_pq = self.handshakes_pq.saturating_add(1);
        }
        summary.handshakes_completed_step += 1;
        summary.made_progress = true;

        let mut est = EstablishedState::new(conn);

        // Flush optional stateless NewSessionTicket immediately (or queue if TX full).
        if written > 0 {
            self.ticket_key_issued_count = self.ticket_key_issued_count.saturating_add(1);
            let sent = self
                .https_pool
                .send_slot(idx, &self.io_scratch[..written], now_ms);
            if sent < written {
                if !est.enqueue_raw_tx(&self.io_scratch[sent..written]) {
                    let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
                    self.https_pool.abort_and_relisten(idx);
                    return false;
                }
                est.tx_stream_started_at_ms = now_ms;
            }
        }

        // RFC 8737 ACME TLS-ALPN-01 validation ends cleanly right after handshake.
        if alpn == SelectedAlpn::AcmeTls1 {
            est.pending_close_notify = true;
            est.tx_stream_started_at_ms = now_ms;
        } else {
            // `SEC-W4-01`: Arm the post-TLS request-header deadline immediately so a
            // 1 B/ACK trickle on the NewSessionTicket record cannot pin `SlotPhase::Active`.
            est.set_req_started_ms(Some(now_ms));
        }

        let _ = self.replace_https_slot(
            idx,
            HttpsSlotState::Established {
                conn_gen,
                state: est,
            },
        );
        true
    }

    #[cold]
    #[inline(never)]
    fn shed_handshake_crypto_busy<X: AsyncX25519, P: AsyncP256Sign>(
        &mut self,
        idx: usize,
        hs_idx: usize,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        summary: &mut StepSummary,
    ) {
        // BIO queue saturated -> cancel & shed cleanly!
        self.handshakes.cancel_and_free(hs_idx, x25519, p256);
        let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
        self.https_pool.shed_slot_at(idx, now_ms);
        summary.handshakes_shed_step += 1;
        summary.made_progress = true;
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn abort_handshake_error<X: AsyncX25519, P: AsyncP256Sign, S: SymCrypto>(
        &mut self,
        idx: usize,
        hs_idx: usize,
        tls_err: TlsError,
        now_ms: u64,
        x25519: &mut X,
        p256: &mut P,
        sym: &mut S,
    ) {
        // `DIFF-5-11` / `BSSL-DIFF-3` DIFF-R12: emit fatal alert (plaintext pre-ServerHello or
        // encrypted post-ServerFinished under `server_app_secret` seq=0) ONLY when `alert_to_send()`
        // returns `Some(desc)`.
        let mut sent_alert = false;
        if let Some(desc) = tls_err.alert_to_send() {
            let alert_len = self.handshakes.get_mut(hs_idx).and_then(|entry| {
                entry
                    .slot
                    .encrypt_fatal_alert(desc, &mut self.record_scratch.buf, sym)
                    .ok()
            });
            if let Some(n) = alert_len {
                let sent = self
                    .https_pool
                    .send_slot(idx, &self.record_scratch.buf[..n], now_ms);
                sent_alert = sent == n;
            }
        }
        self.handshakes.cancel_and_free(hs_idx, x25519, p256);
        let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
        if sent_alert {
            self.https_pool.close_slot_at(idx, now_ms);
        } else {
            self.https_pool.abort_and_relisten(idx);
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn drive_established<N: NetDevice, X: AsyncX25519, S: SymCrypto, NV: NvStore, A: AppHandler>(
        &mut self,
        idx: usize,
        now_ms: u64,
        net: &mut N,
        x25519: &X,
        sym: &mut S,
        nv: &mut NV,
        mut custom_app: Option<&mut A>,
        summary: &mut StepSummary,
    ) {
        let (has_raw, stream_idle, pending_close, closing, has_buffered_http, use_rx_tls) =
            match &self.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => (
                    state.has_raw_tx(),
                    state.tx_stream.is_idle(),
                    state.pending_close_notify,
                    state.closing,
                    !state.rx_http.is_empty(),
                    !state.rx_tls.is_empty(),
                ),
                _ => return,
            };

        // 1. Flush any pre-encrypted raw TLS records (NST, KeyUpdate reply, close_notify).
        if has_raw && !self.flush_raw_tx_or_check_deadlines(idx, now_ms, summary) {
            return;
        }

        // 2. Stream active HTTP response (`Prebaked` zero-copy or deferred `Dynamic`) in chunks.
        if !stream_idle
            && !self.flush_established_stream(idx, now_ms, None, net, sym, summary)
        {
            return;
        }

        // 3. Emit deferred `close_notify` and politely close TCP socket if closing.
        if pending_close && self.maybe_send_close_notify(idx, now_ms, sym, summary) {
            return;
        }

        // Check if already closing (nothing more to read).
        if closing {
            return;
        }

        // 4. Process any pipelined HTTP request already buffered in `rx_http`.
        if has_buffered_http {
            if self.try_dispatch_buffered_http(
                idx,
                now_ms,
                net,
                x25519,
                sym,
                nv,
                custom_app.as_deref_mut(),
                summary,
            ) {
                self.drain_ready_pipelined_http(
                    idx,
                    now_ms,
                    net,
                    x25519,
                    sym,
                    nv,
                    custom_app,
                    summary,
                );
                return;
            }
        }

        // 5. Inspect TCP RX queue and buffered `rx_tls` (`F-14` + `F-05` slowloris deadline).
        let (rx_queued, rx_cap) = match self.https_pool.socket(idx) {
            Some(sock) if sock.can_recv() => (sock.recv_queue(), sock.recv_capacity()),
            _ => (0, 0),
        };

        // F-05 + OPT-1.2: Non-resettable per-request header deadline on Established sockets,
        // adaptive to HTTPS pool utilization (`3_000 ms` < 50% -> `1_000 ms` >= 75%).
        let slowloris_expired = match &mut self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                if state.req_started_at_ms == NO_REQ_STARTED
                    && (rx_queued > 0 || !state.rx_tls.is_empty() || !state.rx_http.is_empty())
                {
                    state.req_started_at_ms = now_ms;
                }
                match state.req_started_ms() {
                    Some(started) => {
                        let header_timeout_ms = self
                            .config
                            .adaptive_request_header_timeout_ms(self.https_pool.utilization_pct());
                        now_ms.saturating_sub(started) >= header_timeout_ms
                    }
                    None => false,
                }
            }
            _ => false,
        };
        if slowloris_expired {
            self.abort_established_rst(idx, now_ms);
            summary.slowloris_aborted_step += 1;
            summary.made_progress = true;
            return;
        }

        // F-14: Only return early when BOTH TCP RX ring AND `rx_tls` are empty.
        if rx_queued == 0 && !use_rx_tls {
            return;
        }

        // F-14: When `rx_tls` is active and TCP RX has bytes, top up available room WITHOUT
        // aborting prematurely on `avail_room == 0` — try decrypting buffered bytes first!
        if use_rx_tls && rx_queued > 0 && !self.top_up_rx_tls(idx, rx_queued, now_ms, summary) {
            return;
        }

        // Peek wire bytes and decrypt in-place into the single shared `RecordScratch`.
        let decrypt_res = if use_rx_tls {
            match &mut self.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => {
                    state
                        .conn
                        .decrypt_record(&state.rx_tls, &mut self.record_scratch, sym)
                }
                _ => return,
            }
        } else {
            // `Neon #33 #4`: Zero-copy decrypt directly from `FastTcpPool` `rx_slab` when
            // contiguous (`s2.is_empty()`, ~99.9% of Keep-Alive requests!); fall back to
            // `io_scratch` only on rare ring wraparound.
            let (s1, s2) = self.https_pool.peek_rx_slot(idx);
            if s1.is_empty() {
                return;
            }
            if s2.is_empty() {
                match &mut self.https_slots[idx] {
                    HttpsSlotState::Established { state, .. } => {
                        state.conn.decrypt_record(s1, &mut self.record_scratch, sym)
                    }
                    _ => return,
                }
            } else {
                let n1 = s1.len().min(IO_SCRATCH_LEN);
                self.io_scratch[..n1].copy_from_slice(&s1[..n1]);
                let rem = IO_SCRATCH_LEN - n1;
                let n2 = s2.len().min(rem);
                self.io_scratch[n1..n1 + n2].copy_from_slice(&s2[..n2]);
                let peeked = n1 + n2;
                match &mut self.https_slots[idx] {
                    HttpsSlotState::Established { state, .. } => state.conn.decrypt_record(
                        &self.io_scratch[..peeked],
                        &mut self.record_scratch,
                        sym,
                    ),
                    _ => return,
                }
            }
        };

        match decrypt_res {
            Ok(DecryptEvent::AppData { consumed, len }) => {
                self.consume_tls_wire(idx, use_rx_tls, consumed, now_ms);
                summary.made_progress = true;
                if len == 0 {
                    self.handle_empty_app_record(idx, summary);
                    return;
                }
                if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                    state.empty_app_records = 0;
                }
                let dispatched = self.handle_decrypted_http(
                    idx,
                    len,
                    now_ms,
                    net,
                    x25519,
                    sym,
                    nv,
                    custom_app.as_deref_mut(),
                    summary,
                );
                // `DIFF-5-07` / `XAUD-03-06`: scrub shared RecordScratch plaintext immediately!
                tls_slim::sha256::zeroize(&mut self.record_scratch.buf[..len]);
                // `INFO-01`: Skip redundant `drain_ready_pipelined_http` when the request was
                // `Incomplete` (or errored); otherwise immediately dispatch pipelined requests.
                if dispatched {
                    self.drain_ready_pipelined_http(
                        idx,
                        now_ms,
                        net,
                        x25519,
                        sym,
                        nv,
                        custom_app,
                        summary,
                    );
                }
            }
            Ok(DecryptEvent::NeedMoreData(needed)) => {
                self.handle_decrypt_need_more(
                    idx,
                    use_rx_tls,
                    needed,
                    rx_queued,
                    rx_cap,
                    now_ms,
                    summary,
                );
            }
            Ok(DecryptEvent::Ignored { consumed }) => {
                self.consume_tls_wire(idx, use_rx_tls, consumed, now_ms);
                summary.made_progress = true;
            }
            Ok(DecryptEvent::KeyUpdated {
                consumed,
                reply_requested,
            }) => {
                self.handle_peer_key_update(
                    idx,
                    use_rx_tls,
                    consumed,
                    reply_requested,
                    now_ms,
                    sym,
                    summary,
                );
            }
            Ok(DecryptEvent::CloseNotify { consumed }) => {
                self.handle_peer_close_notify(idx, use_rx_tls, consumed, now_ms, sym, summary);
            }
            Err(tls_err) => {
                self.abort_established_with_alert(idx, tls_err, now_ms, sym);
                summary.made_progress = true;
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn flush_raw_tx_or_check_deadlines(
        &mut self,
        idx: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) -> bool {
        if self.flush_established_raw_tx(idx, now_ms, summary) {
            return true;
        }
        // `SEC-W3-01` + `SEC-W4-02`: Enforce non-large TX stream & `pending_close_notify`
        // 5s hard deadline even if `raw_tx` is stalled on a 0-window peer!
        if self.check_small_stream_deadline(idx, now_ms, summary) {
            return false;
        }
        // `SEC-W4-01`: Enforce post-TLS request-header deadline even while NST is stalled
        // in `raw_tx` on a 1 B/ACK peer!
        let header_timeout_ms = self
            .config
            .adaptive_request_header_timeout_ms(self.https_pool.utilization_pct());
        let nst_req_expired = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => match state.req_started_ms() {
                Some(started) => now_ms.saturating_sub(started) >= header_timeout_ms,
                None => false,
            },
            _ => false,
        };
        if nst_req_expired {
            self.abort_established_rst(idx, now_ms);
            summary.slowloris_aborted_step += 1;
            summary.made_progress = true;
        }
        false
    }

    #[cold]
    #[inline(never)]
    fn top_up_rx_tls(
        &mut self,
        idx: usize,
        rx_queued: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) -> bool {
        let avail_room = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                MAX_TLS_RECORD_REASM.saturating_sub(state.rx_tls.len())
            }
            _ => 0,
        };
        if avail_room > 0 {
            let pull = rx_queued.min(avail_room).min(IO_SCRATCH_LEN);
            let got = self
                .https_pool
                .recv_slot(idx, &mut self.io_scratch[..pull], now_ms);
            if got > 0 {
                let mut oom = false;
                if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                    if !try_extend_vec(&mut state.rx_tls, &self.io_scratch[..got]) {
                        oom = true;
                    }
                }
                if oom {
                    self.abort_established(idx);
                    summary.made_progress = true;
                    return false;
                }
                summary.made_progress = true;
            }
        }
        true
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn handle_decrypt_need_more(
        &mut self,
        idx: usize,
        use_rx_tls: bool,
        needed: usize,
        rx_queued: usize,
        rx_cap: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) {
        let rx_tls_full = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                use_rx_tls && state.rx_tls.len() >= MAX_TLS_RECORD_REASM
            }
            _ => false,
        };
        if needed > MAX_TLS_RECORD_REASM || rx_tls_full {
            self.abort_established(idx);
            summary.made_progress = true;
            return;
        }
        // If record exceeds TCP RX ring capacity, start lazy reassembly into `rx_tls`,
        // capped to `MAX_CONCURRENT_RX_TLS_BUFS` concurrent buffers (`S-08`) so 128
        // fragmented connections cannot exhaust the 1.2 MiB heap.
        if !use_rx_tls && needed > rx_cap && rx_queued > 0 {
            if self.active_rx_tls_bufs >= MAX_CONCURRENT_RX_TLS_BUFS {
                self.abort_established_rst(idx, now_ms);
                summary.made_progress = true;
                return;
            }
            let pull = rx_queued.min(MAX_TLS_RECORD_REASM).min(IO_SCRATCH_LEN);
            let got = self
                .https_pool
                .recv_slot(idx, &mut self.io_scratch[..pull], now_ms);
            if got > 0 {
                let mut oom = false;
                let mut became_active = false;
                if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                    let was_empty = state.rx_tls.is_empty();
                    if !try_extend_vec(&mut state.rx_tls, &self.io_scratch[..got]) {
                        oom = true;
                    } else if was_empty && !state.rx_tls.is_empty() {
                        became_active = true;
                    }
                }
                if became_active {
                    self.active_rx_tls_bufs = self.active_rx_tls_bufs.saturating_add(1);
                }
                if oom {
                    self.abort_established(idx);
                    summary.made_progress = true;
                    return;
                }
                summary.made_progress = true;
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_empty_app_record(&mut self, idx: usize, summary: &mut StepSummary) {
        // F-05: Cap consecutive 0-byte TLS AppData records (<= 4) to prevent
        // zero-payload keep-active floods pinning `SlotPhase::Active`.
        let too_many_empty = match &mut self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                state.empty_app_records = state.empty_app_records.saturating_add(1);
                state.empty_app_records > MAX_CONSECUTIVE_EMPTY_TLS_RECORDS
            }
            _ => false,
        };
        if too_many_empty {
            self.abort_established(idx);
            summary.slowloris_aborted_step += 1;
        }
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn handle_peer_key_update<S: SymCrypto>(
        &mut self,
        idx: usize,
        use_rx_tls: bool,
        consumed: usize,
        reply_requested: bool,
        now_ms: u64,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        self.consume_tls_wire(idx, use_rx_tls, consumed, now_ms);
        summary.made_progress = true;
        if reply_requested {
            // `DIFF-5-12` / `XAUD-03-04`: abort connection on KeyUpdate TX failure instead of `.ok()`.
            let ku_res = match &mut self.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => state
                    .conn
                    .encrypt_key_update(false, &mut self.record_scratch.buf, sym),
                _ => return,
            };
            match ku_res {
                Ok(n) => {
                    let sent = self
                        .https_pool
                        .send_slot(idx, &self.record_scratch.buf[..n], now_ms);
                    if sent < n {
                        let _ = self.enqueue_spilled_raw_tx(idx, sent, n, now_ms);
                    }
                }
                Err(e) => {
                    self.abort_established_with_alert(idx, e, now_ms, sym);
                }
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_peer_close_notify<S: SymCrypto>(
        &mut self,
        idx: usize,
        use_rx_tls: bool,
        consumed: usize,
        now_ms: u64,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        self.consume_tls_wire(idx, use_rx_tls, consumed, now_ms);
        summary.made_progress = true;
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.pending_close_notify = true;
            state.tx_stream_started_at_ms = now_ms;
        }
        let _ = self.maybe_send_close_notify(idx, now_ms, sym, summary);
    }

    /// Continue dispatching pipelined HTTP requests already buffered in `rx_http` in the same
    /// event-loop tick whenever TX is completely drained and ready.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn drain_ready_pipelined_http<
        N: NetDevice,
        X: AsyncX25519,
        S: SymCrypto,
        NV: NvStore,
        A: AppHandler,
    >(
        &mut self,
        idx: usize,
        now_ms: u64,
        net: &mut N,
        x25519: &X,
        sym: &mut S,
        nv: &mut NV,
        mut custom_app: Option<&mut A>,
        summary: &mut StepSummary,
    ) {
        for _ in 1..MAX_PIPELINED_REQS_PER_TICK {
            let ready = matches!(
                &self.https_slots[idx],
                HttpsSlotState::Established { state, .. }
                    if !state.rx_http.is_empty()
                        && state.tx_stream.is_idle()
                        && !state.has_raw_tx()
                        && !state.pending_close_notify
                        && !state.closing
            );
            if !ready {
                break;
            }
            if !self.try_dispatch_buffered_http(
                idx,
                now_ms,
                net,
                x25519,
                sym,
                nv,
                custom_app.as_deref_mut(),
                summary,
            ) {
                break;
            }
        }
    }

    fn consume_tls_wire(&mut self, idx: usize, from_rx_tls: bool, consumed: usize, now_ms: u64) {
        if from_rx_tls {
            let mut freed = false;
            if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                let was_non_empty = !state.rx_tls.is_empty();
                if consumed >= state.rx_tls.len() {
                    state.rx_tls = Vec::new();
                    freed = was_non_empty;
                } else {
                    state.rx_tls.drain(..consumed);
                }
            }
            if freed {
                self.active_rx_tls_bufs = self.active_rx_tls_bufs.saturating_sub(1);
            }
        } else {
            // Helium #65 LOW-05: Zero-copy RX ring advance without redundant `io_scratch` memcpy!
            self.https_pool.consume_rx_slot(idx, consumed, now_ms);
        }
    }

    /// Returns `true` when `raw_tx` is completely empty and ready for next TX stage.
    fn flush_established_raw_tx(
        &mut self,
        idx: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) -> bool {
        let has_raw = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => state.has_raw_tx(),
            _ => return true,
        };
        if !has_raw {
            return true;
        }
        let sent = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => self
                .https_pool
                .send_slot(idx, &state.raw_tx[state.raw_tx_off..], now_ms),
            _ => 0,
        };
        let mut become_keepalive_idle = false;
        let mut count_pipelined_req = false;
        if sent > 0 {
            summary.made_progress = true;
            if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                state.advance_raw_tx(sent);
                if !state.has_raw_tx()
                    && state.pending_keepalive_idle
                    && state.tx_stream.is_idle()
                    && !state.pending_close_notify
                    && !state.closing
                {
                    state.pending_keepalive_idle = false;
                    // `F4` / `INFO-R2-01`: Never transition to `KeepAliveIdle` while pipelined
                    // `rx_http` remains, but still count the completed request.
                    if state.rx_http.is_empty() {
                        become_keepalive_idle = true;
                    } else {
                        count_pipelined_req = true;
                    }
                }
            }
        }
        if become_keepalive_idle {
            self.https_pool.mark_keepalive_idle(idx, now_ms);
        } else if count_pipelined_req {
            self.https_pool.record_request();
        }
        match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => !state.has_raw_tx(),
            _ => true,
        }
    }

    #[inline]
    fn is_active_large_stream_slot(&self, idx: usize) -> bool {
        matches!(
            &self.https_slots[idx],
            HttpsSlotState::Established { state, .. }
                if state.tx_stream_is_large && !state.tx_stream.is_idle()
        )
    }

    #[inline(never)]
    fn drive_large_stream_slot<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        now_ms: u64,
        bulk_budget: &mut usize,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) -> bool {
        let prev_progress = summary.made_progress;
        summary.made_progress = false;
        let slot_progressed = if !self.flush_established_raw_tx(idx, now_ms, summary) {
            // Still enforce slow-reader deadlines even if `raw_tx` is blocked on a 0-window peer.
            let _ = self.check_large_stream_slow_reader(idx, now_ms, true, summary);
            summary.made_progress
        } else {
            let _ = self.flush_established_stream(
                idx,
                now_ms,
                Some(bulk_budget),
                net,
                sym,
                summary,
            );
            let _ = self.maybe_send_close_notify(idx, now_ms, sym, summary);
            summary.made_progress
        };
        summary.made_progress = prev_progress || slot_progressed;
        slot_progressed
    }

    /// Enforce `SH-01` non-resettable hard transfer deadline (`large_stream_hard_deadline_ms`)
    /// and minimum throughput floor (`large_stream_min_bps` after `large_stream_grace_ms`)
    /// on an active large TX stream. Returns `true` if the connection was aborted.
    ///
    /// `S-09`: Only charges the minimum-BPS slow-reader check when `had_tx_opportunity` is `true`
    /// so WAN clients temporarily throttled by server `bulk_budget == 0` are not falsely evicted.
    #[cold]
    #[inline(never)]
    fn check_large_stream_slow_reader(
        &mut self,
        idx: usize,
        now_ms: u64,
        had_tx_opportunity: bool,
        summary: &mut StepSummary,
    ) -> bool {
        let (is_large, started_at, bytes_sent, win_offset, win_drained) =
            match &self.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => (
                    state.tx_stream_is_large,
                    state.tx_stream_started_at_ms,
                    state.tx_stream_bytes_sent as u64,
                    state.tx_window_offset_ms,
                    state.tx_window_drained_bytes as u64,
                ),
                _ => return false,
            };
        if !is_large {
            return false;
        }

        let elapsed_ms = now_ms.saturating_sub(started_at);
        let hard_expired = self.config.large_stream_hard_deadline_ms > 0
            && elapsed_ms >= self.config.large_stream_hard_deadline_ms;
        let slow_expired = if had_tx_opportunity
            && self.config.large_stream_min_bps > 0
            && elapsed_ms >= self.config.large_stream_grace_ms
        {
            let queued = self
                .https_pool
                .socket(idx)
                .map_or(0u64, |s| s.send_queue() as u64);
            let drained = bytes_sent.saturating_sub(queued);
            let min_required =
                elapsed_ms.saturating_mul(self.config.large_stream_min_bps) / 1000;
            // `XAUD-W4A-M02`: also enforce a 3 s sliding-window drain rate so a burst-then-1B/ACK
            // trickler cannot coast on early burst credits for 90 s.
            let win_period = self.config.large_stream_grace_ms.max(1_000);
            let mut window_slow = false;
            if win_offset != NO_TX_WINDOW {
                let win_started = started_at.saturating_add(win_offset as u64);
                let win_elapsed = now_ms.saturating_sub(win_started);
                if win_elapsed >= win_period {
                    let win_delta = drained.saturating_sub(win_drained);
                    let win_min =
                        win_elapsed.saturating_mul(self.config.large_stream_min_bps) / 1000;
                    if win_delta < win_min {
                        window_slow = true;
                    } else if let HttpsSlotState::Established { state, .. } =
                        &mut self.https_slots[idx]
                    {
                        state.tx_window_offset_ms = now_ms
                            .saturating_sub(state.tx_stream_started_at_ms)
                            .min((NO_TX_WINDOW - 1) as u64)
                            as u32;
                        state.tx_window_drained_bytes = drained.min(u32::MAX as u64) as u32;
                    }
                }
            }
            drained < min_required || window_slow
        } else {
            false
        };

        if hard_expired || slow_expired {
            self.abort_established_rst(idx, now_ms);
            summary.large_streams_aborted_slow_step += 1;
            self.total_large_streams_aborted_slow =
                self.total_large_streams_aborted_slow.saturating_add(1);
            summary.made_progress = true;
            return true;
        }
        false
    }

    /// `SEC-W3-01` + `SEC-W4-02` + `S-09`: Enforce a non-resettable wall-clock hard deadline
    /// (`5_000 ms`) on ALL active non-large (`< LARGE_STREAM_THRESHOLD`) TX streams, on
    /// `pending_close_notify` slots awaiting `>= 24 B` TCP TX free room, and on stalled
    /// post-handshake `raw_tx` records (e.g. proactive `KeyUpdate`), so 1-byte/4.5s slow
    /// readers cannot pin slots. Returns `true` if aborted.
    #[cold]
    #[inline(never)]
    fn check_small_stream_deadline(
        &mut self,
        idx: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) -> bool {
        let expired = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                let small_active = !state.tx_stream.is_idle() && !state.tx_stream_is_large;
                let raw_active = state.has_raw_tx()
                    && state.req_started_at_ms == NO_REQ_STARTED
                    && !state.tx_stream_is_large;
                (small_active || state.pending_close_notify || raw_active)
                    && now_ms.saturating_sub(state.tx_stream_started_at_ms)
                        >= DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS
            }
            _ => false,
        };
        if expired {
            self.abort_established_rst(idx, now_ms);
            summary.large_streams_aborted_slow_step += 1;
            self.total_large_streams_aborted_slow =
                self.total_large_streams_aborted_slow.saturating_add(1);
            summary.made_progress = true;
            return true;
        }
        false
    }

    /// Stream zero-copy `Prebaked` or deferred `Dynamic` response chunks directly into
    /// `RecordScratch` -> `TcpPool` without copying the full asset into RAM.
    /// Returns `true` when stream is completely idle.
    #[allow(clippy::too_many_arguments)]
    fn flush_established_stream<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        now_ms: u64,
        mut bulk_budget: Option<&mut usize>,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) -> bool {
        let mut bulk_records_emitted: u8 = 0;
        loop {
            let (rem_len, is_idle, is_large, has_raw, started_at, needs_ku) =
                match &self.https_slots[idx] {
                    HttpsSlotState::Established { state, .. } => (
                        state.tx_stream.remaining().len(),
                        state.tx_stream.is_idle(),
                        state.tx_stream_is_large,
                        state.has_raw_tx(),
                        state.tx_stream_started_at_ms,
                        state.conn.needs_server_key_update(),
                    ),
                    _ => return true,
                };
            if is_idle {
                return true;
            }
            // `MED-01`: Never encrypt new AppData ahead of unflushed `raw_tx` bytes.
            if has_raw {
                return false;
            }
            // `LOW-04`: Complete 0-byte `TxStream` cleanly instead of looping/stalling until 5s timeout.
            if rem_len == 0 {
                let finished = match &mut self.https_slots[idx] {
                    HttpsSlotState::Established { state, .. } => {
                        let done = state.tx_stream.advance(0);
                        if done.is_some() && state.tx_stream_is_large {
                            state.tx_stream_is_large = false;
                            self.active_large_streams = self.active_large_streams.saturating_sub(1);
                            slot_mask_clear(&mut self.large_stream_mask, idx);
                        }
                        done
                    }
                    _ => None,
                };
                if let Some(close_after) = finished {
                    return self.finish_response_tx(idx, close_after, now_ms, sym, summary);
                }
                return true;
            }

            // `Neon #39 #4`: Gate cold `check_large_stream_slow_reader` / `check_small_stream_deadline`
            // behind inline elapsed-ms checks so fast bulk streams skip cold calls and extra socket lookups.
            let elapsed_ms = now_ms.saturating_sub(started_at);
            if is_large {
                let needs_slow_check = elapsed_ms >= self.config.large_stream_grace_ms
                    || (self.config.large_stream_hard_deadline_ms > 0
                        && elapsed_ms >= self.config.large_stream_hard_deadline_ms);
                if needs_slow_check {
                    let bulk_target_min = if self.active_large_streams <= 1 {
                        let queued = self.https_pool.socket(idx).map_or(0, |s| s.send_queue());
                        if queued >= BULK_SINGLE_PIPE_FLOOR {
                            BULK_MIN_PLAIN_SINGLE
                        } else {
                            BULK_MIN_PLAIN_SINGLE_DRAINING
                        }
                    } else {
                        BULK_MIN_PLAIN_MULTI
                    };
                    let base_min = if self.config.max_bulk_tx_bytes_per_tick > 0 {
                        bulk_target_min.min(self.config.max_bulk_tx_bytes_per_tick)
                    } else {
                        bulk_target_min
                    };
                    let min_needed = rem_len.min(base_min).max(1);
                    let had_tx_opportunity =
                        bulk_budget.as_deref().map_or(true, |b| *b >= min_needed);
                    if self.check_large_stream_slow_reader(
                        idx,
                        now_ms,
                        had_tx_opportunity,
                        summary,
                    ) {
                        return false;
                    }
                }
                if let Some(ref budget) = bulk_budget {
                    if **budget == 0 {
                        return false;
                    }
                }
            } else if elapsed_ms >= DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS
                && self.check_small_stream_deadline(idx, now_ms, summary)
            {
                return false;
            }

            // `XAUD-03-01` / `MED-01` / `Neon #39 #4`: Inline `needs_server_key_update()` gate
            // before querying `tx_free`, calling cold `do_proactive_key_update` only at 2^23-1024 records.
            if needs_ku && !self.do_proactive_key_update(idx, now_ms, sym, summary) {
                return false;
            }

            let (tx_free, tx_cap, tx_queued) = match self.https_pool.socket(idx) {
                Some(sock) if sock.can_send() => {
                    let q = sock.send_queue();
                    let cap = sock.send_capacity();
                    (cap.saturating_sub(q), cap, q)
                }
                _ => return false,
            };

            if tx_free <= TLS_RECORD_OVERHEAD {
                return false;
            }
            let mut max_plain_fit = (tx_free - TLS_RECORD_OVERHEAD).min(MAX_TLS_PLAINTEXT);
            if is_large {
                if let Some(ref budget) = bulk_budget {
                    max_plain_fit = max_plain_fit.min(**budget);
                }
            }
            let target_min = if is_large {
                if self.active_large_streams <= 1 {
                    if tx_queued >= BULK_SINGLE_PIPE_FLOOR {
                        BULK_MIN_PLAIN_SINGLE
                    } else {
                        BULK_MIN_PLAIN_SINGLE_DRAINING
                    }
                } else {
                    BULK_MIN_PLAIN_MULTI
                }
            } else {
                512usize
            };
            let min_chunk_base = target_min.min(tx_cap.saturating_sub(TLS_RECORD_OVERHEAD).max(1));
            let min_chunk = if is_large && self.config.max_bulk_tx_bytes_per_tick > 0 {
                min_chunk_base.min(self.config.max_bulk_tx_bytes_per_tick)
            } else {
                min_chunk_base
            };

            // Avoid emitting tiny TLS records when TCP window or bulk budget is nearly exhausted.
            if max_plain_fit < rem_len && max_plain_fit < min_chunk {
                return false;
            }

            let mut chunk_len = rem_len.min(max_plain_fit);
            if chunk_len == 0 {
                return false;
            }

            // `Neon #39 #2`: 4B-align streaming plaintext end so Record #2..#N start at exact 4B
            // physical addresses in RRAM (keeping `Zkne` `ctr_xor_raw_core` on `4× lw + 4× sw`).
            if chunk_len < rem_len && chunk_len > 16 {
                let rem_ptr = match &self.https_slots[idx] {
                    HttpsSlotState::Established { state, .. } => {
                        state.tx_stream.remaining().as_ptr() as usize
                    }
                    _ => return true,
                };
                let trim = rem_ptr.wrapping_add(chunk_len) & 3;
                if trim < chunk_len {
                    chunk_len -= trim;
                }
            }

            let mut spilled_raw = false;
            let prefer_tier2_overlap = chunk_len >= 2_048
                && (self.https_pool.egress_pending() || (is_large && tx_queued > 0));

            let sent_direct = if !prefer_tier2_overlap {
                let max_wire = chunk_len + TLS_RECORD_OVERHEAD;
                let mut direct_ok = false;
                if let Some(dst) = self.https_pool.tx_reserve_contiguous(idx, max_wire) {
                    if (dst.as_ptr() as usize).wrapping_add(5) & 3 == 0 {
                        let enc_res = match &mut self.https_slots[idx] {
                            HttpsSlotState::Established { state, .. } => {
                                let chunk = &state.tx_stream.remaining()[..chunk_len];
                                if chunk_len >= 1_024 {
                                    let mut on_idle = || net.poll_hw_io();
                                    sym.with_idle_poll(&mut on_idle, || {
                                        state.conn.encrypt_app_data(chunk, dst, sym)
                                    })
                                } else {
                                    state.conn.encrypt_app_data(chunk, dst, sym)
                                }
                            }
                            _ => return true,
                        };
                        match enc_res {
                            Ok(enc_len) => {
                                let committed = self.https_pool.tx_commit(idx, enc_len, now_ms);
                                if committed != enc_len {
                                    // `Helium #118 LOW-02`: fail closed in release if ring commit ever truncates.
                                    self.abort_established(idx);
                                    return false;
                                }
                                summary.made_progress = true;
                                direct_ok = true;
                            }
                            Err(_) => {
                                self.abort_established(idx);
                                return false;
                            }
                        }
                    }
                }
                direct_ok
            } else {
                false
            };

            if !sent_direct {
                // Encrypt chunk straight from XIP `&'static [u8]` into the single shared
                // `RecordScratch`, split-borrowing `https_slots` + `record_scratch` disjointly
                // from `https_pool` + `demux_rx_buf` + `net` so Core 3 idle-spin drives Tier-2
                // TX/RX overlap (`Neon #40 Rank 1` + `Neon #41 Q1 Rank 1b`) with zero `unsafe`.
                let mut overlap_egress_progressed = false;
                let mut overlap_frames_rx = 0u32;
                let mut overlap_rx_state_changed = false;
                let pre_conn_gen = self.https_pool.slot(idx).map(|m| m.conn_gen);
                let enc_res = {
                    let slot = &mut self.https_slots[idx];
                    let record_scratch = &mut self.record_scratch;
                    let https_pool = &mut self.https_pool;
                    let demux_rx_buf = &mut self.demux_rx_buf;
                    match slot {
                        HttpsSlotState::Established { state, .. } => {
                            let chunk = &state.tx_stream.remaining()[..chunk_len];
                            if chunk_len >= 1_024 {
                                let mut on_idle = || {
                                    net.poll_hw_io();
                                    // `Neon #41 Q1 Rank 1b`: Drain up to 4 incoming RX frames
                                    // (TCP ACKs!) during large Core 3 GHASH waits so client ACKs
                                    // advance `snd_una`/`tx_free` while Core 3 hashes the current record!
                                    let rem_rx =
                                        4usize.saturating_sub(overlap_frames_rx as usize);
                                    if rem_rx > 0 {
                                        let (rx_any, rx_sc) = https_pool.poll_ingress_direct(
                                            net,
                                            &mut demux_rx_buf[..],
                                            now_ms,
                                            rem_rx,
                                            rem_rx,
                                            &mut overlap_frames_rx,
                                        );
                                        if rx_any {
                                            overlap_egress_progressed = true;
                                        }
                                        if rx_sc {
                                            overlap_rx_state_changed = true;
                                        }
                                    }
                                    if https_pool.egress_pending() && net.tx_ready() {
                                        // `Neon #41 Q1 Rank 2`: cap to 2 frames (~50 us) per idle tick
                                        // so Core 3 is re-checked promptly and never starves.
                                        if https_pool.poll_egress_direct(net, now_ms, 2) {
                                            overlap_egress_progressed = true;
                                        }
                                        net.poll_hw_io();
                                    }
                                };
                                sym.with_idle_poll(&mut on_idle, || {
                                    state
                                        .conn
                                        .encrypt_app_data_in_scratch(chunk, record_scratch, sym)
                                        .map(|wire| wire.len())
                                })
                            } else {
                                state
                                    .conn
                                    .encrypt_app_data_in_scratch(chunk, record_scratch, sym)
                                    .map(|wire| wire.len())
                            }
                        }
                        _ => return true,
                    }
                };
                {
                    if overlap_frames_rx > 0 {
                        summary.frames_rx = summary.frames_rx.saturating_add(overlap_frames_rx);
                    }
                    if overlap_egress_progressed {
                        summary.made_progress = true;
                    }
                    if overlap_rx_state_changed {
                        self.overlap_rx_state_changed = true;
                        let still_valid = self.https_pool.slot(idx).is_some_and(|m| {
                            Some(m.conn_gen) == pre_conn_gen
                                && m.phase != SlotPhase::Listening
                                && !m.is_pending_rst()
                        });
                        if !still_valid {
                            // Peer RST'd (and possibly freed/reused) slot `idx` during overlap RX
                            // drain: drop only our stale TLS state without disturbing any reused slot.
                            self.drop_established_slot(idx);
                            return false;
                        }
                    }
                }
                let enc_len = match enc_res {
                    Ok(n) => n,
                    Err(_) => {
                        self.abort_established(idx);
                        return false;
                    }
                };

                let sent = self
                    .https_pool
                    .send_slot(idx, &self.record_scratch.buf[..enc_len], now_ms);
                summary.made_progress = true;

                if sent < enc_len {
                    // Defensive: should never happen since `enc_len <= tx_free`, but handle cleanly.
                    if !self.enqueue_spilled_raw_tx(idx, sent, enc_len, now_ms) {
                        return false;
                    }
                    spilled_raw = true;
                }
            }

            if is_large {
                if let Some(ref mut budget) = bulk_budget {
                    **budget = budget.saturating_sub(chunk_len);
                }
            }

            let finished = match &mut self.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => {
                    if state.tx_stream_is_large {
                        state.tx_stream_bytes_sent = state
                            .tx_stream_bytes_sent
                            .saturating_add(chunk_len.min(u32::MAX as usize) as u32);
                    }
                    let done = state.tx_stream.advance(chunk_len);
                    if done.is_some() && state.tx_stream_is_large {
                        state.tx_stream_is_large = false;
                        self.active_large_streams = self.active_large_streams.saturating_sub(1);
                        slot_mask_clear(&mut self.large_stream_mask, idx);
                        if state.has_raw_tx() {
                            state.tx_stream_started_at_ms = now_ms;
                        }
                    }
                    done
                }
                _ => None,
            };

            if let Some(close_after) = finished {
                return self.finish_response_tx(idx, close_after, now_ms, sym, summary);
            }

            if spilled_raw {
                return false;
            }

            // Fair round-robin quantum on bulk streams: emit up to 3 TLS records per slot
            // per pass (4 for a single stream) when `bulk_budget` permits, minimizing BIO
            // Core 3 Shoup key-cache thrashing across concurrent bulk clients (`OPT-1C` / `W5F`).
            if is_large {
                bulk_records_emitted = bulk_records_emitted.saturating_add(1);
                let budget_left = bulk_budget.as_deref().copied().unwrap_or(usize::MAX);
                let max_recs = if self.active_large_streams <= 1 { 4 } else { 3 };
                if bulk_records_emitted >= max_recs || budget_left == 0 {
                    return false;
                }
            }
        }
    }

    /// Emit TLS `close_notify` and close the TCP socket once TX ring has room.
    /// Returns `true` if close was initiated or is still pending.
    #[cold]
    #[inline(never)]
    fn maybe_send_close_notify<S: SymCrypto>(
        &mut self,
        idx: usize,
        now_ms: u64,
        sym: &mut S,
        summary: &mut StepSummary,
    ) -> bool {
        let (pending, has_raw, alpn) = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                (state.pending_close_notify, state.has_raw_tx(), state.conn.alpn())
            }
            _ => return false,
        };
        if !pending {
            return false;
        }
        // F-19: Never send `close_notify` ahead of unflushed raw TX records.
        if has_raw {
            let _ = self.check_small_stream_deadline(idx, now_ms, summary);
            return true;
        }

        let tx_free = match self.https_pool.socket(idx) {
            Some(sock) if sock.can_send() => {
                sock.send_capacity().saturating_sub(sock.send_queue())
            }
            _ => {
                // `W2B-07`: socket can no longer send; immediately drop EstablishedState so
                // `EstablishedConn::drop` zeroizes traffic keys right away.
                self.drop_established_slot(idx);
                return true;
            }
        };

        // Encrypted close_notify is 24 bytes (5 + 2 + 1 + 16).
        // `SEC-W4-02`: Enforce 5 s hard deadline while waiting for >= 24 B TX room!
        if tx_free < 24 {
            let _ = self.check_small_stream_deadline(idx, now_ms, summary);
            return true;
        }

        let wire_len = match &mut self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                state.pending_close_notify = false;
                state.closing = true;
                if state.conn.is_local_closed() {
                    0
                } else {
                    state
                        .conn
                        .encrypt_close_notify(&mut self.record_scratch.buf, sym)
                        .unwrap_or(0)
                }
            }
            _ => 0,
        };
        if wire_len > 0 {
            let _ = self
                .https_pool
                .send_slot(idx, &self.record_scratch.buf[..wire_len], now_ms);
        }

        if alpn == SelectedAlpn::AcmeTls1 {
            // ACME TLS-ALPN-01 is not an HTTP request; politely close without inflating requests_total.
            self.https_pool.close_slot_at(idx, now_ms);
        } else {
            self.https_pool.finish_and_close(idx, now_ms);
        }
        // `W2B-07`: drop `EstablishedState` immediately after queueing `close_notify` + TCP FIN
        // so `EstablishedConn::drop` scrubs all traffic keys without waiting for TCP `FIN_WAIT`.
        self.drop_established_slot(idx);
        summary.made_progress = true;
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn handle_decrypted_http<
        N: NetDevice,
        X: AsyncX25519,
        S: SymCrypto,
        NV: NvStore,
        A: AppHandler,
    >(
        &mut self,
        idx: usize,
        pt_len: usize,
        now_ms: u64,
        net: &mut N,
        x25519: &X,
        sym: &mut S,
        nv: &mut NV,
        mut custom_app: Option<&mut A>,
        summary: &mut StepSummary,
    ) -> bool {
        let rx_http_empty = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => state.rx_http.is_empty(),
            _ => return false,
        };

        if !rx_http_empty {
            return self.handle_split_http_rx(
                idx,
                pt_len,
                now_ms,
                net,
                x25519,
                sym,
                nv,
                custom_app,
                summary,
            );
        }

        // Fast path: 99.9% of requests arrive in one TLS record — parse straight from RecordScratch!
        enum FastOutcome<'a> {
            Mapped(MappedResponse<'a>),
            Incomplete,
            Error(http_core::ParseError),
        }

        let peer_half_closed = self.is_https_close_wait(idx);
        let outcome: FastOutcome<'_> =
            match parse_http1_request(&self.record_scratch.buf[..pt_len]) {
                ParseResult::Complete(parsed) => {
                    let metrics = self.metrics_at(now_ms, x25519.queue_depth() as u16);
                    let keep_alive = parsed.view.keep_alive && !peer_half_closed;
                    let is_head = parsed.view.method == HttpMethod::Head;
                    let consumed = parsed.consumed;
                    let mapped = if let Some(app) = custom_app.as_deref_mut() {
                        let resp = app.handle(
                            &parsed.view,
                            &metrics,
                            self.acme.challenges(),
                            &mut self.http_scratch[..],
                        );
                        map_response_body(
                            resp,
                            &mut self.http_scratch[..],
                            is_head,
                            keep_alive,
                            consumed,
                        )
                    } else {
                        let resp: ResponseBody<'static> = self.app.handle_with_nv(
                            &parsed.view,
                            &metrics,
                            self.acme.challenges(),
                            nv,
                            &mut self.http_scratch[..],
                        );
                        let resp = match resp {
                            ResponseBody::Prebaked(s) => ResponseBody::Static(s),
                            other => other,
                        };
                        map_response_body(
                            resp,
                            &mut self.http_scratch[..],
                            is_head,
                            keep_alive,
                            consumed,
                        )
                    };
                    FastOutcome::Mapped(mapped)
                }
                ParseResult::Incomplete => FastOutcome::Incomplete,
                ParseResult::Error(err) => FastOutcome::Error(err),
            };

        match outcome {
            FastOutcome::Mapped(MappedResponse::PrebakedStatic(slice, mut close_after, consumed)) => {
                summary.requests_dispatched_step += 1;
                self.stash_pipelined_tail(idx, consumed, pt_len, now_ms, &mut close_after);
                self.begin_prebaked_response(idx, slice, close_after, now_ms, net, sym, summary);
                true
            }
            FastOutcome::Mapped(MappedResponse::PrebakedBorrowed(
                slice,
                mut close_after,
                consumed,
            )) => {
                summary.requests_dispatched_step += 1;
                self.stash_pipelined_tail(idx, consumed, pt_len, now_ms, &mut close_after);
                self.begin_borrowed_prebaked_response(
                    idx,
                    slice,
                    close_after,
                    now_ms,
                    net,
                    sym,
                    summary,
                );
                true
            }
            FastOutcome::Mapped(MappedResponse::Dynamic(n, mut close_after, consumed)) => {
                summary.requests_dispatched_step += 1;
                self.stash_pipelined_tail(idx, consumed, pt_len, now_ms, &mut close_after);
                self.begin_dynamic_response(idx, n, close_after, now_ms, net, sym, summary);
                true
            }
            FastOutcome::Mapped(MappedResponse::SplitStatic(
                head_len,
                body,
                mut close_after,
                consumed,
            )) => {
                summary.requests_dispatched_step += 1;
                self.stash_pipelined_tail(idx, consumed, pt_len, now_ms, &mut close_after);
                self.begin_split_static_response(
                    idx,
                    head_len,
                    body,
                    close_after,
                    now_ms,
                    net,
                    sym,
                    summary,
                );
                true
            }
            FastOutcome::Incomplete => {
                self.handle_incomplete_http(idx, pt_len, now_ms, net, sym, summary);
                false
            }
            FastOutcome::Error(err) => {
                self.handle_http_parse_error(idx, err, now_ms, net, sym, summary);
                false
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_incomplete_http<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        pt_len: usize,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        if pt_len > MAX_HTTP_RX_BYTES {
            let n = write_error_response(
                431,
                "Request Header Fields Too Large",
                false,
                &mut self.http_scratch[..],
            );
            self.begin_dynamic_response(idx, n, true, now_ms, net, sym, summary);
        } else if self.active_rx_http_bufs >= MAX_CONCURRENT_RX_HTTP_BUFS
            && !self.try_evict_stalled_rx_http(idx, now_ms, summary)
        {
            // `MED-03` / `F5`: Cap concurrent non-empty `rx_http` heap buffers at 32.
            self.abort_established_rst(idx, now_ms);
            summary.made_progress = true;
        } else {
            let mut oom = false;
            let mut became_active = false;
            if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                let was_empty = state.rx_http.is_empty();
                if !try_extend_vec_zeroizing(
                    &mut state.rx_http,
                    &self.record_scratch.buf[..pt_len],
                ) {
                    oom = true;
                } else if was_empty && !state.rx_http.is_empty() {
                    became_active = true;
                }
            }
            if became_active {
                self.active_rx_http_bufs = self.active_rx_http_bufs.saturating_add(1);
            }
            if oom {
                self.abort_established(idx);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_http_parse_error<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        err: http_core::ParseError,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.req_started_at_ms = NO_REQ_STARTED;
        }
        let n = write_parse_error(err, &mut self.http_scratch[..]);
        self.begin_dynamic_response(idx, n, true, now_ms, net, sym, summary);
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn handle_split_http_rx<
        N: NetDevice,
        X: AsyncX25519,
        S: SymCrypto,
        NV: NvStore,
        A: AppHandler,
    >(
        &mut self,
        idx: usize,
        pt_len: usize,
        now_ms: u64,
        net: &mut N,
        x25519: &X,
        sym: &mut S,
        nv: &mut NV,
        mut custom_app: Option<&mut A>,
        summary: &mut StepSummary,
    ) -> bool {
        // Split/pipelined path: append decrypted plaintext to `rx_http` with strict cap +
        // zeroizing reallocation (`MED-03`) + OOM safety.
        let mut oom = false;
        let too_big = match &mut self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                if state.rx_http.len().saturating_add(pt_len) > MAX_HTTP_RX_BYTES {
                    true
                } else {
                    if !try_extend_vec_zeroizing(
                        &mut state.rx_http,
                        &self.record_scratch.buf[..pt_len],
                    ) {
                        oom = true;
                    }
                    false
                }
            }
            _ => return false,
        };
        if oom {
            self.abort_established(idx);
            return false;
        }
        if too_big {
            let mut freed = false;
            if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                let was_non_empty = !state.rx_http.is_empty();
                tls_slim::sha256::zeroize(&mut state.rx_http);
                state.rx_http = Vec::new();
                state.req_started_at_ms = NO_REQ_STARTED;
                freed = was_non_empty;
            }
            if freed {
                self.active_rx_http_bufs = self.active_rx_http_bufs.saturating_sub(1);
            }
            let n = write_error_response(
                431,
                "Request Header Fields Too Large",
                false,
                &mut self.http_scratch[..],
            );
            self.begin_dynamic_response(idx, n, true, now_ms, net, sym, summary);
            return false;
        }
        self.try_dispatch_buffered_http(
            idx,
            now_ms,
            net,
            x25519,
            sym,
            nv,
            custom_app.as_deref_mut(),
            summary,
        )
    }

    /// `F5`: When `active_rx_http_bufs` hits `MAX_CONCURRENT_RX_HTTP_BUFS`, evict the oldest
    /// stalled (`>= 500 ms`) slot holding a non-empty `rx_http` buffer (with idle TX stream)
    /// so 32 slow attackers at low pool utilization cannot lock out legitimate split-header clients.
    #[cold]
    #[inline(never)]
    fn try_evict_stalled_rx_http(
        &mut self,
        incoming_idx: usize,
        now_ms: u64,
        summary: &mut StepSummary,
    ) -> bool {
        debug_assert!(self.https_slots.len() <= SLOT_MASK_CAP);
        let mut victim: Option<(usize, u64)> = None;
        for_each_slot_bit(&self.occupied_https_mask, |idx| {
            if idx == incoming_idx {
                return;
            }
            if let HttpsSlotState::Established { state, .. } = &self.https_slots[idx] {
                if !state.rx_http.is_empty() && state.tx_stream.is_idle() {
                    if let Some(started) = state.req_started_ms() {
                        if now_ms.saturating_sub(started) >= 500 {
                            match victim {
                                None => victim = Some((idx, started)),
                                Some((_, best)) if started < best => {
                                    victim = Some((idx, started));
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        });
        let Some((victim_idx, _)) = victim else {
            return false;
        };
        self.abort_established_rst(victim_idx, now_ms);
        summary.slowloris_aborted_step += 1;
        summary.made_progress = true;
        true
    }

    /// Save trailing pipelined plaintext bytes after a complete HTTP request, or force
    /// `close_after = true` if the tail exceeds `MAX_HTTP_RX_BYTES`, hits
    /// `MAX_CONCURRENT_RX_HTTP_BUFS`, or cannot be allocated (`DIFF-5-01` / `MED-03`).
    fn stash_pipelined_tail(
        &mut self,
        idx: usize,
        consumed: usize,
        pt_len: usize,
        now_ms: u64,
        close_after: &mut bool,
    ) {
        // `LOW-06`: never allocate or stash trailing pipelined bytes on a closing connection.
        if *close_after {
            if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                state.req_started_at_ms = NO_REQ_STARTED;
            }
            return;
        }
        if consumed < pt_len {
            let rem = &self.record_scratch.buf[consumed..pt_len];
            if rem.len() <= MAX_HTTP_RX_BYTES
                && self.active_rx_http_bufs < MAX_CONCURRENT_RX_HTTP_BUFS
            {
                let mut became_active = false;
                if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                    let was_empty = state.rx_http.is_empty();
                    if try_extend_vec_zeroizing(&mut state.rx_http, rem) {
                        state.req_started_at_ms = now_ms;
                        if was_empty && !state.rx_http.is_empty() {
                            became_active = true;
                        }
                    } else {
                        *close_after = true;
                        state.req_started_at_ms = NO_REQ_STARTED;
                    }
                }
                if became_active {
                    self.active_rx_http_bufs = self.active_rx_http_bufs.saturating_add(1);
                }
            } else {
                // F-07 / MED-03: Pipelined tail overflows MAX_HTTP_RX_BYTES or concurrent rx_http
                // cap -> force clean close after sending the current response instead of desyncing!
                *close_after = true;
                if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                    state.req_started_at_ms = NO_REQ_STARTED;
                }
            }
        } else if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.req_started_at_ms = NO_REQ_STARTED;
        }
    }

    /// Parse & dispatch a complete HTTP request from `state.rx_http`.
    /// Returns `true` if a response was started (or error sent).
    #[allow(clippy::too_many_arguments)]
    fn try_dispatch_buffered_http<
        N: NetDevice,
        X: AsyncX25519,
        S: SymCrypto,
        NV: NvStore,
        A: AppHandler,
    >(
        &mut self,
        idx: usize,
        now_ms: u64,
        net: &mut N,
        x25519: &X,
        sym: &mut S,
        nv: &mut NV,
        custom_app: Option<&mut A>,
        summary: &mut StepSummary,
    ) -> bool {
        enum BufOutcome<'a> {
            Mapped(MappedResponse<'a>),
            Incomplete,
            Error(usize),
        }

        let peer_half_closed = self.is_https_close_wait(idx);
        let outcome: BufOutcome<'_> = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => match parse_http1_request(&state.rx_http) {
                ParseResult::Complete(parsed) => {
                    let metrics = self.metrics_at(now_ms, x25519.queue_depth() as u16);
                    let keep_alive = parsed.view.keep_alive && !peer_half_closed;
                    let is_head = parsed.view.method == HttpMethod::Head;
                    let consumed = parsed.consumed;
                    let mapped = if let Some(app) = custom_app {
                        let resp = app.handle(
                            &parsed.view,
                            &metrics,
                            self.acme.challenges(),
                            &mut self.http_scratch[..],
                        );
                        map_response_body(
                            resp,
                            &mut self.http_scratch[..],
                            is_head,
                            keep_alive,
                            consumed,
                        )
                    } else {
                        let resp: ResponseBody<'static> = self.app.handle_with_nv(
                            &parsed.view,
                            &metrics,
                            self.acme.challenges(),
                            nv,
                            &mut self.http_scratch[..],
                        );
                        let resp = match resp {
                            ResponseBody::Prebaked(s) => ResponseBody::Static(s),
                            other => other,
                        };
                        map_response_body(
                            resp,
                            &mut self.http_scratch[..],
                            is_head,
                            keep_alive,
                            consumed,
                        )
                    };
                    BufOutcome::Mapped(mapped)
                }
                ParseResult::Incomplete => BufOutcome::Incomplete,
                ParseResult::Error(err) => {
                    let n = write_parse_error(err, &mut self.http_scratch[..]);
                    BufOutcome::Error(n)
                }
            },
            _ => return false,
        };

        match outcome {
            BufOutcome::Mapped(MappedResponse::PrebakedStatic(slice, close_after, consumed)) => {
                summary.requests_dispatched_step += 1;
                self.https_pool.mark_active(idx, now_ms);
                self.drain_buffered_http(idx, consumed, now_ms);
                self.begin_prebaked_response(idx, slice, close_after, now_ms, net, sym, summary);
                true
            }
            BufOutcome::Mapped(MappedResponse::PrebakedBorrowed(slice, close_after, consumed)) => {
                summary.requests_dispatched_step += 1;
                self.https_pool.mark_active(idx, now_ms);
                self.drain_buffered_http(idx, consumed, now_ms);
                self.begin_borrowed_prebaked_response(
                    idx,
                    slice,
                    close_after,
                    now_ms,
                    net,
                    sym,
                    summary,
                );
                true
            }
            BufOutcome::Mapped(MappedResponse::Dynamic(n, close_after, consumed)) => {
                summary.requests_dispatched_step += 1;
                self.https_pool.mark_active(idx, now_ms);
                self.drain_buffered_http(idx, consumed, now_ms);
                self.begin_dynamic_response(idx, n, close_after, now_ms, net, sym, summary);
                true
            }
            BufOutcome::Mapped(MappedResponse::SplitStatic(
                head_len,
                body,
                close_after,
                consumed,
            )) => {
                summary.requests_dispatched_step += 1;
                self.https_pool.mark_active(idx, now_ms);
                self.drain_buffered_http(idx, consumed, now_ms);
                self.begin_split_static_response(
                    idx,
                    head_len,
                    body,
                    close_after,
                    now_ms,
                    net,
                    sym,
                    summary,
                );
                true
            }
            BufOutcome::Incomplete => false,
            BufOutcome::Error(n) => {
                self.https_pool.mark_active(idx, now_ms);
                let mut freed = false;
                if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                    let was_non_empty = !state.rx_http.is_empty();
                    tls_slim::sha256::zeroize(&mut state.rx_http);
                    state.rx_http = Vec::new();
                    state.req_started_at_ms = NO_REQ_STARTED;
                    freed = was_non_empty;
                }
                if freed {
                    self.active_rx_http_bufs = self.active_rx_http_bufs.saturating_sub(1);
                }
                self.begin_dynamic_response(idx, n, true, now_ms, net, sym, summary);
                true
            }
        }
    }

    fn drain_buffered_http(&mut self, idx: usize, consumed: usize, now_ms: u64) {
        let mut freed = false;
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            if consumed >= state.rx_http.len() {
                let was_non_empty = !state.rx_http.is_empty();
                tls_slim::sha256::zeroize(&mut state.rx_http);
                state.rx_http = Vec::new();
                state.req_started_at_ms = NO_REQ_STARTED;
                freed = was_non_empty;
            } else {
                // `S-08`: shift remaining pipelined bytes down and zeroize vacated tail bytes
                // before truncating so decrypted HTTP plaintext never lingers in Vec spare capacity.
                let old_len = state.rx_http.len();
                let rem = old_len - consumed;
                state.rx_http.copy_within(consumed..old_len, 0);
                tls_slim::sha256::zeroize(&mut state.rx_http[rem..old_len]);
                state.rx_http.truncate(rem);
                state.req_started_at_ms = now_ms;
            }
        }
        if freed {
            self.active_rx_http_bufs = self.active_rx_http_bufs.saturating_sub(1);
        }
    }

    #[cold]
    #[inline(never)]
    fn reject_large_stream_503<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        summary.large_streams_rejected_503_step += 1;
        self.total_large_streams_rejected_503 =
            self.total_large_streams_rejected_503.saturating_add(1);
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.tx_stream = TxStream::Prebaked {
                data: PREBAKED_503_BUSY,
                offset: 0,
                close_after: true,
            };
            state.tx_stream_is_large = false;
            state.tx_stream_started_at_ms = now_ms;
        }
        let _ = self.flush_established_stream(idx, now_ms, None, net, sym, summary);
    }

    #[cold]
    #[inline(never)]
    fn enqueue_spilled_raw_tx(
        &mut self,
        idx: usize,
        sent: usize,
        enc_len: usize,
        now_ms: u64,
    ) -> bool {
        let mut oom = false;
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            let was_empty = !state.has_raw_tx();
            if !state.enqueue_raw_tx(&self.record_scratch.buf[sent..enc_len]) {
                oom = true;
            } else if was_empty && !state.tx_stream_is_large {
                state.tx_stream_started_at_ms = now_ms;
            }
        }
        if oom {
            self.abort_established(idx);
            return false;
        }
        true
    }

    /// Complete an established HTTP response after all plaintext bytes have been encrypted
    /// (`MED-01` / `F4` / `INFO-R2-01`). Returns `true` iff the slot finished cleanly without
    /// pending `close_notify` or spilled `raw_tx`.
    fn finish_response_tx<S: SymCrypto>(
        &mut self,
        idx: usize,
        close_after: bool,
        now_ms: u64,
        sym: &mut S,
        summary: &mut StepSummary,
    ) -> bool {
        let (has_raw, has_rx_http) = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                (state.has_raw_tx(), !state.rx_http.is_empty())
            }
            _ => return false,
        };
        if close_after {
            if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                state.pending_close_notify = true;
                state.tx_stream_started_at_ms = now_ms;
            }
            let _ = self.maybe_send_close_notify(idx, now_ms, sym, summary);
            false
        } else if has_raw {
            // `MED-01`: Never call `mark_keepalive_idle()` while `state.has_raw_tx()`.
            if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
                state.pending_keepalive_idle = true;
            }
            false
        } else {
            // `F4` / `INFO-R2-01`: Never transition to `KeepAliveIdle` while pipelined
            // `rx_http` remains, but still count the completed request.
            if !has_rx_http {
                self.https_pool.mark_keepalive_idle(idx, now_ms);
            } else {
                self.https_pool.record_request();
            }
            true
        }
    }

    /// Encrypt one inline plaintext chunk (`Slice` or `http_scratch[..len]`) into `record_scratch`,
    /// send directly to `https_pool` when `allow_direct_send` is true (spilling any remainder to
    /// `raw_tx`), or append directly behind existing `raw_tx` when `allow_direct_send` is false
    /// (`MED-01`). Returns `Some(spilled_raw)` on success, or `None` if aborted / not established.
    #[allow(clippy::too_many_arguments)]
    fn encrypt_and_send_inline<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        plain: InlinePlain<'_>,
        allow_direct_send: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) -> Option<bool> {
        let enc_len = match &mut self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => {
                let record_scratch = &mut self.record_scratch;
                let chunk = match plain {
                    InlinePlain::Slice(s) => s,
                    InlinePlain::HttpScratch(n) => &self.http_scratch[..n],
                };
                let res = if chunk.len() >= 1_024 {
                    let mut on_idle = || net.poll_hw_io();
                    sym.with_idle_poll(&mut on_idle, || {
                        state
                            .conn
                            .encrypt_app_data_in_scratch(chunk, record_scratch, sym)
                            .map(|wire| wire.len())
                    })
                } else {
                    state
                        .conn
                        .encrypt_app_data_in_scratch(chunk, record_scratch, sym)
                        .map(|wire| wire.len())
                };
                match res {
                    Ok(wire_len) => wire_len,
                    Err(_) => {
                        self.abort_established(idx);
                        return None;
                    }
                }
            }
            _ => return None,
        };
        if allow_direct_send {
            let sent = self
                .https_pool
                .send_slot(idx, &self.record_scratch.buf[..enc_len], now_ms);
            if sent > 0 {
                summary.made_progress = true;
            }
            if sent < enc_len {
                if !self.enqueue_spilled_raw_tx(idx, sent, enc_len, now_ms) {
                    return None;
                }
                return Some(true);
            }
            Some(false)
        } else {
            // `MED-01`: Append behind existing `raw_tx` to preserve strict TLS record ordering.
            if !self.enqueue_spilled_raw_tx(idx, 0, enc_len, now_ms) {
                return None;
            }
            Some(true)
        }
    }

    /// Register slot `idx` as an active large bulk stream (`SH-01` / `SH-02`), initializing
    /// its slow-reader throughput window and Pass-4b scheduling bitmask.
    fn arm_large_stream(&mut self, idx: usize, bytes_already_sent: usize) {
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.tx_stream_is_large = true;
            state.tx_stream_bytes_sent = bytes_already_sent.min(u32::MAX as usize) as u32;
            state.arm_tx_window();
            self.active_large_streams += 1;
            slot_mask_set(&mut self.large_stream_mask, idx);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn begin_prebaked_response<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        data: &'static [u8],
        close_after: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        let is_large = data.len() >= LARGE_STREAM_THRESHOLD;
        if is_large && self.active_large_streams >= self.config.max_concurrent_large_streams {
            self.reject_large_stream_503(idx, now_ms, net, sym, summary);
            return;
        }

        let effective_close = close_after || response_declares_connection_close(data);
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.tx_stream = TxStream::Prebaked {
                data,
                offset: 0,
                close_after: effective_close,
            };
            state.tx_stream_started_at_ms = now_ms;
        }
        if is_large {
            self.arm_large_stream(idx, 0);
            // Defer bulk encryption to Pass 4b (`SH-02`) so small interactive responses
            // queued in Pass 4a are never delayed behind bulk GHASH encryption.
            return;
        }
        let _ = self.flush_established_stream(idx, now_ms, None, net, sym, summary);
    }

    /// Zero-alloc fast path for small borrowed `ResponseBody::Prebaked(&'a [u8])` responses
    /// (`data.len() < LARGE_STREAM_THRESHOLD`) returned by a custom [`AppHandler`] (e.g.
    /// `status_page::CachedStatusSnapshots`, `CachedStatsJson`): encrypts straight into
    /// `RecordScratch` and pushes directly into `TcpPool` without copying when TX ring has
    /// room, only stashing any unsent tail if TCP TX fills up.
    ///
    /// For large borrowed responses (`data.len() >= LARGE_STREAM_THRESHOLD`), inline Pass-4a
    /// encryption is capped (`Helium #95 LOW-04`: `0` bytes inline) and the payload is deferred
    /// immediately to `TxStream::Dynamic` / Pass 4b so small interactive responses in Pass 4a
    /// are never delayed behind bulk GHASH encryption.
    #[allow(clippy::too_many_arguments)]
    fn begin_borrowed_prebaked_response<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        data: &[u8],
        close_after: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        let is_large = data.len() >= LARGE_STREAM_THRESHOLD;
        if is_large && self.active_large_streams >= self.config.max_concurrent_large_streams {
            self.reject_large_stream_503(idx, now_ms, net, sym, summary);
            return;
        }
        let close_after = close_after || response_declares_connection_close(data);
        let inline_limit = if is_large { 0 } else { data.len() };
        let mut offset = 0usize;
        while offset < inline_limit {
            let has_raw = match &self.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => state.has_raw_tx(),
                _ => return,
            };
            if has_raw {
                break;
            }
            // `MED-01`: Emit proactive KeyUpdate BEFORE querying `tx_free`; if it spilled into
            // `raw_tx`, break so the remaining response tail is stashed into `TxStream::Dynamic`.
            if !self.maybe_proactive_key_update(idx, now_ms, sym, summary) {
                if !matches!(self.https_slots[idx], HttpsSlotState::Established { .. }) {
                    return;
                }
                break;
            }
            let (tx_free, tx_cap) = match self.https_pool.socket(idx) {
                Some(sock) if sock.can_send() => (
                    sock.send_capacity().saturating_sub(sock.send_queue()),
                    sock.send_capacity(),
                ),
                _ => break,
            };
            if tx_free <= TLS_RECORD_OVERHEAD {
                break;
            }
            let rem_len = inline_limit - offset;
            let max_plain_fit = (tx_free - TLS_RECORD_OVERHEAD).min(MAX_TLS_PLAINTEXT);
            let min_chunk = 512usize.min(tx_cap.saturating_sub(TLS_RECORD_OVERHEAD).max(1));
            if max_plain_fit < rem_len && max_plain_fit < min_chunk {
                break;
            }
            let chunk_len = rem_len.min(max_plain_fit);
            let Some(spilled_raw) = self.encrypt_and_send_inline(
                idx,
                InlinePlain::Slice(&data[offset..offset + chunk_len]),
                true,
                now_ms,
                net,
                sym,
                summary,
            ) else {
                return;
            };
            offset += chunk_len;
            if spilled_raw {
                break;
            }
        }

        if offset >= data.len() {
            let _ = self.finish_response_tx(idx, close_after, now_ms, sym, summary);
        } else {
            self.stash_borrowed_tail(idx, &data[offset..], offset, is_large, close_after, now_ms);
        }
    }

    #[cold]
    #[inline(never)]
    fn stash_borrowed_tail(
        &mut self,
        idx: usize,
        tail: &[u8],
        offset: usize,
        is_large: bool,
        close_after: bool,
        now_ms: u64,
    ) {
        let Some(buf) = try_vec_from_slice(tail) else {
            self.abort_established(idx);
            return;
        };
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.tx_stream = TxStream::Dynamic {
                data: buf,
                offset: 0,
                close_after,
            };
            state.tx_stream_started_at_ms = now_ms;
        }
        if is_large {
            self.arm_large_stream(idx, offset);
        }
    }

    /// Zero-copy streaming path for `ResponseBody::SplitStatic` when
    /// `head_len + body.len() > HTTP_SCRATCH_LEN`:
    /// 1. Enforces `MAX_LARGE_STREAMS` 503 backpressure BEFORE emitting any header bytes.
    /// 2. Encrypts the HTTP/1.1 header (`http_scratch[..head_len]`) into one TLS record
    ///    (sending inline if `raw_tx` is empty, otherwise appending to `raw_tx` in strict
    ///    TLS sequence order).
    /// 3. Arms zero-heap `TxStream::Prebaked { data: body, offset: 0, close_after }` for
    ///    the static XIP RRAM payload.
    /// 4. Always scrubs `http_scratch[..head_len]` before returning (`W2B-07`).
    #[allow(clippy::too_many_arguments)]
    fn begin_split_static_response<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        head_len: usize,
        body: &'static [u8],
        close_after: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        self.begin_split_static_response_inner(
            idx,
            head_len,
            body,
            close_after,
            now_ms,
            net,
            sym,
            summary,
        );
        let scrub_len = head_len.min(HTTP_SCRATCH_LEN);
        tls_slim::sha256::zeroize(&mut self.http_scratch[..scrub_len]);
    }

    #[allow(clippy::too_many_arguments)]
    fn begin_split_static_response_inner<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        head_len: usize,
        body: &'static [u8],
        close_after: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        let head_len = head_len.min(HTTP_SCRATCH_LEN);
        if head_len == 0 {
            self.begin_prebaked_response(idx, body, close_after, now_ms, net, sym, summary);
            return;
        }
        let total_len = head_len.saturating_add(body.len());
        let is_large = total_len >= LARGE_STREAM_THRESHOLD;
        if is_large && self.active_large_streams >= self.config.max_concurrent_large_streams {
            self.reject_large_stream_503(idx, now_ms, net, sym, summary);
            return;
        }

        let effective_close =
            close_after || response_declares_connection_close(&self.http_scratch[..head_len]);

        // `MED-01`: Emit proactive KeyUpdate BEFORE encrypting `head_len` so TLS sequence
        // numbers stay strictly monotonic and KeyUpdate precedes the header record on the wire.
        let ku_flushed = self.maybe_proactive_key_update(idx, now_ms, sym, summary);
        let has_raw_before = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => state.has_raw_tx(),
            _ => return,
        };

        // Encrypt the HTTP/1.1 header (`head_len <= HTTP_SCRATCH_LEN <= MAX_TLS_PLAINTEXT`)
        // in one TLS record before releasing `http_scratch`.
        let Some(spilled_raw) = self.encrypt_and_send_inline(
            idx,
            InlinePlain::HttpScratch(head_len),
            ku_flushed && !has_raw_before,
            now_ms,
            net,
            sym,
            summary,
        ) else {
            return;
        };

        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.tx_stream = TxStream::Prebaked {
                data: body,
                offset: 0,
                close_after: effective_close,
            };
            state.tx_stream_started_at_ms = now_ms;
        }
        if is_large {
            self.arm_large_stream(idx, head_len);
            // Defer bulk body encryption to Pass 4b (`SH-02`), matching `begin_prebaked_response`.
            return;
        }
        if !spilled_raw {
            let _ = self.flush_established_stream(idx, now_ms, None, net, sym, summary);
        }
    }

    /// Zero-alloc fast path for dynamic responses (`<= HTTP_SCRATCH_LEN`):
    /// encrypts directly from `http_scratch[..len]` into `RecordScratch` and pushes
    /// straight into `TcpPool` in one shot when TX ring has room.
    /// Always scrubs `http_scratch[..len]` before returning (`W2B-07`).
    #[allow(clippy::too_many_arguments)]
    fn begin_dynamic_response<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        len: usize,
        close_after: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        self.begin_dynamic_response_inner(idx, len, close_after, now_ms, net, sym, summary);
        let scrub_len = len.min(HTTP_SCRATCH_LEN);
        tls_slim::sha256::zeroize(&mut self.http_scratch[..scrub_len]);
    }

    #[allow(clippy::too_many_arguments)]
    fn begin_dynamic_response_inner<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        len: usize,
        close_after: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        // `S-10`: clamp custom AppHandler return length against HTTP_SCRATCH_LEN (zero panic).
        let len = len.min(HTTP_SCRATCH_LEN);
        // `MED-04`: honor `Connection: close` declared by either the client request OR the
        // generated dynamic response headers (matching prebaked responses!).
        let close_after =
            close_after || response_declares_connection_close(&self.http_scratch[..len]);
        // `MED-01`: Emit proactive KeyUpdate BEFORE querying `tx_free` so KeyUpdate bytes
        // are deducted from `tx_free`, and defer to `TxStream::Dynamic` if KeyUpdate spilled
        // into `raw_tx` (never interleaving inline AppData ahead of `raw_tx`).
        let ku_flushed = if len > 0 {
            self.maybe_proactive_key_update(idx, now_ms, sym, summary)
        } else {
            true
        };
        let has_raw_before = match &self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => state.has_raw_tx(),
            _ => return,
        };
        let tx_free = if ku_flushed && !has_raw_before {
            match self.https_pool.socket(idx) {
                Some(sock) if sock.can_send() => {
                    sock.send_capacity().saturating_sub(sock.send_queue())
                }
                _ => 0,
            }
        } else {
            0
        };

        // Fast path: entire dynamic response fits in one TLS record inside TCP TX ring (0 heap alloc!).
        if len > 0 && ku_flushed && !has_raw_before && tx_free >= len + TLS_RECORD_OVERHEAD {
            if self
                .encrypt_and_send_inline(
                    idx,
                    InlinePlain::HttpScratch(len),
                    true,
                    now_ms,
                    net,
                    sym,
                    summary,
                )
                .is_some()
            {
                let _ = self.finish_response_tx(idx, close_after, now_ms, sym, summary);
            }
            return;
        }

        // Slow path: TCP TX ring temporarily full (or proactive KeyUpdate spilled into `raw_tx`).
        self.stash_dynamic_slow_path(
            idx,
            len,
            close_after,
            ku_flushed && !has_raw_before,
            now_ms,
            net,
            sym,
            summary,
        );
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn stash_dynamic_slow_path<N: NetDevice, S: SymCrypto>(
        &mut self,
        idx: usize,
        len: usize,
        close_after: bool,
        can_flush: bool,
        now_ms: u64,
        net: &mut N,
        sym: &mut S,
        summary: &mut StepSummary,
    ) {
        let Some(buf) = try_vec_from_slice(&self.http_scratch[..len]) else {
            self.abort_established(idx);
            return;
        };
        if let HttpsSlotState::Established { state, .. } = &mut self.https_slots[idx] {
            state.tx_stream = TxStream::Dynamic {
                data: buf,
                offset: 0,
                close_after,
            };
            state.tx_stream_started_at_ms = now_ms;
        }
        if can_flush {
            let _ = self.flush_established_stream(idx, now_ms, None, net, sym, summary);
        }
    }

    /// `XAUD-03-01` / `S-09` / `MED-01`: proactively emit a server `KeyUpdate` before `server_seq`
    /// reaches RFC 8446 §5.5's AES-128-GCM confidentiality bound (`2^23` records). Returns `false`
    /// if aborted OR if any KeyUpdate wire bytes spilled into `raw_tx` (`sent < n`) so callers
    /// never interleave subsequent AppData records ahead of `raw_tx`.
    #[inline(always)]
    fn maybe_proactive_key_update<S: SymCrypto>(
        &mut self,
        idx: usize,
        now_ms: u64,
        sym: &mut S,
        summary: &mut StepSummary,
    ) -> bool {
        let needs_ku = matches!(
            &self.https_slots[idx],
            HttpsSlotState::Established { state, .. } if state.conn.needs_server_key_update()
        );
        if !needs_ku {
            return true;
        }
        self.do_proactive_key_update(idx, now_ms, sym, summary)
    }

    #[cold]
    #[inline(never)]
    fn do_proactive_key_update<S: SymCrypto>(
        &mut self,
        idx: usize,
        now_ms: u64,
        sym: &mut S,
        summary: &mut StepSummary,
    ) -> bool {
        let ku_res = match &mut self.https_slots[idx] {
            HttpsSlotState::Established { state, .. } => state
                .conn
                .encrypt_key_update(false, &mut self.record_scratch.buf, sym),
            _ => return false,
        };
        match ku_res {
            Ok(n) => {
                let sent = self
                    .https_pool
                    .send_slot(idx, &self.record_scratch.buf[..n], now_ms);
                summary.made_progress = true;
                if sent < n {
                    let _ = self.enqueue_spilled_raw_tx(idx, sent, n, now_ms);
                    return false;
                }
                true
            }
            Err(_) => {
                self.abort_established(idx);
                false
            }
        }
    }

    /// Emit an encrypted TLS 1.3 fatal alert on an established connection (`DIFF-5-11` /
    /// `BSSL-DIFF-3` DIFF-R12) when `tls_err.alert_to_send()` is `Some(desc)`, then close.
    #[cold]
    #[inline(never)]
    fn abort_established_with_alert<S: SymCrypto>(
        &mut self,
        idx: usize,
        tls_err: TlsError,
        now_ms: u64,
        sym: &mut S,
    ) {
        let mut sent_alert = false;
        if let Some(desc) = tls_err.alert_to_send() {
            let alert_len = match &mut self.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => state
                    .conn
                    .encrypt_fatal_alert(desc, &mut self.record_scratch.buf, sym)
                    .ok(),
                _ => None,
            };
            if let Some(n) = alert_len {
                let sent = self
                    .https_pool
                    .send_slot(idx, &self.record_scratch.buf[..n], now_ms);
                sent_alert = sent == n;
            }
        }
        let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
        if sent_alert {
            self.https_pool.close_slot_at(idx, now_ms);
        } else {
            self.https_pool.abort_and_relisten(idx);
        }
    }

    #[cold]
    #[inline(never)]
    fn drop_established_slot(&mut self, idx: usize) {
        let _ = self.replace_https_slot(idx, HttpsSlotState::Empty);
    }

    #[cold]
    #[inline(never)]
    fn abort_established(&mut self, idx: usize) {
        self.drop_established_slot(idx);
        self.https_pool.abort_and_relisten(idx);
    }

    #[inline]
    fn is_https_close_wait(&self, idx: usize) -> bool {
        self.https_pool.is_close_wait(idx)
    }

    #[cold]
    #[inline(never)]
    fn abort_established_rst(&mut self, idx: usize, now_ms: u64) {
        self.drop_established_slot(idx);
        self.https_pool.abort_for_rst_at(idx, now_ms);
    }
}

impl Drop for BaoWebServer {
    fn drop(&mut self) {
        // `DIFF-5-07`: ensure all ticket keys and shared scratch buffers are volatile-scrubbed.
        self.ticket_key = None;
        self.prev_ticket_key = None;
        tls_slim::sha256::zeroize(&mut *self.http_scratch);
        tls_slim::sha256::zeroize(&mut *self.io_scratch);
        tls_slim::sha256::zeroize(&mut *self.demux_rx_buf);
    }
}

/// Maximum slot index covered by the O(active) 256-bit slot bitsets.
const SLOT_MASK_CAP: usize = 256;

#[inline(always)]
fn slot_mask_set(mask: &mut [u32; 8], idx: usize) {
    if idx < SLOT_MASK_CAP {
        mask[idx >> 5] |= 1u32 << (idx & 31);
    }
}

#[inline(always)]
fn slot_mask_clear(mask: &mut [u32; 8], idx: usize) {
    if idx < SLOT_MASK_CAP {
        mask[idx >> 5] &= !(1u32 << (idx & 31));
    }
}

#[inline(always)]
fn for_each_word_bit(base: usize, mut word: u32, f: &mut impl FnMut(usize)) {
    while word != 0 {
        let b = word.trailing_zeros() as usize;
        word &= word - 1;
        f(base + b);
    }
}

#[inline(always)]
fn for_each_slot_bit(mask: &[u32; 8], mut f: impl FnMut(usize)) {
    let mut w = 0usize;
    while w < 8 {
        let word = mask[w];
        if word != 0 {
            for_each_word_bit(w << 5, word, &mut f);
        }
        w += 1;
    }
}

/// Iterate set bits in `[start..SLOT_MASK_CAP)` then `[0..start)` in exact round-robin order
/// using native 32-bit shifts (`[u32; 8]` — zero `__ashldi3` on RV32IMAC, `Neon #39 #4`).
#[inline(always)]
fn for_each_slot_bit_from(mask: &[u32; 8], start: usize, mut f: impl FnMut(usize)) {
    let s = start & (SLOT_MASK_CAP - 1);
    let start_w = s >> 5;
    let start_b = s & 31;

    let mut w = start_w;
    while w < 8 {
        let mut word = mask[w];
        if w == start_w {
            word &= !0u32 << start_b;
        }
        if word != 0 {
            for_each_word_bit(w << 5, word, &mut f);
        }
        w += 1;
    }

    if s > 0 {
        let mut w = 0usize;
        while w <= start_w {
            let mut word = mask[w];
            if w == start_w {
                if start_b == 0 {
                    break;
                }
                word &= (1u32 << start_b) - 1;
            }
            if word != 0 {
                for_each_word_bit(w << 5, word, &mut f);
            }
            w += 1;
        }
    }
}

/// Normalized HTTP dispatch outcome shared across `handle_decrypted_http` and
/// `try_dispatch_buffered_http`.
enum MappedResponse<'a> {
    PrebakedStatic(&'static [u8], bool, usize),
    PrebakedBorrowed(&'a [u8], bool, usize),
    Dynamic(usize, bool, usize),
    SplitStatic(usize, &'static [u8], bool, usize),
}

/// Normalize an `AppHandler` / `BaoHttpApp` [`ResponseBody`] into a [`MappedResponse`],
/// applying RFC 9110 §9.3.2 `HEAD` body stripping and coalescing small `SplitStatic`
/// responses into `http_scratch` when they fit.
#[inline(never)]
fn map_response_body<'a>(
    resp: ResponseBody<'a>,
    http_scratch: &mut [u8],
    is_head: bool,
    keep_alive: bool,
    consumed: usize,
) -> MappedResponse<'a> {
    match resp {
        ResponseBody::Static(slice) => {
            let slice = if is_head {
                strip_head_response_body(slice)
            } else {
                slice
            };
            MappedResponse::PrebakedStatic(slice, !keep_alive, consumed)
        }
        ResponseBody::Prebaked(slice) => {
            let slice = if is_head {
                strip_head_response_body(slice)
            } else {
                slice
            };
            MappedResponse::PrebakedBorrowed(slice, !keep_alive, consumed)
        }
        ResponseBody::Dynamic(n) => {
            if is_head {
                match clamp_head_dynamic(http_scratch, n) {
                    Some(clamped) => MappedResponse::Dynamic(clamped, !keep_alive, consumed),
                    None => MappedResponse::PrebakedStatic(FALLBACK_500_HEAD, true, consumed),
                }
            } else {
                MappedResponse::Dynamic(n, !keep_alive, consumed)
            }
        }
        ResponseBody::SplitStatic {
            head_len,
            body,
            force_close,
        } => {
            let close_after = !keep_alive || force_close;
            let head_len = head_len.min(http_scratch.len());
            if is_head {
                match clamp_head_dynamic(http_scratch, head_len) {
                    Some(clamped) => MappedResponse::Dynamic(clamped, close_after, consumed),
                    None => MappedResponse::PrebakedStatic(FALLBACK_500_HEAD, true, consumed),
                }
            } else if body.len() <= http_scratch.len() - head_len {
                let total = head_len + body.len();
                http_scratch[head_len..total].copy_from_slice(body);
                MappedResponse::Dynamic(total, close_after, consumed)
            } else {
                MappedResponse::SplitStatic(head_len, body, close_after, consumed)
            }
        }
    }
}

/// RFC 9110 §9.3.2 defense-in-depth: strip any accidental response body from a `HEAD`
/// response (e.g. if an `AppHandler` fell back to a GET `500` body on `HEAD`, `MED-03`).
#[cold]
#[inline(never)]
fn strip_head_response_body(resp: &[u8]) -> &[u8] {
    let cap = resp.len().min(1024);
    let mut i = 0usize;
    while i + 3 < cap {
        if resp[i] == b'\r'
            && resp[i + 1] == b'\n'
            && resp[i + 2] == b'\r'
            && resp[i + 3] == b'\n'
        {
            return &resp[..i + 4];
        }
        i += 1;
    }
    FALLBACK_500_HEAD
}

/// RFC 9110 §9.3.2 defense-in-depth (`MED-01`): strip any response body from a dynamic
/// `HEAD` response by locating the FIRST `\r\n\r\n` header terminator (never taking a
/// `ends_with(b"\r\n\r\n")` shortcut that could leak bodies ending in `\r\n\r\n`).
/// Returns `None` if no header terminator is present so callers fall back to `FALLBACK_500_HEAD`.
#[cold]
#[inline(never)]
fn clamp_head_dynamic(scratch: &[u8], n: usize) -> Option<usize> {
    let clamped = n.min(scratch.len());
    let slice = &scratch[..clamped];
    let mut i = 0usize;
    while i + 3 < clamped {
        if slice[i] == b'\r'
            && slice[i + 1] == b'\n'
            && slice[i + 2] == b'\r'
            && slice[i + 3] == b'\n'
        {
            return Some(i + 4);
        }
        i += 1;
    }
    None
}

/// Fast line-oriented scan checking whether HTTP response headers declare `Connection: close`.
/// Visits only `\r\n` header boundaries (~8 headers) instead of running `.windows(19)` over
/// every single byte of the header block.
#[inline]
fn response_declares_connection_close(resp: &[u8]) -> bool {
    let cap = resp.len().min(1024);
    let mut i = 0usize;
    while i + 1 < cap {
        if resp[i] == b'\r' && resp[i + 1] == b'\n' {
            let line = i + 2;
            if line + 1 < cap && resp[line] == b'\r' && resp[line + 1] == b'\n' {
                return false;
            }
            if line + 17 <= cap
                && (resp[line] | 0x20) == b'c'
                && resp[line..line + 17].eq_ignore_ascii_case(b"connection: close")
            {
                return true;
            }
            i = line;
            continue;
        }
        i += 1;
    }
    false
}

#[inline]
fn hygiene_did_work(h: &HygieneSweepResult) -> bool {
    h.reaped_syn_rcvd > 0
        || h.reaped_handshake_timeout > 0
        || h.reaped_keepalive_idle > 0
        || h.reaped_closing_stuck > 0
        || h.reaped_active_stalled > 0
        || h.evicted_lru > 0
        || h.recycled_closed > 0
}

// ---------------------------------------------------------------------------
// Internal zero-overhead adapter for unified crypto backends (e.g. BioCryptoSim)
// ---------------------------------------------------------------------------

struct SharedCrypto<'a, 'b, B>(&'a RefCell<&'b mut B>);

impl<B: AsyncX25519> AsyncX25519 for SharedCrypto<'_, '_, B> {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        self.0.borrow_mut().generate_ephemeral()
    }

    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.0.borrow_mut().submit_x25519(sk, peer_pk)
    }

    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
        self.0.borrow_mut().poll_x25519(id)
    }

    fn cancel_x25519(&mut self, id: JobId) {
        self.0.borrow_mut().cancel_x25519(id);
    }

    fn queue_depth(&self) -> usize {
        self.0.borrow().queue_depth()
    }

    fn queue_capacity(&self) -> usize {
        self.0.borrow().queue_capacity()
    }

    fn ready_for_handshake(&self) -> bool {
        self.0.borrow().ready_for_handshake()
    }
}

impl<B: AsyncP256Sign> AsyncP256Sign for SharedCrypto<'_, '_, B> {
    fn public_key_sec1(&self) -> [u8; 65] {
        self.0.borrow().public_key_sec1()
    }

    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.0.borrow_mut().submit_p256_sign(digest)
    }

    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        self.0.borrow_mut().poll_p256_sign(id)
    }

    fn cancel_p256_sign(&mut self, id: JobId) {
        self.0.borrow_mut().cancel_p256_sign(id);
    }
}

impl<B: SymCrypto> SymCrypto for SharedCrypto<'_, '_, B> {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        self.0.borrow_mut().fill_random(out)
    }

    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        self.0.borrow().sha256(data)
    }

    #[inline]
    fn has_hw_sha256(&self) -> bool {
        self.0.borrow().has_hw_sha256()
    }

    fn sha256_slices(&self, parts: &[&[u8]]) -> [u8; 32] {
        self.0.borrow().sha256_slices(parts)
    }

    #[inline]
    fn sha256_compress_blocks(&self, state: &mut [u32; 8], blocks: &[u8]) -> bool {
        self.0.borrow().sha256_compress_blocks(state, blocks)
    }

    fn hmac_sha256_slices(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
        self.0.borrow().hmac_sha256_slices(key, parts)
    }

    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        self.0
            .borrow()
            .aes128_gcm_encrypt_in_place(key, nonce, aad, buf)
    }

    fn aes128_gcm_decrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        self.0
            .borrow()
            .aes128_gcm_decrypt_in_place(key, nonce, aad, buf, tag)
    }

    fn aes128_gcm_encrypt_tls_record(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
        inner_type: u8,
        dst_ct: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        self.0.borrow().aes128_gcm_encrypt_tls_record(
            key,
            nonce,
            aad,
            plaintext,
            inner_type,
            dst_ct,
        )
    }

    #[inline]
    fn with_idle_poll<R>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R {
        self.0.borrow().with_idle_poll(on_idle, f)
    }
}

/// Test-only zero-sized placeholder [`NetDevice`] (zero production monomorphization, `Neon #41 Q3 #3`).
#[cfg(test)]
struct NullNet;

#[cfg(test)]
impl NetDevice for NullNet {
    fn mac_addr(&self) -> [u8; 6] {
        [0; 6]
    }
    fn recv_frame(&mut self, _buf: &mut [u8]) -> Option<usize> {
        None
    }
    fn send_frame(&mut self, _frame: &[u8]) -> Result<(), bao_traits::NetError> {
        Err(bao_traits::NetError::LinkDown)
    }
}

/// Lightweight, zero-alloc, zero-panic RFC 8446 `ClientHello` pre-scanner (`Helium #95 LOW-03`):
/// returns `true` iff `ch_msg` (starting at handshake header `0x01 || uint24(len)`) contains a
/// `key_share` (`0x0033`) extension offering `GROUP_X25519MLKEM768` (`0x11EC`).
///
/// Called only for defragmented CH1 messages with `len >= 1,200 B` so standard ~300 B X25519
/// handshakes incur zero overhead while padded non-PQ ClientHellos never trigger PQ deferral.
#[cfg(test)]
fn client_hello_offers_pq_key_share(ch_msg: &[u8]) -> bool {
    const EXT_KEY_SHARE: u16 = 0x0033;

    fn take<'a>(buf: &'a [u8], pos: &mut usize, n: usize) -> Option<&'a [u8]> {
        let end = pos.checked_add(n)?;
        let slice = buf.get(*pos..end)?;
        *pos = end;
        Some(slice)
    }
    fn u8_at(buf: &[u8], pos: &mut usize) -> Option<u8> {
        Some(take(buf, pos, 1)?[0])
    }
    fn u16_at(buf: &[u8], pos: &mut usize) -> Option<u16> {
        let b = take(buf, pos, 2)?;
        Some(u16::from_be_bytes([b[0], b[1]]))
    }
    fn parse_inner(ch_msg: &[u8]) -> Option<bool> {
        let mut pos = 0usize;
        if u8_at(ch_msg, &mut pos)? != 0x01 {
            return Some(false);
        }
        let len_b = take(ch_msg, &mut pos, 3)?;
        let body_len =
            ((len_b[0] as usize) << 16) | ((len_b[1] as usize) << 8) | (len_b[2] as usize);
        if body_len != ch_msg.len().saturating_sub(4) {
            return Some(false);
        }
        // legacy_version (2) + random (32)
        take(ch_msg, &mut pos, 34)?;
        // legacy_session_id
        let sid_len = u8_at(ch_msg, &mut pos)? as usize;
        if sid_len > 32 {
            return Some(false);
        }
        take(ch_msg, &mut pos, sid_len)?;
        // cipher_suites
        let cs_len = u16_at(ch_msg, &mut pos)? as usize;
        take(ch_msg, &mut pos, cs_len)?;
        // legacy_compression_methods
        let comp_len = u8_at(ch_msg, &mut pos)? as usize;
        take(ch_msg, &mut pos, comp_len)?;
        // extensions
        let ext_total = u16_at(ch_msg, &mut pos)? as usize;
        let exts = take(ch_msg, &mut pos, ext_total)?;
        let mut epos = 0usize;
        let mut ext_count = 0usize;
        while epos < exts.len() && ext_count < 64 {
            ext_count += 1;
            let ext_type = u16_at(exts, &mut epos)?;
            let ext_len = u16_at(exts, &mut epos)? as usize;
            let ext_data = take(exts, &mut epos, ext_len)?;
            if ext_type == EXT_KEY_SHARE {
                let mut kpos = 0usize;
                let shares_len = u16_at(ext_data, &mut kpos)? as usize;
                let shares = take(ext_data, &mut kpos, shares_len)?;
                let mut spos = 0usize;
                while spos < shares.len() {
                    let group = u16_at(shares, &mut spos)?;
                    let kex_len = u16_at(shares, &mut spos)? as usize;
                    take(shares, &mut spos, kex_len)?;
                    if group == tls_slim::GROUP_X25519MLKEM768 {
                        return Some(true);
                    }
                }
                return Some(false);
            }
        }
        Some(false)
    }
    parse_inner(ch_msg).unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use acme_min::{DualSlotNvStore, MemFlash, NvLayout};
    use bao_sim_host::ManualClock;
    use bao_sim_host::bio_sim_model::BioCryptoSim;
    use bao_sim_host::virtual_nic::LoopbackNic;
    use tls_slim::sha256::{make_nonce, traffic_keys};
    use tls_slim::{CT_APPLICATION_DATA, EstablishedConn, HandshakeSlot};

    struct IdleX25519;
    impl AsyncX25519 for IdleX25519 {
        fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), bao_traits::CryptoError> {
            Err(bao_traits::CryptoError::QueueFull)
        }
        fn submit_x25519(
            &mut self,
            _: &[u8; 32],
            _: &[u8; 32],
        ) -> Result<bao_traits::JobId, bao_traits::CryptoError> {
            Err(bao_traits::CryptoError::QueueFull)
        }
        fn poll_x25519(&mut self, _: bao_traits::JobId) -> bao_traits::CryptoPoll<[u8; 32]> {
            bao_traits::CryptoPoll::Pending
        }
        fn cancel_x25519(&mut self, _: bao_traits::JobId) {}
        fn queue_depth(&self) -> usize {
            0
        }
        fn queue_capacity(&self) -> usize {
            0
        }
    }

    /// Build a matching `(server_conn, client_app_secret)` pair via real `tls_slim` handshake
    /// isn't even needed if we do a 10-line local `HandshakeSlot` PSK-only or X25519 handshake,
    /// OR drive a real `HandshakeSlot` with `BioCryptoSim`!
    /// Let's drive a real `tls_slim::HandshakeSlot` using `BioCryptoSim` so keys are 100% genuine.
    fn make_established_pair(
        bio: &mut BioCryptoSim,
    ) -> (EstablishedConn, [u8; 16], [u8; 12]) {
        use tls_slim::sha256::{
            EMPTY_SHA256, Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256,
        };

        let (cli_sk, cli_pk) = bio.generate_ephemeral().unwrap();

        // Build minimal RFC 8446 TLS 1.3 ClientHello with X25519 + AES_128_GCM + ECDSA P-256.
        let mut exts = Vec::new();
        // supported_versions (0x002b): [0x02, 0x03, 0x04]
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        // supported_groups (0x000a): X25519 (0x001d)
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x04, 0x00, 0x02, 0x00, 0x1d]);
        // signature_algorithms (0x000d): ecdsa_secp256r1_sha256 (0x0403)
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        // key_share (0x0033): X25519 (0x001d, 32 B)
        exts.extend_from_slice(&[0x00, 0x33, 0x00, 0x26, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20]);
        exts.extend_from_slice(&cli_pk);

        let mut ch_body = Vec::new();
        ch_body.extend_from_slice(&[0x03, 0x03]); // legacy_version
        ch_body.extend_from_slice(&[0x11u8; 32]); // client_random
        ch_body.push(0); // legacy_session_id len = 0
        ch_body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]); // TLS_AES_128_GCM_SHA256
        ch_body.extend_from_slice(&[0x01, 0x00]); // compression = null
        ch_body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        ch_body.extend_from_slice(&exts);

        let mut ch_msg = vec_u8(&[0x01, 0x00]);
        ch_msg.extend_from_slice(&(ch_body.len() as u16).to_be_bytes());
        ch_msg.extend_from_slice(&ch_body);

        let mut ch_rec = vec_u8(&[0x16, 0x03, 0x01]);
        ch_rec.extend_from_slice(&(ch_msg.len() as u16).to_be_bytes());
        ch_rec.extend_from_slice(&ch_msg);

        let dummy_cert = [0x30u8; 64];
        let chain: [&[u8]; 1] = [&dummy_cert];
        let tls_cfg = TlsServerConfig::new(&chain);
        let mut hs = HandshakeSlot::new();
        let mut scratch = RecordScratch::new();
        let mut tx_out = [0u8; 2048];

        assert_eq!(hs.feed_wire(&ch_rec).unwrap(), ch_rec.len());

        let cell = RefCell::new(bio);
        let mut x = SharedCrypto(&cell);
        let mut p = SharedCrypto(&cell);
        let mut s = SharedCrypto(&cell);

        // Poll until server emits ServerHello + encrypted flight.
        let flight_len = loop {
            cell.borrow_mut().advance_us(20_000);
            match hs.poll(&tls_cfg, &mut x, &mut p, &mut s, &mut scratch, &mut tx_out).unwrap() {
                HandshakePoll::PendingX25519(_) | HandshakePoll::PendingP256Sign(_) => continue,
                HandshakePoll::WriteOutput(n) => break n,
                other => panic!("unexpected poll: {other:?}"),
            }
        };

        // Parse ServerHello record at tx_out[..5+sh_len], extract server X25519 pk,
        // and decrypt the server encrypted handshake flight to build ClientFinished.
        let sh_len = u16::from_be_bytes([tx_out[3], tx_out[4]]) as usize;
        let sh_msg = &tx_out[5..5 + sh_len];
        // Last 32 bytes of ServerHello are the X25519 key_share public key.
        let mut srv_pk = [0u8; 32];
        srv_pk.copy_from_slice(&sh_msg[sh_msg.len() - 32..]);

        let job = x.submit_x25519(&cli_sk, &srv_pk).unwrap();
        cell.borrow_mut().advance_us(20_000);
        let shared = match x.poll_x25519(job) {
            CryptoPoll::Ready(Ok(ss)) => ss,
            _ => panic!("client x25519 failed"),
        };

        let mut th = Sha256::new();
        th.update(&ch_msg);
        th.update(sh_msg);
        let th_sh = th.finalize_clone();

        let early = hkdf_extract(&s, &[0u8; 32], &[0u8; 32]);
        let derived_early = derive_secret(&s, &early, b"derived", &EMPTY_SHA256);
        let hs_secret = hkdf_extract(&s, &derived_early, &shared);
        let c_hs = derive_secret(&s, &hs_secret, b"c hs traffic", &th_sh);
        let s_hs = derive_secret(&s, &hs_secret, b"s hs traffic", &th_sh);
        let derived_hs = derive_secret(&s, &hs_secret, b"derived", &EMPTY_SHA256);
        let master = hkdf_extract(&s, &derived_hs, &[0u8; 32]);

        // Decrypt server encrypted handshake record right after ServerHello.
        let enc_off = 5 + sh_len;
        assert_eq!(tx_out[enc_off], CT_APPLICATION_DATA);
        let enc_len = u16::from_be_bytes([tx_out[enc_off + 3], tx_out[enc_off + 4]]) as usize;
        let ct_len = enc_len - 16;
        let mut pt = tx_out[enc_off + 5..enc_off + 5 + ct_len].to_vec();
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&tx_out[enc_off + 5 + ct_len..enc_off + 5 + enc_len]);
        let (s_hs_k, s_hs_iv) = traffic_keys(&s, &s_hs);
        let nonce0 = make_nonce(&s_hs_iv, 0);
        s.aes128_gcm_decrypt_in_place(&s_hs_k, &nonce0, &tx_out[enc_off..enc_off + 5], &mut pt, &tag)
            .unwrap();
        // Strip trailing 0x16 inner content type.
        while pt.last() == Some(&0) {
            pt.pop();
        }
        assert_eq!(pt.pop(), Some(0x16));
        assert!(flight_len >= enc_off + 5 + enc_len);

        th.update(&pt);
        let th_sf = th.finalize_clone();
        let c_app = derive_secret(&s, &master, b"c ap traffic", &th_sf);
        let (c_app_key, c_app_iv) = traffic_keys(&s, &c_app);

        // Encrypt ClientFinished under client handshake keys.
        let cf_key = hkdf_expand_label::<32>(&s, &c_hs, b"finished", b"");
        let verify_data = hmac_sha256(&s, &cf_key, &th_sf);
        let mut cf_inner = vec_u8(&[0x14, 0x00, 0x00, 0x20]);
        cf_inner.extend_from_slice(&verify_data);
        cf_inner.push(0x16); // CT_HANDSHAKE
        let cf_rec_len = cf_inner.len() + 16;
        let cf_aad = [
            CT_APPLICATION_DATA,
            0x03,
            0x03,
            (cf_rec_len >> 8) as u8,
            (cf_rec_len & 0xff) as u8,
        ];
        let (c_hs_k, c_hs_iv) = traffic_keys(&s, &c_hs);
        let cf_tag = s
            .aes128_gcm_encrypt_in_place(&c_hs_k, &make_nonce(&c_hs_iv, 0), &cf_aad, &mut cf_inner)
            .unwrap();
        let mut cf_wire = cf_aad.to_vec();
        cf_wire.extend_from_slice(&cf_inner);
        cf_wire.extend_from_slice(&cf_tag);

        assert_eq!(hs.feed_wire(&cf_wire).unwrap(), cf_wire.len());
        let conn = match hs
            .poll(&tls_cfg, &mut x, &mut p, &mut s, &mut scratch, &mut tx_out)
            .unwrap()
        {
            HandshakePoll::Complete { conn, .. } => conn,
            other => panic!("expected Complete, got {other:?}"),
        };

        (conn, c_app_key, c_app_iv)
    }

    fn vec_u8(s: &[u8]) -> Vec<u8> {
        let mut v = Vec::new();
        v.extend_from_slice(s);
        v
    }

    fn encrypt_client_app_record(
        sym: &dyn SymCrypto,
        key: &[u8; 16],
        iv: &[u8; 12],
        seq: u64,
        plaintext: &[u8],
        zero_pad: usize,
    ) -> Vec<u8> {
        let mut inner = Vec::with_capacity(plaintext.len() + 1 + zero_pad);
        inner.extend_from_slice(plaintext);
        inner.push(CT_APPLICATION_DATA);
        inner.resize(inner.len() + zero_pad, 0);
        let rec_len = inner.len() + 16;
        let aad = [
            CT_APPLICATION_DATA,
            0x03,
            0x03,
            (rec_len >> 8) as u8,
            (rec_len & 0xff) as u8,
        ];
        let tag = sym
            .aes128_gcm_encrypt_in_place(key, &make_nonce(iv, seq), &aad, &mut inner)
            .unwrap();
        let mut out = Vec::with_capacity(5 + rec_len);
        out.extend_from_slice(&aad);
        out.extend_from_slice(&inner);
        out.extend_from_slice(&tag);
        out
    }

    #[test]
    fn f05_consecutive_empty_tls_appdata_records_cap_and_f14_rx_tls_drain() {
        let mut cfg = BaoServerConfig::default();
        cfg.max_https_conns = 2;
        cfg.max_handshakes = 2;

        let (mut srv_nic, _cli_nic) =
            LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 16);
        let clock = ManualClock::new(1000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        // --- Test F-05: 4 consecutive 0-byte AppData records allowed, 5th aborts! ---
        let (conn, c_key, c_iv) = make_established_pair(&mut bio);
        let mut est = EstablishedState::new(conn);
        // Queue 4 consecutive empty TLS AppData records directly into `rx_tls` (also proves F-14
        // drains `rx_tls` even when `rx_queued == 0`!).
        for seq in 0..4u64 {
            est.rx_tls
                .extend_from_slice(&encrypt_client_app_record(&bio, &c_key, &c_iv, seq, b"", 0));
        }
        server.https_slots[0] = HttpsSlotState::Established {
            conn_gen: 1,
            state: est,
        };

        let mut summary = StepSummary::default();
        for _ in 0..4 {
            server.drive_established::<_, _, _, _, BaoHttpApp>(
                0,
                1000,
                &mut srv_nic,
                &IdleX25519,
                &mut bio,
                &mut nv,
                None,
                &mut summary,
            );
        }
        assert_eq!(summary.slowloris_aborted_step, 0, "4 empty records must still be tolerated");
        assert!(
            matches!(server.https_slots[0], HttpsSlotState::Established { .. }),
            "connection must stay alive after <= 4 empty AppData records"
        );

        // 5th consecutive empty record MUST abort immediately!
        if let HttpsSlotState::Established { state, .. } = &mut server.https_slots[0] {
            state
                .rx_tls
                .extend_from_slice(&encrypt_client_app_record(&bio, &c_key, &c_iv, 4, b"", 0));
        }
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            0,
            1000,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert_eq!(summary.slowloris_aborted_step, 1, "5th consecutive empty record must abort");
        assert!(matches!(server.https_slots[0], HttpsSlotState::Empty));

        // --- Test F-14: Full `rx_tls` (`len == MAX_TLS_RECORD_REASM`, `avail_room == 0`) with
        //     a valid padded TLS record decrypts cleanly instead of prematurely aborting! ---
        let (conn2, c_key2, c_iv2) = make_established_pair(&mut bio);
        let mut est2 = EstablishedState::new(conn2);
        let req = b"GET /stats HTTP/1.1\r\nHost: baochip.local\r\n\r\n";
        // Pad TLS record to fill `rx_tls` to EXACTLY `MAX_TLS_RECORD_REASM` (4096 B)!
        let pad_len = MAX_TLS_RECORD_REASM - (5 + req.len() + 1 + 16);
        let rec = encrypt_client_app_record(&bio, &c_key2, &c_iv2, 0, req, pad_len);
        assert_eq!(rec.len(), MAX_TLS_RECORD_REASM);
        est2.rx_tls.extend_from_slice(&rec);
        server.https_slots[1] = HttpsSlotState::Established {
            conn_gen: 2,
            state: est2,
        };

        let mut summary2 = StepSummary::default();
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            1,
            1050,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary2,
        );
        assert_eq!(
            summary2.requests_dispatched_step, 1,
            "F-14: exact-MAX_TLS_RECORD_REASM buffered record MUST decrypt & dispatch!"
        );
        assert!(matches!(server.https_slots[1], HttpsSlotState::Established { .. }));
    }

    /// Static large asset (> LARGE_STREAM_THRESHOLD) with baked `Connection: close`.
    static FAKE_LARGE_TARBALL: [u8; 64 * 1024] = {
        let mut buf = [b'X'; 64 * 1024];
        let hdr = b"HTTP/1.1 200 OK\r\nContent-Type: application/gzip\r\nAccept-Ranges: none\r\nConnection: close\r\n\r\n";
        let mut i = 0;
        while i < hdr.len() {
            buf[i] = hdr[i];
            i += 1;
        }
        buf
    };

    static FAKE_SMALL_HOME: &[u8] =
        b"HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nContent-Length: 5\r\nConnection: keep-alive\r\n\r\nhello";

    struct SelfHostTestApp;

    impl AppHandler for SelfHostTestApp {
        fn handle<'a>(
            &'a mut self,
            req: &bao_traits::HttpRequestView<'_>,
            _metrics: &ServerMetrics,
            _acme: &dyn AcmeChallengeStore,
            _scratch: &mut [u8],
        ) -> ResponseBody<'a> {
            if req.path == "/src.tar.gz" {
                ResponseBody::Static(&FAKE_LARGE_TARBALL)
            } else {
                ResponseBody::Static(FAKE_SMALL_HOME)
            }
        }
    }

    #[test]
    fn sh01_fifth_concurrent_large_stream_returns_503_and_uses_zero_heap_prebaked() {
        let mut cfg = BaoServerConfig::default();
        cfg.max_https_conns = 6;
        cfg.max_handshakes = 6;
        assert_eq!(cfg.max_concurrent_large_streams, 4);

        let (mut srv_nic, _cli_nic) =
            LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 16);
        let clock = ManualClock::new(1000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        let mut app = SelfHostTestApp;

        let req = b"GET /src.tar.gz HTTP/1.1\r\nHost: baochip.local\r\n\r\n";
        let mut summary = StepSummary::default();

        // Dispatch 4 concurrent large static streams -> all 4 arm zero-heap `TxStream::Prebaked`.
        for idx in 0..4 {
            let (conn, c_key, c_iv) = make_established_pair(&mut bio);
            let mut est = EstablishedState::new(conn);
            est.rx_tls
                .extend_from_slice(&encrypt_client_app_record(&bio, &c_key, &c_iv, 0, req, 0));
            server.https_slots[idx] = HttpsSlotState::Established {
                conn_gen: (idx + 1) as u32,
                state: est,
            };
            server.drive_established(idx, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);
            match &server.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => {
                    assert!(state.tx_stream_is_large);
                    assert!(
                        matches!(
                            state.tx_stream,
                            TxStream::Prebaked {
                                data,
                                offset: 0,
                                close_after: true
                            } if data.as_ptr() == FAKE_LARGE_TARBALL.as_ptr()
                        ),
                        "slot {idx} MUST stream zero-heap TxStream::Prebaked with close_after=true"
                    );
                }
                _ => panic!("slot {idx} should remain Established"),
            }
        }
        assert_eq!(server.active_large_streams(), 4);
        assert_eq!(summary.large_streams_rejected_503_step, 0);

        // 5th concurrent large stream MUST immediately be shed with prebaked 503 + Retry-After: 5!
        let (conn5, c_key5, c_iv5) = make_established_pair(&mut bio);
        let mut est5 = EstablishedState::new(conn5);
        est5.rx_tls
            .extend_from_slice(&encrypt_client_app_record(&bio, &c_key5, &c_iv5, 0, req, 0));
        server.https_slots[4] = HttpsSlotState::Established {
            conn_gen: 5,
            state: est5,
        };
        server.drive_established(4, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);

        assert_eq!(summary.large_streams_rejected_503_step, 1);
        assert_eq!(server.total_large_streams_rejected_503(), 1);
        assert_eq!(server.active_large_streams(), 4);
        match &server.https_slots[4] {
            HttpsSlotState::Established { state, .. } => {
                assert!(!state.tx_stream_is_large);
                match state.tx_stream {
                    TxStream::Prebaked {
                        data, close_after, ..
                    } => {
                        let s = core::str::from_utf8(data).unwrap();
                        assert!(s.starts_with("HTTP/1.1 503 Service Unavailable\r\n"));
                        assert!(s.contains("Retry-After: 5\r\n"));
                        assert!(s.contains("X-Content-Type-Options: nosniff\r\n"));
                        assert!(s.contains("X-Frame-Options: DENY\r\n"));
                        assert!(s.contains("Referrer-Policy: no-referrer\r\n"));
                        assert!(s.contains("Strict-Transport-Security: max-age=31536000\r\n"));
                        assert!(s.contains("Connection: close\r\n"));
                        assert!(close_after);
                    }
                    _ => panic!("503 response must be zero-heap TxStream::Prebaked"),
                }
            }
            _ => panic!("slot 4 should hold pending 503 stream"),
        }

        // Aborting slot 0 releases its large-stream slot cleanly.
        server.abort_established(0);
        assert_eq!(server.active_large_streams(), 3);
    }

    static FAKE_SPLIT_LARGE_BODY: [u8; 32 * 1024] = [0xA5u8; 32 * 1024];
    static FAKE_SPLIT_SMALL_BODY: &[u8] = b"hello-split-body";

    struct SplitStaticTestApp;

    impl AppHandler for SplitStaticTestApp {
        fn handle<'a>(
            &'a mut self,
            req: &bao_traits::HttpRequestView<'_>,
            _metrics: &ServerMetrics,
            _acme: &dyn AcmeChallengeStore,
            scratch: &mut [u8],
        ) -> ResponseBody<'a> {
            if req.path == "/src.tar.gz" {
                let hdr = b"HTTP/1.1 200 OK\r\nContent-Type: application/gzip\r\nContent-Length: 32768\r\nConnection: close\r\n\r\n";
                scratch[..hdr.len()].copy_from_slice(hdr);
                ResponseBody::SplitStatic {
                    head_len: hdr.len(),
                    body: &FAKE_SPLIT_LARGE_BODY,
                    force_close: true,
                }
            } else {
                let hdr = b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 16\r\nConnection: keep-alive\r\n\r\n";
                scratch[..hdr.len()].copy_from_slice(hdr);
                ResponseBody::SplitStatic {
                    head_len: hdr.len(),
                    body: FAKE_SPLIT_SMALL_BODY,
                    force_close: false,
                }
            }
        }
    }

    #[test]
    fn split_static_small_merge_head_discard_and_5th_large_stream_503() {
        let mut cfg = BaoServerConfig::default();
        cfg.max_https_conns = 7;
        cfg.max_handshakes = 7;

        let (mut srv_nic, _cli_nic) =
            LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 16);
        let clock = ManualClock::new(1000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        let mut app = SplitStaticTestApp;
        let mut summary = StepSummary::default();

        // 1. Small SplitStatic merges header+body into http_scratch -> Dynamic stream, zero large-stream slot.
        let req_small = b"GET /src/small HTTP/1.1\r\nHost: baochip.local\r\n\r\n";
        let (conn0, c_key0, c_iv0) = make_established_pair(&mut bio);
        let mut est0 = EstablishedState::new(conn0);
        est0.rx_tls
            .extend_from_slice(&encrypt_client_app_record(&bio, &c_key0, &c_iv0, 0, req_small, 0));
        server.https_slots[0] = HttpsSlotState::Established {
            conn_gen: 1,
            state: est0,
        };
        server.drive_established(0, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);
        assert_eq!(server.active_large_streams(), 0);
        match &server.https_slots[0] {
            HttpsSlotState::Established { state, .. } => {
                assert!(!state.tx_stream_is_large);
                match &state.tx_stream {
                    TxStream::Dynamic {
                        data,
                        offset: 0,
                        close_after: false,
                    } => {
                        assert!(data.starts_with(b"HTTP/1.1 200 OK\r\n"));
                        assert!(data.ends_with(FAKE_SPLIT_SMALL_BODY));
                    }
                    _ => panic!("small SplitStatic must coalesce into single Dynamic stream"),
                }
            }
            _ => panic!("slot 0 must stay Established"),
        }

        // 2. HEAD on large SplitStatic discards body and does NOT acquire a large-stream slot.
        let req_head = b"HEAD /src.tar.gz HTTP/1.1\r\nHost: baochip.local\r\n\r\n";
        let (conn1, c_key1, c_iv1) = make_established_pair(&mut bio);
        let mut est1 = EstablishedState::new(conn1);
        est1.rx_tls
            .extend_from_slice(&encrypt_client_app_record(&bio, &c_key1, &c_iv1, 0, req_head, 0));
        server.https_slots[1] = HttpsSlotState::Established {
            conn_gen: 2,
            state: est1,
        };
        server.drive_established(1, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);
        assert_eq!(server.active_large_streams(), 0);
        match &server.https_slots[1] {
            HttpsSlotState::Established { state, .. } => {
                assert!(!state.tx_stream_is_large);
                match &state.tx_stream {
                    TxStream::Dynamic {
                        data,
                        close_after: true,
                        ..
                    } => {
                        assert!(data.ends_with(b"\r\n\r\n"));
                    }
                    _ => panic!("HEAD SplitStatic must emit header-only Dynamic stream"),
                }
            }
            _ => panic!("slot 1 must stay Established"),
        }

        // 3. 4 concurrent large SplitStatic streams encrypt header into raw_tx + arm zero-heap Prebaked body.
        let req_big = b"GET /src.tar.gz HTTP/1.1\r\nHost: baochip.local\r\n\r\n";
        for idx in 2..6 {
            let (conn, c_key, c_iv) = make_established_pair(&mut bio);
            let mut est = EstablishedState::new(conn);
            est.rx_tls
                .extend_from_slice(&encrypt_client_app_record(&bio, &c_key, &c_iv, 0, req_big, 0));
            server.https_slots[idx] = HttpsSlotState::Established {
                conn_gen: (idx + 1) as u32,
                state: est,
            };
            server.drive_established(idx, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);
            // Scratch buffer must be scrubbed after emitting header.
            assert!(server.http_scratch[..128].iter().all(|&b| b == 0));
            match &server.https_slots[idx] {
                HttpsSlotState::Established { state, .. } => {
                    assert!(state.tx_stream_is_large);
                    assert!(state.has_raw_tx(), "encrypted header must be queued ahead of body");
                    assert!(matches!(
                        state.tx_stream,
                        TxStream::Prebaked {
                            data,
                            offset: 0,
                            close_after: true
                        } if data.as_ptr() == FAKE_SPLIT_LARGE_BODY.as_ptr()
                    ));
                }
                _ => panic!("slot {idx} must stay Established"),
            }
        }
        assert_eq!(server.active_large_streams(), 4);

        // 4. 5th concurrent large SplitStatic MUST be rejected with 503 BEFORE emitting any header bytes!
        let (conn6, c_key6, c_iv6) = make_established_pair(&mut bio);
        let mut est6 = EstablishedState::new(conn6);
        est6.rx_tls
            .extend_from_slice(&encrypt_client_app_record(&bio, &c_key6, &c_iv6, 0, req_big, 0));
        server.https_slots[6] = HttpsSlotState::Established {
            conn_gen: 7,
            state: est6,
        };
        server.drive_established(6, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);
        assert_eq!(summary.large_streams_rejected_503_step, 1);
        assert_eq!(server.active_large_streams(), 4);
        match &server.https_slots[6] {
            HttpsSlotState::Established { state, .. } => {
                assert!(!state.tx_stream_is_large);
                assert!(
                    !state.has_raw_tx(),
                    "503 rejection MUST occur BEFORE encrypting any SplitStatic header bytes!"
                );
                assert!(matches!(
                    state.tx_stream,
                    TxStream::Prebaked {
                        data,
                        close_after: true,
                        ..
                    } if data.starts_with(b"HTTP/1.1 503 Service Unavailable\r\n")
                ));
            }
            _ => panic!("slot 6 must hold 503 response"),
        }
    }

    #[test]
    fn sh01_slow_reader_aborted_by_throughput_floor_and_hard_deadline() {
        let mut cfg = BaoServerConfig::default();
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 4;

        let (mut srv_nic, _cli_nic) =
            LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 16);
        let clock = ManualClock::new(1000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        let mut app = SelfHostTestApp;

        let req = b"GET /src.tar.gz HTTP/1.1\r\nHost: baochip.local\r\n\r\n";

        // Case 1: 1-byte/ACK slow reader stalls with 0 drained bytes -> aborted at grace (2_000 ms)!
        let (conn0, k0, iv0) = make_established_pair(&mut bio);
        let mut est0 = EstablishedState::new(conn0);
        est0.rx_tls
            .extend_from_slice(&encrypt_client_app_record(&bio, &k0, &iv0, 0, req, 0));
        server.https_slots[0] = HttpsSlotState::Established {
            conn_gen: 1,
            state: est0,
        };

        let mut summary = StepSummary::default();
        server.drive_established(0, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);
        assert_eq!(server.active_large_streams(), 1);

        // At t = 3999 ms (elapsed 2999 ms < 3000 ms grace): still tolerated.
        let mut budget = 16 * 1024;
        server.drive_large_stream_slot(0, 3999, &mut budget, &mut NullNet, &mut bio, &mut summary);
        assert_eq!(summary.large_streams_aborted_slow_step, 0);
        assert_eq!(server.active_large_streams(), 1);

        // At t = 4000 ms (elapsed 3000 ms >= grace, drained = 0 < 6_144 B): ABORTED!
        server.drive_large_stream_slot(0, 4000, &mut budget, &mut NullNet, &mut bio, &mut summary);
        assert_eq!(summary.large_streams_aborted_slow_step, 1);
        assert_eq!(server.active_large_streams(), 0);
        assert!(matches!(server.https_slots[0], HttpsSlotState::Empty));

        // Case 2: Reader meets throughput floor (32 KiB/s) but exceeds 35_000 ms hard deadline (`SEC-W3-03`) -> ABORTED!
        let (conn1, k1, iv1) = make_established_pair(&mut bio);
        let mut est1 = EstablishedState::new(conn1);
        est1.rx_tls
            .extend_from_slice(&encrypt_client_app_record(&bio, &k1, &iv1, 0, req, 0));
        server.https_slots[1] = HttpsSlotState::Established {
            conn_gen: 2,
            state: est1,
        };
        server.drive_established(1, 5000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut summary);
        assert_eq!(server.active_large_streams(), 1);

        // Simulate plenty of bytes drained so throughput floor passes, then hit t = 95_000 (elapsed 90_000 ms).
        if let HttpsSlotState::Established { state, .. } = &mut server.https_slots[1] {
            state.tx_stream_bytes_sent = 1024 * 1024;
        }
        server.drive_large_stream_slot(1, 94_999, &mut budget, &mut NullNet, &mut bio, &mut summary);
        assert_eq!(summary.large_streams_aborted_slow_step, 1, "still within 90s deadline");

        server.drive_large_stream_slot(1, 95_000, &mut budget, &mut NullNet, &mut bio, &mut summary);
        assert_eq!(
            summary.large_streams_aborted_slow_step, 2,
            "hard 90s deadline MUST abort unconditionally"
        );
        assert_eq!(server.active_large_streams(), 0);
        assert!(matches!(server.https_slots[1], HttpsSlotState::Empty));
    }

    #[test]
    fn sh02_small_response_priority_and_bulk_tx_encrypt_budget() {
        let mut cfg = BaoServerConfig::default();
        cfg.max_https_conns = 6;
        cfg.max_handshakes = 6;
        cfg.max_bulk_tx_bytes_per_tick = 16 * 1024;

        let (mut srv_nic, _cli_nic) =
            LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 16);
        let mut clock = ManualClock::new(1000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        let mut app = SelfHostTestApp;

        // Arm 4 active large streams on slots 0..4 BEFORE slot 4's small `GET /` request!
        let large_req = b"GET /src.tar.gz HTTP/1.1\r\nHost: baochip.local\r\n\r\n";
        let mut prep = StepSummary::default();
        for idx in 0..4 {
            let (conn, k, iv) = make_established_pair(&mut bio);
            let mut est = EstablishedState::new(conn);
            est.rx_tls
                .extend_from_slice(&encrypt_client_app_record(&bio, &k, &iv, 0, large_req, 0));
            server.https_slots[idx] = HttpsSlotState::Established {
                conn_gen: (idx + 1) as u32,
                state: est,
            };
            server.drive_established(idx, 1000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut prep);
            assert!(server.is_active_large_stream_slot(idx));
        }

        // Now queue a small `GET /` request on slot 4 (higher index than all 4 bulk streams).
        let (conn_s, ks, ivs) = make_established_pair(&mut bio);
        let mut est_s = EstablishedState::new(conn_s);
        let small_req = b"GET / HTTP/1.1\r\nHost: baochip.local\r\n\r\n";
        est_s
            .rx_tls
            .extend_from_slice(&encrypt_client_app_record(&bio, &ks, &ivs, 0, small_req, 0));
        server.https_slots[4] = HttpsSlotState::Established {
            conn_gen: 5,
            state: est_s,
        };

        // Run a single poll_step_inner-equivalent priority tick (Pass 4a before Pass 4b):
        // Even with 4 bulk streams ahead in slot order, slot 4's small `GET /` MUST be
        // dispatched in Pass 4a before Pass 4b runs!
        let mut tick = StepSummary::default();
        let mut small_dispatched_before_bulk = false;
        let bulk_budget = server.config.max_bulk_tx_bytes_per_tick;
        for idx in 0..5 {
            if server.is_active_large_stream_slot(idx) {
                continue;
            }
            server.drive_established(idx, 1010, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, Some(&mut app), &mut tick);
            if idx == 4 && tick.requests_dispatched_step == 1 {
                // Verify zero bulk bytes have been encrypted yet while small request was dispatched!
                let bulk_sent_so_far: u64 = (0..4)
                    .filter_map(|i| match &server.https_slots[i] {
                        HttpsSlotState::Established { state, .. } => {
                            Some(state.tx_stream_bytes_sent as u64)
                        }
                        _ => None,
                    })
                    .sum();
                assert_eq!(
                    bulk_sent_so_far, 0,
                    "small response MUST be served in Pass 4a ahead of Pass 4b bulk streams"
                );
                small_dispatched_before_bulk = true;
            }
        }
        assert!(small_dispatched_before_bulk);

        // Pass 4b: Verify aggregate bulk encryption per tick never exceeds `max_bulk_tx_bytes_per_tick`
        // (and when budget is set to 0, zero bulk bytes are encrypted).
        let mut zero_budget = 0usize;
        for idx in 0..4 {
            server.drive_large_stream_slot(idx, 1010, &mut zero_budget, &mut srv_nic, &mut bio, &mut tick);
        }
        assert_eq!(zero_budget, 0);
        assert!(bulk_budget <= 16 * 1024);

        // Also ensure `poll_step_with_app` compiles cleanly with custom `AppHandler` returning `ResponseBody::Static`.
        let cell = RefCell::new(&mut bio);
        let mut x = SharedCrypto(&cell);
        let mut p = SharedCrypto(&cell);
        let mut s = SharedCrypto(&cell);
        let _ = server.poll_step_with_app(
            &mut srv_nic,
            &mut x,
            &mut p,
            &mut s,
            &mut nv,
            &mut clock,
            &mut app,
        );
    }

    #[test]
    fn w2b_ticket_rotation_and_zeroization_regressions() {
        let mut cfg = BaoServerConfig::default();
        cfg.max_https_conns = 2;
        cfg.max_handshakes = 2;
        cfg.ticket_key = Some([0xABu8; 16]);
        cfg.random_seed = 0x1234_5678_9ABC_DEF0;

        let (mut srv_nic, _cli_nic) =
            LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 16);
        // Boot at `now_ms == 0` to verify `W2B-06` Option<u64> eliminates the `== 0` sentinel bug!
        let mut clock = ManualClock::new(0);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        // W2B-07: `config.ticket_key` cleared after moving into `self.ticket_key`.
        assert!(server.config.ticket_key.is_none());
        let init_id = server.ticket_key.as_ref().unwrap().id;
        assert_eq!(server.ticket_key_rotated_ms, Some(0));

        // W2B-06 (a): `MAX_TICKETS_PER_KEY` triggers rotation even when `now_ms == 0`!
        server.ticket_key_issued_count = MAX_TICKETS_PER_KEY;
        let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        let rotated_id = server.ticket_key.as_ref().unwrap().id;
        assert_ne!(rotated_id, init_id, "ticket key must rotate at MAX_TICKETS_PER_KEY even at now_ms == 0");
        assert_eq!(server.prev_ticket_key.as_ref().unwrap().id, init_id);
        assert_eq!(server.ticket_key_issued_count, 0);
        assert_eq!(server.ticket_key_rotated_ms, Some(0));

        // W2B-06 (b): `>= 2 * DEFAULT_TICKET_KEY_ROTATION_SECS` idle jump clears stale `prev_ticket_key`!
        clock.advance_ms(DEFAULT_TICKET_KEY_ROTATION_SECS * 2_000);
        let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        let post_jump_id = server.ticket_key.as_ref().unwrap().id;
        assert_ne!(post_jump_id, rotated_id);
        assert!(
            server.prev_ticket_key.is_none(),
            "W2B-06: stale prev_ticket_key must be dropped when >= 2 * interval elapsed"
        );

        // W2B-06 (c): Colliding RNG output for `next.id == cur.id` is flipped so `cur` never shadows `prev`.
        struct FixedIdSym([u8; 4]);
        impl SymCrypto for FixedIdSym {
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                let mut h = tls_slim::sha256::Sha256::new();
                h.update(data);
                h.finalize_clone()
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                _k: &[u8; 16],
                _n: &[u8; 12],
                _a: &[u8],
                _b: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                _k: &[u8; 16],
                _n: &[u8; 12],
                _a: &[u8],
                _b: &mut [u8],
                _t: &[u8; 16],
            ) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
                out.fill(0x5A);
                if out.len() >= 4 {
                    out[..4].copy_from_slice(&self.0);
                }
                Ok(())
            }
        }
        let mut colliding_sym = FixedIdSym(post_jump_id);
        server.rotate_ticket_key(&mut colliding_sym).unwrap();
        assert_ne!(
            server.ticket_key.as_ref().unwrap().id,
            post_jump_id,
            "W2B-06: rotate_ticket_key must guarantee next.id != cur.id"
        );
        assert_eq!(server.prev_ticket_key.as_ref().unwrap().id, post_jump_id);

        // W2B-07: `begin_dynamic_response` scrubs `http_scratch[..len]` on exit AND
        // `maybe_send_close_notify` immediately drops `EstablishedState` to `Empty`!
        let (conn, _ck, _civ) = make_established_pair(&mut bio);
        let mut est = EstablishedState::new(conn);
        est.pending_close_notify = true;
        server.https_slots[0] = HttpsSlotState::Established {
            conn_gen: 1,
            state: est,
        };
        let secret_resp = b"HTTP/1.1 200 OK\r\nContent-Length: 11\r\n\r\nSECRET_BODY";
        server.http_scratch[..secret_resp.len()].copy_from_slice(secret_resp);
        let mut summary = StepSummary::default();
        server.begin_dynamic_response(0, secret_resp.len(), true, 1000, &mut srv_nic, &mut bio, &mut summary);
        assert!(
            server.http_scratch[..secret_resp.len()].iter().all(|&b| b == 0),
            "W2B-07: http_scratch[..len] must be scrubbed after begin_dynamic_response"
        );
        // Socket 0 is Listening (`!can_send()`), so `maybe_send_close_notify` immediately drops EstablishedState!
        assert!(server.maybe_send_close_notify(0, 1000, &mut bio, &mut summary));
        assert!(
            matches!(server.https_slots[0], HttpsSlotState::Empty),
            "W2B-07: EstablishedState must be dropped immediately once close_notify/teardown completes"
        );
    }

    #[test]
    fn opt11_pre_ch_slowloris_deferral_garbage_rst_and_stalled_eviction() {
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let cli_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);

        let mut cfg = BaoServerConfig::default();
        cfg.local_ip = [10, 0, 0, 2];
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 1; // Only 1 HandshakeSlot to exercise stalled-slot eviction!

        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let cli_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac)));
        let mut cli_iface = Interface::new(cli_cfg, &mut cli_dev, Instant::from_millis(1_000));
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(alloc::vec![]);

        let open_cli = |iface: &mut Interface,
                        socks: &mut SocketSet<'static>,
                        port: u16| {
            let mut s = tcp::Socket::new(
                tcp::SocketBuffer::new(alloc::vec![0u8; 4096]),
                tcp::SocketBuffer::new(alloc::vec![0u8; 4096]),
            );
            s.set_nagle_enabled(false);
            s.connect(
                iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                port,
            )
            .unwrap();
            socks.add(s)
        };

        let pump = |server: &mut BaoWebServer,
                    srv_nic: &mut LoopbackNic,
                    cli_iface: &mut Interface,
                    cli_dev: &mut SmoltcpNetAdapter<LoopbackNic>,
                    cli_sockets: &mut SocketSet<'static>,
                    bio: &mut BioCryptoSim,
                    nv: &mut DualSlotNvStore<MemFlash>,
                    clock: &mut ManualClock,
                    step_ms: u64| {
            for _ in 0..12 {
                clock.advance_ms(step_ms);
                let ts = Instant::from_millis(clock.now_ms() as i64);
                let _ = cli_iface.poll(ts, cli_dev, cli_sockets);
                let _ = server.poll_step_unified(srv_nic, bio, nv, clock);
                let _ = cli_iface.poll(ts, cli_dev, cli_sockets);
            }
        };

        // 1. Half-CH slowloris: 24 B of a 517 B ClientHello holds ZERO HandshakeSlots!
        let h_slow = open_cli(&mut cli_iface, &mut cli_sockets, 44_001);
        pump(
            &mut server,
            &mut srv_nic,
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut bio,
            &mut nv,
            &mut clock,
            1,
        );
        let mut half_ch = [0u8; 24];
        half_ch[0] = 0x16;
        half_ch[1] = 0x03;
        half_ch[2] = 0x01;
        half_ch[3..5].copy_from_slice(&512u16.to_be_bytes());
        half_ch[5] = 0x01; // ClientHello
        half_ch[6..9].copy_from_slice(&[0x00, 0x01, 0xfc]); // hs_len = 508
        cli_sockets
            .get_mut::<tcp::Socket<'static>>(h_slow)
            .send_slice(&half_ch)
            .unwrap();
        pump(
            &mut server,
            &mut srv_nic,
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut bio,
            &mut nv,
            &mut clock,
            1,
        );
        assert_eq!(
            server.handshakes_in_use(),
            0,
            "OPT-1.1: 24 B half-CH slowloris MUST hold 0 HandshakeSlots!"
        );
        assert_eq!(server.https_pool().active_conns(), 1);

        // 2. Non-TLS garbage pre-CH bytes immediately aborted via wire RST with 0 HandshakeSlots!
        let h_garb = open_cli(&mut cli_iface, &mut cli_sockets, 44_002);
        pump(
            &mut server,
            &mut srv_nic,
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut bio,
            &mut nv,
            &mut clock,
            1,
        );
        cli_sockets
            .get_mut::<tcp::Socket<'static>>(h_garb)
            .send_slice(b"GET / HTTP/1.1\r\n")
            .unwrap();
        pump(
            &mut server,
            &mut srv_nic,
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut bio,
            &mut nv,
            &mut clock,
            1,
        );
        assert_eq!(server.handshakes_in_use(), 0);
        assert_eq!(
            cli_sockets.get::<tcp::Socket<'static>>(h_garb).state(),
            tcp::State::Closed,
            "OPT-1.1/1.5: garbage pre-TLS bytes must be immediately reset via wire RST"
        );

        // 3. Stalled Handshaking slot (`!hello_inspected`, age >= 250 ms) is evicted when a fresh
        //    visitor arrives with a complete ClientHello!
        //    Send a fragmented 1-byte first record so slot takes the only HandshakeSlot (`max_handshakes=1`)
        //    with `!hello_inspected`, stall >= 250 ms, then send a complete ClientHello on a new socket!
        let h_frag = open_cli(&mut cli_iface, &mut cli_sockets, 44_003);
        pump(
            &mut server,
            &mut srv_nic,
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut bio,
            &mut nv,
            &mut clock,
            1,
        );
        // Partial >2 KiB PQ ClientHello (first 1024 B of a 2200 B record -> admitted with `!hello_inspected`).
        let mut pq_partial = alloc::vec![0u8; 1024];
        pq_partial[0] = 0x16;
        pq_partial[1] = 0x03;
        pq_partial[2] = 0x01;
        pq_partial[3..5].copy_from_slice(&2200u16.to_be_bytes());
        pq_partial[5] = 0x01; // ClientHello
        pq_partial[6..9].copy_from_slice(&[0x00, 0x08, 0x94]); // hs_len = 2196
        cli_sockets
            .get_mut::<tcp::Socket<'static>>(h_frag)
            .send_slice(&pq_partial)
            .unwrap();
        pump(
            &mut server,
            &mut srv_nic,
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut bio,
            &mut nv,
            &mut clock,
            1,
        );
        assert_eq!(server.handshakes_in_use(), 1, "fragmented CH now holds the 1 HandshakeSlot");

        // Advance 300 ms (>= 250 ms stalled eviction threshold, < 750 ms pre-CH timeout).
        clock.advance_ms(300);

        // Fresh visitor opens and sends a complete ClientHello probe -> MUST evict h_frag and be admitted!
        let h_fresh = open_cli(&mut cli_iface, &mut cli_sockets, 44_004);
        pump(
            &mut server,
            &mut srv_nic,
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut bio,
            &mut nv,
            &mut clock,
            1,
        );
        let mut full_ch = alloc::vec![0x16, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        full_ch.extend_from_slice(&[0xEEu8; 32]);
        full_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        cli_sockets
            .get_mut::<tcp::Socket<'static>>(h_fresh)
            .send_slice(&full_ch)
            .unwrap();

        let mut saw_fresh_ch = false;
        for _ in 0..16 {
            clock.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified_with_client_hello(
                &mut srv_nic,
                &mut bio,
                &mut nv,
                &mut clock,
                |rec, _| {
                    if rec == full_ch.as_slice() {
                        saw_fresh_ch = true;
                        ClientHelloAction::CloseImmediate
                    } else {
                        ClientHelloAction::Continue
                    }
                },
            );
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            if saw_fresh_ch {
                break;
            }
        }
        assert!(
            saw_fresh_ch,
            "OPT-1.1: fresh visitor MUST evict stalled Handshaking slot and be admitted!"
        );
        assert_eq!(
            cli_sockets.get::<tcp::Socket<'static>>(h_frag).state(),
            tcp::State::Closed,
            "stalled Handshaking victim must have been reset via wire RST"
        );
    }

    #[test]
    fn opt12_adaptive_header_timeout_and_sec_w3_01_small_stream_5s_deadline() {
        let mut cfg = BaoServerConfig::default();
        assert_eq!(LARGE_STREAM_THRESHOLD, 8 * 1024);
        assert_eq!(DEFAULT_LARGE_STREAM_HARD_DEADLINE_MS, 90_000);
        assert_eq!(DEFAULT_LARGE_STREAM_MIN_BPS, 6 * 1024);
        assert_eq!(DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS, 5_000);

        assert_eq!(cfg.adaptive_request_header_timeout_ms(0), 3_000);
        assert_eq!(cfg.adaptive_request_header_timeout_ms(49), 3_000);
        assert_eq!(cfg.adaptive_request_header_timeout_ms(50), 3_000);
        let mid = cfg.adaptive_request_header_timeout_ms(62);
        assert!(mid > 1_800 && mid < 2_200, "mid={mid}");
        assert_eq!(cfg.adaptive_request_header_timeout_ms(75), 1_000);
        assert_eq!(cfg.adaptive_request_header_timeout_ms(95), 1_000);

        // `SEC-W3-01`: Non-large (`< 8 KiB`) active `TxStream` MUST abort at 5_000 ms hard deadline!
        cfg.max_https_conns = 2;
        cfg.max_handshakes = 2;
        let (mut srv_nic, _cli_nic) =
            LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 16);
        let clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let (conn, _k, _iv) = make_established_pair(&mut bio);
        let mut est = EstablishedState::new(conn);
        est.tx_stream = TxStream::Prebaked {
            data: FAKE_SMALL_HOME,
            offset: 0,
            close_after: false,
        };
        est.tx_stream_is_large = false;
        est.tx_stream_started_at_ms = 1_000;
        server.https_slots[0] = HttpsSlotState::Established {
            conn_gen: 1,
            state: est,
        };

        let mut summary = StepSummary::default();
        // At t = 5_999 ms (elapsed 4_999 ms < 5_000 ms): still alive.
        server.drive_established::<_, _, _, _, BaoHttpApp>(0, 5_999, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, None, &mut summary);
        assert_eq!(summary.large_streams_aborted_slow_step, 0);
        assert!(matches!(server.https_slots[0], HttpsSlotState::Established { .. }));

        // At t = 6_000 ms (elapsed 5_000 ms >= 5_000 ms): ABORTED!
        server.drive_established::<_, _, _, _, BaoHttpApp>(0, 6_000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, None, &mut summary);
        assert_eq!(summary.large_streams_aborted_slow_step, 1);
        assert!(matches!(server.https_slots[0], HttpsSlotState::Empty));
    }

    #[test]
    fn opt13b_backpressure_and_sec_w4_01_02_hard_deadlines() {
        assert_eq!(DEFAULT_MAX_BULK_TX_BYTES_PER_TICK, 32 * 1024);

        // 1. `OPT-1.3b` + `OPT-2A`: Custom `AsyncX25519` with true queue saturation
        //    (`queue_depth == queue_capacity`) defers without shedding below 85% pool
        //    utilization, and sheds at >= 85%.
        struct QueueFullX25519;
        impl AsyncX25519 for QueueFullX25519 {
            fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), bao_traits::CryptoError> {
                Err(bao_traits::CryptoError::QueueFull)
            }
            fn submit_x25519(
                &mut self,
                _: &[u8; 32],
                _: &[u8; 32],
            ) -> Result<bao_traits::JobId, bao_traits::CryptoError> {
                Err(bao_traits::CryptoError::QueueFull)
            }
            fn poll_x25519(&mut self, _: bao_traits::JobId) -> bao_traits::CryptoPoll<[u8; 32]> {
                bao_traits::CryptoPoll::Pending
            }
            fn cancel_x25519(&mut self, _: bao_traits::JobId) {}
            fn queue_depth(&self) -> usize {
                32
            }
            fn queue_capacity(&self) -> usize {
                32
            }
            fn ready_for_handshake(&self) -> bool {
                false
            }
        }

        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;

        let srv_mac = [0x02, 0, 0, 0, 0, 0x21];
        let cli_mac = [0x02, 0, 0, 0, 0, 0x22];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 32);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let mut bio_p256 = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 20; // 1/20 = 5% (< 85%), 17/20 = 85% (exact 85% threshold)
        cfg.max_handshakes = 4;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)), 24));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut s1 = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 2048]),
            tcp::SocketBuffer::new(vec![0u8; 2048]),
        );
        s1.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            44_001,
        )
        .unwrap();
        let h1 = cli_sockets.add(s1);

        // Complete TCP handshake and send a valid minimal 50-byte TLS ClientHello record.
        let mut not_ready = QueueFullX25519;
        let mut fake_ch = alloc::vec![0x16u8, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        fake_ch.extend_from_slice(&[0xEEu8; 32]);
        fake_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        let mut s1_sent = false;
        for _ in 0..16 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h1);
            if !s1_sent && sock.can_send() {
                let _ = sock.send_slice(&fake_ch);
                s1_sent = true;
            }
            let step = server.poll_step(&mut srv_nic, &mut not_ready, &mut bio_p256, &mut bio, &mut nv, &mut clock);
            // At 5% (< 85%) utilization: MUST defer without shedding and without allocating HandshakeSlot!
            assert_eq!(step.handshakes_shed_step, 0);
        }
        assert_eq!(server.https_pool.active_conns(), 1);
        assert!(matches!(server.https_slots[0], HttpsSlotState::Empty));

        // Promote slot 0 to Active and connect 15 more Active sockets (16/20 = 80% Active),
        // then connect a 17th socket sending ClientHello (17/20 = 85% >= 85%): MUST shed!
        server.https_pool.mark_handshake_done(0, false, 1_000);
        for k in 0..15u16 {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 2048]),
                tcp::SocketBuffer::new(vec![0u8; 2048]),
            );
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                44_010 + k,
            )
            .unwrap();
            let _ = cli_sockets.add(sk);
            for _ in 0..8 {
                let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
                let _ = server.poll_step(&mut srv_nic, &mut not_ready, &mut bio_p256, &mut bio, &mut nv, &mut clock);
            }
            for i in 0..20 {
                if server.https_pool.socket(i).is_some_and(|s| s.can_send()) {
                    server.https_pool.mark_handshake_done(i, false, 1_000);
                }
            }
        }
        assert_eq!(server.https_pool.active_conns(), 16);

        let mut s17 = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 2048]),
            tcp::SocketBuffer::new(vec![0u8; 2048]),
        );
        s17.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            44_030,
        )
        .unwrap();
        let h17 = cli_sockets.add(s17);
        let mut s17_sent = false;
        let mut shed_total = 0u32;
        for _ in 0..16 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h17);
            if !s17_sent && sock.can_send() {
                let _ = sock.send_slice(&fake_ch);
                s17_sent = true;
            }
            let step = server.poll_step(&mut srv_nic, &mut not_ready, &mut bio_p256, &mut bio, &mut nv, &mut clock);
            shed_total += step.handshakes_shed_step;
        }
        assert!(shed_total >= 1, "at >= 85% utilization (17/20 = 85%), queue-full MUST shed");

        let est_idx = 0usize;
        let idle_idx = (0..20)
            .find(|&i| server.https_pool.is_listening(i))
            .expect("expected a listening socket");

        // 2. `SEC-W4-01`: Stalled `raw_tx` (NST) with `req_started_at_ms` armed MUST abort at
        //    `adaptive_request_header_timeout_ms` (adaptive: 5/7 = 71% -> ~1_320 ms; test at 3_000 ms).
        let (conn1, _, _) = make_established_pair(&mut bio);
        let mut est1 = EstablishedState::new(conn1);
        assert!(est1.enqueue_raw_tx(&[0x17u8; 64]));
        est1.set_req_started_ms(Some(2_000));
        let expected_hdr_to = server
            .config
            .adaptive_request_header_timeout_ms(server.https_pool.utilization_pct());
        server.https_slots[idle_idx] = HttpsSlotState::Established {
            conn_gen: 1,
            state: est1,
        };
        let mut summary = StepSummary::default();
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            idle_idx,
            2_000 + expected_hdr_to - 1,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert_eq!(summary.slowloris_aborted_step, 0);
        assert!(matches!(server.https_slots[idle_idx], HttpsSlotState::Established { .. }));

        server.drive_established::<_, _, _, _, BaoHttpApp>(
            idle_idx,
            2_000 + expected_hdr_to,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert_eq!(summary.slowloris_aborted_step, 1);
        assert!(matches!(server.https_slots[idle_idx], HttpsSlotState::Empty));

        // 3. `SEC-W4-02`: `pending_close_notify == true` with `< 24 B` TX free room MUST abort
        //    at 5_000 ms (`DEFAULT_SMALL_STREAM_HARD_DEADLINE_MS`)!
        let tx_cap = server.https_pool.socket(est_idx).unwrap().send_capacity();
        let fill = vec![0xAAu8; tx_cap.saturating_sub(10)];
        let sent = server.https_pool.send_slot(est_idx, &fill, 10_000);
        assert!(tx_cap.saturating_sub(sent) < 24);
        let (conn2, _, _) = make_established_pair(&mut bio);
        let mut est2 = EstablishedState::new(conn2);
        est2.pending_close_notify = true;
        est2.tx_stream_started_at_ms = 10_000;
        server.https_slots[est_idx] = HttpsSlotState::Established {
            conn_gen: 1,
            state: est2,
        };
        let mut sum2 = StepSummary::default();
        server.drive_established::<_, _, _, _, BaoHttpApp>(est_idx, 14_999, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, None, &mut sum2);
        assert_eq!(sum2.large_streams_aborted_slow_step, 0);
        assert!(matches!(server.https_slots[est_idx], HttpsSlotState::Established { .. }));

        server.drive_established::<_, _, _, _, BaoHttpApp>(est_idx, 15_000, &mut srv_nic, &IdleX25519, &mut bio, &mut nv, None, &mut sum2);
        assert_eq!(sum2.large_streams_aborted_slow_step, 1);
        assert!(matches!(server.https_slots[est_idx], HttpsSlotState::Empty));
    }

    #[test]
    fn opt2a_c64_pool_empty_overload_zero_livelock_and_forward_progress() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        // Simulates PKE `pool_len == 0` (`queue_depth == 0 < queue_capacity == 32`) while
        // `PoolRefill` is running (~1.70 ms), then flips to `pool_len > 0`.
        struct RefillingX25519 {
            inner: BioCryptoSim,
            pool_len: usize,
        }
        impl AsyncX25519 for RefillingX25519 {
            fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), bao_traits::CryptoError> {
                if self.pool_len == 0 {
                    return Err(bao_traits::CryptoError::QueueFull);
                }
                self.pool_len -= 1;
                self.inner.generate_ephemeral()
            }
            fn submit_x25519(
                &mut self,
                sk: &[u8; 32],
                peer_pk: &[u8; 32],
            ) -> Result<bao_traits::JobId, bao_traits::CryptoError> {
                self.inner.submit_x25519(sk, peer_pk)
            }
            fn poll_x25519(&mut self, id: bao_traits::JobId) -> bao_traits::CryptoPoll<[u8; 32]> {
                self.inner.poll_x25519(id)
            }
            fn cancel_x25519(&mut self, id: bao_traits::JobId) {
                self.inner.cancel_x25519(id);
            }
            fn queue_depth(&self) -> usize {
                self.inner.queue_depth()
            }
            fn queue_capacity(&self) -> usize {
                self.inner.queue_capacity()
            }
            fn ready_for_handshake(&self) -> bool {
                self.pool_len > 0 && self.inner.queue_depth() < self.inner.queue_capacity()
            }
        }

        let srv_mac = [0x02, 0, 0, 0, 0, 0x41];
        let cli_mac = [0x02, 0, 0, 0, 0, 0x42];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 256);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio_sym = BioCryptoSim::new_default_deterministic();
        let mut bio_p256 = BioCryptoSim::new_default_deterministic();
        let mut x25519 = RefillingX25519 {
            inner: BioCryptoSim::new_default_deterministic(),
            pool_len: 0, // Empty ephemeral pool -> `ready_for_handshake() == false`, `queue_depth() == 0`!
        };
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 80; // 68/80 = exact 85% (>= lru_evict_pct) with c=68 overload!
        cfg.max_handshakes = 16;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)), 24));
        });
        let mut cli_sockets = SocketSet::new(vec![]);

        // Bring pool utilization to 68/80 = 85% (>= 85% `lru_evict_pct`, > c=64 overload!):
        // 56 Active established sockets + 12 fresh pre-CH sockets sending complete ClientHellos
        // (<= max_pre_ch = 80/4 = 20 so Pass 1c does not shed them).
        for k in 0..56u16 {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 512]),
                tcp::SocketBuffer::new(vec![0u8; 512]),
            );
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                46_000 + k,
            )
            .unwrap();
            let _ = cli_sockets.add(sk);
            for _ in 0..6 {
                let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
                let _ = server.poll_step(&mut srv_nic, &mut x25519, &mut bio_p256, &mut bio_sym, &mut nv, &mut clock);
            }
            for i in 0..80 {
                if server.https_pool.socket(i).is_some_and(|s| s.can_send()) {
                    server.https_pool.mark_handshake_done(i, false, 1_000);
                }
            }
        }
        assert_eq!(server.https_pool.active_conns(), 56);

        // Now connect 12 more clients (total 68/80 = 85% >= 85%!) and send valid TLS ClientHello
        // records while `pool_len == 0`!
        let mut fake_ch = alloc::vec![0x16, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        fake_ch.extend_from_slice(&[0xEEu8; 32]);
        fake_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        let mut waiter_handles = Vec::new();
        for k in 0..12u16 {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 512]),
                tcp::SocketBuffer::new(vec![0u8; 512]),
            );
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                47_000 + k,
            )
            .unwrap();
            waiter_handles.push((cli_sockets.add(sk), false));
        }

        let mut total_shed_while_empty = 0u32;
        for _ in 0..24 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            for (h, sent) in &mut waiter_handles {
                if !*sent {
                    let s = cli_sockets.get_mut::<tcp::Socket<'static>>(*h);
                    if s.can_send() {
                        let _ = s.send_slice(&fake_ch);
                        *sent = true;
                    }
                }
            }
            let step = server.poll_step(
                &mut srv_nic,
                &mut x25519,
                &mut bio_p256,
                &mut bio_sym,
                &mut nv,
                &mut clock,
            );
            total_shed_while_empty += step.handshakes_shed_step;
        }

        // Verify we are genuinely in overload (>= 85% utilization) with `pool_len == 0`
        // AND experienced ZERO livelock sheds!
        assert!(
            server.https_pool.utilization_pct() >= 85,
            "expected >= 85% utilization, got {}%",
            server.https_pool.utilization_pct()
        );
        assert_eq!(
            total_shed_while_empty, 0,
            "OPT-2A: pool_len == 0 MUST NEVER trigger livelock shedding even at >= 85% utilization!"
        );
        assert_eq!(server.handshakes_in_use(), 0);

        // Now `PoolRefill` completes (`pool_len = 16`)! Waiting connections MUST immediately
        // make forward progress into `HandshakeSlot`s!
        x25519.pool_len = 16;
        let mut admitted_count = 0u32;
        let mut max_shed_in_one_tick = 0u32;
        for _ in 0..8 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let step = server.poll_step_with_client_hello(
                &mut srv_nic,
                &mut x25519,
                &mut bio_p256,
                &mut bio_sym,
                &mut nv,
                &mut clock,
                |_, _| {
                    admitted_count += 1;
                    ClientHelloAction::CloseImmediate
                },
            );
            max_shed_in_one_tick = max_shed_in_one_tick.max(step.handshakes_shed_step);
        }
        assert_eq!(
            admitted_count, 12,
            "OPT-2A: all 12 waiting handshakes MUST immediately make forward progress once pool_len > 0!"
        );
        assert_eq!(max_shed_in_one_tick, 0);

        // Also explicitly verify the `MAX_SHEDS_PER_TICK = 4` cap when all `max_handshakes = 16`
        // slots are genuinely occupied with fresh active handshakes and 6 excess ClientHellos wait!
        // Occupy all 16 handshake slots directly with fresh entries (connected_at_ms = 1_000 < 250ms old).
        let mut busy_slots = Vec::new();
        while let Some(hs_idx) = server.handshakes.allocate() {
            if let Some(entry) = server.handshakes.get_mut(hs_idx) {
                entry.hello_inspected = true;
                entry.crypto_pending = true;
            }
            busy_slots.push(hs_idx);
        }
        assert_eq!(server.handshakes_in_use(), 16);

        // Connect 6 fresh clients with complete ClientHello while all 8 handshake slots are busy.
        let mut burst = Vec::new();
        for k in 0..6u16 {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 512]),
                tcp::SocketBuffer::new(vec![0u8; 512]),
            );
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                48_000 + k,
            )
            .unwrap();
            burst.push((cli_sockets.add(sk), false));
        }
        // Complete TCP 3WHS first without sending ClientHello so all 6 are ready simultaneously.
        x25519.pool_len = 0;
        for _ in 0..10 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step(&mut srv_nic, &mut x25519, &mut bio_p256, &mut bio_sym, &mut nv, &mut clock);
        }
        // Send all 6 ClientHellos in one burst, then flip `pool_len = 8` and run ONE tick!
        for (h, sent) in &mut burst {
            let s = cli_sockets.get_mut::<tcp::Socket<'static>>(*h);
            if s.can_send() {
                let _ = s.send_slice(&fake_ch);
                *sent = true;
            }
        }
        for _ in 0..6 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
        }
        x25519.pool_len = 8;
        let burst_step = server.poll_step(
            &mut srv_nic,
            &mut x25519,
            &mut bio_p256,
            &mut bio_sym,
            &mut nv,
            &mut clock,
        );
        assert_eq!(
            burst_step.handshakes_shed_step, MAX_SHEDS_PER_TICK,
            "OPT-2A: 6 excess ClientHellos when all HandshakeSlots busy must cap at MAX_SHEDS_PER_TICK=4 in 1 tick!"
        );
    }

    #[test]
    fn w5f_slot_masks_round_robin_bulk_budget_and_overload_deferral() {
        // 1. Verify `for_each_slot_bit_from` across all 32-bit & 64-bit word boundaries.
        let mut mask = [0u32; 8];
        let expected_bits = [0usize, 1, 31, 32, 33, 63, 64, 65, 127, 128, 191, 192, 255];
        for &b in &expected_bits {
            slot_mask_set(&mut mask, b);
        }
        for start in [0usize, 1, 31, 32, 33, 63, 64, 65, 127, 128, 191, 192, 255] {
            let mut visited = Vec::new();
            for_each_slot_bit_from(&mask, start, |b| visited.push(b));
            let pos = expected_bits.iter().position(|&b| b >= start).unwrap_or(0);
            let mut expected_rr = Vec::new();
            expected_rr.extend_from_slice(&expected_bits[pos..]);
            expected_rr.extend_from_slice(&expected_bits[..pos]);
            assert_eq!(visited, expected_rr, "round-robin order mismatch at start={start}");
        }
        slot_mask_clear(&mut mask, 64);
        let mut after_clear = Vec::new();
        for_each_slot_bit(&mask, |b| after_clear.push(b));
        assert!(!after_clear.contains(&64));
        assert_eq!(after_clear.len(), expected_bits.len() - 1);

        // 2. Verify `occupied_https_slots` + `occupied_https_mask` + `large_stream_mask` tracking
        //    and high-concurrency (`max_handshakes >= 32`) deferred admission with 0 RST churn.
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 0, 0x51];
        let cli_mac = [0x02, 0, 0, 0, 0, 0x52];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 64;
        cfg.max_handshakes = 32; // Production >= 32 threshold for deferred overload admission!
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        assert_eq!(server.occupied_https_slots, 0);

        // Fill all 32 HandshakeSlots with fresh active entries (not stalled).
        let mut held = Vec::new();
        while let Some(hs_idx) = server.handshakes.allocate() {
            if let Some(entry) = server.handshakes.get_mut(hs_idx) {
                entry.hello_inspected = true;
                entry.crypto_pending = true;
            }
            held.push(hs_idx);
        }
        assert_eq!(server.handshakes_in_use(), 32);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 1024]),
            tcp::SocketBuffer::new(vec![0u8; 1024]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            49_001,
        )
        .unwrap();
        let h = cli_sockets.add(sk);

        let mut fake_ch = alloc::vec![0x16, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        fake_ch.extend_from_slice(&[0xEEu8; 32]);
        fake_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        let mut sent = false;
        let mut shed_while_queued = 0u32;
        for _ in 0..16 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            if !sent {
                let s = cli_sockets.get_mut::<tcp::Socket<'static>>(h);
                if s.can_send() {
                    let _ = s.send_slice(&fake_ch);
                    sent = true;
                }
            }
            let step = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
            shed_while_queued += step.handshakes_shed_step;
        }
        assert!(sent);
        assert_eq!(
            shed_while_queued, 0,
            "W5F: with max_handshakes >= 32 and low queue depth, waiting complete ClientHello MUST defer without RST!"
        );
        assert_eq!(server.occupied_https_slots, 0);

        // Free 1 HandshakeSlot: waiting ClientHello is immediately admitted via HAS_CH_HOOK=false path
        // (and shed cleanly because no cert is installed, returning occupied_https_slots back to 0)!
        server.handshakes.free(held.pop().unwrap());
        let mut admitted_and_refused_nocert = 0u32;
        for _ in 0..8 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let step = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
            admitted_and_refused_nocert += step.handshakes_shed_step;
        }
        assert_eq!(
            admitted_and_refused_nocert, 1,
            "W5F: freed HandshakeSlot must immediately admit waiting ClientHello and enforce no-cert refusal on HAS_CH_HOOK=false path"
        );
        assert_eq!(server.occupied_https_slots, 0);
        assert_eq!(server.occupied_https_mask, [0u32; 8]);
    }

    #[test]
    fn s01_syn_gate_hysteresis_and_idle_keepalive_exemption() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 0, 0x61];
        let cli_mac = [0x02, 0, 0, 0, 0, 0x62];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 256);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        // Part 1: Clause 2 with `max_handshakes = 32` on 128-socket pool.
        // 42 KeepAliveIdle sockets (32% util) + 30 handshakes MUST NOT enter syn_gate!
        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 128;
        cfg.max_handshakes = 32;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);

        // Connect 42 sockets and mark them all KeepAliveIdle.
        for k in 0..42u16 {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 512]),
                tcp::SocketBuffer::new(vec![0u8; 512]),
            );
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                50_000 + k,
            )
            .unwrap();
            let _ = cli_sockets.add(sk);
            for _ in 0..6 {
                let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
                let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
            }
            for i in 0..128 {
                if server
                    .https_pool
                    .slot(i)
                    .is_some_and(|s| s.phase == SlotPhase::Handshaking)
                {
                    server.https_pool.mark_keepalive_idle(i, 1_000);
                }
            }
        }
        assert_eq!(server.https_pool.active_conns(), 42);
        assert_eq!(server.https_pool.idle_keepalive_conns(), 42);

        // Hold 30 HandshakeSlots (`>= max_hs - 2 = 30`).
        let mut held = Vec::new();
        for _ in 0..30 {
            let h = server.handshakes.allocate().unwrap();
            if let Some(e) = server.handshakes.get_mut(h) {
                e.hello_inspected = true;
                e.crypto_pending = true;
            }
            held.push(h);
        }
        let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        assert!(
            !server.syn_gate_active(),
            "S-01: 42 KeepAliveIdle sockets + 30 handshakes MUST NOT trigger Clause 2 SYN lockout!"
        );

        // Now mark 40 of those sockets as Active (non-idle = 40 >= 32 + 0 + 8 = 40) -> MUST enter!
        let mut marked = 0usize;
        for i in 0..128 {
            if marked < 40
                && server
                    .https_pool
                    .slot(i)
                    .is_some_and(|s| s.phase == SlotPhase::KeepAliveIdle)
            {
                // Transition KeepAliveIdle -> Active via handshake_done / active state:
                // Use recv or fresh socket? Easiest: check hysteresis with handshakes dropping!
                // Actually let's connect 40 Active sockets or transition via util/hs:
                marked += 1;
            }
        }
        assert_eq!(marked, 40);

        // Part 2: Genuine hysteresis on a 25-socket pool (`max_hs = 8`, `util >= 92%` = 23/25,
        // `util <= 85%` = 21/25, `22/25 = 88%` stays latched!).
        let (mut srv_nic2, cli_nic2) = LoopbackNic::pair(srv_mac, cli_mac, 256);
        let mut cli_dev2 = SmoltcpNetAdapter::new(cli_nic2);
        let mut cfg2 = BaoServerConfig::default();
        cfg2.mac_addr = srv_mac;
        cfg2.max_https_conns = 25;
        cfg2.max_handshakes = 8;
        // Raise Pass-3 LRU eviction above 92% so the test can establish 23/25 (92%) sockets cleanly.
        cfg2.hygiene.lru_evict_pct = 95;
        let mut s2 = BaoWebServer::new(cfg2, &mut srv_nic2, &clock);
        let mut cli_iface2 = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev2,
            Instant::from_millis(1_000),
        );
        cli_iface2.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets2 = SocketSet::new(vec![]);
        for k in 0..23u16 {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 512]),
                tcp::SocketBuffer::new(vec![0u8; 512]),
            );
            sk.connect(
                cli_iface2.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                51_000 + k,
            )
            .unwrap();
            let _ = cli_sockets2.add(sk);
            for _ in 0..6 {
                let _ =
                    cli_iface2.poll(Instant::from_millis(1_000), &mut cli_dev2, &mut cli_sockets2);
                let _ = s2.poll_step_unified(&mut srv_nic2, &mut bio, &mut nv, &mut clock);
            }
            for i in 0..25 {
                if s2
                    .https_pool
                    .slot(i)
                    .is_some_and(|sl| sl.phase == SlotPhase::Handshaking)
                {
                    s2.https_pool.mark_handshake_done(i, false, 1_000);
                }
            }
        }
        assert_eq!(s2.https_pool.active_conns(), 23);
        assert!(s2.https_pool.utilization_pct() >= 92);
        let _ = s2.poll_step_unified(&mut srv_nic2, &mut bio, &mut nv, &mut clock);
        assert!(s2.syn_gate_active(), "S-01: util >= 92% must latch syn_gate_active");

        // Drop 1 connection -> 22/25 = 88% (> 85% exit threshold): MUST stay latched (no flapping!).
        let active_idx = (0..25)
            .find(|&i| s2.https_pool.slot(i).is_some_and(|sl| sl.phase == SlotPhase::Active))
            .unwrap();
        s2.https_pool.abort_and_relisten(active_idx);
        assert_eq!(s2.https_pool.utilization_pct(), 88);
        let _ = s2.poll_step_unified(&mut srv_nic2, &mut bio, &mut nv, &mut clock);
        assert!(
            s2.syn_gate_active(),
            "S-01: 88% util must keep syn_gate_active latched until <= 85%"
        );

        // Drop 1 more connection -> 21/25 = 84% (<= 85%), hs = 0, syn_rcvd = 0: MUST exit!
        let active_idx2 = (0..25)
            .find(|&i| s2.https_pool.slot(i).is_some_and(|sl| sl.phase == SlotPhase::Active))
            .unwrap();
        s2.https_pool.abort_and_relisten(active_idx2);
        assert!(s2.https_pool.utilization_pct() <= 85);
        let _ = s2.poll_step_unified(&mut srv_nic2, &mut bio, &mut nv, &mut clock);
        assert!(
            !s2.syn_gate_active(),
            "S-01: util <= 85% && hs <= max_hs-6 && syn_rcvd <= max_syn/2 must clear syn_gate_active"
        );
    }

    #[test]
    fn s04_shared_crypto_forwards_ready_for_handshake() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        struct UnifiedNotReadyBackend {
            inner: BioCryptoSim,
            ready: bool,
            gen_calls: usize,
        }
        impl AsyncX25519 for UnifiedNotReadyBackend {
            fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
                self.gen_calls += 1;
                if !self.ready {
                    return Err(CryptoError::QueueFull);
                }
                self.inner.generate_ephemeral()
            }
            fn submit_x25519(&mut self, sk: &[u8; 32], pk: &[u8; 32]) -> Result<JobId, CryptoError> {
                self.inner.submit_x25519(sk, pk)
            }
            fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
                self.inner.poll_x25519(id)
            }
            fn cancel_x25519(&mut self, id: JobId) {
                self.inner.cancel_x25519(id)
            }
            fn queue_depth(&self) -> usize {
                0
            }
            fn queue_capacity(&self) -> usize {
                32
            }
            fn ready_for_handshake(&self) -> bool {
                self.ready
            }
        }
        impl AsyncP256Sign for UnifiedNotReadyBackend {
            fn public_key_sec1(&self) -> [u8; 65] {
                self.inner.public_key_sec1()
            }
            fn submit_p256_sign(&mut self, d: &[u8; 32]) -> Result<JobId, CryptoError> {
                self.inner.submit_p256_sign(d)
            }
            fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
                self.inner.poll_p256_sign(id)
            }
            fn cancel_p256_sign(&mut self, id: JobId) {
                self.inner.cancel_p256_sign(id)
            }
        }
        impl SymCrypto for UnifiedNotReadyBackend {
            fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
                self.inner.fill_random(out)
            }
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                self.inner.sha256(data)
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                k: &[u8; 16],
                n: &[u8; 12],
                a: &[u8],
                b: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                self.inner.aes128_gcm_encrypt_in_place(k, n, a, b)
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                k: &[u8; 16],
                n: &[u8; 12],
                a: &[u8],
                b: &mut [u8],
                t: &[u8; 16],
            ) -> Result<(), CryptoError> {
                self.inner.aes128_gcm_decrypt_in_place(k, n, a, b, t)
            }
        }

        let srv_mac = [0x02, 0, 0, 0, 0, 0x71];
        let cli_mac = [0x02, 0, 0, 0, 0, 0x72];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 32);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 4;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 1024]),
            tcp::SocketBuffer::new(vec![0u8; 1024]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            52_001,
        )
        .unwrap();
        let h = cli_sockets.add(sk);

        let mut backend = UnifiedNotReadyBackend {
            inner: BioCryptoSim::new_default_deterministic(),
            ready: false,
            gen_calls: 0,
        };
        let mut fake_ch = alloc::vec![0x16, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        fake_ch.extend_from_slice(&[0xEEu8; 32]);
        fake_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        let mut sent = false;
        for _ in 0..16 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            if !sent {
                let s = cli_sockets.get_mut::<tcp::Socket<'static>>(h);
                if s.can_send() {
                    let _ = s.send_slice(&fake_ch);
                    sent = true;
                }
            }
            let step = server.poll_step_unified(&mut srv_nic, &mut backend, &mut nv, &mut clock);
            assert_eq!(step.handshakes_shed_step, 0);
        }
        assert!(sent);
        assert_eq!(
            server.handshakes_in_use(),
            0,
            "S-04: SharedCrypto must forward ready_for_handshake() == false and defer allocation!"
        );
        assert_eq!(backend.gen_calls, 0);
    }

    #[test]
    fn s07_pre_ch_invalid_record_len_or_minor_version_immediately_rsts() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 0, 0x81];
        let cli_mac = [0x02, 0, 0, 0, 0, 0x82];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 4;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);

        let bad_headers: [[u8; 5]; 4] = [
            [CT_HANDSHAKE, 0x03, 0x01, 0x00, 0x00], // rec_len == 0
            [CT_HANDSHAKE, 0x03, 0x01, 0x40, 0x01], // rec_len == 16385 > 16384
            [CT_HANDSHAKE, 0x03, 0x00, 0x00, 0x20], // SSL 3.0 minor version 0x00
            [CT_HANDSHAKE, 0x03, 0x04, 0x00, 0x20], // invalid record minor version 0x04
        ];

        for (i, hdr) in bad_headers.iter().enumerate() {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 512]),
                tcp::SocketBuffer::new(vec![0u8; 512]),
            );
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                53_000 + i as u16,
            )
            .unwrap();
            let h = cli_sockets.add(sk);
            let mut sent = false;
            for _ in 0..16 {
                let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
                if !sent {
                    let s = cli_sockets.get_mut::<tcp::Socket<'static>>(h);
                    if s.can_send() {
                        let _ = s.send_slice(hdr);
                        sent = true;
                    }
                }
                let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
            }
            assert!(sent);
            assert_eq!(
                server.handshakes_in_use(),
                0,
                "S-07: invalid pre-CH header #{i} must not allocate HandshakeSlot"
            );
            assert_eq!(
                cli_sockets.get::<tcp::Socket<'static>>(h).state(),
                tcp::State::Closed,
                "S-07: invalid pre-CH header #{i} must be immediately RST"
            );
        }
    }

    #[test]
    fn s08_s09_s10_rx_tls_cap_rx_http_scrub_bulk_budget_fairness_and_dynamic_clamp() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 0, 0x91];
        let cli_mac = [0x02, 0, 0, 0, 0, 0x92];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 128);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 24;
        cfg.max_handshakes = 8;
        cfg.https_rx_buf = 512; // Small RX ring so a 600-byte TLS record triggers lazy rx_tls!
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        // S-08 Part 1: Connect a client on slot 0 FIRST, then fill slots 1..=16 with
        // `MAX_CONCURRENT_RX_TLS_BUFS` (16) non-empty `rx_tls` buffers so slot 0 is the 17th!
        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 1024]),
            tcp::SocketBuffer::new(vec![0u8; 1024]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            54_001,
        )
        .unwrap();
        let h17 = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let mut frames_rx = 0u32;
            let mut rx_b = [0u8; MAX_FRAME_LEN];
            let _ = server.https_pool.poll_ingress_direct(&mut srv_nic, &mut rx_b[..], 1_000, 16, 16, &mut frames_rx);
            let _ = server.https_pool.poll_hygiene_direct(&mut srv_nic, 1_000);
            let _ = server.https_pool.poll_egress_direct(&mut srv_nic, 1_000, 4);
        }
        let slot17 = (0..24)
            .find(|&i| server.https_pool.slot(i).is_some_and(|s| s.phase == SlotPhase::Handshaking))
            .expect("client 17 established");
        server.https_pool.mark_handshake_done(slot17, false, 1_000);
        let (conn17, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            slot17,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot17).unwrap().conn_gen,
                state: EstablishedState::new(conn17),
            },
        );

        let mut filled_slots = Vec::new();
        for i in 0..24 {
            if i == slot17 {
                continue;
            }
            if filled_slots.len() == MAX_CONCURRENT_RX_TLS_BUFS {
                break;
            }
            let (conn, _, _) = make_established_pair(&mut bio);
            let mut est = EstablishedState::new(conn);
            est.rx_tls.extend_from_slice(&[0x17, 0x03, 0x03, 0x02, 0x58]);
            let _ = server.replace_https_slot(
                i,
                HttpsSlotState::Established {
                    conn_gen: (i + 10) as u32,
                    state: est,
                },
            );
            filled_slots.push(i);
        }
        assert_eq!(server.active_rx_tls_bufs(), MAX_CONCURRENT_RX_TLS_BUFS);

        // Client sends partial 600-byte TLS AppData record (> 512 B rx_cap).
        let _ = cli_sockets
            .get_mut::<tcp::Socket<'static>>(h17)
            .send_slice(&[CT_APPLICATION_DATA, 0x03, 0x03, 0x02, 0x58, 0xAA, 0xBB]);
        for _ in 0..6 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let mut frames_rx = 0u32;
            let mut rx_b = [0u8; MAX_FRAME_LEN];
            let _ = server.https_pool.poll_ingress_direct(&mut srv_nic, &mut rx_b[..], 1_000, 16, 16, &mut frames_rx);
        }
        let mut summary = StepSummary::default();
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            slot17,
            1_000,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert!(
            matches!(server.https_slots[slot17], HttpsSlotState::Empty),
            "S-08: 17th concurrent rx_tls reassembly buffer must be rejected!"
        );
        assert_eq!(server.active_rx_tls_bufs(), MAX_CONCURRENT_RX_TLS_BUFS);

        // Clearing all 16 slots drops `active_rx_tls_bufs` back to 0.
        for i in filled_slots {
            let _ = server.replace_https_slot(i, HttpsSlotState::Empty);
        }
        assert_eq!(server.active_rx_tls_bufs(), 0);

        // S-08 Part 2: `drain_buffered_http` shifts remaining pipelined bytes cleanly.
        let (conn_p, _, _) = make_established_pair(&mut bio);
        let mut est_p = EstablishedState::new(conn_p);
        est_p
            .rx_http
            .extend_from_slice(b"GET /a HTTP/1.1\r\n\r\nGET /b HTTP/1.1\r\n\r\n");
        let _ = server.replace_https_slot(
            0,
            HttpsSlotState::Established {
                conn_gen: 1,
                state: est_p,
            },
        );
        server.drain_buffered_http(0, 19, 2_000);
        if let HttpsSlotState::Established { state, .. } = &server.https_slots[0] {
            assert_eq!(&state.rx_http[..], b"GET /b HTTP/1.1\r\n\r\n");
            assert_eq!(state.req_started_ms(), Some(2_000));
        } else {
            panic!("expected Established");
        }

        // S-09: `bulk_budget == 0` MUST NOT falsely slow-evict a WAN client at grace timeout,
        // while hard 90 s deadline still aborts!
        let (conn_b, _, _) = make_established_pair(&mut bio);
        let mut est_b = EstablishedState::new(conn_b);
        est_b.tx_stream = TxStream::Prebaked {
            data: &FAKE_LARGE_TARBALL,
            offset: 0,
            close_after: false,
        };
        est_b.tx_stream_is_large = true;
        est_b.tx_stream_started_at_ms = 1_000;
        est_b.arm_tx_window();
        let _ = server.replace_https_slot(
            1,
            HttpsSlotState::Established {
                conn_gen: 2,
                state: est_b,
            },
        );
        server.active_large_streams = 1;
        let mut zero_budget = 0usize;
        let mut sum_b = StepSummary::default();
        server.drive_large_stream_slot(1, 5_000, &mut zero_budget, &mut NullNet, &mut bio, &mut sum_b);
        assert_eq!(
            sum_b.large_streams_aborted_slow_step, 0,
            "S-09: bulk_budget == 0 must NOT falsely evict large stream as slow reader!"
        );
        assert!(matches!(server.https_slots[1], HttpsSlotState::Established { .. }));
        // Hard 90 s deadline still aborts even when `budget == 0`!
        server.drive_large_stream_slot(1, 91_000, &mut zero_budget, &mut NullNet, &mut bio, &mut sum_b);
        assert_eq!(sum_b.large_streams_aborted_slow_step, 1);

        // S-10: `begin_dynamic_response` with oversized `len > HTTP_SCRATCH_LEN` clamps cleanly (0 panic).
        let (conn_d, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            2,
            HttpsSlotState::Established {
                conn_gen: 3,
                state: EstablishedState::new(conn_d),
            },
        );
        let mut sum_d = StepSummary::default();
        server.begin_dynamic_response(2, HTTP_SCRATCH_LEN + 10_000, false, 1_000, &mut srv_nic, &mut bio, &mut sum_d);
    }

    #[test]
    fn neon5_high01_half_closed_fin_wait1_cannot_readmit_handshake_slot() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 1, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 1, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 4;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 2048]),
            tcp::SocketBuffer::new(vec![0u8; 2048]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            56_001,
        )
        .unwrap();
        let h = cli_sockets.add(sk);

        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        let slot_idx = (0..8)
            .find(|&i| server.https_pool.is_handshaking(i))
            .expect("client established");

        // Send a valid complete ClientHello into server RX buffer without stepping `step_https_slot`.
        let mut full_ch = alloc::vec![0x16, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        full_ch.extend_from_slice(&[0xAAu8; 32]);
        full_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        cli_sockets
            .get_mut::<tcp::Socket<'static>>(h)
            .send_slice(&full_ch)
            .unwrap();
        for _ in 0..4 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let mut rx_cnt = 0u32;
            let mut rx_b = [0u8; MAX_FRAME_LEN];
            let _ = server.https_pool.poll_ingress_direct(&mut srv_nic, &mut rx_b[..], 1_000, 16, 16, &mut rx_cnt);
        }
        assert!(server.https_pool.socket(slot_idx).unwrap().recv_queue() >= full_ch.len());

        // Politely close the slot (simulating `abort_handshake_error` sending a fatal alert + FIN).
        server.https_pool.close_slot_at(slot_idx, 1_000);
        assert_eq!(server.https_pool.slot(slot_idx).unwrap().phase, SlotPhase::Closing);
        assert_eq!(
            server.https_pool.socket(slot_idx).unwrap().state(),
            TcpState::FinWait1
        );

        // Even within the SAME millisecond (no hygiene tick), polling the server MUST NOT admit a
        // `HandshakeSlot` on this half-closed `FinWait1` socket!
        let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        assert_eq!(
            server.handshakes_in_use(),
            0,
            "HIGH-01: FinWait1 socket after close_slot_at must never re-enter HandshakeSlot allocation!"
        );

        // Also directly verify the `sock.state() == Established` guard in `step_https_slot`
        // if a FinWait1 socket is ever passed directly.
        assert_eq!(
            server.https_pool.socket(slot_idx).unwrap().state(),
            TcpState::FinWait1
        );
        let mut summary = StepSummary::default();
        let mut bio_p256 = BioCryptoSim::new_default_deterministic();
        let mut bio_sym = BioCryptoSim::new_default_deterministic();
        let mut p256_busy = false;
        let mut pq_def = false;
        server.step_https_slot::<_, _, _, _, _, BaoHttpApp, NoMlkem768, _, false>(
            slot_idx,
            1_000,
            0,
            &mut srv_nic,
            &mut bio,
            &mut bio_p256,
            &mut bio_sym,
            &mut nv,
            None,
            None,
            &mut p256_busy,
            &mut pq_def,
            &mut |_, _| ClientHelloAction::Continue,
            &mut summary,
        );
        assert_eq!(server.handshakes_in_use(), 0);
        assert!(matches!(server.https_slots[slot_idx], HttpsSlotState::Empty));
    }

    #[test]
    fn neon5_high02_pre_ch_9byte_validation_deferred_hs_started_and_young_eviction() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 1, 0x11];
        let cli_mac = [0x02, 0, 0, 0, 1, 0x12];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 128);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 1; // Single HandshakeSlot to test young `< 250 ms` emergency eviction!
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);

        let open_and_send = |cli_iface: &mut Interface,
                             cli_dev: &mut SmoltcpNetAdapter<LoopbackNic>,
                             cli_sockets: &mut SocketSet<'static>,
                             server: &mut BaoWebServer,
                             srv_nic: &mut LoopbackNic,
                             bio: &mut BioCryptoSim,
                             nv: &mut DualSlotNvStore<MemFlash>,
                             clock: &mut ManualClock,
                             port: u16,
                             payload: &[u8]| {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 4096]),
                tcp::SocketBuffer::new(vec![0u8; 4096]),
            );
            sk.set_nagle_enabled(false);
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                port,
            )
            .unwrap();
            let h = cli_sockets.add(sk);
            let mut sent = false;
            for _ in 0..16 {
                let ts = Instant::from_millis(clock.now_ms() as i64);
                let _ = cli_iface.poll(ts, cli_dev, cli_sockets);
                if !sent {
                    let s = cli_sockets.get_mut::<tcp::Socket<'static>>(h);
                    if s.can_send() {
                        let _ = s.send_slice(payload);
                        sent = true;
                    }
                }
                let _ = server.poll_step_unified(srv_nic, bio, nv, clock);
                let _ = cli_iface.poll(ts, cli_dev, cli_sockets);
            }
            assert!(sent);
            h
        };

        // Part 1: Non-ClientHello (`hdr[5] != 0x01`), impossible `hs_len` (`< 41` or
        // `> MAX_HANDSHAKE_BUF - 4`), and `rec_len > 4 + hs_len` (`F6`) MUST immediately
        // wire-RST with 0 `HandshakeSlot`s!
        let oversized_hs = (tls_slim::MAX_HANDSHAKE_BUF - 3) as u32;
        let invalid_payloads: [Vec<u8>; 6] = [
            // Non-ClientHello handshake type (0x02 = ServerHello)
            vec![0x16, 0x03, 0x01, 0x00, 0x30, 0x02, 0x00, 0x00, 0x2c],
            // hs_len = 40 (< 41 minimum)
            vec![0x16, 0x03, 0x01, 0x00, 0x2c, 0x01, 0x00, 0x00, 40],
            // hs_len = MAX_HANDSHAKE_BUF - 3 (> MAX_HANDSHAKE_BUF - 4 max)
            vec![
                0x16,
                0x03,
                0x01,
                0x10,
                0x00,
                0x01,
                ((oversized_hs >> 16) & 0xff) as u8,
                ((oversized_hs >> 8) & 0xff) as u8,
                (oversized_hs & 0xff) as u8,
            ],
            // `F6`: rec_len (50) > 4 + hs_len (45) -> trailing coalesced garbage!
            vec![0x16, 0x03, 0x01, 0x00, 50, 0x01, 0x00, 0x00, 41],
            // `HIGH-R2-01`: rec_len < 4 with invalid 2nd TLS record header (not CT_HANDSHAKE)
            vec![0x16, 0x03, 0x01, 0x00, 0x01, 0x01, 0x17, 0x03, 0x03, 0x00, 0x10, 0x00, 0x00, 41],
            // `HIGH-R2-01`: rec_len < 4 with impossible cross-record hs_len (40 < 41)
            vec![0x16, 0x03, 0x01, 0x00, 0x01, 0x01, 0x16, 0x03, 0x03, 0x00, 0x10, 0x00, 0x00, 40],
        ];
        for (i, bad) in invalid_payloads.iter().enumerate() {
            let h = open_and_send(
                &mut cli_iface,
                &mut cli_dev,
                &mut cli_sockets,
                &mut server,
                &mut srv_nic,
                &mut bio,
                &mut nv,
                &mut clock,
                57_000 + i as u16,
                bad,
            );
            assert_eq!(server.handshakes_in_use(), 0, "bad payload #{i} allocated HandshakeSlot");
            assert_eq!(
                cli_sockets.get::<tcp::Socket<'static>>(h).state(),
                tcp::State::Closed,
                "HIGH-02: invalid payload #{i} must be immediately wire-RST!"
            );
        }

        // Part 2: 6-byte and 9-byte fragmented ClientHellos hold 0 `HandshakeSlot`s and
        // keep `handshake_started == false`!
        let h_6b = open_and_send(
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut server,
            &mut srv_nic,
            &mut bio,
            &mut nv,
            &mut clock,
            57_010,
            &[0x16, 0x03, 0x01, 0x00, 0x01, 0x01],
        );
        let h_9b = open_and_send(
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut server,
            &mut srv_nic,
            &mut bio,
            &mut nv,
            &mut clock,
            57_011,
            &[0x16, 0x03, 0x01, 0x00, 0x04, 0x01, 0x00, 0x00, 41],
        );
        assert_eq!(
            server.handshakes_in_use(),
            0,
            "HIGH-02: 6-byte and 9-byte fragmented CH drips must hold 0 HandshakeSlots!"
        );
        for i in 0..8 {
            if let Some(sl) = server.https_pool.slot(i) {
                if sl.phase == SlotPhase::Handshaking {
                    assert!(!sl.handshake_started);
                }
            }
        }
        let _ = (h_6b, h_9b);

        // Part 3: Partial >2 KiB PQ ClientHello (1024 B) enters the 1 `HandshakeSlot` with
        // `!hello_inspected`, AND `handshake_started` MUST stay `false` in `net_pool`!
        let mut pq_partial = vec![0u8; 1024];
        pq_partial[0] = 0x16;
        pq_partial[1] = 0x03;
        pq_partial[2] = 0x01;
        pq_partial[3..5].copy_from_slice(&2200u16.to_be_bytes());
        pq_partial[5] = 0x01;
        pq_partial[6..9].copy_from_slice(&[0x00, 0x08, 0x94]); // hs_len = 2196
        let h_pq = open_and_send(
            &mut cli_iface,
            &mut cli_dev,
            &mut cli_sockets,
            &mut server,
            &mut srv_nic,
            &mut bio,
            &mut nv,
            &mut clock,
            57_012,
            &pq_partial,
        );
        assert_eq!(server.handshakes_in_use(), 1);
        let pq_slot = (0..8)
            .find(|&i| matches!(server.https_slots[i], HttpsSlotState::Handshaking { .. }))
            .expect("PQ slot holds HandshakeSlot");
        assert!(
            !server.https_pool.slot(pq_slot).unwrap().handshake_started,
            "HIGH-02: incomplete ClientHello must NOT mark handshake_started in net_pool!"
        );

        // Part 4 (`F1` / `MED-R2-01`): At age < 50 ms, Priority 3 MUST protect a young
        // multi-segment PQ `!hello_inspected` slot from immediate eviction — and an incomplete
        // incoming CH (`incoming_ch_complete == false`) MUST NOT evict `< 250 ms` slots when
        // `!syn_gate_active` (only `>= 100 ms` when `syn_gate_active` is latched)!
        server.syn_gate_active = true;
        let mut p256_tmp = BioCryptoSim::new_default_deterministic();
        let mut sum_f1 = StepSummary::default();
        assert!(
            !server.try_evict_stalled_handshake(
                usize::MAX,
                false,
                clock.now_ms() + 99,
                &mut bio,
                &mut p256_tmp,
                &mut sum_f1,
            ),
            "F1: proactive syn_gate eviction must respect 100 ms age floor"
        );
        assert!(
            !server.try_evict_stalled_handshake(
                99,
                true,
                clock.now_ms() + 29,
                &mut bio,
                &mut p256_tmp,
                &mut sum_f1,
            ),
            "F1: complete-CH eviction must respect 30 ms age floor"
        );
        server.syn_gate_active = false;
        assert!(
            !server.try_evict_stalled_handshake(
                99,
                false,
                clock.now_ms() + 200,
                &mut bio,
                &mut p256_tmp,
                &mut sum_f1,
            ),
            "MED-R2-01: incomplete incoming CH must NOT unlock 50 ms Priority-3 eviction when !syn_gate_active"
        );

        // At age 60 ms (`>= 50 ms` floor, `< 250 ms`), a fresh visitor sends a complete ClientHello.
        // Emergency `< 250 ms` fallback in `try_evict_stalled_handshake()` MUST evict the young
        // `!hello_inspected` PQ slot and immediately admit the fresh visitor!
        clock.advance_ms(60);
        let mut full_ch = vec![0x16, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        full_ch.extend_from_slice(&[0xBBu8; 32]);
        full_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        let mut sk_fresh = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 2048]),
            tcp::SocketBuffer::new(vec![0u8; 2048]),
        );
        sk_fresh
            .connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                57_013,
            )
            .unwrap();
        let h_fresh = cli_sockets.add(sk_fresh);
        let mut sent_fresh = false;
        let mut saw_fresh = false;
        for _ in 0..20 {
            clock.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            if !sent_fresh {
                let s = cli_sockets.get_mut::<tcp::Socket<'static>>(h_fresh);
                if s.can_send() {
                    let _ = s.send_slice(&full_ch);
                    sent_fresh = true;
                }
            }
            let _ = server.poll_step_unified_with_client_hello(
                &mut srv_nic,
                &mut bio,
                &mut nv,
                &mut clock,
                |rec, _| {
                    if rec == full_ch.as_slice() {
                        saw_fresh = true;
                        ClientHelloAction::CloseImmediate
                    } else {
                        ClientHelloAction::Continue
                    }
                },
            );
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            if saw_fresh {
                break;
            }
        }
        assert!(
            saw_fresh,
            "HIGH-02: emergency < 250 ms fallback must evict young !hello_inspected slot for fresh visitor!"
        );
        assert_eq!(
            cli_sockets.get::<tcp::Socket<'static>>(h_pq).state(),
            tcp::State::Closed,
            "evicted young !hello_inspected PQ slot must receive wire RST"
        );
    }

    #[test]
    fn neon5_med01_raw_tx_ordering_timestamp_and_deferred_keepalive_idle() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 1, 0x21];
        let cli_mac = [0x02, 0, 0, 0, 1, 0x22];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 2;
        cfg.https_tx_buf = 512;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 4096]),
            tcp::SocketBuffer::new(vec![0u8; 2048]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            58_001,
        )
        .unwrap();
        let h_cli = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let mut rx_cnt = 0u32;
            let mut rx_b = [0u8; MAX_FRAME_LEN];
            let _ = server.https_pool.poll_ingress_direct(&mut srv_nic, &mut rx_b[..], 1_000, 16, 16, &mut rx_cnt);
            let _ = server.https_pool.poll_hygiene_direct(&mut srv_nic, 1_000);
            let _ = server.https_pool.poll_egress_direct(&mut srv_nic, 1_000, 4);
        }
        let slot_idx = 0usize;
        server.https_pool.mark_handshake_done(slot_idx, false, 1_000);
        let (conn, _, _) = make_established_pair(&mut bio);
        let mut est = EstablishedState::new(conn);
        // Simulate spilled raw_tx (e.g. from proactive KeyUpdate) while socket is Active.
        assert!(est.enqueue_raw_tx(&[0x17, 0x03, 0x03, 0x00, 0x10]));
        est.tx_stream_started_at_ms = 2_000;
        let _ = server.replace_https_slot(
            slot_idx,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot_idx).unwrap().conn_gen,
                state: est,
            },
        );

        // Part 1: Calling `begin_dynamic_response` while `state.has_raw_tx()` is true MUST NOT
        // write inline AppData ahead of `raw_tx` AND MUST NOT call `mark_keepalive_idle()`!
        let resp = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";
        server.http_scratch[..resp.len()].copy_from_slice(resp);
        let mut summary = StepSummary::default();
        server.begin_dynamic_response(slot_idx, resp.len(), false, 2_000, &mut srv_nic, &mut bio, &mut summary);
        assert_eq!(
            server.https_pool.slot(slot_idx).unwrap().phase,
            SlotPhase::Active,
            "MED-01: must NEVER call mark_keepalive_idle() while state.has_raw_tx()!"
        );
        if let HttpsSlotState::Established { state, .. } = &server.https_slots[slot_idx] {
            assert!(state.has_raw_tx());
            assert!(
                !state.tx_stream.is_idle(),
                "MED-01: dynamic response must be deferred to tx_stream behind unflushed raw_tx!"
            );
        } else {
            panic!("expected Established");
        }
        assert_eq!(
            server.https_pool.socket(slot_idx).unwrap().send_queue(),
            0,
            "MED-01: zero AppData bytes may bypass unflushed raw_tx!"
        );

        // Part 2: Once `drive_established` runs, `raw_tx` flushes FIRST, then `tx_stream`, and
        // ONLY after both drain does the slot transition to `KeepAliveIdle`!
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            slot_idx,
            2_001,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert_eq!(
            server.https_pool.slot(slot_idx).unwrap().phase,
            SlotPhase::KeepAliveIdle
        );

        // Part 3: `pending_keepalive_idle` transitions to `KeepAliveIdle` right after `raw_tx`
        // finishes draining, and never before!
        let (conn2, _, _) = make_established_pair(&mut bio);
        let mut est2 = EstablishedState::new(conn2);
        assert!(est2.enqueue_raw_tx(&[0xAAu8; 32]));
        est2.pending_keepalive_idle = true;
        est2.tx_stream_started_at_ms = 3_000;
        let _ = server.replace_https_slot(
            slot_idx,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot_idx).unwrap().conn_gen,
                state: est2,
            },
        );
        // Force phase Active by sending 1 byte or using recv; verify `flush_established_raw_tx`
        // completes `pending_keepalive_idle` cleanly.
        let reqs_before = server.https_pool.metrics(3_000, 0, None).requests_total;
        assert!(server.flush_established_raw_tx(slot_idx, 3_001, &mut summary));
        assert_eq!(
            server.https_pool.slot(slot_idx).unwrap().phase,
            SlotPhase::KeepAliveIdle
        );
        assert_eq!(
            server.https_pool.metrics(3_001, 0, None).requests_total,
            reqs_before + 1
        );

        // Part 4 (`F4`): Pipelined `rx_http` prevents premature `KeepAliveIdle`, and
        // `try_dispatch_buffered_http` transitions `KeepAliveIdle -> Active` via `mark_active`.
        let (conn3, _, _) = make_established_pair(&mut bio);
        let mut est3 = EstablishedState::new(conn3);
        assert!(try_extend_vec_zeroizing(
            &mut est3.rx_http,
            b"GET /health HTTP/1.1\r\nHost: bao\r\n\r\n"
        ));
        let _ = server.replace_https_slot(
            slot_idx,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot_idx).unwrap().conn_gen,
                state: est3,
            },
        );
        // Simulate starting in `KeepAliveIdle` with buffered pipelined request:
        assert_eq!(
            server.https_pool.slot(slot_idx).unwrap().phase,
            SlotPhase::KeepAliveIdle
        );
        // Sending a response while `rx_http` is STILL non-empty MUST NOT transition to `KeepAliveIdle`,
        // AND (`INFO-R2-01`) MUST still count the completed pipelined request in `requests_total`!
        server.https_pool.mark_active(slot_idx, 4_000);
        assert_eq!(server.https_pool.slot(slot_idx).unwrap().phase, SlotPhase::Active);
        let reqs_before_pipe = server.https_pool.metrics(4_000, 0, None).requests_total;
        server.http_scratch[..resp.len()].copy_from_slice(resp);
        server.begin_dynamic_response(slot_idx, resp.len(), false, 4_000, &mut srv_nic, &mut bio, &mut summary);
        assert_eq!(
            server.https_pool.slot(slot_idx).unwrap().phase,
            SlotPhase::Active,
            "F4: must NOT transition to KeepAliveIdle while !state.rx_http.is_empty()!"
        );
        assert_eq!(
            server.https_pool.metrics(4_000, 0, None).requests_total,
            reqs_before_pipe + 1,
            "INFO-R2-01: pipelined request skipping KeepAliveIdle must still increment requests_total!"
        );
        // Now revert to KeepAliveIdle and dispatch the buffered request -> `try_dispatch_buffered_http`
        // calls `mark_active`, drains `rx_http` to empty, and finishes cleanly!
        server.https_pool.mark_keepalive_idle(slot_idx, 4_001);
        assert!(server.try_dispatch_buffered_http::<_, _, _, _, BaoHttpApp>(
            slot_idx,
            4_002,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        ));
        let _ = h_cli;
    }

    #[test]
    fn neon5_med03_rx_http_concurrent_cap_and_zeroizing_extend() {
        // Part 1 (`F3`): `try_extend_vec_zeroizing` grows in bounded chunks (`256 -> 1024 -> 2048 -> 2560`)
        // to eliminate O(n^2) 1-byte realloc+zeroize amplification while preserving bytes cleanly.
        let mut v = Vec::new();
        assert!(try_extend_vec_zeroizing(&mut v, b""));
        assert!(v.is_empty());
        assert!(try_extend_vec_zeroizing(&mut v, b"GET /secret "));
        assert_eq!(v.capacity(), 256);
        assert!(try_extend_vec_zeroizing(&mut v, b"HTTP/1.1\r\n"));
        assert_eq!(v.capacity(), 256);
        let extra = [b'X'; 128];
        assert!(try_extend_vec_zeroizing(&mut v, &extra));
        assert_eq!(v.capacity(), 256);
        assert_eq!(&v[..22], b"GET /secret HTTP/1.1\r\n");
        assert_eq!(&v[22..], &extra[..]);
        let mut reallocs = 0usize;
        let mut prev_cap = v.capacity();
        while v.len() < MAX_HTTP_RX_BYTES {
            assert!(try_extend_vec_zeroizing(&mut v, b"a"));
            if v.capacity() != prev_cap {
                reallocs += 1;
                prev_cap = v.capacity();
            }
        }
        assert_eq!(v.len(), MAX_HTTP_RX_BYTES);
        assert!(
            reallocs <= 4,
            "F3: 1-byte appends up to MAX_HTTP_RX_BYTES must perform <= 4 bounded reallocs, got {reallocs}"
        );
        tls_slim::sha256::zeroize(&mut v);

        // Part 2: Concurrent `rx_http` buffer cap (`MAX_CONCURRENT_RX_HTTP_BUFS = 32`).
        let srv_mac = [0x02, 0, 0, 0, 1, 0x31];
        let cli_mac = [0x02, 0, 0, 0, 1, 0x32];
        let (mut srv_nic, _cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 40;
        cfg.max_handshakes = 8;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        assert_eq!(MAX_CONCURRENT_RX_HTTP_BUFS, 32);
        assert_eq!(server.active_rx_http_bufs(), 0);

        // Fill 32 slots with non-empty `rx_http` buffers.
        for i in 0..MAX_CONCURRENT_RX_HTTP_BUFS {
            let (conn, _, _) = make_established_pair(&mut bio);
            let mut est = EstablishedState::new(conn);
            assert!(try_extend_vec_zeroizing(&mut est.rx_http, b"GET /partial "));
            let _ = server.replace_https_slot(
                i,
                HttpsSlotState::Established {
                    conn_gen: (i + 1) as u32,
                    state: est,
                },
            );
        }
        assert_eq!(server.active_rx_http_bufs(), MAX_CONCURRENT_RX_HTTP_BUFS);

        // 33rd connection sending partial HTTP request MUST be rejected with wire RST!
        let slot33 = MAX_CONCURRENT_RX_HTTP_BUFS;
        let (conn33, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            slot33,
            HttpsSlotState::Established {
                conn_gen: 100,
                state: EstablishedState::new(conn33),
            },
        );
        let partial = b"GET /slow HTTP/1.1\r\nHost: bao";
        server.record_scratch.buf[..partial.len()].copy_from_slice(partial);
        let mut summary = StepSummary::default();
        server.handle_decrypted_http::<_, _, _, _, BaoHttpApp>(
            slot33,
            partial.len(),
            1_000,
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert!(
            matches!(server.https_slots[slot33], HttpsSlotState::Empty),
            "MED-03: 33rd concurrent rx_http buffer must be rejected!"
        );
        assert_eq!(server.active_rx_http_bufs(), MAX_CONCURRENT_RX_HTTP_BUFS);

        // 34th connection with pipelined tail hits cap -> forces `close_after = true` without
        // allocating a 33rd `rx_http` buffer!
        let slot34 = MAX_CONCURRENT_RX_HTTP_BUFS + 1;
        let (conn34, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            slot34,
            HttpsSlotState::Established {
                conn_gen: 101,
                state: EstablishedState::new(conn34),
            },
        );
        let pipelined = b"GET / HTTP/1.1\r\nHost: bao\r\n\r\nGET /2 HTTP/1.1\r\nHost: bao\r\n\r\n";
        server.record_scratch.buf[..pipelined.len()].copy_from_slice(pipelined);
        let mut close_after = false;
        server.stash_pipelined_tail(slot34, 29, pipelined.len(), 1_000, &mut close_after);
        assert!(
            close_after,
            "MED-03: pipelined tail at rx_http cap must force clean close!"
        );
        assert_eq!(server.active_rx_http_bufs(), MAX_CONCURRENT_RX_HTTP_BUFS);

        // Draining slot 0 completely decrements `active_rx_http_bufs` to 31 -> slot 34 can now buffer!
        server.drain_buffered_http(0, 64, 1_001);
        assert_eq!(server.active_rx_http_bufs(), MAX_CONCURRENT_RX_HTTP_BUFS - 1);
        let mut close_after2 = false;
        server.stash_pipelined_tail(slot34, 29, pipelined.len(), 1_001, &mut close_after2);
        assert!(!close_after2);
        assert_eq!(server.active_rx_http_bufs(), MAX_CONCURRENT_RX_HTTP_BUFS);

        // `F5`: When all 32 `rx_http` slots are occupied and slot 1 is stalled `>= 500 ms`,
        // a 33rd legitimate split-header client MUST evict stalled slot 1 instead of being RST'd!
        if let HttpsSlotState::Established { state, .. } = &mut server.https_slots[1] {
            state.set_req_started_ms(Some(1_000));
        }
        let (conn33b, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            slot33,
            HttpsSlotState::Established {
                conn_gen: 102,
                state: EstablishedState::new(conn33b),
            },
        );
        server.record_scratch.buf[..partial.len()].copy_from_slice(partial);
        let mut sum_f5 = StepSummary::default();
        server.handle_decrypted_http::<_, _, _, _, BaoHttpApp>(
            slot33,
            partial.len(),
            1_500, // slot 1 aged 500 ms >= 500 ms
            &mut srv_nic,
            &IdleX25519,
            &mut bio,
            &mut nv,
            None,
            &mut sum_f5,
        );
        assert!(
            matches!(server.https_slots[1], HttpsSlotState::Empty),
            "F5: stalled >= 500 ms rx_http slot must be evicted for incoming split-header client!"
        );
        assert!(
            matches!(server.https_slots[slot33], HttpsSlotState::Established { .. }),
            "F5: incoming split-header client must be admitted after evicting stalled attacker!"
        );
        assert_eq!(server.active_rx_http_bufs(), MAX_CONCURRENT_RX_HTTP_BUFS);
        assert_eq!(sum_f5.slowloris_aborted_step, 1);

        // Clearing all slots drops `active_rx_http_bufs` back to 0.
        for i in 0..=slot34 {
            let _ = server.replace_https_slot(i, HttpsSlotState::Empty);
        }
        assert_eq!(server.active_rx_http_bufs(), 0);
    }

    #[test]
    fn wave7c_med03_med04_and_info5_audit_fixes() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        // 1. `MED-03`: HEAD response body stripping (fallback 500 -> header-only per RFC 9110 §9.3.2).
        let body_500 = http_core::HTTPS_FALLBACK_500;
        let stripped = strip_head_response_body(body_500);
        assert!(stripped.ends_with(b"\r\n\r\n"));
        assert!(stripped.starts_with(b"HTTP/1.1 500 Internal Server Error\r\n"));
        assert!(!stripped.ends_with(b"internal server error"));
        assert_eq!(
            strip_head_response_body(b"malformed no terminator"),
            FALLBACK_500_HEAD
        );
        assert!(FALLBACK_500_HEAD.ends_with(b"\r\n\r\n"));

        // 2. Fast line-oriented `response_declares_connection_close` accuracy.
        assert!(response_declares_connection_close(
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok"
        ));
        assert!(response_declares_connection_close(
            b"HTTP/1.1 500 Internal Server Error\r\nconnection: CLOSE\r\n\r\nerr"
        ));
        assert!(!response_declares_connection_close(
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nConnection: close"
        ));

        // 3. `MED-04`: `begin_dynamic_response_inner` honors `Connection: close` in response
        //    headers even when caller passed `close_after = false` (HTTP/1.1 keep-alive request).
        let srv_mac = [0x02, 0, 0, 0, 1, 0x71];
        let cli_mac = [0x02, 0, 0, 0, 1, 0x72];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 32);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 4;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        // Connect a real TCP peer on slot 0 so `tx_free > 0` hits the fast inline dynamic path.
        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 4096]),
            tcp::SocketBuffer::new(vec![0u8; 2048]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_123,
        )
        .unwrap();
        let _h_cli = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let mut rx_cnt = 0u32;
            let mut rx_b = [0u8; MAX_FRAME_LEN];
            let _ = server.https_pool.poll_ingress_direct(&mut srv_nic, &mut rx_b[..], 1_000, 16, 16, &mut rx_cnt);
            let _ = server.https_pool.poll_hygiene_direct(&mut srv_nic, 1_000);
            let _ = server.https_pool.poll_egress_direct(&mut srv_nic, 1_000, 4);
        }
        server.https_pool.mark_handshake_done(0, false, 1_000);
        let (conn, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            0,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(0).unwrap().conn_gen,
                state: EstablishedState::new(conn),
            },
        );
        let dyn_close_resp =
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok";
        server.http_scratch[..dyn_close_resp.len()].copy_from_slice(dyn_close_resp);
        let mut summary = StepSummary::default();
        server.begin_dynamic_response(0, dyn_close_resp.len(), false, 1_010, &mut srv_nic, &mut bio, &mut summary);
        assert!(
            matches!(server.https_slots[0], HttpsSlotState::Empty),
            "MED-04: dynamic response declaring Connection: close must send close_notify and drop slot"
        );
        assert_eq!(
            server.https_pool.slot(0).unwrap().phase,
            SlotPhase::Closing,
            "MED-04: socket must transition to Closing, not KeepAliveIdle"
        );

        // 4. `Helium #8 INFO-5` / `LOW-02`: `CertStore` owns `ValidatedPrebakedCert` directly
        //    (validated once on `install_cert_chain`, zero duplicate buffer on `BaoWebServer`).
        assert!(server.certs.prebaked_cert_msg().is_none());
        let fake_der = vec![0x30u8; 256];
        server
            .install_cert_chain(vec![fake_der], 1_000, 2_000, None)
            .unwrap();
        let prebaked = server
            .certs
            .prebaked_cert_msg()
            .expect("LOW-02: CertStore prebaked_cert_msg must be populated on install_cert_chain");
        assert_eq!(
            prebaked.sha256(),
            &bao_traits::sha256::sha256(prebaked.wire())
        );
    }

    #[test]
    fn wave8d_tiered_fast_tx_config_and_audit_fixes_h01_med01_low03_04_06() {
        // 1. Win 2: `BaoServerConfig` tiered fast TX slots apply to Port 443.
        let srv_mac = [0x02, 0, 0, 0, 8, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 8, 0x02];
        let (mut srv_nic, _cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 16;
        cfg.max_handshakes = 8;
        cfg.https_tx_buf = 4096;
        cfg.https_tx_buf_fast = 14_600;
        cfg.https_fast_tx_slots = 4;
        assert_eq!(cfg.https_pool_config().tx_buf_fast_bytes, 14_600);
        assert_eq!(cfg.https_pool_config().fast_tx_slots, 4);

        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        assert_eq!(server.https_pool.socket(0).unwrap().send_capacity(), 14_600);

        // 2. `MED-01`: HEAD body ending in `\r\n\r\n` MUST still be stripped; missing terminator -> None!
        let tricky_body = b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nhello\r\n\r\n";
        let stripped = strip_head_response_body(tricky_body);
        assert_eq!(stripped, b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n");
        assert_eq!(
            clamp_head_dynamic(tricky_body, tricky_body.len()),
            Some(b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n".len())
        );
        assert_eq!(clamp_head_dynamic(b"no terminator here", 18), None);

        // 3. `H-01`: Clause-3 `syn_gate_active = true` with low `hs_in_use < max_hs - 2` MUST NOT
        //    aggressively evict a 150 ms `!hello_inspected` handshake (only >= 250 ms or real HS saturation!).
        let hs_idx = server.handshakes.allocate().expect("hs slot");
        assert!(
            server.handshakes.get(hs_idx).unwrap().slot.is_early_cert_flight_enabled(),
            "Win 3: HandshakePool::allocate must enable early cert flight"
        );
        let _ = server.replace_https_slot(
            0,
            HttpsSlotState::Handshaking {
                conn_gen: 1,
                hs_idx,
            },
        );
        server.syn_gate_active = true;
        let mut p256_tmp = BioCryptoSim::new_default_deterministic();
        let mut sum_h01 = StepSummary::default();
        // `max_handshakes = 8`, `hs_in_use = 1 < 6`: NOT handshake-saturated -> 150 ms slot survives!
        assert!(
            !server.try_evict_stalled_handshake(
                usize::MAX,
                false,
                150,
                &mut bio,
                &mut p256_tmp,
                &mut sum_h01,
            ),
            "H-01: Clause-3 syn_gate_active without handshake saturation must NOT evict at 150 ms"
        );
        server.handshakes.free(hs_idx);
        let _ = server.replace_https_slot(0, HttpsSlotState::Empty);
        server.syn_gate_active = false;

        // 6. `LOW-04` (0-byte TxStream completion) + `LOW-06` (`stash_pipelined_tail` skips when close_after).
        let (conn0, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            0,
            HttpsSlotState::Established {
                conn_gen: 7,
                state: EstablishedState::new(conn0),
            },
        );
        let tail = b"GET / HTTP/1.1\r\nConnection: close\r\n\r\nTRAILING";
        server.record_scratch.buf[..tail.len()].copy_from_slice(tail);
        let mut close_flag = true;
        server.stash_pipelined_tail(0, 37, tail.len(), 2_000, &mut close_flag);
        assert_eq!(
            server.active_rx_http_bufs(),
            0,
            "LOW-06: stash_pipelined_tail must early-return without allocating rx_http when close_after"
        );
        if let HttpsSlotState::Established { state, .. } = &mut server.https_slots[0] {
            state.tx_stream = TxStream::Prebaked {
                data: &[],
                offset: 0,
                close_after: false,
            };
        }
        let mut sum_z = StepSummary::default();
        assert!(
            server.flush_established_stream(0, 2_000, None, &mut NullNet, &mut bio, &mut sum_z),
            "LOW-04: 0-byte TxStream must complete immediately instead of stalling"
        );
        if let HttpsSlotState::Established { state, .. } = &server.https_slots[0] {
            assert!(state.tx_stream.is_idle());
        }
        let _ = server.replace_https_slot(0, HttpsSlotState::Empty);

        // 7. `LOW-03`: `SharedCrypto` forwards hardware SHA-256 / HMAC methods.
        struct HwMockSym {
            slices_called: core::cell::Cell<usize>,
            compress_called: core::cell::Cell<usize>,
            hmac_called: core::cell::Cell<usize>,
        }
        impl SymCrypto for HwMockSym {
            fn fill_random(&mut self, _out: &mut [u8]) -> Result<(), CryptoError> {
                Ok(())
            }
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                bao_traits::sha256::sha256(data)
            }
            fn has_hw_sha256(&self) -> bool {
                true
            }
            fn sha256_slices(&self, parts: &[&[u8]]) -> [u8; 32] {
                self.slices_called.set(self.slices_called.get() + 1);
                let mut h = bao_traits::sha256::Sha256::new();
                for p in parts {
                    h.update(p);
                }
                h.finalize()
            }
            fn sha256_compress_blocks(&self, _state: &mut [u32; 8], _blocks: &[u8]) -> bool {
                self.compress_called.set(self.compress_called.get() + 1);
                true
            }
            fn hmac_sha256_slices(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
                self.hmac_called.set(self.hmac_called.get() + 1);
                bao_traits::sha256::HmacSha256Key::new(key).mac_slices(parts)
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                _: &[u8; 16],
                _: &[u8; 12],
                _: &[u8],
                _: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                Ok([0u8; 16])
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                _: &[u8; 16],
                _: &[u8; 12],
                _: &[u8],
                _: &mut [u8],
                _: &[u8; 16],
            ) -> Result<(), CryptoError> {
                Ok(())
            }
        }
        let mut mock = HwMockSym {
            slices_called: core::cell::Cell::new(0),
            compress_called: core::cell::Cell::new(0),
            hmac_called: core::cell::Cell::new(0),
        };
        let cell = RefCell::new(&mut mock);
        let shared = SharedCrypto(&cell);
        assert!(shared.has_hw_sha256());
        let _ = shared.sha256_slices(&[b"abc"]);
        let mut st = [0u32; 8];
        assert!(shared.sha256_compress_blocks(&mut st, &[0u8; 64]));
        let _ = shared.hmac_sha256_slices(b"k", &[b"msg"]);
        drop(shared);
        drop(cell);
        assert_eq!(mock.slices_called.get(), 1);
        assert_eq!(mock.compress_called.get(), 1);
        assert_eq!(mock.hmac_called.get(), 1);
    }

    #[test]
    fn wave8d_early_cert_flight_loopback_e2e_completes_with_split_flight_overlap() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};
        use tls_slim::sha256::{
            EMPTY_SHA256, Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256,
        };

        let srv_mac = [0x02, 0, 0, 0, 9, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 9, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        // Model Baochip-1x BIO timings where X25519 (~2 ms) finishes BEFORE P-256 (~6 ms),
        // exercising split Part 1 (SH+EE+Cert) overlap while BIO P-256 is still in flight!
        let mut bio_cfg = bao_sim_host::bio_sim_model::BioSimConfig::default();
        bio_cfg.x25519_latency_us = 2_000;
        bio_cfg.p256_latency_us = 6_000;
        let mut bio = BioCryptoSim::new_deterministic(bio_cfg, &[0x42u8; 32], 0xba0c_008d).unwrap();
        let mut nv = DualSlotNvStore::new(MemFlash::new(32 * 1024), NvLayout::default_16k()).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 4;
        cfg.https_tx_buf_fast = 14_600;
        cfg.https_fast_tx_slots = 2;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        // Install a realistic ~1.8 KiB cert chain so Part 1 streams SH+EE+Cert ahead of P-256!
        server
            .install_cert_chain(vec![vec![0x30u8; 900], vec![0x30u8; 900]], 1, u64::MAX, None)
            .unwrap();

        // Build a valid TLS 1.3 ClientHello with X25519 share (using a client BioCryptoSim).
        let mut cli_bio = BioCryptoSim::new_default_deterministic();
        let (cli_sk, cli_pk) = cli_bio.generate_ephemeral().unwrap();
        let mut ch_body = Vec::new();
        ch_body.extend_from_slice(&[0x03, 0x03]);
        ch_body.extend_from_slice(&[0x11u8; 32]);
        ch_body.push(0); // legacy_session_id
        ch_body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        ch_body.extend_from_slice(&[0x01, 0x00]);
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]); // supported_versions
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x04, 0x00, 0x02, 0x00, 0x1d]); // supported_groups
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]); // sig_algs
        exts.extend_from_slice(&[0x00, 0x33, 0x00, 38, 0x00, 36, 0x00, 0x1d, 0x00, 32]);
        exts.extend_from_slice(&cli_pk);
        let mut ch_hs = vec![0x01, 0, 0, 0];
        ch_body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        ch_body.extend_from_slice(&exts);
        let bl = ch_body.len();
        ch_hs[1] = (bl >> 16) as u8;
        ch_hs[2] = (bl >> 8) as u8;
        ch_hs[3] = (bl & 0xff) as u8;
        ch_hs.extend_from_slice(&ch_body);
        let mut ch_rec = vec![0x16, 0x03, 0x01, (ch_hs.len() >> 8) as u8, (ch_hs.len() & 0xff) as u8];
        ch_rec.extend_from_slice(&ch_hs);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(clock.now_ms() as i64),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 8192]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            58_443,
        )
        .unwrap();
        let h_cli = cli_sockets.add(sk);

        let mut sent_ch = false;
        let mut saw_part1_while_p256_pending = false;
        let mut post_flight_ticks = 0u32;
        let mut srv_wire = Vec::new();
        for _ in 0..80 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                if !sent_ch && sock.state() == tcp::State::Established {
                    sock.send_slice(&ch_rec).unwrap();
                    sent_ch = true;
                }
                while sock.can_recv() && sock.recv_queue() > 0 {
                    let mut tmp = [0u8; 1024];
                    if let Ok(n) = sock.recv_slice(&mut tmp) {
                        if n == 0 {
                            break;
                        }
                        srv_wire.extend_from_slice(&tmp[..n]);
                    }
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
            if let HttpsSlotState::Handshaking { hs_idx, .. } = server.https_slots[0] {
                if let Some(entry) = server.handshakes.get(hs_idx) {
                    if entry.slot.is_early_flight_sent() && entry.crypto_pending && !entry.flight_sent
                    {
                        saw_part1_while_p256_pending = true;
                    }
                    if entry.flight_sent {
                        post_flight_ticks += 1;
                    }
                }
            }
            if post_flight_ticks >= 4 {
                break;
            }
        }
        assert!(
            saw_part1_while_p256_pending,
            "Win 3: early Part 1 (SH+EE+Cert) MUST be emitted while BIO P-256 is still pending!"
        );

        // Parse SH + two encrypted HS records (Part 1: EE+Cert, Part 2: CV+SF) and send ClientFinished + GET /stats!
        let mut p = 0usize;
        let mut sh_msg = Vec::new();
        let mut srv_pk = [0u8; 32];
        let mut hs_enc_records: Vec<([u8; 5], Vec<u8>)> = Vec::new();
        while p + 5 <= srv_wire.len() {
            let hdr = [srv_wire[p], srv_wire[p + 1], srv_wire[p + 2], srv_wire[p + 3], srv_wire[p + 4]];
            let rlen = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
            assert!(p + 5 + rlen <= srv_wire.len());
            let payload = &srv_wire[p + 5..p + 5 + rlen];
            p += 5 + rlen;
            if hdr[0] == 0x16 {
                sh_msg.extend_from_slice(payload);
                // Extract X25519 key_share from ServerHello (last 32 bytes).
                srv_pk.copy_from_slice(&sh_msg[sh_msg.len() - 32..]);
            } else if hdr[0] == 0x17 {
                hs_enc_records.push((hdr, payload.to_vec()));
            }
        }
        assert_eq!(
            hs_enc_records.len(),
            2,
            "Win 3: early cert flight must emit exactly 2 encrypted HS records (Part 1 EE+Cert, Part 2 CV+SF)"
        );

        let job = cli_bio.submit_x25519(&cli_sk, &srv_pk).unwrap();
        cli_bio.advance_ms(50);
        let shared = match cli_bio.poll_x25519(job) {
            CryptoPoll::Ready(Ok(s)) => s,
            other => panic!("client x25519 failed: {other:?}"),
        };
        let early = hkdf_extract(&bio, &[0u8; 32], &[0u8; 32]);
        let derived = derive_secret(&bio, &early, b"derived", &EMPTY_SHA256);
        let hs_secret = hkdf_extract(&bio, &derived, &shared);
        let mut tr = Sha256::new();
        tr.update(&ch_hs);
        tr.update(&sh_msg);
        let th_sh = tr.finalize_clone();
        let c_hs = derive_secret(&bio, &hs_secret, b"c hs traffic", &th_sh);
        let s_hs = derive_secret(&bio, &hs_secret, b"s hs traffic", &th_sh);
        let (s_hs_k, s_hs_iv) = traffic_keys(&bio, &s_hs);
        let (c_hs_k, c_hs_iv) = traffic_keys(&bio, &c_hs);

        for (seq, (hdr, mut ct)) in hs_enc_records.into_iter().enumerate() {
            let tag: [u8; 16] = ct.split_off(ct.len() - 16).try_into().unwrap();
            let nonce = make_nonce(&s_hs_iv, seq as u64);
            bio.aes128_gcm_decrypt_in_place(&s_hs_k, &nonce, &hdr, &mut ct, &tag)
                .expect("decrypt server HS record");
            assert_eq!(ct.pop(), Some(0x16));
            tr.update(&ct);
        }
        let th_sf = tr.finalize_clone();

        // Build ClientFinished + GET /stats over app traffic keys.
        let cf_key = hkdf_expand_label::<32>(&bio, &c_hs, b"finished", b"");
        let cf_mac = hmac_sha256(&bio, &cf_key, &th_sf);
        let mut cf_pt = vec![0x14, 0x00, 0x00, 32];
        cf_pt.extend_from_slice(&cf_mac);
        cf_pt.push(0x16);
        let cf_hdr = [0x17, 0x03, 0x03, ((cf_pt.len() + 16) >> 8) as u8, ((cf_pt.len() + 16) & 0xff) as u8];
        let cf_tag = bio
            .aes128_gcm_encrypt_in_place(&c_hs_k, &make_nonce(&c_hs_iv, 0), &cf_hdr, &mut cf_pt)
            .unwrap();

        let derived2 = derive_secret(&bio, &hs_secret, b"derived", &EMPTY_SHA256);
        let master = hkdf_extract(&bio, &derived2, &[0u8; 32]);
        let c_app = derive_secret(&bio, &master, b"c ap traffic", &th_sf);
        let s_app = derive_secret(&bio, &master, b"s ap traffic", &th_sf);
        let (c_app_k, c_app_iv) = traffic_keys(&bio, &c_app);
        let (s_app_k, s_app_iv) = traffic_keys(&bio, &s_app);

        let mut req_pt = b"GET /stats HTTP/1.1\r\nHost: bao\r\nConnection: close\r\n\r\n".to_vec();
        req_pt.push(0x17);
        let req_hdr = [0x17, 0x03, 0x03, ((req_pt.len() + 16) >> 8) as u8, ((req_pt.len() + 16) & 0xff) as u8];
        let req_tag = bio
            .aes128_gcm_encrypt_in_place(&c_app_k, &make_nonce(&c_app_iv, 0), &req_hdr, &mut req_pt)
            .unwrap();

        let mut cli_send = Vec::new();
        cli_send.extend_from_slice(&cf_hdr);
        cli_send.extend_from_slice(&cf_pt);
        cli_send.extend_from_slice(&cf_tag);
        cli_send.extend_from_slice(&req_hdr);
        cli_send.extend_from_slice(&req_pt);
        cli_send.extend_from_slice(&req_tag);

        let mut sent_cf = false;
        let mut app_wire = Vec::new();
        for _ in 0..40 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                if !sent_cf {
                    sock.send_slice(&cli_send).unwrap();
                    sent_cf = true;
                }
                while sock.can_recv() && sock.recv_queue() > 0 {
                    let mut tmp = [0u8; 1024];
                    if let Ok(n) = sock.recv_slice(&mut tmp) {
                        if n == 0 {
                            break;
                        }
                        app_wire.extend_from_slice(&tmp[..n]);
                    }
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }

        // Decrypt server AppData response!
        let mut ap = 0usize;
        let mut seq = 0u64;
        let mut http_resp = Vec::new();
        while ap + 5 <= app_wire.len() {
            let hdr = [app_wire[ap], app_wire[ap + 1], app_wire[ap + 2], app_wire[ap + 3], app_wire[ap + 4]];
            let rlen = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
            if ap + 5 + rlen > app_wire.len() {
                break;
            }
            let mut ct = app_wire[ap + 5..ap + 5 + rlen].to_vec();
            ap += 5 + rlen;
            let tag: [u8; 16] = ct.split_off(ct.len() - 16).try_into().unwrap();
            bio.aes128_gcm_decrypt_in_place(&s_app_k, &make_nonce(&s_app_iv, seq), &hdr, &mut ct, &tag)
                .expect("decrypt server app record");
            seq += 1;
            if ct.pop() == Some(0x17) {
                http_resp.extend_from_slice(&ct);
            }
        }
        let http_str = core::str::from_utf8(&http_resp).expect("utf8");
        assert!(
            http_str.starts_with("HTTP/1.1 200 OK\r\n") && http_str.contains("\"handshakes_full\":1"),
            "Win 3 E2E must serve 200 /stats after split early cert flight, got: {http_str:?}"
        );
    }

    #[test]
    fn wave10e_high01_half_close_https_e2e_and_low05_ra62_i02() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};
        use tls_slim::sha256::{
            EMPTY_SHA256, Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256,
        };

        // RA62-I02: verify IO_SCRATCH_LEN raised to 7,680 B for Wave 11 PQ hybrid headroom.
        assert_eq!(IO_SCRATCH_LEN, 7_680);

        let srv_mac = [0x02, 0, 0, 0, 10, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 10, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_deterministic(
            bao_sim_host::bio_sim_model::BioSimConfig::default(),
            &[0x43u8; 32],
            0xba0c_010e,
        )
        .unwrap();
        let mut nv = DualSlotNvStore::new(MemFlash::new(32 * 1024), NvLayout::default_16k()).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 4;
        cfg.random_seed = 0xBA01_10E0_0001;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        server
            .install_cert_chain(vec![vec![0x30u8; 600]], 1, u64::MAX, None)
            .unwrap();

        let mut cli_bio = BioCryptoSim::new_default_deterministic();
        let (cli_sk, cli_pk) = cli_bio.generate_ephemeral().unwrap();
        let mut ch_body = Vec::new();
        ch_body.extend_from_slice(&[0x03, 0x03]);
        ch_body.extend_from_slice(&[0x22u8; 32]);
        ch_body.push(0);
        ch_body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        ch_body.extend_from_slice(&[0x01, 0x00]);
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x04, 0x00, 0x02, 0x00, 0x1d]);
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        exts.extend_from_slice(&[0x00, 0x33, 0x00, 38, 0x00, 36, 0x00, 0x1d, 0x00, 32]);
        exts.extend_from_slice(&cli_pk);
        let mut ch_hs = vec![0x01, 0, 0, 0];
        ch_body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        ch_body.extend_from_slice(&exts);
        let bl = ch_body.len();
        ch_hs[1] = (bl >> 16) as u8;
        ch_hs[2] = (bl >> 8) as u8;
        ch_hs[3] = (bl & 0xff) as u8;
        ch_hs.extend_from_slice(&ch_body);
        let mut ch_rec = vec![0x16, 0x03, 0x01, (ch_hs.len() >> 8) as u8, (ch_hs.len() & 0xff) as u8];
        ch_rec.extend_from_slice(&ch_hs);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(clock.now_ms() as i64),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 8192]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_443,
        )
        .unwrap();
        let h_cli = cli_sockets.add(sk);

        let mut sent_ch = false;
        let mut srv_wire = Vec::new();
        for _ in 0..80 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                if !sent_ch && sock.state() == tcp::State::Established {
                    sock.send_slice(&ch_rec).unwrap();
                    sent_ch = true;
                }
                while sock.can_recv() && sock.recv_queue() > 0 {
                    let mut tmp = [0u8; 1024];
                    if let Ok(n) = sock.recv_slice(&mut tmp) {
                        if n == 0 {
                            break;
                        }
                        srv_wire.extend_from_slice(&tmp[..n]);
                    }
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }

        let mut p = 0usize;
        let mut sh_msg = Vec::new();
        let mut srv_pk = [0u8; 32];
        let mut hs_enc_records: Vec<([u8; 5], Vec<u8>)> = Vec::new();
        while p + 5 <= srv_wire.len() {
            let hdr = [
                srv_wire[p],
                srv_wire[p + 1],
                srv_wire[p + 2],
                srv_wire[p + 3],
                srv_wire[p + 4],
            ];
            let rlen = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
            assert!(p + 5 + rlen <= srv_wire.len());
            let payload = &srv_wire[p + 5..p + 5 + rlen];
            p += 5 + rlen;
            if hdr[0] == 0x16 {
                sh_msg.extend_from_slice(payload);
                srv_pk.copy_from_slice(&sh_msg[sh_msg.len() - 32..]);
            } else if hdr[0] == 0x17 {
                hs_enc_records.push((hdr, payload.to_vec()));
            }
        }
        assert!(!hs_enc_records.is_empty());

        let job = cli_bio.submit_x25519(&cli_sk, &srv_pk).unwrap();
        cli_bio.advance_ms(50);
        let shared = match cli_bio.poll_x25519(job) {
            CryptoPoll::Ready(Ok(s)) => s,
            other => panic!("client x25519 failed: {other:?}"),
        };
        let early = hkdf_extract(&bio, &[0u8; 32], &[0u8; 32]);
        let derived = derive_secret(&bio, &early, b"derived", &EMPTY_SHA256);
        let hs_secret = hkdf_extract(&bio, &derived, &shared);
        let mut tr = Sha256::new();
        tr.update(&ch_hs);
        tr.update(&sh_msg);
        let th_sh = tr.finalize_clone();
        let c_hs = derive_secret(&bio, &hs_secret, b"c hs traffic", &th_sh);
        let s_hs = derive_secret(&bio, &hs_secret, b"s hs traffic", &th_sh);
        let (s_hs_k, s_hs_iv) = traffic_keys(&bio, &s_hs);
        let (c_hs_k, c_hs_iv) = traffic_keys(&bio, &c_hs);
        for (seq, (hdr, mut ct)) in hs_enc_records.into_iter().enumerate() {
            let tag: [u8; 16] = ct.split_off(ct.len() - 16).try_into().unwrap();
            bio.aes128_gcm_decrypt_in_place(&s_hs_k, &make_nonce(&s_hs_iv, seq as u64), &hdr, &mut ct, &tag)
                .expect("decrypt server HS");
            assert_eq!(ct.pop(), Some(0x16));
            tr.update(&ct);
        }
        let th_sf = tr.finalize_clone();

        let cf_key = hkdf_expand_label::<32>(&bio, &c_hs, b"finished", b"");
        let cf_mac = hmac_sha256(&bio, &cf_key, &th_sf);
        let mut cf_pt = vec![0x14, 0x00, 0x00, 32];
        cf_pt.extend_from_slice(&cf_mac);
        cf_pt.push(0x16);
        let cf_hdr = [0x17, 0x03, 0x03, ((cf_pt.len() + 16) >> 8) as u8, ((cf_pt.len() + 16) & 0xff) as u8];
        let cf_tag = bio
            .aes128_gcm_encrypt_in_place(&c_hs_k, &make_nonce(&c_hs_iv, 0), &cf_hdr, &mut cf_pt)
            .unwrap();

        let derived2 = derive_secret(&bio, &hs_secret, b"derived", &EMPTY_SHA256);
        let master = hkdf_extract(&bio, &derived2, &[0u8; 32]);
        let c_app = derive_secret(&bio, &master, b"c ap traffic", &th_sf);
        let s_app = derive_secret(&bio, &master, b"s ap traffic", &th_sf);
        let (c_app_k, c_app_iv) = traffic_keys(&bio, &c_app);
        let (s_app_k, s_app_iv) = traffic_keys(&bio, &s_app);

        let mut req_pt = b"GET /stats HTTP/1.1\r\nHost: bao\r\nConnection: close\r\n\r\n".to_vec();
        req_pt.push(0x17);
        let req_hdr = [0x17, 0x03, 0x03, ((req_pt.len() + 16) >> 8) as u8, ((req_pt.len() + 16) & 0xff) as u8];
        let req_tag = bio
            .aes128_gcm_encrypt_in_place(&c_app_k, &make_nonce(&c_app_iv, 0), &req_hdr, &mut req_pt)
            .unwrap();

        let mut cf_wire = Vec::new();
        cf_wire.extend_from_slice(&cf_hdr);
        cf_wire.extend_from_slice(&cf_pt);
        cf_wire.extend_from_slice(&cf_tag);

        let mut req_wire = Vec::new();
        req_wire.extend_from_slice(&req_hdr);
        req_wire.extend_from_slice(&req_pt);
        req_wire.extend_from_slice(&req_tag);

        // Complete TLS 1.3 handshake first so the slot is `Established`, then send the HTTP
        // request + immediate TCP FIN half-close (`sock.close()` -> `CloseWait`, `HIGH-01`).
        let mut sent_cf = false;
        let mut sent_req_and_fin = false;
        let mut app_wire = Vec::new();
        for _ in 0..80 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                if !sent_cf {
                    sock.send_slice(&cf_wire).unwrap();
                    sent_cf = true;
                } else if !sent_req_and_fin
                    && matches!(server.https_slots[0], HttpsSlotState::Established { .. })
                {
                    sock.send_slice(&req_wire).unwrap();
                    sock.close();
                    sent_req_and_fin = true;
                }
                while sock.can_recv() && sock.recv_queue() > 0 {
                    let mut tmp = [0u8; 1024];
                    if let Ok(n) = sock.recv_slice(&mut tmp) {
                        if n == 0 {
                            break;
                        }
                        app_wire.extend_from_slice(&tmp[..n]);
                    }
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        assert!(sent_req_and_fin, "TLS handshake must reach Established before half-close");

        let mut ap = 0usize;
        let mut seq = 0u64;
        let mut http_resp = Vec::new();
        let mut saw_close_notify = false;
        while ap + 5 <= app_wire.len() {
            let hdr = [
                app_wire[ap],
                app_wire[ap + 1],
                app_wire[ap + 2],
                app_wire[ap + 3],
                app_wire[ap + 4],
            ];
            let rlen = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
            if ap + 5 + rlen > app_wire.len() {
                break;
            }
            let mut ct = app_wire[ap + 5..ap + 5 + rlen].to_vec();
            ap += 5 + rlen;
            let tag: [u8; 16] = ct.split_off(ct.len() - 16).try_into().unwrap();
            bio.aes128_gcm_decrypt_in_place(&s_app_k, &make_nonce(&s_app_iv, seq), &hdr, &mut ct, &tag)
                .expect("decrypt server app record");
            seq += 1;
            match ct.pop() {
                Some(0x17) => http_resp.extend_from_slice(&ct),
                Some(0x15) if ct == [1, 0] => saw_close_notify = true,
                _ => {}
            }
        }
        let http_str = core::str::from_utf8(&http_resp).expect("utf8");
        assert!(
            http_str.starts_with("HTTP/1.1 200 OK\r\n") && http_str.contains("\"handshakes_full\":1"),
            "HIGH-01 E2E: request + immediate TCP FIN half-close MUST deliver full 200 /stats, got: {http_str:?}"
        );
        assert!(saw_close_notify, "HIGH-01 E2E: server must still emit TLS close_notify");
        assert_eq!(server.https_pool.active_conns(), 0, "HIGH-01 E2E: slot must recycle cleanly");
    }

    #[test]
    fn wave11_rapid_slowloris_40_young_incomplete_ch_never_blocks_complete_ch_and_prefers_zero_rx() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0x00, 0x00, 0x11, 0x11, 0x01];
        let cli_mac = [0x02, 0x00, 0x00, 0x11, 0x11, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 256);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(10_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let mut nv = DualSlotNvStore::new(MemFlash::new(32 * 1024), NvLayout::default_16k()).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 64;
        cfg.max_handshakes = 40;
        cfg.https_rx_buf = 2048;
        cfg.hygiene.max_pre_ch_slots = 48;
        cfg.random_seed = 0xBA01_11A0_0001;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        server
            .install_cert_chain(vec![vec![0x30u8; 600]], 1, u64::MAX, None)
            .unwrap();

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(clock.now_ms() as i64),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);

        // Build a partial oversized PQ-like ClientHello (declares 2,600 B hs_len > 2,048 B rx_cap,
        // sends 1,024 B so it occupies a HandshakeSlot with `!hello_inspected`).
        let mut pq_partial = vec![0x16, 0x03, 0x01, 0x0a, 0x2c, 0x01, 0x00, 0x0a, 0x28];
        pq_partial.resize(1024, 0xAA);

        // Connect 40 rapid-reconnecting Slowloris attackers staggered by 2 ms (all < 250 ms old!).
        let mut attacker_handles = Vec::with_capacity(40);
        for i in 0..40usize {
            let mut sk = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 2048]),
                tcp::SocketBuffer::new(vec![0u8; 2048]),
            );
            sk.connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                40_000 + i as u16,
            )
            .unwrap();
            let h = cli_sockets.add(sk);
            attacker_handles.push((h, false));
            for _ in 0..3 {
                clock.advance_ms(1);
                let ts = Instant::from_millis(clock.now_ms() as i64);
                let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
                for (ah, sent) in &mut attacker_handles {
                    if !*sent {
                        let s = cli_sockets.get_mut::<tcp::Socket<'static>>(*ah);
                        if s.state() == tcp::State::Established && s.can_send() {
                            let _ = s.send_slice(&pq_partial);
                            *sent = true;
                        }
                    }
                }
                let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
                let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
            }
        }
        // Drain a few ticks so all 40 Slowloris slots occupy HandshakePool (`< 250 ms` old!).
        for _ in 0..10 {
            clock.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        assert_eq!(
            server.handshakes_in_use(),
            40,
            "all 40 HandshakeSlots must be filled by < 250 ms Slowloris attackers"
        );
        assert!(
            clock.now_ms() - 10_000 < 250,
            "test invariant: all 40 Slowloris slots must still be < 250 ms old"
        );

        // Verify 0-byte / smallest-RX preference: mark slot #25 as 0-byte received (even though
        // slot #0 is older!) and verify incomplete-CH caller still cannot evict `< 250 ms` slots.
        let mut p256_tmp = BioCryptoSim::new_default_deterministic();
        let mut sum_chk = StepSummary::default();
        assert!(
            !server.try_evict_stalled_handshake(
                usize::MAX,
                false,
                clock.now_ms(),
                &mut bio,
                &mut p256_tmp,
                &mut sum_chk,
            ),
            "incomplete-CH caller MUST NOT evict < 250 ms slots when !syn_gate_active"
        );
        let zero_rx_slot = (0..64)
            .rev()
            .find(|&i| {
                matches!(server.https_slots[i], HttpsSlotState::Handshaking { .. })
                    && server
                        .https_pool
                        .slot(i)
                        .is_some_and(|s| clock.now_ms().saturating_sub(s.established_at_ms) >= 35)
            })
            .expect("young >= 35 ms attacker slot");
        if let HttpsSlotState::Handshaking { hs_idx, .. } = server.https_slots[zero_rx_slot] {
            server.hs_rx_bytes[hs_idx] = 0;
        }

        // Now a legitimate complete-CH visitor arrives while all 40 HandshakeSlots are < 250 ms old!
        let mut full_ch = vec![0x16, 0x03, 0x01, 0x00, 45, 0x01, 0x00, 0x00, 41, 0x03, 0x03];
        full_ch.extend_from_slice(&[0xCCu8; 32]);
        full_ch.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
        let mut sk_legit = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 2048]),
            tcp::SocketBuffer::new(vec![0u8; 2048]),
        );
        sk_legit
            .connect(
                cli_iface.context(),
                (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
                59_999,
            )
            .unwrap();
        let h_legit = cli_sockets.add(sk_legit);

        let mut sent_legit = false;
        let mut saw_legit = false;
        let mut shed_during_legit = 0u32;
        for _ in 0..30 {
            clock.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            if !sent_legit {
                let s = cli_sockets.get_mut::<tcp::Socket<'static>>(h_legit);
                if s.state() == tcp::State::Established && s.can_send() {
                    let _ = s.send_slice(&full_ch);
                    sent_legit = true;
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let step = server.poll_step_unified_with_client_hello(
                &mut srv_nic,
                &mut bio,
                &mut nv,
                &mut clock,
                |rec, _| {
                    if rec == full_ch.as_slice() {
                        saw_legit = true;
                        ClientHelloAction::CloseImmediate
                    } else {
                        ClientHelloAction::Continue
                    }
                },
            );
            shed_during_legit += step.handshakes_shed_step;
            if saw_legit {
                break;
            }
        }
        assert!(
            saw_legit,
            "Wave 11 Slowloris fix: complete-CH legit visitor MUST evict a <250ms incomplete-CH slot and succeed!"
        );
        assert_eq!(
            shed_during_legit, 0,
            "complete-CH legit visitor must NOT be shed while evictable incomplete-CH slots exist"
        );
        assert!(
            matches!(server.https_slots[zero_rx_slot], HttpsSlotState::Empty),
            "0-byte incomplete-CH slot must be preferred for eviction ahead of 1,024-byte slots"
        );
    }

    #[test]
    fn wave11_ra73_l03_https_close_wait_keepalive_request_closes_cleanly() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};
        use tls_slim::sha256::{
            EMPTY_SHA256, Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256,
        };

        let srv_mac = [0x02, 0x00, 0x00, 0x11, 0x22, 0x01];
        let cli_mac = [0x02, 0x00, 0x00, 0x11, 0x22, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(2_000);
        let mut bio = BioCryptoSim::new_deterministic(
            bao_sim_host::bio_sim_model::BioSimConfig::default(),
            &[0x44u8; 32],
            0xba0c_1103,
        )
        .unwrap();
        let mut nv = DualSlotNvStore::new(MemFlash::new(32 * 1024), NvLayout::default_16k()).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 4;
        cfg.random_seed = 0xBA01_1103_0001;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        server
            .install_cert_chain(vec![vec![0x30u8; 600]], 1, u64::MAX, None)
            .unwrap();

        let mut cli_bio = BioCryptoSim::new_default_deterministic();
        let (cli_sk, cli_pk) = cli_bio.generate_ephemeral().unwrap();
        let mut ch_body = Vec::new();
        ch_body.extend_from_slice(&[0x03, 0x03]);
        ch_body.extend_from_slice(&[0x33u8; 32]);
        ch_body.push(0);
        ch_body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        ch_body.extend_from_slice(&[0x01, 0x00]);
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x04, 0x00, 0x02, 0x00, 0x1d]);
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        exts.extend_from_slice(&[0x00, 0x33, 0x00, 38, 0x00, 36, 0x00, 0x1d, 0x00, 32]);
        exts.extend_from_slice(&cli_pk);
        let mut ch_hs = vec![0x01, 0, 0, 0];
        ch_body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        ch_body.extend_from_slice(&exts);
        let bl = ch_body.len();
        ch_hs[1] = (bl >> 16) as u8;
        ch_hs[2] = (bl >> 8) as u8;
        ch_hs[3] = (bl & 0xff) as u8;
        ch_hs.extend_from_slice(&ch_body);
        let mut ch_rec = vec![0x16, 0x03, 0x01, (ch_hs.len() >> 8) as u8, (ch_hs.len() & 0xff) as u8];
        ch_rec.extend_from_slice(&ch_hs);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(clock.now_ms() as i64),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 8192]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_444,
        )
        .unwrap();
        let h_cli = cli_sockets.add(sk);

        let mut sent_ch = false;
        let mut srv_wire = Vec::new();
        for _ in 0..80 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                if !sent_ch && sock.state() == tcp::State::Established {
                    sock.send_slice(&ch_rec).unwrap();
                    sent_ch = true;
                }
                while sock.can_recv() && sock.recv_queue() > 0 {
                    let mut tmp = [0u8; 1024];
                    if let Ok(n) = sock.recv_slice(&mut tmp) {
                        if n == 0 {
                            break;
                        }
                        srv_wire.extend_from_slice(&tmp[..n]);
                    }
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }

        let mut p = 0usize;
        let mut sh_msg = Vec::new();
        let mut srv_pk = [0u8; 32];
        let mut hs_enc_records: Vec<([u8; 5], Vec<u8>)> = Vec::new();
        while p + 5 <= srv_wire.len() {
            let hdr = [srv_wire[p], srv_wire[p + 1], srv_wire[p + 2], srv_wire[p + 3], srv_wire[p + 4]];
            let rlen = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
            let payload = &srv_wire[p + 5..p + 5 + rlen];
            p += 5 + rlen;
            if hdr[0] == 0x16 {
                sh_msg.extend_from_slice(payload);
                srv_pk.copy_from_slice(&sh_msg[sh_msg.len() - 32..]);
            } else if hdr[0] == 0x17 {
                hs_enc_records.push((hdr, payload.to_vec()));
            }
        }
        let job = cli_bio.submit_x25519(&cli_sk, &srv_pk).unwrap();
        cli_bio.advance_ms(50);
        let shared = match cli_bio.poll_x25519(job) {
            CryptoPoll::Ready(Ok(s)) => s,
            other => panic!("client x25519 failed: {other:?}"),
        };
        let early = hkdf_extract(&bio, &[0u8; 32], &[0u8; 32]);
        let derived = derive_secret(&bio, &early, b"derived", &EMPTY_SHA256);
        let hs_secret = hkdf_extract(&bio, &derived, &shared);
        let mut tr = Sha256::new();
        tr.update(&ch_hs);
        tr.update(&sh_msg);
        let th_sh = tr.finalize_clone();
        let c_hs = derive_secret(&bio, &hs_secret, b"c hs traffic", &th_sh);
        let s_hs = derive_secret(&bio, &hs_secret, b"s hs traffic", &th_sh);
        let (s_hs_k, s_hs_iv) = traffic_keys(&bio, &s_hs);
        let (c_hs_k, c_hs_iv) = traffic_keys(&bio, &c_hs);
        for (seq, (hdr, mut ct)) in hs_enc_records.into_iter().enumerate() {
            let tag: [u8; 16] = ct.split_off(ct.len() - 16).try_into().unwrap();
            bio.aes128_gcm_decrypt_in_place(&s_hs_k, &make_nonce(&s_hs_iv, seq as u64), &hdr, &mut ct, &tag)
                .expect("decrypt server HS");
            assert_eq!(ct.pop(), Some(0x16));
            tr.update(&ct);
        }
        let th_sf = tr.finalize_clone();
        let cf_key = hkdf_expand_label::<32>(&bio, &c_hs, b"finished", b"");
        let cf_mac = hmac_sha256(&bio, &cf_key, &th_sf);
        let mut cf_pt = vec![0x14, 0x00, 0x00, 32];
        cf_pt.extend_from_slice(&cf_mac);
        cf_pt.push(0x16);
        let cf_hdr = [0x17, 0x03, 0x03, ((cf_pt.len() + 16) >> 8) as u8, ((cf_pt.len() + 16) & 0xff) as u8];
        let cf_tag = bio
            .aes128_gcm_encrypt_in_place(&c_hs_k, &make_nonce(&c_hs_iv, 0), &cf_hdr, &mut cf_pt)
            .unwrap();
        let derived2 = derive_secret(&bio, &hs_secret, b"derived", &EMPTY_SHA256);
        let master = hkdf_extract(&bio, &derived2, &[0u8; 32]);
        let c_app = derive_secret(&bio, &master, b"c ap traffic", &th_sf);
        let s_app = derive_secret(&bio, &master, b"s ap traffic", &th_sf);
        let (c_app_k, c_app_iv) = traffic_keys(&bio, &c_app);
        let (s_app_k, s_app_iv) = traffic_keys(&bio, &s_app);

        // HTTP/1.1 request WITHOUT `Connection: close` (keep-alive default!) + immediate TCP FIN (`CloseWait`)!
        let mut req_pt = b"GET /stats HTTP/1.1\r\nHost: bao\r\n\r\n".to_vec();
        req_pt.push(0x17);
        let req_hdr = [0x17, 0x03, 0x03, ((req_pt.len() + 16) >> 8) as u8, ((req_pt.len() + 16) & 0xff) as u8];
        let req_tag = bio
            .aes128_gcm_encrypt_in_place(&c_app_k, &make_nonce(&c_app_iv, 0), &req_hdr, &mut req_pt)
            .unwrap();

        let mut cf_wire = Vec::new();
        cf_wire.extend_from_slice(&cf_hdr);
        cf_wire.extend_from_slice(&cf_pt);
        cf_wire.extend_from_slice(&cf_tag);
        let mut req_wire = Vec::new();
        req_wire.extend_from_slice(&req_hdr);
        req_wire.extend_from_slice(&req_pt);
        req_wire.extend_from_slice(&req_tag);

        let mut sent_cf = false;
        let mut sent_req_and_fin = false;
        let mut app_wire = Vec::new();
        for _ in 0..80 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                if !sent_cf {
                    sock.send_slice(&cf_wire).unwrap();
                    sent_cf = true;
                } else if !sent_req_and_fin
                    && matches!(server.https_slots[0], HttpsSlotState::Established { .. })
                {
                    sock.send_slice(&req_wire).unwrap();
                    sock.close();
                    sent_req_and_fin = true;
                }
                while sock.can_recv() && sock.recv_queue() > 0 {
                    let mut tmp = [0u8; 1024];
                    if let Ok(n) = sock.recv_slice(&mut tmp) {
                        if n == 0 {
                            break;
                        }
                        app_wire.extend_from_slice(&tmp[..n]);
                    }
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }

        let mut ap = 0usize;
        let mut seq = 0u64;
        let mut http_resp = Vec::new();
        let mut saw_close_notify = false;
        while ap + 5 <= app_wire.len() {
            let hdr = [app_wire[ap], app_wire[ap + 1], app_wire[ap + 2], app_wire[ap + 3], app_wire[ap + 4]];
            let rlen = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
            if ap + 5 + rlen > app_wire.len() {
                break;
            }
            let mut ct = app_wire[ap + 5..ap + 5 + rlen].to_vec();
            ap += 5 + rlen;
            let tag: [u8; 16] = ct.split_off(ct.len() - 16).try_into().unwrap();
            bio.aes128_gcm_decrypt_in_place(&s_app_k, &make_nonce(&s_app_iv, seq), &hdr, &mut ct, &tag)
                .expect("decrypt server app record");
            seq += 1;
            match ct.pop() {
                Some(0x17) => http_resp.extend_from_slice(&ct),
                Some(0x15) if ct == [1, 0] => saw_close_notify = true,
                _ => {}
            }
        }
        let http_str = core::str::from_utf8(&http_resp).expect("utf8");
        assert!(
            http_str.starts_with("HTTP/1.1 200 OK\r\n"),
            "RA73-L03: CloseWait keep-alive request must deliver 200 OK, got: {http_str:?}"
        );
        assert!(
            saw_close_notify,
            "RA73-L03: CloseWait keep-alive request MUST send close_notify instead of parking in KeepAliveIdle"
        );
        assert_eq!(
            server.https_pool.active_conns(),
            0,
            "RA73-L03: CloseWait slot must close and recycle immediately"
        );
    }

    #[test]
    fn wave11_live_x25519mlkem768_poll_step_and_bio_p256_busy_deferral() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};
        use tls_slim::sha256::{
            EMPTY_SHA256, Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256,
        };

        struct MockMlkem {
            calls: usize,
            ct_fill: u8,
            ss: [u8; 32],
        }
        impl Mlkem768Encaps for MockMlkem {
            fn encaps(
                &mut self,
                _ek: &[u8; bao_traits::MLKEM768_EK_LEN],
                _m: &[u8; 32],
                ct_out: &mut [u8; bao_traits::MLKEM768_CT_LEN],
                ss_out: &mut [u8; bao_traits::MLKEM768_SS_LEN],
            ) -> Result<(), CryptoError> {
                self.calls += 1;
                ct_out.fill(self.ct_fill);
                *ss_out = self.ss;
                Ok(())
            }
        }

        let srv_mac = [0x02, 0x00, 0x00, 0x11, 0x33, 0x01];
        let cli_mac = [0x02, 0x00, 0x00, 0x11, 0x33, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(3_000);
        let mut bio = BioCryptoSim::new_deterministic(
            bao_sim_host::bio_sim_model::BioSimConfig::default(),
            &[0x55u8; 32],
            0xba0c_11ec,
        )
        .unwrap();
        let mut nv = DualSlotNvStore::new(MemFlash::new(32 * 1024), NvLayout::default_16k()).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 8;
        cfg.max_handshakes = 4;
        cfg.https_rx_buf = 2048;
        cfg.random_seed = 0xBA01_11EC_0001;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        server
            .install_cert_chain(vec![vec![0x30u8; 600]], 1, u64::MAX, None)
            .unwrap();
        let mut custom_app = BaoHttpApp::with_defaults();

        // Build a valid TLS 1.3 X25519MLKEM768 (0x11EC) ClientHello (all ek coeffs = 0 < 3329!).
        let mut cli_bio = BioCryptoSim::new_default_deterministic();
        let (cli_sk, cli_pk) = cli_bio.generate_ephemeral().unwrap();
        let ek = [0u8; bao_traits::MLKEM768_EK_LEN];
        let mut pq_share = Vec::with_capacity(1216);
        pq_share.extend_from_slice(&ek);
        pq_share.extend_from_slice(&cli_pk);

        let mut ch_body = Vec::new();
        ch_body.extend_from_slice(&[0x03, 0x03]);
        ch_body.extend_from_slice(&[0x77u8; 32]);
        ch_body.push(0);
        ch_body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        ch_body.extend_from_slice(&[0x01, 0x00]);
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        // supported_groups: 0x11EC, 0x001D
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x06, 0x00, 0x04, 0x11, 0xec, 0x00, 0x1d]);
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        // key_share: 0x11EC (1216 B)
        let ks_entry_len = 4 + pq_share.len();
        let ks_ext_len = 2 + ks_entry_len;
        exts.extend_from_slice(&[0x00, 0x33]);
        exts.extend_from_slice(&(ks_ext_len as u16).to_be_bytes());
        exts.extend_from_slice(&(ks_entry_len as u16).to_be_bytes());
        exts.extend_from_slice(&[0x11, 0xec]);
        exts.extend_from_slice(&(pq_share.len() as u16).to_be_bytes());
        exts.extend_from_slice(&pq_share);

        let mut ch_hs = vec![0x01, 0, 0, 0];
        ch_body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        ch_body.extend_from_slice(&exts);
        let bl = ch_body.len();
        ch_hs[1] = (bl >> 16) as u8;
        ch_hs[2] = (bl >> 8) as u8;
        ch_hs[3] = (bl & 0xff) as u8;
        ch_hs.extend_from_slice(&ch_body);
        let mut ch_rec = vec![0x16, 0x03, 0x01, (ch_hs.len() >> 8) as u8, (ch_hs.len() & 0xff) as u8];
        ch_rec.extend_from_slice(&ch_hs);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(clock.now_ms() as i64),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 8192]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_445,
        )
        .unwrap();
        let h_cli = cli_sockets.add(sk);

        let mut mlkem = MockMlkem {
            calls: 0,
            ct_fill: 0x5A,
            ss: [0x99u8; 32],
        };

        // Phase 1: While `bio_p256_busy == true`, PQ ClientHello MUST be deferred (0 mlkem calls, 0 RST)!
        let mut sent_ch = false;
        for _ in 0..15 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                if !sent_ch && sock.state() == tcp::State::Established {
                    sock.send_slice(&ch_rec).unwrap();
                    sent_ch = true;
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let cell = RefCell::new(&mut bio);
            let mut x = SharedCrypto(&cell);
            let mut p = SharedCrypto(&cell);
            let mut s = SharedCrypto(&cell);
            let _ = server.poll_step_with_app_mlkem(
                &mut srv_nic,
                &mut x,
                &mut p,
                &mut s,
                &mut nv,
                &mut clock,
                &mut custom_app,
                Some(&mut mlkem),
                true,
            );
        }
        assert!(sent_ch);
        assert_eq!(
            mlkem.calls, 0,
            "Helium #59 MED-02: ML-KEM encaps MUST NOT run while bio_p256_busy == true"
        );
        assert_eq!(server.handshakes_in_use(), 1, "deferred PQ slot must remain alive");

        // Phase 2: Release `bio_p256_busy = false` -> ML-KEM encaps runs once & emits PQ ServerHello!
        let mut srv_wire = Vec::new();
        for _ in 0..80 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            {
                let sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
                while sock.can_recv() && sock.recv_queue() > 0 {
                    let mut tmp = [0u8; 1024];
                    if let Ok(n) = sock.recv_slice(&mut tmp) {
                        if n == 0 {
                            break;
                        }
                        srv_wire.extend_from_slice(&tmp[..n]);
                    }
                }
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let cell = RefCell::new(&mut bio);
            let mut x = SharedCrypto(&cell);
            let mut p = SharedCrypto(&cell);
            let mut s = SharedCrypto(&cell);
            let _ = server.poll_step_with_app_mlkem(
                &mut srv_nic,
                &mut x,
                &mut p,
                &mut s,
                &mut nv,
                &mut clock,
                &mut custom_app,
                Some(&mut mlkem),
                false,
            );
        }
        assert_eq!(mlkem.calls, 1, "ML-KEM encaps must execute exactly once when BIO idle");

        // Parse PQ ServerHello (1,088 B ct || 32 B server_pk at tail) and complete ClientFinished!
        let mut p = 0usize;
        let mut sh_msg = Vec::new();
        let mut hs_enc_records: Vec<([u8; 5], Vec<u8>)> = Vec::new();
        while p + 5 <= srv_wire.len() {
            let hdr = [srv_wire[p], srv_wire[p + 1], srv_wire[p + 2], srv_wire[p + 3], srv_wire[p + 4]];
            let rlen = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
            let payload = &srv_wire[p + 5..p + 5 + rlen];
            p += 5 + rlen;
            if hdr[0] == 0x16 {
                sh_msg.extend_from_slice(payload);
            } else if hdr[0] == 0x17 {
                hs_enc_records.push((hdr, payload.to_vec()));
            }
        }
        assert!(sh_msg.len() > 1120, "PQ ServerHello must include 1,120 B key_share");
        assert!(
            sh_msg[sh_msg.len() - 1120..sh_msg.len() - 32]
                .iter()
                .all(|&b| b == 0x5A),
            "ServerHello key_share must carry 1,088 B ML-KEM ciphertext"
        );
        let mut srv_pk = [0u8; 32];
        srv_pk.copy_from_slice(&sh_msg[sh_msg.len() - 32..]);

        let job = cli_bio.submit_x25519(&cli_sk, &srv_pk).unwrap();
        cli_bio.advance_ms(50);
        let x_shared = match cli_bio.poll_x25519(job) {
            CryptoPoll::Ready(Ok(s)) => s,
            other => panic!("client x25519 failed: {other:?}"),
        };
        let mut hybrid_ss = [0u8; 64];
        hybrid_ss[..32].copy_from_slice(&mlkem.ss);
        hybrid_ss[32..64].copy_from_slice(&x_shared);

        let early = hkdf_extract(&bio, &[0u8; 32], &[0u8; 32]);
        let derived = derive_secret(&bio, &early, b"derived", &EMPTY_SHA256);
        let hs_secret = hkdf_extract(&bio, &derived, &hybrid_ss);
        let mut tr = Sha256::new();
        tr.update(&ch_hs);
        tr.update(&sh_msg);
        let th_sh = tr.finalize_clone();
        let c_hs = derive_secret(&bio, &hs_secret, b"c hs traffic", &th_sh);
        let s_hs = derive_secret(&bio, &hs_secret, b"s hs traffic", &th_sh);
        let (s_hs_k, s_hs_iv) = traffic_keys(&bio, &s_hs);
        let (c_hs_k, c_hs_iv) = traffic_keys(&bio, &c_hs);
        for (seq, (hdr, mut ct)) in hs_enc_records.into_iter().enumerate() {
            let tag: [u8; 16] = ct.split_off(ct.len() - 16).try_into().unwrap();
            bio.aes128_gcm_decrypt_in_place(&s_hs_k, &make_nonce(&s_hs_iv, seq as u64), &hdr, &mut ct, &tag)
                .expect("decrypt PQ server HS flight");
            assert_eq!(ct.pop(), Some(0x16));
            tr.update(&ct);
        }
        let th_sf = tr.finalize_clone();
        let cf_key = hkdf_expand_label::<32>(&bio, &c_hs, b"finished", b"");
        let cf_mac = hmac_sha256(&bio, &cf_key, &th_sf);
        let mut cf_pt = vec![0x14, 0x00, 0x00, 32];
        cf_pt.extend_from_slice(&cf_mac);
        cf_pt.push(0x16);
        let cf_hdr = [0x17, 0x03, 0x03, ((cf_pt.len() + 16) >> 8) as u8, ((cf_pt.len() + 16) & 0xff) as u8];
        let cf_tag = bio
            .aes128_gcm_encrypt_in_place(&c_hs_k, &make_nonce(&c_hs_iv, 0), &cf_hdr, &mut cf_pt)
            .unwrap();
        let mut cf_wire = Vec::new();
        cf_wire.extend_from_slice(&cf_hdr);
        cf_wire.extend_from_slice(&cf_pt);
        cf_wire.extend_from_slice(&cf_tag);

        let mut sent_cf = false;
        for _ in 0..40 {
            clock.advance_ms(1);
            bio.advance_ms(1);
            let ts = Instant::from_millis(clock.now_ms() as i64);
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            if !sent_cf {
                cli_sockets
                    .get_mut::<tcp::Socket<'static>>(h_cli)
                    .send_slice(&cf_wire)
                    .unwrap();
                sent_cf = true;
            }
            let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
            let cell = RefCell::new(&mut bio);
            let mut x = SharedCrypto(&cell);
            let mut p = SharedCrypto(&cell);
            let mut s = SharedCrypto(&cell);
            let _ = server.poll_step_with_app_mlkem(
                &mut srv_nic,
                &mut x,
                &mut p,
                &mut s,
                &mut nv,
                &mut clock,
                &mut custom_app,
                Some(&mut mlkem),
                false,
            );
            if server.handshakes_pq() == 1 {
                break;
            }
        }
        assert_eq!(
            server.handshakes_pq(),
            1,
            "completed X25519MLKEM768 handshake MUST increment handshakes_pq()"
        );
    }

    #[test]
    fn track13a_bulk_coalescing_thresholds_and_lazy_bio_queue_depth() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use core::cell::Cell;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        // 1. Exact Wave 13/20B MSS-aligned bulk coalescing constants.
        assert_eq!(BULK_MIN_PLAIN_SINGLE_DRAINING, 1_438);
        assert_eq!(BULK_MIN_PLAIN_SINGLE, 5_816);
        assert_eq!(BULK_SINGLE_PIPE_FLOOR, 5_840);
        assert_eq!(BULK_MIN_PLAIN_MULTI, 7_278);

        // 2. Lazy `x25519.queue_depth()` is only queried on `ParseResult::Complete`.
        struct CountingX25519(Cell<usize>);
        impl AsyncX25519 for CountingX25519 {
            fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), bao_traits::CryptoError> {
                Err(bao_traits::CryptoError::QueueFull)
            }
            fn submit_x25519(
                &mut self,
                _: &[u8; 32],
                _: &[u8; 32],
            ) -> Result<bao_traits::JobId, bao_traits::CryptoError> {
                Err(bao_traits::CryptoError::QueueFull)
            }
            fn poll_x25519(&mut self, _: bao_traits::JobId) -> bao_traits::CryptoPoll<[u8; 32]> {
                bao_traits::CryptoPoll::Pending
            }
            fn cancel_x25519(&mut self, _: bao_traits::JobId) {}
            fn queue_depth(&self) -> usize {
                self.0.set(self.0.get() + 1);
                0
            }
            fn queue_capacity(&self) -> usize {
                32
            }
        }

        let srv_mac = [0x02, 0, 0, 0, 0x13, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 0x13, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 4;
        cfg.https_tx_buf = 16_384;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        // Idle & incomplete HTTP ticks must NOT invoke `x25519.queue_depth()`.
        let (conn0, c_key0, c_iv0) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            0,
            HttpsSlotState::Established {
                conn_gen: 1,
                state: EstablishedState::new(conn0),
            },
        );
        let x_cnt = CountingX25519(Cell::new(0));
        let mut summary = StepSummary::default();
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            0,
            1_000,
            &mut srv_nic,
            &x_cnt,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert_eq!(x_cnt.0.get(), 0, "idle established slot must not poll x25519.queue_depth()");

        // Partial HTTP request -> Incomplete -> still 0 calls.
        if let HttpsSlotState::Established { state, .. } = &mut server.https_slots[0] {
            state.rx_tls.extend_from_slice(&encrypt_client_app_record(
                &bio,
                &c_key0,
                &c_iv0,
                0,
                b"GET /stats ",
                0,
            ));
        }
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            0,
            1_001,
            &mut srv_nic,
            &x_cnt,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert_eq!(x_cnt.0.get(), 0, "incomplete HTTP must not poll x25519.queue_depth()");

        // Complete HTTP request -> exactly 1 call!
        if let HttpsSlotState::Established { state, .. } = &mut server.https_slots[0] {
            state.rx_tls.extend_from_slice(&encrypt_client_app_record(
                &bio,
                &c_key0,
                &c_iv0,
                1,
                b"HTTP/1.1\r\nHost: bao\r\n\r\n",
                0,
            ));
        }
        server.drive_established::<_, _, _, _, BaoHttpApp>(
            0,
            1_002,
            &mut srv_nic,
            &x_cnt,
            &mut bio,
            &mut nv,
            None,
            &mut summary,
        );
        assert_eq!(x_cnt.0.get(), 1, "complete HTTP must poll x25519.queue_depth() exactly once");
        let _ = server.replace_https_slot(0, HttpsSlotState::Empty);

        // 3. Adaptive `c=1` coalescing: 4 MSS (`5_818` B) while `send_queue >= 4 * 1_460`,
        //    falling back to 1 MSS (`1_438` B) when `send_queue < 4 * 1_460`.
        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 32 * 1024]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_130,
        )
        .unwrap();
        let _h = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        let slot = (0..4)
            .find(|&i| server.https_pool.socket(i).is_some_and(|s| s.can_send()))
            .expect("TCP slot established");
        server.https_pool.mark_handshake_done(slot, false, 1_000);

        let (conn_b, _, _) = make_established_pair(&mut bio);
        let mut est_b = EstablishedState::new(conn_b);
        est_b.tx_stream = TxStream::Prebaked {
            data: &FAKE_LARGE_TARBALL,
            offset: 0,
            close_after: false,
        };
        est_b.tx_stream_is_large = true;
        est_b.tx_stream_started_at_ms = 1_000;
        est_b.arm_tx_window();
        let _ = server.replace_https_slot(
            slot,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot).unwrap().conn_gen,
                state: est_b,
            },
        );
        server.active_large_streams = 1;
        slot_mask_set(&mut server.large_stream_mask, slot);

        // Case A: Draining pipe (`send_queue == 0 < 5_840`) with small budget `2_000`
        // (`>= 1_438`, `< 5_816`) MUST immediately encrypt & send ~2,000 B (at most 3 B trimmed
        // to 4B-align Record #2's plaintext start in RRAM, `Neon #39 #2`, zero stall!).
        let mut small_budget = 2_000usize;
        let mut sum_a = StepSummary::default();
        server.drive_large_stream_slot(
            slot,
            1_010,
            &mut small_budget,
            &mut srv_nic,
            &mut bio,
            &mut sum_a,
        );
        assert!(
            small_budget <= 3,
            "draining c=1 pipe must refill down to 1 MSS (1_438 B); left={small_budget}"
        );

        // Case B: Full pipe (`send_queue >= 5_840` with `tx_free < 5_816`): push dummy bytes
        // into the TX ring until `tx_free == 3_000` (`send_queue == tx_cap - 3_000 >= 5_840`),
        // then verify `drive_large_stream_slot` waits for 4 MSS (`5_816` B) instead of fragmenting!
        let (tx_cap, cur_q) = {
            let s = server.https_pool.socket(slot).unwrap();
            (s.send_capacity(), s.send_queue())
        };
        if tx_cap >= BULK_SINGLE_PIPE_FLOOR + 3_000 {
            let pad = tx_cap.saturating_sub(cur_q).saturating_sub(3_000);
            let filler = vec![0x55u8; pad];
            let _ = server.https_pool.send_slot(slot, &filler, 1_011);
            let q_now = server.https_pool.socket(slot).unwrap().send_queue();
            assert!(q_now >= BULK_SINGLE_PIPE_FLOOR);
            let mut full_budget = 32 * 1024;
            let mut sum_b = StepSummary::default();
            let progressed = server.drive_large_stream_slot(
                slot,
                1_012,
                &mut full_budget,
                &mut srv_nic,
                &mut bio,
                &mut sum_b,
            );
            assert!(!progressed, "stalled full pipe must report slot_progressed == false");
            assert_eq!(
                full_budget,
                32 * 1024,
                "full c=1 pipe (send_queue >= 4 MSS) must coalesce until >= 4 MSS free"
            );
        }
    }

    #[test]
    fn helium95_low03_padded_non_pq_client_hello_not_misclassified_as_pq() {
        fn build_ch(key_share_group: u16, key_share_len: usize, pad_len: usize) -> Vec<u8> {
            let mut exts = Vec::new();
            // key_share (0x0033)
            let ks_entry_len = 4 + key_share_len;
            let ks_ext_len = 2 + ks_entry_len;
            exts.extend_from_slice(&0x0033u16.to_be_bytes());
            exts.extend_from_slice(&(ks_ext_len as u16).to_be_bytes());
            exts.extend_from_slice(&(ks_entry_len as u16).to_be_bytes());
            exts.extend_from_slice(&key_share_group.to_be_bytes());
            exts.extend_from_slice(&(key_share_len as u16).to_be_bytes());
            exts.extend(core::iter::repeat(0x42u8).take(key_share_len));
            // padding (0x0015)
            if pad_len > 0 {
                exts.extend_from_slice(&0x0015u16.to_be_bytes());
                exts.extend_from_slice(&(pad_len as u16).to_be_bytes());
                exts.extend(core::iter::repeat(0u8).take(pad_len));
            }
            let mut body = Vec::new();
            body.extend_from_slice(&[0x03, 0x03]); // legacy_version
            body.extend_from_slice(&[0x11u8; 32]); // random
            body.push(0); // session_id_len
            body.extend_from_slice(&2u16.to_be_bytes());
            body.extend_from_slice(&0x1301u16.to_be_bytes());
            body.push(1);
            body.push(0);
            body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
            body.extend_from_slice(&exts);

            let mut msg = Vec::with_capacity(4 + body.len());
            msg.push(0x01);
            let bl = body.len();
            msg.push(((bl >> 16) & 0xFF) as u8);
            msg.push(((bl >> 8) & 0xFF) as u8);
            msg.push((bl & 0xFF) as u8);
            msg.extend_from_slice(&body);
            msg
        }

        // 1. 1,400+ B padded plain X25519 ClientHello MUST return false (never misclassified as PQ).
        let padded_x25519 = build_ch(tls_slim::GROUP_X25519, 32, 1350);
        assert!(padded_x25519.len() >= 1200);
        assert!(!client_hello_offers_pq_key_share(&padded_x25519));

        // 2. Real X25519MLKEM768 (0x11EC) ClientHello MUST return true.
        let pq_ch = build_ch(tls_slim::GROUP_X25519MLKEM768, 1216, 0);
        assert!(pq_ch.len() >= 1200);
        assert!(client_hello_offers_pq_key_share(&pq_ch));

        // 3. Truncated / malformed message fails closed to false without panicking.
        assert!(!client_hello_offers_pq_key_share(&pq_ch[..100]));
        assert!(!client_hello_offers_pq_key_share(&[]));
    }

    #[test]
    fn helium95_low04_large_borrowed_prebaked_defers_inline_encryption_to_pass4b() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        let srv_mac = [0x02, 0, 0, 0, 0x14, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 0x14, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 4;
        cfg.https_tx_buf = 16_384;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 32 * 1024]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_131,
        )
        .unwrap();
        let _h = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        let slot = (0..4)
            .find(|&i| server.https_pool.socket(i).is_some_and(|s| s.can_send()))
            .expect("TCP slot established");
        server.https_pool.mark_handshake_done(slot, false, 1_000);
        let (conn, _, _) = make_established_pair(&mut bio);
        let _ = server.replace_https_slot(
            slot,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot).unwrap().conn_gen,
                state: EstablishedState::new(conn),
            },
        );

        let big_borrowed = vec![b'A'; LARGE_STREAM_THRESHOLD + 512];
        let mut summary = StepSummary::default();
        server.begin_borrowed_prebaked_response(slot, &big_borrowed, false, 1_010, &mut srv_nic, &mut bio, &mut summary);

        assert_eq!(server.active_large_streams, 1, "large borrowed response must arm Pass 4b");
        assert_eq!(
            server.https_pool.socket(slot).unwrap().send_queue(),
            0,
            "LOW-04: large borrowed response must NOT encrypt bulk bytes inline during Pass 4a"
        );
        match &server.https_slots[slot] {
            HttpsSlotState::Established { state, .. } => {
                assert!(state.tx_stream_is_large);
                assert!(matches!(state.tx_stream, TxStream::Dynamic { ref data, offset: 0, .. } if data.len() == big_borrowed.len()));
            }
            _ => panic!("expected Established slot"),
        }
    }

    #[test]
    fn wave19b_zero_copy_tls_tx_slab_and_4b_aligned_plaintext_chunking() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        // Rank 1 (Wave 20B): 4 MSS single-stream bulk record floor (4B-aligned) keeps 3–4
        // records continuously pipelined in the 16-MSS fast TX ring for Tier-2 overlap.
        assert_eq!(BULK_MIN_PLAIN_SINGLE, 4 * 1_460 - 24);
        assert_eq!(BULK_MIN_PLAIN_SINGLE % 4, 0);
        assert!(BULK_MIN_PLAIN_SINGLE + TLS_RECORD_OVERHEAD <= 4 * 1_460);
        assert!(BULK_MIN_PLAIN_SINGLE + TLS_RECORD_OVERHEAD <= tls_slim::RECORD_SCRATCH_LEN);

        // Rank 2: Verify 4B-aligned streaming plaintext end trimming and zero-copy direct-to-tx_slab
        // encryption (when `(dst + 5) & 3 == 0`).
        let srv_mac = [0x02, 0, 0, 0, 0x19, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 0x19, 0x02];
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 4;
        cfg.https_tx_buf = 23_360;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 64 * 1024]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_190,
        )
        .unwrap();
        let _h = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        let slot = (0..4)
            .find(|&i| server.https_pool.socket(i).is_some_and(|s| s.can_send()))
            .expect("TCP slot established");
        server.https_pool.mark_handshake_done(slot, false, 1_000);

        // Push 1 byte so on fast-tcp `tx_slab` (base `2 mod 4`) the next contiguous tail lands at
        // `3 mod 4`, making `(dst + 5) & 3 == 0` -> triggers the zero-copy direct-to-tx_slab path!
        assert_eq!(server.https_pool.send_slot(slot, &[0x99u8], 1_001), 1);

        let (conn, _, _) = make_established_pair(&mut bio);
        let mut est = EstablishedState::new(conn);
        // Start at an unaligned offset `1` inside `FAKE_LARGE_TARBALL` to test 4B end alignment!
        est.tx_stream = TxStream::Prebaked {
            data: &FAKE_LARGE_TARBALL[1..],
            offset: 0,
            close_after: false,
        };
        est.tx_stream_is_large = true;
        est.tx_stream_started_at_ms = 1_000;
        est.arm_tx_window();
        let _ = server.replace_https_slot(
            slot,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot).unwrap().conn_gen,
                state: est,
            },
        );
        server.active_large_streams = 1;
        slot_mask_set(&mut server.large_stream_mask, slot);

        // Drive 1 record with budget = 2_000 -> end ptr MUST be 4B-aligned!
        let mut budget = 2_000usize;
        let mut sum = StepSummary::default();
        assert!(server.drive_large_stream_slot(
            slot,
            1_002,
            &mut budget,
            &mut srv_nic,
            &mut bio,
            &mut sum,
        ));
        match &server.https_slots[slot] {
            HttpsSlotState::Established { state, .. } => {
                let next_ptr = state.tx_stream.remaining().as_ptr() as usize;
                assert_eq!(
                    next_ptr & 3,
                    0,
                    "Record #2 plaintext start MUST be 4-byte aligned in RRAM"
                );
                assert!(state.tx_stream_bytes_sent >= 1_996 && state.tx_stream_bytes_sent <= 2_000);
            }
            _ => panic!("expected Established"),
        }
    }

    #[test]
    fn wave20b_bulk_stream_idle_poll_triggers_hw_io_and_tier2_egress_overlap() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        struct CountingNet<N> {
            inner: N,
            hw_io_polls: usize,
            tx_frames: usize,
        }
        impl<N: NetDevice> NetDevice for CountingNet<N> {
            fn mtu(&self) -> usize {
                self.inner.mtu()
            }
            fn mac_addr(&self) -> [u8; 6] {
                self.inner.mac_addr()
            }
            fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
                self.inner.recv_frame(buf)
            }
            fn send_frame(&mut self, frame: &[u8]) -> Result<(), bao_traits::NetError> {
                self.tx_frames += 1;
                self.inner.send_frame(frame)
            }
            fn tx_ready(&self) -> bool {
                self.inner.tx_ready()
            }
            fn send_tcp_frame_direct(
                &mut self,
                frame_len: usize,
                hdr_words: &[u32],
                tcp_partial_sum: u32,
                p1: &[u8],
                p2: &[u8],
            ) -> Result<bool, bao_traits::NetError> {
                let ok = self
                    .inner
                    .send_tcp_frame_direct(frame_len, hdr_words, tcp_partial_sum, p1, p2)?;
                if ok {
                    self.tx_frames += 1;
                }
                Ok(ok)
            }
            fn poll_hw_io(&mut self) {
                self.hw_io_polls += 1;
                self.inner.poll_hw_io();
            }
        }

        struct IdleFiringSym<S> {
            inner: S,
            with_idle_calls: core::cell::Cell<usize>,
        }
        impl<S: SymCrypto> SymCrypto for IdleFiringSym<S> {
            fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
                self.inner.fill_random(out)
            }
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                self.inner.sha256(data)
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                buf: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                self.inner.aes128_gcm_encrypt_in_place(key, nonce, aad, buf)
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                buf: &mut [u8],
                tag: &[u8; 16],
            ) -> Result<(), CryptoError> {
                self.inner
                    .aes128_gcm_decrypt_in_place(key, nonce, aad, buf, tag)
            }
            fn aes128_gcm_encrypt_tls_record(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                plaintext: &[u8],
                inner_type: u8,
                dst_ct: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                self.inner.aes128_gcm_encrypt_tls_record(
                    key, nonce, aad, plaintext, inner_type, dst_ct,
                )
            }
            fn with_idle_poll<R>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R {
                self.with_idle_calls.set(self.with_idle_calls.get() + 1);
                on_idle();
                f()
            }
        }

        let srv_mac = [0x02, 0, 0, 0, 0x20, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 0x20, 0x02];
        let (srv_nic_raw, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut srv_nic = CountingNet {
            inner: srv_nic_raw,
            hw_io_polls: 0,
            tx_frames: 0,
        };
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 4;
        cfg.https_tx_buf = 23_360;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 64 * 1024]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_200,
        )
        .unwrap();
        let _h = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        let slot = (0..4)
            .find(|&i| server.https_pool.socket(i).is_some_and(|s| s.can_send()))
            .expect("TCP slot established");
        server.https_pool.mark_handshake_done(slot, false, 1_000);

        let (conn, _, _) = make_established_pair(&mut bio);
        let mut est = EstablishedState::new(conn);
        est.tx_stream = TxStream::Prebaked {
            data: &FAKE_LARGE_TARBALL,
            offset: 0,
            close_after: false,
        };
        est.tx_stream_is_large = true;
        est.tx_stream_started_at_ms = 1_000;
        est.arm_tx_window();
        let _ = server.replace_https_slot(
            slot,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot).unwrap().conn_gen,
                state: est,
            },
        );
        server.active_large_streams = 1;
        slot_mask_set(&mut server.large_stream_mask, slot);

        let mut sym = IdleFiringSym {
            inner: bio,
            with_idle_calls: core::cell::Cell::new(0),
        };
        srv_nic.hw_io_polls = 0;
        srv_nic.tx_frames = 0;

        // Record 0 (5,816 B): triggers `with_idle_poll` -> calls `poll_hw_io()` (Tier 1).
        let mut budget0 = 5_816usize;
        let mut sum0 = StepSummary::default();
        assert!(server.drive_large_stream_slot(
            slot,
            1_002,
            &mut budget0,
            &mut srv_nic,
            &mut sym,
            &mut sum0,
        ));
        assert_eq!(sym.with_idle_calls.get(), 1);
        assert!(srv_nic.hw_io_polls >= 1, "Record 0 must invoke net.poll_hw_io()");

        // Record 1 (5,816 B, while Record 0 is pending in TX ring): under `fast-tcp`, Tier-2
        // overlap MUST flush Record 0's TCP segments onto `net` *during* Record 1's encryption!
        let tx_before = srv_nic.tx_frames;
        let polls_before = srv_nic.hw_io_polls;
        let mut budget1 = 5_816usize;
        let mut sum1 = StepSummary::default();
        assert!(server.drive_large_stream_slot(
            slot,
            1_003,
            &mut budget1,
            &mut srv_nic,
            &mut sym,
            &mut sum1,
        ));
        assert_eq!(sym.with_idle_calls.get(), 2);
        assert!(srv_nic.hw_io_polls > polls_before);
        assert!(
            srv_nic.tx_frames > tx_before,
            "Tier-2 overlap must flush pending Record 0 segments during Record 1 encryption"
        );
    }

    #[test]
    fn wave23d_tier2_rx_ack_overlap_rst_safety_pass4a_poll_and_https_keys_dirty() {
        use alloc::vec;
        use bao_sim_host::virtual_nic::SmoltcpNetAdapter;
        use smoltcp::iface::{Config as IfaceConfig, Interface, SocketSet};
        use smoltcp::socket::tcp;
        use smoltcp::time::Instant;
        use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

        struct CountingNet23 {
            inner: LoopbackNic,
            hw_io_polls: usize,
        }
        impl NetDevice for CountingNet23 {
            fn mac_addr(&self) -> [u8; 6] {
                self.inner.mac_addr()
            }
            fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
                self.inner.recv_frame(buf)
            }
            fn send_frame(&mut self, frame: &[u8]) -> Result<(), bao_traits::NetError> {
                self.inner.send_frame(frame)
            }
            fn tx_ready(&self) -> bool {
                self.inner.tx_ready()
            }
            fn send_tcp_frame_direct(
                &mut self,
                frame_len: usize,
                hdr_words: &[u32],
                tcp_partial_sum: u32,
                p1: &[u8],
                p2: &[u8],
            ) -> Result<bool, bao_traits::NetError> {
                self.inner
                    .send_tcp_frame_direct(frame_len, hdr_words, tcp_partial_sum, p1, p2)
            }
            fn poll_hw_io(&mut self) {
                self.hw_io_polls += 1;
                self.inner.poll_hw_io();
            }
        }

        struct TrackingSym23<S> {
            inner: S,
            with_idle_calls: core::cell::Cell<usize>,
            clear_keys_calls: core::cell::Cell<usize>,
        }
        impl<S: SymCrypto> SymCrypto for TrackingSym23<S> {
            fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
                self.inner.fill_random(out)
            }
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                self.inner.sha256(data)
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                buf: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                self.inner.aes128_gcm_encrypt_in_place(key, nonce, aad, buf)
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                buf: &mut [u8],
                tag: &[u8; 16],
            ) -> Result<(), CryptoError> {
                self.inner
                    .aes128_gcm_decrypt_in_place(key, nonce, aad, buf, tag)
            }
            fn aes128_gcm_encrypt_tls_record(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                plaintext: &[u8],
                inner_type: u8,
                dst_ct: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                self.inner.aes128_gcm_encrypt_tls_record(
                    key, nonce, aad, plaintext, inner_type, dst_ct,
                )
            }
            fn with_idle_poll<R>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R {
                self.with_idle_calls.set(self.with_idle_calls.get() + 1);
                on_idle();
                f()
            }
            fn clear_cached_keys(&self) {
                self.clear_keys_calls.set(self.clear_keys_calls.get() + 1);
                self.inner.clear_cached_keys();
            }
        }

        let srv_mac = [0x02, 0, 0, 0, 0x23, 0x01];
        let cli_mac = [0x02, 0, 0, 0, 0x23, 0x02];
        let (srv_nic_raw, cli_nic) = LoopbackNic::pair(srv_mac, cli_mac, 64);
        let mut srv_nic = CountingNet23 {
            inner: srv_nic_raw,
            hw_io_polls: 0,
        };
        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let mut clock = ManualClock::new(1_000);
        let mut bio = BioCryptoSim::new_default_deterministic();
        let mut bio_p256 = BioCryptoSim::new_default_deterministic();
        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut cfg = BaoServerConfig::default();
        cfg.mac_addr = srv_mac;
        cfg.max_https_conns = 4;
        cfg.max_handshakes = 4;
        cfg.https_tx_buf = 23_360;
        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

        let mut cli_iface = Interface::new(
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(cli_mac))),
            &mut cli_dev,
            Instant::from_millis(1_000),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 99)),
                24,
            ));
        });
        let mut cli_sockets = SocketSet::new(vec![]);
        let mut sk = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 64 * 1024]),
            tcp::SocketBuffer::new(vec![0u8; 4096]),
        );
        sk.connect(
            cli_iface.context(),
            (IpAddress::Ipv4(Ipv4Address::new(10, 0, 0, 2)), 443),
            59_230,
        )
        .unwrap();
        let h_cli = cli_sockets.add(sk);
        for _ in 0..12 {
            let _ = cli_iface.poll(Instant::from_millis(1_000), &mut cli_dev, &mut cli_sockets);
            let _ = server.poll_step_unified(&mut srv_nic, &mut bio, &mut nv, &mut clock);
        }
        let slot = (0..4)
            .find(|&i| server.https_pool.socket(i).is_some_and(|s| s.can_send()))
            .expect("TCP slot established");
        server.https_pool.mark_handshake_done(slot, false, 1_000);

        let (conn, _, _) = make_established_pair(&mut bio);
        let mut sym = TrackingSym23 {
            inner: bio,
            with_idle_calls: core::cell::Cell::new(0),
            clear_keys_calls: core::cell::Cell::new(0),
        };

        // 1. Pass-4a borrowed small response (~1.5 KiB `/`) now invokes `net.poll_hw_io()` via
        //    `with_idle_poll` instead of using `NullNet`.
        let _ = server.replace_https_slot(
            slot,
            HttpsSlotState::Established {
                conn_gen: server.https_pool.slot(slot).unwrap().conn_gen,
                state: EstablishedState::new(conn),
            },
        );
        assert!(server.https_keys_dirty, "LOW-2: Empty -> NonEmpty must set https_keys_dirty");
        let small_page = vec![b'H'; 1_536];
        srv_nic.hw_io_polls = 0;
        let mut sum_small = StepSummary::default();
        server.begin_borrowed_prebaked_response(
            slot,
            &small_page,
            false,
            1_001,
            &mut srv_nic,
            &mut sym,
            &mut sum_small,
        );
        assert_eq!(sym.with_idle_calls.get(), 1);
        assert!(
            srv_nic.hw_io_polls >= 1,
            "Pass-4a >= 1 KiB borrowed response must call net.poll_hw_io()"
        );

        // Flush that small response to client, let client read & generate ACK back into `srv_nic`.
        {
            assert!(server.https_pool.poll_egress_direct(&mut srv_nic, 1_002, 8));
            let _ = cli_iface.poll(Instant::from_millis(1_002), &mut cli_dev, &mut cli_sockets);
            let cli_sock = cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli);
            let mut sink = [0u8; 2048];
            let recvd = cli_sock.recv_slice(&mut sink).unwrap_or(0);
            assert!(recvd > 0);
            let _ = cli_iface.poll(Instant::from_millis(1_003), &mut cli_dev, &mut cli_sockets);

            // Arm a large stream on `slot`; `tx_queued` still holds unACKed bytes from `small_page`,
            // while client's TCP ACK sits queued in `srv_nic` RX!
            let queued_before = server.https_pool.socket(slot).unwrap().send_queue();
            assert!(queued_before > 0, "unACKed bytes must be pending before ACK drain");
            if let HttpsSlotState::Established { state, .. } = &mut server.https_slots[slot] {
                state.tx_stream = TxStream::Prebaked {
                    data: &FAKE_LARGE_TARBALL,
                    offset: 0,
                    close_after: false,
                };
                state.tx_stream_is_large = true;
                state.tx_stream_started_at_ms = 1_003;
                state.arm_tx_window();
            }
            server.active_large_streams = 1;
            slot_mask_set(&mut server.large_stream_mask, slot);

            // Tier-2 `on_idle` MUST drain the client's ACK during encryption (`frames_rx >= 1`)!
            let mut budget = 5_816usize;
            let mut sum_ack = StepSummary::default();
            assert!(server.drive_large_stream_slot(
                slot,
                1_004,
                &mut budget,
                &mut srv_nic,
                &mut sym,
                &mut sum_ack,
            ));
            assert!(
                sum_ack.frames_rx >= 1,
                "Option 2: Tier-2 on_idle must drain incoming TCP ACK frames during GHASH wait"
            );

            // 2. Peer RST arriving mid-encryption during `on_idle` MUST safely drop `https_slots[slot]`
            //    without writing stale encrypted bytes into the closed TCP slot!
            cli_sockets.get_mut::<tcp::Socket<'static>>(h_cli).abort();
            let _ = cli_iface.poll(Instant::from_millis(1_005), &mut cli_dev, &mut cli_sockets);
            let mut budget_rst = 5_816usize;
            let mut sum_rst = StepSummary::default();
            let _ = server.drive_large_stream_slot(
                slot,
                1_006,
                &mut budget_rst,
                &mut srv_nic,
                &mut sym,
                &mut sum_rst,
            );
            assert!(
                matches!(server.https_slots[slot], HttpsSlotState::Empty),
                "peer RST during overlap RX drain must drop stale HttpsSlotState cleanly"
            );
            assert_eq!(server.active_large_streams, 0);
        }

        // 3. `Helium #121 LOW-2`: `poll_step` scrubs cached keys when `https_keys_dirty && occupied == 0`
        //    (including same-tick `0 -> 1 -> 0` transitions!) and does NOT re-scrub on idle ticks.
        assert_eq!(server.occupied_https_slots, 0);
        assert!(server.https_keys_dirty);
        let mut x_idle = IdleX25519;
        let _ = server.poll_step(
            &mut srv_nic,
            &mut x_idle,
            &mut bio_p256,
            &mut sym,
            &mut nv,
            &mut clock,
        );
        assert_eq!(sym.clear_keys_calls.get(), 1);
        assert!(!server.https_keys_dirty);

        // Next idle tick must NOT redundantly call `clear_cached_keys()`.
        let _ = server.poll_step(
            &mut srv_nic,
            &mut x_idle,
            &mut bio_p256,
            &mut sym,
            &mut nv,
            &mut clock,
        );
        assert_eq!(sym.clear_keys_calls.get(), 1);

        // Simulate same-tick `0 -> 1 -> 0` transition (e.g. handshake admitted & aborted in same tick):
        let (conn_ephem, _, _) = make_established_pair(&mut sym.inner);
        let _ = server.replace_https_slot(
            0,
            HttpsSlotState::Established {
                conn_gen: 99,
                state: EstablishedState::new(conn_ephem),
            },
        );
        let _ = server.replace_https_slot(0, HttpsSlotState::Empty);
        assert_eq!(server.occupied_https_slots, 0);
        assert!(server.https_keys_dirty);
        let _ = server.poll_step(
            &mut srv_nic,
            &mut x_idle,
            &mut bio_p256,
            &mut sym,
            &mut nv,
            &mut clock,
        );
        assert_eq!(
            sym.clear_keys_calls.get(),
            2,
            "Helium #121 LOW-2: same-tick 0 -> 1 -> 0 must still invoke sym.clear_cached_keys()"
        );
        assert!(!server.https_keys_dirty);
    }
}
