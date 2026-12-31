#![no_std]
#![forbid(unsafe_code)]
//! Minimal open-source `#![no_std]` + `alloc` outbound ACME v2 transport for Baochip-1x (`bao-httpd`).
//!
//! Built strictly from battle-tested open-source `#![no_std]` crates — ZERO hand-rolled DNS,
//! ZERO hand-rolled X.509, ZERO hand-rolled TLS, ZERO RSA, ZERO `unsafe`:
//! - **DNS**: `smoltcp::socket::dns::Socket` (`features = ["socket-dns"]`)
//! - **TLS 1.3 + X.509**: `rustls` 0.23 (`UnbufferedClientConnection`) + `rustls-webpki` 0.103
//!   with minimal ECDSA P-384/SHA-384 (`p384`) + P-256/SHA-256 (`p256`) + `TLS13_AES_128_GCM_SHA256`
//!   pinned to `ISRG Root X2` (543 B DER, covers Let's Encrypt Staging + Production).
//! - **HTTP/1.1**: minimal RFC 8555 ACME glue (`GET`/`HEAD`/`POST`, `Content-Length`, `chunked`,
//!   `Replay-Nonce`, `Location`, `Retry-After`, `Date`) supporting both `https://` and `http://`.
//! - **SNTP v4**: tiny 48-byte UDP exchange via `smoltcp::socket::udp::Socket` + `acme_min::sntp`
//!   plus automatic HTTP `Date:` fallback.

extern crate alloc;

pub mod http;
mod p384_verify;
pub mod tls_client;
pub mod tls_provider;

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use acme_min::sntp::sync_clock_from_trusted_http_date_with_floor;
use acme_min::{
    AcmeHttpRequest, AcmeHttpResponse, MAX_BACKWARD_STEP_SECS,
    MAX_SANE_UNIX_SECS, MIN_SANE_UNIX_SECS, SNTP_PACKET_LEN, SNTP_PORT, SntpError, SntpTimestamp,
    build_request, parse_response, validate_clock_resync, validate_clock_update,
};
use bao_server::{AcmeDriverEvent, BaoWebServer, FrameQueue, MAX_FRAME_LEN};
use bao_traits::{AsyncP256Sign, Clock, HttpMethod, NetDevice, NetError, NvStore, SymCrypto};
use smoltcp::iface::{Config as IfaceConfig, Interface, SocketHandle, SocketSet, SocketStorage};
use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::dns::{self, GetQueryResultError, QueryHandle};
use smoltcp::socket::{tcp, udp};
use smoltcp::time::Instant;
use smoltcp::wire::{
    DnsQueryType, EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

pub use http::{
    HttpError, HttpResponseParser, MAX_HTTP_BODY_BYTES, MAX_HTTP_HEADER_BYTES,
    MAX_HTTP_INTERIM_RESPONSES, MAX_HTTP_TRAILER_BYTES, OwnedHttpResponse, ParsedUrl,
    format_acme_http1, parse_ipv4_literal,
};
pub use tls_client::{
    BoundedChainServerVerifier, ISRG_ROOT_X2_DER, MAX_CERT_CHAIN_LEN, MAX_SINGLE_CERT_DER_BYTES,
    MAX_TLS_APP_RX_BYTES, TlsClient, TlsClientError, TlsIoStatus, TrustAnchors,
};
pub use tls_provider::{
    SymCryptoMutex, acme_crypto_provider, clear_sym_crypto, clear_sym_crypto_lock_free,
    is_sym_crypto_registered,
    register_shared_sym_crypto, register_sym_crypto,
};

/// Default timeout (10 s) for DNS, SNTP, TCP connect, TLS 1.3 handshake, and HTTP exchange.
pub const DEFAULT_OUTBOUND_TIMEOUT_MS: u64 = 10_000;
/// Fallback Unix timestamp (2026-12-26 UTC) used ONLY as an explicit degraded fallback when
/// UDP/123 SNTP is blocked on the network, after waiting [`SNTP_INITIAL_WAIT_MS`] and when
/// [`AcmeNetConfig::require_sntp_before_tls`] is `false` (`XAUD-02-R2-02`).
///
/// At runtime [`AcmeNetRunner::fallback_floor_unix_secs`] is monotonically advanced from any
/// persisted `CertBundle.not_before` and from TLS-1.3-authenticated HTTPS `Date:` headers so
/// it never regresses behind previously verified real-world time.
pub const DEFAULT_FALLBACK_UNIX_SECS: u64 = 1_798_270_000;
/// Default local UDP port for SNTP v4.
pub const DEFAULT_LOCAL_SNTP_PORT: u16 = 49_200;
/// Default local ephemeral TCP port range `[49201, 49999]` for outbound ACME & self-check sockets.
pub const DEFAULT_LOCAL_TCP_PORT_MIN: u16 = 49_201;
pub const DEFAULT_LOCAL_TCP_PORT_MAX: u16 = 49_999;
/// Default primary Cloudflare public NTP server IPv4 (`162.159.200.1:123`).
pub const DEFAULT_SNTP_IPV4: [u8; 4] = [162, 159, 200, 1];
/// Default secondary Cloudflare public NTP server IPv4 (`162.159.200.123:123`) used for
/// 2-server initial-boot SNTP consensus and failover rotation (`XAUD-02-R2-01`).
pub const DEFAULT_SNTP_SECONDARY_IPV4: [u8; 4] = [162, 159, 200, 123];
/// Maximum skew (30 s) permitted between 2 independent NTP servers during initial boot SNTP
/// quorum (`XAUD-02-R2-01`).
pub const SNTP_INITIAL_AGREEMENT_SECS: u64 = 30;
/// Maximum duration (12 s, `> 2 * 5 s` per-peer SNTP timeout) outbound ACME HTTPS is deferred
/// on boot while waiting for initial 2-server SNTP wall-clock sync (`XAUD-02-R3-01`).
pub const SNTP_INITIAL_WAIT_MS: u64 = 12_000;
/// SNTP UDP retransmit interval (1 s).
const SNTP_RETRANSMIT_MS: u64 = 1_000;
/// Minimum interval (250 ms) between standalone SNTP retry kicks inside `drive_server`.
const SNTP_STANDALONE_RETRY_COOLDOWN_MS: u64 = 250;
/// Minimum interval (60 s) between untrusted TLS certificate time-error SNTP resyncs (`HIGH-1`).
pub const UNTRUSTED_TLS_RESYNC_COOLDOWN_MS: u64 = 60_000;
/// Maximum untrusted TLS certificate time-error SNTP resyncs permitted prior to TLS clock trust (`HIGH-1`).
pub const MAX_UNTRUSTED_TLS_RESYNC_ATTEMPTS: u8 = 4;
/// Maximum forward or backward step (5 minutes) accepted from unauthenticated UDP/123 SNTP once
/// the wall clock has been anchored by a TLS-1.3-authenticated HTTPS `Date:` header (`Audit #77`).
pub const MAX_POST_TLS_SNTP_STEP_SECS: u64 = 300;
/// Hard cap on buffered inbound TLS ciphertext before decryption (`MED-3`).
const MAX_TLS_RX_CIPHER_BYTES: usize = 18_432;
/// Idle polling interval (`100 ms` = 10 Hz) when [`AcmeNetRunner::is_idle`] is `true` and
/// no inbound frames are queued on the outbound `NetDevice` (`OPT-2.5`).
pub const IDLE_POLL_INTERVAL_MS: u64 = 100;

/// Compact `smoltcp` socket buffer sizing (~10 KiB total steady-state socket RAM).
pub const UDP_RX_BUF_BYTES: usize = 256;
pub const UDP_TX_BUF_BYTES: usize = 256;
pub const TCP_RX_BUF_BYTES: usize = 4_096;
pub const TCP_TX_BUF_BYTES: usize = 2_048;

/// Target SNTP v4 server (IPv4 literal or DNS hostname).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SntpTarget {
    Ip([u8; 4], u16),
    Host(String, u16),
}

impl Default for SntpTarget {
    fn default() -> Self {
        Self::Ip(DEFAULT_SNTP_IPV4, SNTP_PORT)
    }
}

/// Outbound transport error surfaced by [`AcmeNetRunner`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AcmeNetError {
    Busy,
    /// Caller failed to supply non-zero hardware TRNG entropy (`NET-01` / `F-16`).
    UnseededRng,
    /// Invalid configuration (e.g. `local_tcp_port_min == 0` or `min > max`, `LOW-4`).
    InvalidConfig,
    InvalidUrl,
    /// CA-supplied URL downgraded from `https://` or crossed the pinned HTTPS origin (`F-15`).
    OriginMismatch,
    DnsFailed,
    DnsTimedOut,
    TcpConnectFailed,
    TcpClosed,
    Tls(TlsClientError),
    Http(HttpError),
    /// Outbound HTTPS blocked because wall clock is unsynced and
    /// `AcmeNetConfig::require_sntp_before_tls` is enabled (`XAUD-02-R2-02`).
    ClockUnsynced,
    TimedOut,
}

impl From<TlsClientError> for AcmeNetError {
    fn from(e: TlsClientError) -> Self {
        Self::Tls(e)
    }
}

impl From<HttpError> for AcmeNetError {
    fn from(e: HttpError) -> Self {
        Self::Http(e)
    }
}

/// Configuration for [`AcmeNetRunner`].
#[derive(Debug, Clone)]
pub struct AcmeNetConfig {
    /// Required caller-supplied TRNG seed for `smoltcp` `IfaceConfig::random_seed` (`NET-01`).
    /// Must be non-zero (never derived from `now_ms ^ mac`).
    pub random_seed: u64,
    pub mac_addr: [u8; 6],
    pub ipv4_addr: [u8; 4],
    pub prefix_len: u8,
    pub gateway_ipv4: Option<[u8; 4]>,
    pub dns_servers: Vec<[u8; 4]>,
    pub sntp_target: SntpTarget,
    /// Optional secondary SNTP targets used for 2-server initial-boot agreement (`<= 30 s`)
    /// and server rotation after an untrusted TLS certificate time error (`XAUD-02-R2-01`).
    ///
    /// When empty and `sntp_target` is the default `162.159.200.1:123`, [`AcmeNetRunner`]
    /// automatically pairs it with [`DEFAULT_SNTP_SECONDARY_IPV4`] (`162.159.200.123:123`).
    pub sntp_fallback_targets: Vec<SntpTarget>,
    pub trust_anchors: TrustAnchors,
    pub timeout_ms: u64,
    pub fallback_unix_secs: u64,
    /// If `true` (default, `XAUD-02-R3-01`), outbound `https://` ACME requests fail closed with
    /// [`AcmeNetError::ClockUnsynced`] whenever wall-clock time is unsynced (`None` or
    /// `< MIN_SANE_UNIX_SECS`), never falling back to `fallback_floor_unix_secs` even after
    /// `sntp_initial_wait_ms`.
    ///
    /// Callers in UDP/123-blocked offline test harnesses may explicitly opt into `false` to
    /// degrade to `fallback_floor_unix_secs` after `sntp_initial_wait_ms`.
    pub require_sntp_before_tls: bool,
    /// If `false` (default, `Audit #77`), outbound plain `http://` ACME requests are rejected
    /// with [`AcmeNetError::OriginMismatch`]; only `https://` is permitted.
    ///
    /// On bare-metal targets (`target_os = "none"`), plain `http://` is compile-time disabled
    /// unless the `insecure-http` Cargo feature is explicitly enabled. Local host mock-CA test
    /// harnesses may opt in by setting `allow_insecure_http = true`.
    pub allow_insecure_http: bool,
    /// If `false` (default, `Audit #66 MED-01`), unauthenticated plain-HTTP `Date:` headers are
    /// NEVER trusted to bootstrap wall-clock time; only TLS-1.3-authenticated HTTPS `Date:`
    /// responses (`self.last_http_via_tls == true`) may sync the clock.
    ///
    /// Local plain-HTTP mock-CA test harnesses may explicitly set `true` to opt into
    /// unsynced plain-HTTP `Date:` bootstrap.
    pub allow_insecure_http_date_fallback: bool,
    /// Duration (ms) `drive_server` waits for initial SNTP sync before opening outbound ACME
    /// HTTPS when the wall clock is unsynced (default: [`SNTP_INITIAL_WAIT_MS`] = `12_000 ms`).
    pub sntp_initial_wait_ms: u64,
    pub local_sntp_port: u16,
    pub local_tcp_port_min: u16,
    pub local_tcp_port_max: u16,
    /// Set `true` when sharing a `NetDevice` with `BaoWebServer` so only the server sends ARP replies.
    pub suppress_arp_reply: bool,
}

impl AcmeNetConfig {
    /// Construct a default configuration with a mandatory caller-supplied TRNG `random_seed`.
    pub fn new(random_seed: u64) -> Self {
        Self {
            random_seed,
            mac_addr: [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01],
            ipv4_addr: [10, 77, 0, 2],
            prefix_len: 24,
            gateway_ipv4: Some([10, 77, 0, 1]),
            dns_servers: vec![[10, 77, 0, 1]],
            sntp_target: SntpTarget::default(),
            sntp_fallback_targets: Vec::new(),
            trust_anchors: TrustAnchors::isrg_x2(),
            timeout_ms: DEFAULT_OUTBOUND_TIMEOUT_MS,
            fallback_unix_secs: DEFAULT_FALLBACK_UNIX_SECS,
            require_sntp_before_tls: true,
            allow_insecure_http: false,
            allow_insecure_http_date_fallback: false,
            sntp_initial_wait_ms: SNTP_INITIAL_WAIT_MS,
            local_sntp_port: DEFAULT_LOCAL_SNTP_PORT,
            local_tcp_port_min: DEFAULT_LOCAL_TCP_PORT_MIN,
            local_tcp_port_max: DEFAULT_LOCAL_TCP_PORT_MAX,
            suppress_arp_reply: false,
        }
    }

    /// Construct a default configuration seeding `random_seed` directly from [`SymCrypto`].
    pub fn from_sym<S: SymCrypto>(sym: &mut S) -> Result<Self, AcmeNetError> {
        let mut bytes = [0u8; 8];
        sym.fill_random(&mut bytes)
            .map_err(|_| AcmeNetError::UnseededRng)?;
        let seed = u64::from_le_bytes(bytes);
        if seed == 0 {
            return Err(AcmeNetError::UnseededRng);
        }
        Ok(Self::new(seed))
    }
}

/// SNTP polling event from [`AcmeNetRunner::poll_step`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SntpEvent {
    Idle,
    InProgress,
    RawReply([u8; SNTP_PACKET_LEN]),
    Synced(SntpTimestamp),
    Failed(SntpError),
    TimedOut,
}

/// Result of one non-blocking [`AcmeNetRunner::poll_step`] tick.
#[derive(Debug)]
pub struct PollStep {
    pub sntp: SntpEvent,
    pub http: Option<Result<OwnedHttpResponse, AcmeNetError>>,
    pub made_progress: bool,
}

/// Summary of one non-blocking [`AcmeNetRunner::drive_server`] tick.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcmeNetStep {
    pub acme_event: AcmeDriverEvent,
    pub sntp_synced: Option<SntpTimestamp>,
    pub sntp_err: Option<SntpError>,
    pub http_delivered: bool,
    pub http_transport_err: Option<AcmeNetError>,
    pub made_progress: bool,
}

impl AcmeNetStep {
    #[inline]
    pub const fn idle() -> Self {
        Self {
            acme_event: AcmeDriverEvent::Idle,
            sntp_synced: None,
            sntp_err: None,
            http_delivered: false,
            http_transport_err: None,
            made_progress: false,
        }
    }
}

// ---------------------------------------------------------------------------
// Internal Job State Machines
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum SntpPeer {
    Ip([u8; 4], u16),
    Host(String, u16),
}

struct ActiveSntp {
    server_ip: [u8; 4],
    server_port: u16,
    packet: [u8; SNTP_PACKET_LEN],
    uses_prebuilt_cookie: bool,
    started_ms: u64,
    last_tx_ms: Option<u64>,
    timeout_ms: u64,
}

enum SntpStage {
    WaitingDns {
        query: QueryHandle,
        port: u16,
        started_ms: u64,
        timeout_ms: u64,
    },
    Active(ActiveSntp),
}

struct FirstSntpSample {
    server_ip: [u8; 4],
    ts: SntpTimestamp,
    raw_pkt: [u8; SNTP_PACKET_LEN],
    uses_prebuilt_cookie: bool,
}

struct SntpJobMeta {
    standalone: bool,
    prebuilt_packet: [u8; SNTP_PACKET_LEN],
    remaining_peers: Vec<SntpPeer>,
    first_sample: Option<FirstSntpSample>,
}

struct SntpJob {
    meta: SntpJobMeta,
    stage: SntpStage,
}

struct ActiveHttp {
    req_wire: Vec<u8>,
    req_sent: usize,
    tls: Option<TlsClient>,
    rx_cipher: Vec<u8>,
    tx_cipher: Vec<u8>,
    app_rx: Vec<u8>,
    parser: HttpResponseParser,
    started_ms: u64,
    connected: bool,
}

enum TcpJob {
    HttpWaitingDns {
        method: HttpMethod,
        req_wire: Vec<u8>,
        url: ParsedUrl,
        query: QueryHandle,
        started_ms: u64,
    },
    HttpActive(Box<ActiveHttp>),
}

enum DnsPoll {
    Pending,
    Resolved([u8; 4]),
    Failed,
    TimedOut,
}

enum DnsPollAll {
    Pending,
    Resolved(Vec<[u8; 4]>),
    Failed,
    TimedOut,
}

/// Unified `#![no_std]` outbound ACME + DNS (`smoltcp::socket::dns`) + SNTP runner.
pub struct AcmeNetRunner {
    config: AcmeNetConfig,
    iface: Interface,
    sockets: SocketSet<'static>,
    dns_handle: SocketHandle,
    udp_handle: SocketHandle,
    tcp_handle: SocketHandle,
    rx_buf: Box<[u8; MAX_FRAME_LEN]>,
    tx_buf: Box<[u8; MAX_FRAME_LEN]>,
    next_tcp_port: u16,
    sntp_job: Option<SntpJob>,
    tcp_job: Option<TcpJob>,
    /// Cached `Arc<rustls::ClientConfig>` + live time anchor reused across ACME HTTPS requests (`Helium #93 R1`).
    cached_tls_config: Option<tls_client::CachedTlsConfig>,
    /// Pinned ACME origin `(use_tls, lowercase_host, port)` (`F-15` / `Audit #77`).
    pinned_origin: Option<(bool, String, u16)>,
    /// True if `pinned_origin` was permanently set from config/caller rather than auto-pinned per run.
    pinned_origin_static: bool,
    /// True if the most recently completed HTTP response arrived over a verified TLS 1.3 connection.
    last_http_via_tls: bool,
    /// Monotonically advancing fallback floor (`[MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS]`)
    /// advanced from persisted cert `notBefore` and TLS-authenticated HTTPS `Date:` (`XAUD-02-03`).
    /// Used ONLY as an explicit degraded fallback after `sntp_initial_wait_ms` when UDP/123 is
    /// blocked and `config.require_sntp_before_tls == false` (`XAUD-02-R2-02`).
    fallback_floor_unix_secs: u64,
    /// `false` while synced only via unauthenticated UDP/123 SNTP; becomes `true` once
    /// `sync_clock_from_trusted_http_date` succeeds from a TLS-1.3-authenticated HTTPS response
    /// (e.g. ISRG Root X2, `XAUD-02-R2-01`).
    clock_trusted_via_tls: bool,
    /// Immutable TLS-authenticated `(unix_secs, now_ms)` anchor persisted whenever
    /// `clock_trusted_via_tls` is set/refreshed in `handle_http_result` (`Helium #104 MED-1`).
    /// Prevents unauthenticated UDP/123 SNTP from cumulatively stepping the clock ±300 s at a time.
    tls_time_anchor: Option<(u64, u64)>,
    /// Armed `true` after an outbound ACME TLS 1.3 certificate time error (`Expired` /
    /// `NotValidYet`) while `!clock_trusted_via_tls`, allowing a fresh SNTP resync from the
    /// next NTP server to overwrite a poisoned unauthenticated clock (`XAUD-02-R2-01`).
    allow_sntp_resync: bool,
    /// Last monotonic `now_ms` an untrusted TLS time-error SNTP resync was triggered (`HIGH-1`).
    last_tls_resync_ms: Option<u64>,
    /// Number of untrusted TLS time-error SNTP resyncs triggered prior to TLS clock trust (`HIGH-1`).
    tls_resync_attempts: u8,
    /// Round-robin cursor into the configured SNTP servers, rotated on 2-server quorum
    /// disagreement or untrusted TLS certificate time error (`XAUD-02-R2-01`).
    sntp_server_cursor: usize,
    /// Monotonic `now_ms` when `drive_server` first deferred an outbound ACME HTTPS request
    /// waiting for initial SNTP sync (`XAUD-02-R2-02`).
    sntp_wait_started_ms: Option<u64>,
    /// Outbound ACME HTTPS request deferred while waiting up to `config.sntp_initial_wait_ms`
    /// for initial SNTP sync (`XAUD-02-R2-02`).
    deferred_https_req: Option<AcmeHttpRequest>,
    /// Last monotonic `now_ms` a standalone SNTP kick was issued by `drive_server`.
    last_standalone_sntp_ms: Option<u64>,
    /// Last monotonic `now_ms` a completely idle `drive_server()` poll completed (`OPT-2.5`).
    last_idle_poll_ms: Option<u64>,
    /// Optional `WaitUntilMs` wake timestamp from `BaoWebServer::poll_acme()`.
    next_acme_wake_ms: Option<u64>,
    /// Prefetched RX frame length sitting in `rx_buf[..len]` from the idle-gate O(1) empty check.
    prefetched_rx_len: Option<usize>,
    #[cfg(test)]
    smoltcp_poll_count: u64,
}

impl AcmeNetRunner {
    /// Fallible constructor requiring non-zero TRNG `config.random_seed` (`NET-01` / `F-16`).
    pub fn try_new<N: NetDevice>(
        config: AcmeNetConfig,
        net: &mut N,
        now_ms: u64,
    ) -> Result<Self, AcmeNetError> {
        if config.random_seed == 0 {
            return Err(AcmeNetError::UnseededRng);
        }
        if config.local_tcp_port_min == 0 || config.local_tcp_port_min > config.local_tcp_port_max {
            return Err(AcmeNetError::InvalidConfig);
        }
        let mut rx_buf = Box::new([0u8; MAX_FRAME_LEN]);
        let mut tx_buf = Box::new([0u8; MAX_FRAME_LEN]);

        let mut iface_cfg =
            IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(config.mac_addr)));
        iface_cfg.random_seed = config.random_seed;

        let mut iface = {
            let mut dev = BorrowedNetDevice {
                net,
                rx_buf: &mut rx_buf,
                tx_buf: &mut tx_buf,
                suppress_arp_reply: config.suppress_arp_reply,
                prefetched_rx_len: None,
            };
            Interface::new(iface_cfg, &mut dev, Instant::from_millis(now_ms as i64))
        };

        iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::from_octets(config.ipv4_addr)),
                config.prefix_len,
            ));
        });
        if let Some(gw) = config.gateway_ipv4 {
            let _ = iface
                .routes_mut()
                .add_default_ipv4_route(Ipv4Address::from_octets(gw));
        }

        let mut sockets = SocketSet::new(vec![
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
        ]);

        // 1. Open-source `smoltcp::socket::dns::Socket` (ZERO custom DNS parser!)
        let dns_servers: Vec<IpAddress> = config
            .dns_servers
            .iter()
            .map(|ip| IpAddress::Ipv4(Ipv4Address::from_octets(*ip)))
            .collect();
        let dns_sock = dns::Socket::new(&dns_servers, vec![None, None]);
        let dns_handle = sockets.add(dns_sock);

        // 2. Tiny UDP socket for 48-byte SNTP v4
        let udp_rx = udp::PacketBuffer::new(
            vec![udp::PacketMetadata::EMPTY; 2],
            vec![0u8; UDP_RX_BUF_BYTES],
        );
        let udp_tx = udp::PacketBuffer::new(
            vec![udp::PacketMetadata::EMPTY; 2],
            vec![0u8; UDP_TX_BUF_BYTES],
        );
        let mut udp_sock = udp::Socket::new(udp_rx, udp_tx);
        let _ = udp_sock.bind(config.local_sntp_port);
        let udp_handle = sockets.add(udp_sock);

        // 3. Single TCP socket for ACME HTTP/1.1 + TLS 1.3 (or port-443 self-check probe)
        let tcp_rx = tcp::SocketBuffer::new(vec![0u8; TCP_RX_BUF_BYTES]);
        let tcp_tx = tcp::SocketBuffer::new(vec![0u8; TCP_TX_BUF_BYTES]);
        let tcp_sock = tcp::Socket::new(tcp_rx, tcp_tx);
        let tcp_handle = sockets.add(tcp_sock);

        // Audit #66 LOW-07: Seed initial ephemeral TCP port within
        // `local_tcp_port_min..=local_tcp_port_max` from caller TRNG `config.random_seed`
        // instead of starting deterministically at `local_tcp_port_min`.
        let port_span = u64::from(config.local_tcp_port_max - config.local_tcp_port_min) + 1;
        let mixed = {
            let mut z = config.random_seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        let next_tcp_port = config.local_tcp_port_min + (mixed % port_span) as u16;
        let fallback_floor_unix_secs = config
            .fallback_unix_secs
            .clamp(MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS);

        Ok(Self {
            config,
            iface,
            sockets,
            dns_handle,
            udp_handle,
            tcp_handle,
            rx_buf,
            tx_buf,
            next_tcp_port,
            sntp_job: None,
            tcp_job: None,
            cached_tls_config: None,
            pinned_origin: None,
            pinned_origin_static: false,
            last_http_via_tls: false,
            fallback_floor_unix_secs,
            clock_trusted_via_tls: false,
            tls_time_anchor: None,
            allow_sntp_resync: false,
            last_tls_resync_ms: None,
            tls_resync_attempts: 0,
            sntp_server_cursor: 0,
            sntp_wait_started_ms: None,
            deferred_https_req: None,
            last_standalone_sntp_ms: None,
            last_idle_poll_ms: None,
            next_acme_wake_ms: None,
            prefetched_rx_len: None,
            #[cfg(test)]
            smoltcp_poll_count: 0,
        })
    }

    /// Allocate the 3 compact `smoltcp` sockets (`dns::Socket` + `udp::Socket` + `tcp::Socket`)
    /// and initialize the IPv4 interface. Panics if `config.random_seed == 0` (use [`Self::try_new`]
    /// for fallible error handling).
    pub fn new<N: NetDevice>(config: AcmeNetConfig, net: &mut N, now_ms: u64) -> Self {
        Self::try_new(config, net, now_ms)
            .expect("AcmeNetConfig::random_seed must be non-zero TRNG entropy")
    }

    /// Explicitly pin all outbound ACME HTTP requests to the `https://` `(host, port)` origin of
    /// `directory_url` (`F-15` / `Audit #77`). Non-`https://` URLs fail closed with
    /// [`AcmeNetError::OriginMismatch`] without clearing an existing pin.
    pub fn pin_https_directory_url(&mut self, directory_url: &str) -> Result<(), AcmeNetError> {
        let parsed = ParsedUrl::parse(directory_url).map_err(|_| AcmeNetError::InvalidUrl)?;
        if !parsed.use_tls {
            return Err(AcmeNetError::OriginMismatch);
        }
        self.pinned_origin = Some((true, parsed.host.to_ascii_lowercase(), parsed.port));
        self.pinned_origin_static = true;
        Ok(())
    }

    /// Currently active SNTP `(server_ipv4, port)` endpoint (sync into [`SharedNetDemux::set_active_sntp`]).
    pub fn active_sntp_endpoint(&self) -> Option<([u8; 4], u16)> {
        match &self.sntp_job {
            Some(SntpJob {
                stage: SntpStage::Active(s),
                ..
            }) => Some((s.server_ip, s.server_port)),
            _ => None,
        }
    }

    pub fn config(&self) -> &AcmeNetConfig {
        &self.config
    }

    /// Returns `true` once wall-clock time has been authenticated via a TLS 1.3-verified
    /// HTTPS `Date:` header (e.g. Let's Encrypt verified against pinned `ISRG Root X2`,
    /// `XAUD-02-R2-01`).
    pub fn is_clock_trusted_via_tls(&self) -> bool {
        self.clock_trusted_via_tls
    }

    /// Returns `true` if an untrusted SNTP clock resync is currently armed following an
    /// outbound TLS certificate time error (`XAUD-02-R2-01`).
    pub fn is_sntp_resync_pending(&self) -> bool {
        self.allow_sntp_resync
    }

    /// Returns `true` if an outbound ACME HTTPS request is currently deferred waiting for
    /// initial SNTP wall-clock sync (`XAUD-02-R2-02`).
    pub fn is_https_deferred_for_sntp(&self) -> bool {
        self.deferred_https_req.is_some()
    }

    /// Handle an outbound ACME TLS 1.3 certificate time error (`Expired` / `NotValidYet`)
    /// when the wall clock has NOT yet been authenticated by TLS (`HIGH-1` / `XAUD-02-R2-01`).
    ///
    /// If `!self.clock_trusted_via_tls`, the resync budget (`MAX_UNTRUSTED_TLS_RESYNC_ATTEMPTS`)
    /// has not been exhausted, and the cooldown (`UNTRUSTED_TLS_RESYNC_COOLDOWN_MS` = 60 s) has
    /// elapsed:
    /// 1. Keeps the existing wall clock intact (NEVER wipes `clock` to `0` on unverified input!).
    /// 2. Arms `allow_sntp_resync = true` so the next valid SNTP reply in
    ///    `[fallback_floor_unix_secs, MAX_SANE_UNIX_SECS]` can step out of a forward-jump poison.
    /// 3. Rotates to the next configured NTP server and kicks a rate-limited background SNTP sync.
    ///
    /// Returns `true` if a background SNTP resync was triggered, or `false` if the clock is
    /// already TLS-authenticated, the cooldown is active, or the resync budget is exhausted.
    #[cold]
    #[inline(never)]
    pub fn on_untrusted_tls_time_error<C: Clock, S: SymCrypto>(
        &mut self,
        clock: &mut C,
        sym: &mut S,
    ) -> bool {
        if self.clock_trusted_via_tls || self.tls_resync_attempts >= MAX_UNTRUSTED_TLS_RESYNC_ATTEMPTS
        {
            return false;
        }
        let now_ms = clock.now_ms();
        if self
            .last_tls_resync_ms
            .is_some_and(|prev| now_ms.saturating_sub(prev) < UNTRUSTED_TLS_RESYNC_COOLDOWN_MS)
        {
            return false;
        }
        self.last_tls_resync_ms = Some(now_ms);
        self.tls_resync_attempts = self.tls_resync_attempts.saturating_add(1);
        self.allow_sntp_resync = true;
        self.sntp_server_cursor = self.sntp_server_cursor.wrapping_add(1);
        self.sntp_wait_started_ms = None;
        if let Some(SntpJob {
            stage: SntpStage::WaitingDns { query, .. },
            ..
        }) = self.sntp_job.take()
        {
            self.sockets
                .get_mut::<dns::Socket>(self.dns_handle)
                .cancel_query(query);
        }
        self.last_standalone_sntp_ms = Some(now_ms);
        self.last_idle_poll_ms = None;
        if self.start_sntp_standalone(now_ms, sym).is_err() {
            self.allow_sntp_resync = false;
            return false;
        }
        true
    }

    /// Monotonically advance the unsynced TLS verification floor (e.g. from a persisted RRAM
    /// certificate's `not_before_unix` or a TLS-authenticated HTTPS `Date:` header, `XAUD-02-03`).
    pub fn advance_fallback_floor(&mut self, unix_secs: u64) {
        if (MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS).contains(&unix_secs)
            && unix_secs > self.fallback_floor_unix_secs
        {
            self.fallback_floor_unix_secs = unix_secs;
        }
    }

    /// Current fallback Unix timestamp floor used only if wall clock is unsynced.
    pub fn fallback_floor_unix_secs(&self) -> u64 {
        self.fallback_floor_unix_secs
    }

    /// Returns `true` if the most recently completed HTTP response arrived over verified TLS 1.3.
    pub fn last_http_via_tls(&self) -> bool {
        self.last_http_via_tls
    }

    /// Returns `true` when no outbound ACME HTTP/TLS, SNTP, deferred HTTPS,
    /// or SNTP resync work is currently active (`OPT-2.5`).
    #[inline]
    pub fn is_idle(&self) -> bool {
        self.tcp_job.is_none()
            && self.sntp_job.is_none()
            && self.deferred_https_req.is_none()
            && !self.allow_sntp_resync
    }

    pub fn is_http_busy(&self) -> bool {
        self.tcp_job.is_some()
    }

    pub fn is_sntp_busy(&self) -> bool {
        self.sntp_job.is_some()
    }

    /// Start an outbound ACME HTTP/1.1 or HTTPS TLS 1.3 request.
    ///
    /// - Enforces `https://` origin pinning (`F-15`) whenever an HTTPS ACME directory origin is pinned.
    /// - When [`AcmeNetConfig::require_sntp_before_tls`] is `true`, fails closed with
    ///   [`AcmeNetError::ClockUnsynced`] if `url.use_tls` and `unix_time_secs` is unsynced
    ///   (`None` or outside `[MIN_SANE_UNIX_SECS, MAX_SANE_UNIX_SECS]`, `XAUD-02-R2-02`).
    #[cold]
    #[inline(never)]
    pub fn start_http_request(
        &mut self,
        req: &AcmeHttpRequest,
        unix_time_secs: Option<u64>,
        now_ms: u64,
    ) -> Result<(), AcmeNetError> {
        if self.tcp_job.is_some() {
            return Err(AcmeNetError::Busy);
        }
        let url = ParsedUrl::parse(&req.url).map_err(|_| AcmeNetError::InvalidUrl)?;
        if !url.use_tls {
            #[cfg(all(target_os = "none", not(feature = "insecure-http")))]
            return Err(AcmeNetError::OriginMismatch);
            #[cfg(not(all(target_os = "none", not(feature = "insecure-http"))))]
            if !self.config.allow_insecure_http {
                return Err(AcmeNetError::OriginMismatch);
            }
        }
        if let Some((pin_tls, pin_host, pin_port)) = self.pinned_origin.as_ref() {
            if url.use_tls != *pin_tls
                || !url.host.eq_ignore_ascii_case(pin_host)
                || url.port != *pin_port
            {
                return Err(AcmeNetError::OriginMismatch);
            }
        }
        if url.use_tls
            && self.config.require_sntp_before_tls
            && !is_sane_unix_secs(unix_time_secs)
        {
            return Err(AcmeNetError::ClockUnsynced);
        }
        let req_wire = format_acme_http1(req, &url);
        self.last_idle_poll_ms = None;
        if let Some(ip) = url.ipv4_literal() {
            let active =
                self.begin_http_tcp(req.method, req_wire, &url, ip, unix_time_secs, now_ms)?;
            self.tcp_job = Some(TcpJob::HttpActive(Box::new(active)));
            Ok(())
        } else {
            let query = self.start_dns_a(&url.host)?;
            self.tcp_job = Some(TcpJob::HttpWaitingDns {
                method: req.method,
                req_wire,
                url,
                query,
                started_ms: now_ms,
            });
            Ok(())
        }
    }

    /// Start an outbound SNTP v4 UDP exchange using a prebuilt 48-byte request packet.
    ///
    /// Fails closed with [`AcmeNetError::UnseededRng`] if the 8-byte transmit cookie
    /// (`packet[40..48]`) is all-zero (`XAUD-02-R2-04`).
    #[cold]
    #[inline(never)]
    pub fn start_sntp_prebuilt(
        &mut self,
        packet: [u8; SNTP_PACKET_LEN],
        now_ms: u64,
    ) -> Result<(), AcmeNetError> {
        if packet[40..48] == [0u8; 8] {
            return Err(AcmeNetError::UnseededRng);
        }
        self.start_sntp_inner(packet, false, now_ms)
    }

    /// Start a standalone SNTP v4 UDP exchange (generates its own non-zero 8-byte transmit cookie).
    ///
    /// Rejects `[0u8; 8]` cookies (redraws once, else fails closed with
    /// [`AcmeNetError::UnseededRng`], `XAUD-02-R2-04`).
    #[cold]
    #[inline(never)]
    pub fn start_sntp_standalone<S: SymCrypto>(
        &mut self,
        now_ms: u64,
        sym: &mut S,
    ) -> Result<(), AcmeNetError> {
        if self.sntp_job.is_some() {
            return Err(AcmeNetError::Busy);
        }
        let cookie = generate_nonzero_sntp_cookie(sym)?;
        self.start_sntp_inner(build_request(cookie), true, now_ms)
    }

    fn effective_sntp_peers(&self) -> Vec<SntpPeer> {
        let mut peers: Vec<SntpPeer> = Vec::new();
        let push_target = |list: &mut Vec<SntpPeer>, target: &SntpTarget| {
            let peer = match target {
                SntpTarget::Ip(ip, port) => SntpPeer::Ip(*ip, *port),
                SntpTarget::Host(host, port) => match parse_ipv4_literal(host) {
                    Some(ip) => SntpPeer::Ip(ip, *port),
                    None => SntpPeer::Host(host.clone(), *port),
                },
            };
            let dup = list.iter().any(|existing| match (existing, &peer) {
                (SntpPeer::Ip(a, pa), SntpPeer::Ip(b, pb)) => a == b && pa == pb,
                (SntpPeer::Host(a, pa), SntpPeer::Host(b, pb)) => {
                    a.eq_ignore_ascii_case(b) && pa == pb
                }
                _ => false,
            });
            if !dup {
                list.push(peer);
            }
        };

        push_target(&mut peers, &self.config.sntp_target);
        if !self.config.sntp_fallback_targets.is_empty() {
            for target in &self.config.sntp_fallback_targets {
                push_target(&mut peers, target);
            }
        } else if self.config.sntp_target == SntpTarget::Ip(DEFAULT_SNTP_IPV4, SNTP_PORT) {
            // Default hardware config pairs primary (`162.159.200.1`) with secondary
            // (`162.159.200.123`) for 2-server initial-boot agreement (`XAUD-02-R2-01`).
            push_target(
                &mut peers,
                &SntpTarget::Ip(DEFAULT_SNTP_SECONDARY_IPV4, SNTP_PORT),
            );
        }

        if peers.len() > 1 {
            let rot = self.sntp_server_cursor % peers.len();
            peers.rotate_left(rot);
        }
        peers
    }

    fn per_peer_sntp_timeout_ms(&self, has_more_peers: bool) -> u64 {
        if has_more_peers {
            (self.config.timeout_ms / 2)
                .max(2_000)
                .min(self.config.timeout_ms)
        } else {
            self.config.timeout_ms
        }
    }

    fn start_sntp_stage_for_peer(
        &mut self,
        peer: SntpPeer,
        packet: [u8; SNTP_PACKET_LEN],
        uses_prebuilt_cookie: bool,
        now_ms: u64,
        timeout_ms: u64,
    ) -> Result<SntpStage, AcmeNetError> {
        match peer {
            SntpPeer::Ip(server_ip, server_port) => Ok(SntpStage::Active(ActiveSntp {
                server_ip,
                server_port,
                packet,
                uses_prebuilt_cookie,
                started_ms: now_ms,
                last_tx_ms: None,
                timeout_ms,
            })),
            SntpPeer::Host(host, port) => {
                let query = self.start_dns_a(&host)?;
                Ok(SntpStage::WaitingDns {
                    query,
                    port,
                    started_ms: now_ms,
                    timeout_ms,
                })
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn start_sntp_inner(
        &mut self,
        packet: [u8; SNTP_PACKET_LEN],
        standalone: bool,
        now_ms: u64,
    ) -> Result<(), AcmeNetError> {
        if self.sntp_job.is_some() {
            return Err(AcmeNetError::Busy);
        }
        let mut peers = self.effective_sntp_peers();
        let mut last_err = AcmeNetError::DnsFailed;
        // Iterate through fallback peers if starting the primary peer fails (e.g. DNS slots full, `MED-6`).
        while !peers.is_empty() {
            let peer = peers.remove(0);
            let timeout_ms = self.per_peer_sntp_timeout_ms(!peers.is_empty());
            match self.start_sntp_stage_for_peer(peer, packet, !standalone, now_ms, timeout_ms) {
                Ok(stage) => {
                    self.last_idle_poll_ms = None;
                    self.sntp_job = Some(SntpJob {
                        meta: SntpJobMeta {
                            standalone,
                            prebuilt_packet: packet,
                            remaining_peers: peers,
                            first_sample: None,
                        },
                        stage,
                    });
                    return Ok(());
                }
                Err(err) => {
                    last_err = err;
                }
            }
        }
        Err(last_err)
    }

    /// Advance one non-blocking tick of DNS, SNTP, TCP, TLS 1.3, HTTP, and port-443 self-check.
    #[inline(never)]
    pub fn poll_step<N: NetDevice, S: SymCrypto, C: Clock>(
        &mut self,
        net: &mut N,
        sym: &mut S,
        clock: &C,
    ) -> PollStep {
        let now_ms = clock.now_ms();
        let unix_secs = clock.unix_time_secs();
        let mut out = PollStep {
            sntp: SntpEvent::Idle,
            http: None,
            made_progress: false,
        };

        // 1. Poll smoltcp RX/TX.
        if self.poll_smoltcp(net, now_ms) {
            out.made_progress = true;
        }

        // 2. Advance SNTP job (DNS resolution + 2-server quorum + UDP exchange + sanity validation).
        if self.sntp_job.is_some() {
            self.step_sntp(clock, sym, now_ms, &mut out);
        }

        // 3. Advance TCP job (ACME HTTP/HTTPS).
        if self.tcp_job.is_some() {
            self.step_tcp(unix_secs, now_ms, &mut out);
        }

        // 4. Flush newly queued packets immediately (skip redundant 2nd smoltcp poll when idle).
        if (out.made_progress || !self.is_idle()) && self.poll_smoltcp(net, now_ms) {
            out.made_progress = true;
        }

        out
    }

    /// High-level non-blocking glue wiring [`BaoWebServer`] + [`AcmeNetRunner`] in ~15 lines!
    ///
    /// Drives SNTP wall-clock sync and all `AcmeDriverEvent::SendHttp` exchanges (supporting
    /// both `TLS-ALPN-01` and `HTTP-01` seamlessly!).
    ///
    /// Steady-state hot path (99.999% of ticks when idle) stays `< 400 B` in `.text` with zero
    /// cold ACME/TLS/SNTP/DNS/DER state machine code inlined into this function (`Wave 7A`).
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    pub fn drive_server<N, A, L, S, NV, C>(
        &mut self,
        server: &mut BaoWebServer,
        net: &mut N,
        account_signer: &mut A,
        leaf_signer: &mut L,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
    ) -> AcmeNetStep
    where
        N: NetDevice,
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
    {
        let now_ms = clock.now_ms();

        // Fast-path 10 Hz idle gate (`OPT-2.5`): when completely idle and < 100 ms since the last
        // idle poll (and any `WaitUntilMs` deadline has not arrived), check for queued outbound RX
        // frames in O(1) without touching `smoltcp`. If none are queued, skip BOTH `poll_smoltcp()`
        // calls and return immediately (~10 ns). Any queued RX frame or active job wakes at 0 ms!
        if self.is_idle()
            && self.prefetched_rx_len.is_none()
            && self
                .last_idle_poll_ms
                .is_some_and(|prev| now_ms.saturating_sub(prev) < IDLE_POLL_INTERVAL_MS)
            && self.next_acme_wake_ms.is_none_or(|wake| now_ms < wake)
        {
            match net.recv_frame(&mut self.rx_buf[..]) {
                None => return AcmeNetStep::idle(),
                Some(len) if len == 0 || len > MAX_FRAME_LEN => return AcmeNetStep::idle(),
                Some(len) => {
                    self.prefetched_rx_len = Some(len);
                }
            }
        }

        self.drive_server_slow(
            server,
            net,
            account_signer,
            leaf_signer,
            sym,
            nv,
            clock,
            now_ms,
        )
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn drive_server_slow<N, A, L, S, NV, C>(
        &mut self,
        server: &mut BaoWebServer,
        net: &mut N,
        account_signer: &mut A,
        leaf_signer: &mut L,
        sym: &mut S,
        nv: &mut NV,
        clock: &mut C,
        now_ms: u64,
    ) -> AcmeNetStep
    where
        N: NetDevice,
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        NV: NvStore,
        C: Clock,
    {
        let mut step = AcmeNetStep::idle();
        self.last_idle_poll_ms = None;
        self.next_acme_wake_ms = None;

        // Advance unsynced TLS fallback floor from any installed/persisted certificate (`XAUD-02-03`),
        // never advancing past the current synced wall clock (`MED-2`).
        if let Some((not_before, not_after)) = server.certs().validity() {
            if not_before < not_after {
                let capped = match valid_wall_clock_secs(clock) {
                    Some(now) => not_before.min(now),
                    None => not_before,
                };
                self.advance_fallback_floor(capped);
            }
        }

        // 1. Kick off periodic SNTP request from BaoWebServer if idle (untrusted TLS resyncs
        //    are initiated strictly once per `CertificateTimeInvalid` in `on_untrusted_tls_time_error`
        //    so each error runs one bounded SNTP peer sweep, `MED-9F-1`).
        if !self.is_sntp_busy() && !self.allow_sntp_resync {
            if let Some(pkt) = server.poll_sntp_request(clock, sym) {
                if self.start_sntp_prebuilt(pkt, now_ms).is_ok() {
                    step.made_progress = true;
                }
            }
        }

        // 2. Advance network poll step (DNS + SNTP + ACME HTTP/TLS + port-443 self-check).
        let polled = self.poll_step(net, sym, clock);
        step.made_progress |= polled.made_progress;

        // 3. Deliver SNTP reply (or terminal timeout/failure) back into BaoWebServer / resync state.
        if !matches!(polled.sntp, SntpEvent::Idle | SntpEvent::InProgress) {
            self.handle_sntp_event(polled.sntp, server, clock, &mut step);
        }

        // 4. Deliver completed ACME HTTP/HTTPS response (or transport failure) to BaoWebServer.
        if let Some(http_res) = polled.http {
            self.handle_http_result(
                http_res,
                server,
                net,
                account_signer,
                leaf_signer,
                sym,
                clock,
                &mut step,
            );
        }

        // Clear stale SNTP wait timer whenever wall-clock time is valid (`MED-6`).
        if valid_wall_clock_secs(clock).is_some() {
            self.sntp_wait_started_ms = None;
        }

        // 6. If an outbound ACME HTTPS request was deferred waiting for initial SNTP sync
        //    (`XAUD-02-R2-02`), either dispatch it once synced / wait window elapsed, or keep waiting.
        if self.deferred_https_req.is_some() {
            if self.handle_deferred_https(server, net, sym, clock, &mut step) {
                return step;
            }
        }

        // 7. Poll BaoWebServer's sans-IO ACME state machine and start next HTTP request if any.
        let ev = server.poll_acme(account_signer, leaf_signer, sym, clock, nv);
        if !matches!(
            ev,
            AcmeDriverEvent::Idle
                | AcmeDriverEvent::WaitUntilMs(_)
                | AcmeDriverEvent::PendingCrypto
        ) {
            if self.handle_acme_event(ev, server, net, sym, clock, &mut step) {
                return step;
            }
        } else {
            step.acme_event = ev;
        }

        // Arm the 10 Hz idle gate ONLY when this tick finished completely idle with zero progress;
        // any active job, `PendingCrypto`, or `made_progress` keeps 0-delay polling on the next tick.
        if self.is_idle()
            && !step.made_progress
            && matches!(
                step.acme_event,
                AcmeDriverEvent::Idle | AcmeDriverEvent::WaitUntilMs(_)
            )
        {
            self.last_idle_poll_ms = Some(clock.now_ms());
            self.next_acme_wake_ms = match step.acme_event {
                AcmeDriverEvent::WaitUntilMs(wake) => Some(wake),
                _ => None,
            };
        }

        step
    }

    /// Validate a candidate SNTP timestamp against `fallback_floor_unix_secs`, step limits,
    /// and tight post-TLS-anchor drift bounds (`MAX_POST_TLS_SNTP_STEP_SECS`, `Audit #77`).
    fn validate_sntp_candidate<C: Clock>(
        &self,
        clock: &C,
        candidate_unix: u64,
    ) -> Result<(), SntpError> {
        validate_sntp_candidate_inner(
            self.allow_sntp_resync,
            self.clock_trusted_via_tls,
            self.tls_time_anchor,
            self.fallback_floor_unix_secs,
            clock,
            candidate_unix,
        )
    }

    #[cold]
    #[inline(never)]
    fn handle_sntp_event<C: Clock>(
        &mut self,
        ev: SntpEvent,
        server: &mut BaoWebServer,
        clock: &mut C,
        step: &mut AcmeNetStep,
    ) {
        match ev {
            SntpEvent::RawReply(raw) => {
                // Enforce `fallback_floor_unix_secs` and post-TLS-anchor jump bounds before
                // delivering raw UDP/123 replies into `BaoWebServer::on_sntp_response` (`Audit #77`).
                let raw_origin: [u8; 8] = raw[24..32].try_into().unwrap_or([0u8; 8]);
                let precheck = parse_response(&raw, Some(raw_origin))
                    .and_then(|ts| self.validate_sntp_candidate(clock, ts.unix_secs));
                self.allow_sntp_resync = false;
                match precheck.and_then(|()| server.on_sntp_response(&raw, clock)) {
                    Ok(ts) => {
                        step.sntp_synced = Some(ts);
                        step.made_progress = true;
                    }
                    Err(err) => {
                        step.sntp_err = Some(err);
                        step.made_progress = true;
                    }
                }
            }
            SntpEvent::Synced(ts) => {
                let valid = self.validate_sntp_candidate(clock, ts.unix_secs);
                // Clear resync mode unconditionally once this bounded SNTP job terminates (`MED-9F-1`).
                self.allow_sntp_resync = false;
                match valid {
                    Ok(()) => {
                        clock.set_unix_time_secs(ts.unix_secs);
                        step.sntp_synced = Some(ts);
                    }
                    Err(err) => {
                        step.sntp_err = Some(err);
                    }
                }
                step.made_progress = true;
            }
            SntpEvent::Failed(err) => {
                self.allow_sntp_resync = false;
                step.sntp_err = Some(err);
                step.made_progress = true;
            }
            SntpEvent::TimedOut => {
                self.allow_sntp_resync = false;
            }
            SntpEvent::Idle | SntpEvent::InProgress => {}
        }
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn handle_http_result<N, A, L, S, C>(
        &mut self,
        http_res: Result<OwnedHttpResponse, AcmeNetError>,
        server: &mut BaoWebServer,
        net: &mut N,
        account_signer: &mut A,
        leaf_signer: &mut L,
        sym: &mut S,
        clock: &mut C,
        step: &mut AcmeNetStep,
    ) where
        N: NetDevice,
        A: AsyncP256Sign,
        L: AsyncP256Sign,
        S: SymCrypto,
        C: Clock,
    {
        step.made_progress = true;
        match http_res {
            Ok(resp) => {
                if (200..=299).contains(&resp.status) {
                    if let Some(date_val) = resp.date_header.as_deref() {
                        if self.last_http_via_tls {
                            // TLS-authenticated HTTPS 2xx `Date:` (verified against pinned root CA,
                            // e.g. ISRG Root X2) overrides unauthenticated UDP/123 SNTP drift while
                            // strictly enforcing `fallback_floor_unix_secs` and never rolling an
                            // already-trusted clock backward beyond `MAX_BACKWARD_STEP_SECS` (`MED-1`).
                            let min_floor = if self.clock_trusted_via_tls {
                                valid_wall_clock_secs(clock).map_or(
                                    self.fallback_floor_unix_secs,
                                    |cur| {
                                        self.fallback_floor_unix_secs
                                            .max(cur.saturating_sub(MAX_BACKWARD_STEP_SECS))
                                    },
                                )
                            } else {
                                self.fallback_floor_unix_secs
                            };
                            if let Ok(ts) = sync_clock_from_trusted_http_date_with_floor(
                                clock, date_val, min_floor,
                            ) {
                                self.clock_trusted_via_tls = true;
                                self.tls_time_anchor = Some((ts, clock.now_ms()));
                                self.allow_sntp_resync = false;
                                self.advance_fallback_floor(ts);
                                let _ = server.on_http_date_fallback(date_val, clock);
                            }
                        } else if self.config.allow_insecure_http_date_fallback
                            && valid_wall_clock_secs(clock).is_none()
                        {
                            let _ = server.on_http_date_fallback(date_val, clock);
                        }
                    }
                }
                // Strip `date_header` before handing off to `AcmeClient` so it cannot bypass
                // `fallback_floor_unix_secs` / `last_http_via_tls` checks (`MED-1`).
                let acme_resp = AcmeHttpResponse {
                    date_header: None,
                    ..resp.as_acme_response()
                };
                server.on_acme_http_response(
                    acme_resp,
                    account_signer,
                    leaf_signer,
                    sym,
                    clock,
                );
                step.http_delivered = true;
            }
            Err(err) => {
                // If outbound ACME TLS 1.3 failed with a certificate time error (`Expired` /
                // `NotValidYet`) while wall-clock time has NOT been TLS-authenticated yet,
                // keep the existing clock intact and trigger a rate-limited background SNTP
                // resync without advancing `sni_guard` exponential failure backoff (`HIGH-1`).
                let mut resync_triggered = false;
                if err == AcmeNetError::Tls(TlsClientError::CertificateTimeInvalid)
                    && !self.clock_trusted_via_tls
                {
                    resync_triggered = self.on_untrusted_tls_time_error(clock, sym);
                    if resync_triggered {
                        let _ = self.poll_smoltcp(net, clock.now_ms());
                    }
                }
                let _ = server.on_acme_transport_error(clock);
                if resync_triggered {
                    self.reset_acme_run_state(true);
                } else {
                    self.reset_acme_run_state(false);
                }
                step.http_transport_err = Some(err);
            }
        }
    }

    /// Returns `true` if `drive_server_slow` should return `step` immediately.
    #[cold]
    #[inline(never)]
    fn handle_deferred_https<N: NetDevice, S: SymCrypto, C: Clock>(
        &mut self,
        server: &mut BaoWebServer,
        net: &mut N,
        sym: &mut S,
        clock: &C,
        step: &mut AcmeNetStep,
    ) -> bool {
        let now_ms = clock.now_ms();
        let synced = valid_wall_clock_secs(clock).is_some();
        if synced {
            self.sntp_wait_started_ms = None;
        }
        let wait_start = if synced {
            now_ms
        } else {
            *self.sntp_wait_started_ms.get_or_insert(now_ms)
        };
        let waited = now_ms.saturating_sub(wait_start) >= self.config.sntp_initial_wait_ms;

        if !synced && !waited {
            self.ensure_sntp_running_for_wait(server, clock, sym, net);
            step.acme_event =
                AcmeDriverEvent::WaitUntilMs(wait_start.saturating_add(self.config.sntp_initial_wait_ms));
            return true;
        }

        if let Some(req) = self.deferred_https_req.take() {
            self.sntp_wait_started_ms = None;
            if !synced && self.config.require_sntp_before_tls {
                let _ = server.on_acme_transport_error(clock);
                self.reset_acme_run_state(true);
                step.http_transport_err = Some(AcmeNetError::ClockUnsynced);
                step.made_progress = true;
                return true;
            }
            self.dispatch_acme_http_request(&req, server, net, clock, step);
            step.acme_event = AcmeDriverEvent::SendHttp(req);
            return true;
        }
        false
    }

    /// Returns `true` if `drive_server_slow` should return `step` immediately.
    #[cold]
    #[inline(never)]
    fn handle_acme_event<N: NetDevice, S: SymCrypto, C: Clock>(
        &mut self,
        ev: AcmeDriverEvent,
        server: &mut BaoWebServer,
        net: &mut N,
        sym: &mut S,
        clock: &C,
        step: &mut AcmeNetStep,
    ) -> bool {
        match &ev {
            AcmeDriverEvent::SendHttp(req) => {
                let needs_sntp_wait = ParsedUrl::parse(&req.url).is_ok_and(|u| u.use_tls)
                    && valid_wall_clock_secs(clock).is_none();
                if needs_sntp_wait {
                    let now_ms = clock.now_ms();
                    let wait_start = *self.sntp_wait_started_ms.get_or_insert(now_ms);
                    let waited =
                        now_ms.saturating_sub(wait_start) >= self.config.sntp_initial_wait_ms;
                    if !waited {
                        // Defer outbound ACME HTTPS and kick SNTP first so initial TLS handshake
                        // validates against real wall-clock time instead of static fallback floor
                        // (`XAUD-02-R2-02`).
                        self.ensure_sntp_running_for_wait(server, clock, sym, net);
                        self.deferred_https_req = Some(req.clone());
                        step.acme_event = AcmeDriverEvent::WaitUntilMs(
                            wait_start.saturating_add(self.config.sntp_initial_wait_ms),
                        );
                        step.made_progress = true;
                        return true;
                    }
                    self.sntp_wait_started_ms = None;
                    if self.config.require_sntp_before_tls {
                        let _ = server.on_acme_transport_error(clock);
                        self.reset_acme_run_state(true);
                        step.http_transport_err = Some(AcmeNetError::ClockUnsynced);
                        step.made_progress = true;
                        step.acme_event = ev;
                        return true;
                    }
                }
                self.dispatch_acme_http_request(req, server, net, clock, step);
            }
            AcmeDriverEvent::CertRenewed { .. } => {
                self.clear_dynamic_pin();
                step.made_progress = true;
            }
            AcmeDriverEvent::Failed { .. } => {
                self.reset_acme_run_state(false);
                step.made_progress = true;
            }
            AcmeDriverEvent::Idle
            | AcmeDriverEvent::WaitUntilMs(_)
            | AcmeDriverEvent::PendingCrypto => {}
        }
        step.acme_event = ev;
        false
    }

    // -----------------------------------------------------------------------
    // Internal helpers
    // -----------------------------------------------------------------------

    fn can_kick_standalone_sntp(&self, now_ms: u64) -> bool {
        self.last_standalone_sntp_ms
            .is_none_or(|prev| now_ms.saturating_sub(prev) >= SNTP_STANDALONE_RETRY_COOLDOWN_MS)
    }

    #[cold]
    #[inline(never)]
    fn ensure_sntp_running_for_wait<N: NetDevice, S: SymCrypto, C: Clock>(
        &mut self,
        server: &mut BaoWebServer,
        clock: &C,
        sym: &mut S,
        net: &mut N,
    ) {
        let now_ms = clock.now_ms();
        if !self.is_sntp_busy() {
            if let Some(pkt) = server.poll_sntp_request(clock, sym) {
                let _ = self.start_sntp_prebuilt(pkt, now_ms);
            } else if self.can_kick_standalone_sntp(now_ms) {
                self.last_standalone_sntp_ms = Some(now_ms);
                let _ = self.start_sntp_standalone(now_ms, sym);
            }
            let _ = self.poll_smoltcp(net, now_ms);
        }
    }

    #[cold]
    #[inline(never)]
    fn dispatch_acme_http_request<N: NetDevice, C: Clock>(
        &mut self,
        req: &AcmeHttpRequest,
        server: &mut BaoWebServer,
        net: &mut N,
        clock: &C,
        step: &mut AcmeNetStep,
    ) {
        self.sntp_wait_started_ms = None;
        // Auto-pin ACME origin `(use_tls, host, port)` on the initial directory fetch if not statically pinned (`F-15` / `Audit #77`).
        if self.pinned_origin.is_none() && req.method == HttpMethod::Get {
            self.pinned_origin = parse_origin(&req.url);
        }
        if let Err(err) = self.start_http_request(req, clock.unix_time_secs(), clock.now_ms()) {
            let _ = server.on_acme_transport_error(clock);
            if err == AcmeNetError::ClockUnsynced {
                self.reset_acme_run_state(true);
            } else {
                self.reset_acme_run_state(false);
            }
            step.http_transport_err = Some(err);
        } else {
            let _ = self.poll_smoltcp(net, clock.now_ms());
        }
        step.made_progress = true;
    }

    fn clear_dynamic_pin(&mut self) {
        if !self.pinned_origin_static {
            self.pinned_origin = None;
        }
    }

    #[cold]
    #[inline(never)]
    fn reset_acme_run_state(&mut self, clear_last_tls: bool) {
        self.deferred_https_req = None;
        self.sntp_wait_started_ms = None;
        if clear_last_tls {
            self.last_http_via_tls = false;
        }
        self.clear_dynamic_pin();
    }

    #[cold]
    #[inline(never)]
    fn start_dns_a(&mut self, host: &str) -> Result<QueryHandle, AcmeNetError> {
        let dns_sock = self.sockets.get_mut::<dns::Socket>(self.dns_handle);
        dns_sock
            .start_query(self.iface.context(), host, DnsQueryType::A)
            .map_err(|_| AcmeNetError::DnsFailed)
    }

    fn poll_dns_ipv4(
        &mut self,
        query: QueryHandle,
        started_ms: u64,
        timeout_ms: u64,
        now_ms: u64,
    ) -> DnsPoll {
        match self.poll_dns_ipv4_all(query, started_ms, timeout_ms, now_ms) {
            DnsPollAll::Pending => DnsPoll::Pending,
            DnsPollAll::Resolved(ips) => match ips.first().copied() {
                Some(ip) => DnsPoll::Resolved(ip),
                None => DnsPoll::Failed,
            },
            DnsPollAll::Failed => DnsPoll::Failed,
            DnsPollAll::TimedOut => DnsPoll::TimedOut,
        }
    }

    fn poll_dns_ipv4_all(
        &mut self,
        query: QueryHandle,
        started_ms: u64,
        timeout_ms: u64,
        now_ms: u64,
    ) -> DnsPollAll {
        let dns_sock = self.sockets.get_mut::<dns::Socket>(self.dns_handle);
        if now_ms.saturating_sub(started_ms) >= timeout_ms {
            dns_sock.cancel_query(query);
            return DnsPollAll::TimedOut;
        }
        match dns_sock.get_query_result(query) {
            Ok(addrs) => {
                let mut out: Vec<[u8; 4]> = Vec::new();
                for a in addrs.iter() {
                    let IpAddress::Ipv4(v4) = a;
                    let octets = v4.octets();
                    if !out.contains(&octets) {
                        out.push(octets);
                    }
                }
                if out.is_empty() {
                    DnsPollAll::Failed
                } else {
                    DnsPollAll::Resolved(out)
                }
            }
            Err(GetQueryResultError::Pending) => DnsPollAll::Pending,
            Err(GetQueryResultError::Failed) => DnsPollAll::Failed,
        }
    }

    fn connect_tcp(&mut self, ip: [u8; 4], port: u16) -> Result<(), AcmeNetError> {
        let local_port = self.alloc_tcp_port();
        let sock = self.sockets.get_mut::<tcp::Socket>(self.tcp_handle);
        sock.abort();
        let remote = IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::from_octets(ip)), port);
        sock.connect(self.iface.context(), remote, local_port)
            .map_err(|_| AcmeNetError::TcpConnectFailed)
    }

    fn alloc_tcp_port(&mut self) -> u16 {
        let port = self.next_tcp_port;
        if self.next_tcp_port >= self.config.local_tcp_port_max {
            self.next_tcp_port = self.config.local_tcp_port_min;
        } else {
            self.next_tcp_port += 1;
        }
        port
    }

    #[inline(never)]
    fn poll_smoltcp<N: NetDevice>(&mut self, net: &mut N, now_ms: u64) -> bool {
        #[cfg(test)]
        {
            self.smoltcp_poll_count = self.smoltcp_poll_count.wrapping_add(1);
        }
        let mut dev = BorrowedNetDevice {
            net,
            rx_buf: &mut self.rx_buf,
            tx_buf: &mut self.tx_buf,
            suppress_arp_reply: self.config.suppress_arp_reply,
            prefetched_rx_len: self.prefetched_rx_len.take(),
        };
        let ts = Instant::from_millis(now_ms as i64);
        matches!(
            self.iface.poll(ts, &mut dev, &mut self.sockets),
            smoltcp::iface::PollResult::SocketStateChanged
        )
    }

    #[cold]
    #[inline(never)]
    fn begin_http_tcp(
        &mut self,
        method: HttpMethod,
        req_wire: Vec<u8>,
        url: &ParsedUrl,
        ip: [u8; 4],
        unix_time_secs: Option<u64>,
        now_ms: u64,
    ) -> Result<ActiveHttp, AcmeNetError> {
        let tls = if url.use_tls {
            let ts = match unix_time_secs
                .filter(|t| (MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS).contains(t))
            {
                Some(t) => t,
                None if self.config.require_sntp_before_tls => {
                    return Err(AcmeNetError::ClockUnsynced);
                }
                // Explicit degraded fallback ONLY when `require_sntp_before_tls == false`
                // (e.g. UDP/123 is blocked on the network after `sntp_initial_wait_ms` elapsed,
                // `XAUD-02-R2-02`). `fallback_floor_unix_secs` is monotonically advanced from
                // persisted `CertBundle.not_before` + TLS-authenticated HTTPS `Date:`.
                None => self.fallback_floor_unix_secs,
            };
            if self.cached_tls_config.is_none() {
                self.cached_tls_config = Some(tls_client::CachedTlsConfig::new(
                    &self.config.trust_anchors,
                    ts,
                )?);
            }
            let cached = self.cached_tls_config.as_ref().unwrap();
            Some(TlsClient::with_cached_config(&url.host, cached, ts)?)
        } else {
            #[cfg(all(target_os = "none", not(feature = "insecure-http")))]
            return Err(AcmeNetError::OriginMismatch);
            #[cfg(not(all(target_os = "none", not(feature = "insecure-http"))))]
            None
        };
        self.connect_tcp(ip, url.port)?;

        Ok(ActiveHttp {
            req_wire,
            req_sent: 0,
            tls,
            rx_cipher: Vec::new(),
            tx_cipher: Vec::new(),
            app_rx: Vec::new(),
            parser: HttpResponseParser::new(method),
            started_ms: now_ms,
            connected: false,
        })
    }

    fn emit_sntp_sample(standalone: bool, sample: FirstSntpSample, out: &mut PollStep) {
        out.made_progress = true;
        if standalone || !sample.uses_prebuilt_cookie {
            out.sntp = SntpEvent::Synced(sample.ts);
        } else {
            out.sntp = SntpEvent::RawReply(sample.raw_pkt);
        }
    }

    #[cold]
    #[inline(never)]
    fn advance_sntp_to_next_peer<S: SymCrypto>(
        &mut self,
        mut meta: SntpJobMeta,
        sym: &mut S,
        now_ms: u64,
        out: &mut PollStep,
    ) {
        let excluded_ip = meta.first_sample.as_ref().map(|s| s.server_ip);
        while !meta.remaining_peers.is_empty() {
            let next_peer = meta.remaining_peers.remove(0);
            if let (Some(excl), SntpPeer::Ip(ip, _)) = (excluded_ip, &next_peer) {
                if *ip == excl {
                    continue;
                }
            }

            let Ok((packet, uses_prebuilt_cookie)) = next_sntp_packet(&meta, sym) else {
                out.sntp = SntpEvent::Failed(SntpError::OriginMismatch);
                out.made_progress = true;
                return;
            };
            let timeout_ms = self.per_peer_sntp_timeout_ms(!meta.remaining_peers.is_empty());
            match self.start_sntp_stage_for_peer(
                next_peer,
                packet,
                uses_prebuilt_cookie,
                now_ms,
                timeout_ms,
            ) {
                Ok(stage) => {
                    self.sntp_job = Some(SntpJob { meta, stage });
                    out.sntp = SntpEvent::InProgress;
                    out.made_progress = true;
                    return;
                }
                Err(_) => continue,
            }
        }

        // No more candidate peers remain:
        // - During `allow_sntp_resync` (unwinding an already-sane clock), require strict 2-server
        //   quorum (`SNTP_INITIAL_AGREEMENT_SECS`) rather than degrading to a single unverified
        //   sample (`Helium #104 MED-2`).
        // - Otherwise, if we already have one valid sample (e.g. secondary NTP server unreachable
        //   on initial boot), degrade to that sample (protected by TLS `CertificateTimeInvalid`).
        if let Some(first) = meta.first_sample {
            if self.allow_sntp_resync {
                self.sntp_server_cursor = self.sntp_server_cursor.wrapping_add(1);
                out.sntp = SntpEvent::Failed(SntpError::Unsynchronized);
                out.made_progress = true;
            } else {
                Self::emit_sntp_sample(meta.standalone, first, out);
            }
        } else {
            out.sntp = SntpEvent::TimedOut;
            out.made_progress = true;
        }
    }

    #[cold]
    #[inline(never)]
    fn step_sntp<C: Clock, S: SymCrypto>(
        &mut self,
        clock: &C,
        sym: &mut S,
        now_ms: u64,
        out: &mut PollStep,
    ) {
        let Some(SntpJob { mut meta, stage }) = self.sntp_job.take() else {
            return;
        };

        match stage {
            SntpStage::WaitingDns {
                query,
                port,
                started_ms,
                timeout_ms,
            } => match self.poll_dns_ipv4_all(query, started_ms, timeout_ms, now_ms) {
                DnsPollAll::Resolved(mut ips) => {
                    // Filter out the first sample's IP so 2-server quorum always uses 2 distinct IPs.
                    if let Some(first) = &meta.first_sample {
                        ips.retain(|ip| *ip != first.server_ip);
                    } else if ips.len() > 1 {
                        let rot = self.sntp_server_cursor % ips.len();
                        ips.rotate_left(rot);
                    }

                    if ips.is_empty() {
                        self.advance_sntp_to_next_peer(meta, sym, now_ms, out);
                        return;
                    }

                    let primary_ip = ips.remove(0);
                    // Queue any additional distinct DNS-resolved IPs ahead of remaining fallback
                    // targets so 2-IP DNS replies satisfy 2-server quorum (`XAUD-02-R2-01`).
                    for extra_ip in ips.into_iter().rev() {
                        let dup = meta.remaining_peers.iter().any(|p| {
                            matches!(p, SntpPeer::Ip(existing, pport) if *existing == extra_ip && *pport == port)
                        });
                        if !dup {
                            meta.remaining_peers.insert(0, SntpPeer::Ip(extra_ip, port));
                        }
                    }

                    let Ok((packet, uses_prebuilt_cookie)) = next_sntp_packet(&meta, sym) else {
                        out.sntp = SntpEvent::Failed(SntpError::OriginMismatch);
                        out.made_progress = true;
                        return;
                    };
                    let probe_timeout =
                        self.per_peer_sntp_timeout_ms(!meta.remaining_peers.is_empty());
                    self.sntp_job = Some(SntpJob {
                        meta,
                        stage: SntpStage::Active(ActiveSntp {
                            server_ip: primary_ip,
                            server_port: port,
                            packet,
                            uses_prebuilt_cookie,
                            started_ms: now_ms,
                            last_tx_ms: None,
                            timeout_ms: probe_timeout,
                        }),
                    });
                    out.sntp = SntpEvent::InProgress;
                    out.made_progress = true;
                }
                DnsPollAll::Pending => {
                    self.sntp_job = Some(SntpJob {
                        meta,
                        stage: SntpStage::WaitingDns {
                            query,
                            port,
                            started_ms,
                            timeout_ms,
                        },
                    });
                    out.sntp = SntpEvent::InProgress;
                }
                DnsPollAll::Failed | DnsPollAll::TimedOut => {
                    self.advance_sntp_to_next_peer(meta, sym, now_ms, out);
                }
            },
            SntpStage::Active(mut sntp) => {
                if now_ms.saturating_sub(sntp.started_ms) >= sntp.timeout_ms {
                    self.advance_sntp_to_next_peer(meta, sym, now_ms, out);
                    return;
                }
                let allow_sntp_resync = self.allow_sntp_resync;
                let clock_trusted_via_tls = self.clock_trusted_via_tls;
                let tls_time_anchor = self.tls_time_anchor;
                let fallback_floor_unix_secs = self.fallback_floor_unix_secs;
                let udp_sock = self.sockets.get_mut::<udp::Socket>(self.udp_handle);

                let expected_remote = IpEndpoint::new(
                    IpAddress::Ipv4(Ipv4Address::from_octets(sntp.server_ip)),
                    sntp.server_port,
                );
                // Extract the 8-byte client transmit cookie (`[40..48]`) to validate RFC 4330
                // Origin Timestamp before accepting any reply (`NET-05` / `F-16`).
                let mut check_cookie = [0u8; 8];
                check_cookie.copy_from_slice(&sntp.packet[40..48]);

                // Check for incoming SNTP reply — strictly verify source IP & port AND RFC 4330
                // validity; ignore spoofed/bogus packets without clearing `self.sntp_job`!
                while udp_sock.can_recv() {
                    let mut buf = [0u8; 96];
                    if let Ok((n, meta_rx)) = udp_sock.recv_slice(&mut buf) {
                        if meta_rx.endpoint != expected_remote || n < SNTP_PACKET_LEN {
                            continue;
                        }
                        let mut pkt = [0u8; SNTP_PACKET_LEN];
                        pkt.copy_from_slice(&buf[..SNTP_PACKET_LEN]);
                        if let Ok(ts) = parse_response(&pkt, Some(check_cookie)) {
                            if validate_sntp_candidate_inner(
                                allow_sntp_resync,
                                clock_trusted_via_tls,
                                tls_time_anchor,
                                fallback_floor_unix_secs,
                                clock,
                                ts.unix_secs,
                            )
                            .is_err()
                            {
                                continue;
                            }

                            if let Some(first) = meta.first_sample.take() {
                                // Second independent NTP server replied: require agreement within
                                // `SNTP_INITIAL_AGREEMENT_SECS` (30 s, `XAUD-02-R2-01`).
                                if first.ts.unix_secs.abs_diff(ts.unix_secs)
                                    <= SNTP_INITIAL_AGREEMENT_SECS
                                {
                                    if meta.standalone || self.allow_sntp_resync {
                                        out.made_progress = true;
                                        out.sntp = SntpEvent::Synced(ts);
                                    } else {
                                        Self::emit_sntp_sample(false, first, out);
                                    }
                                } else {
                                    // Disagreement > 30 s between 2 NTP servers: reject both and
                                    // rotate starting server cursor for next attempt!
                                    self.sntp_server_cursor =
                                        self.sntp_server_cursor.wrapping_add(1);
                                    out.made_progress = true;
                                    out.sntp = SntpEvent::Failed(SntpError::Unsynchronized);
                                }
                                return;
                            }

                            let sample = FirstSntpSample {
                                server_ip: sntp.server_ip,
                                ts,
                                raw_pkt: pkt,
                                uses_prebuilt_cookie: sntp.uses_prebuilt_cookie,
                            };

                            // On initial unsynced boot (or untrusted TLS-time-error resync), query
                            // a 2nd distinct NTP server whenever >= 2 distinct peers are available
                            // (`XAUD-02-R2-01`).
                            let need_quorum = (valid_wall_clock_secs(clock).is_none()
                                || self.allow_sntp_resync)
                                && has_distinct_peer(&meta.remaining_peers, sntp.server_ip);
                            if need_quorum {
                                meta.first_sample = Some(sample);
                                self.advance_sntp_to_next_peer(meta, sym, now_ms, out);
                                return;
                            }
                            if self.allow_sntp_resync {
                                // Helium #104 MED-2 + Helium #110 MED-2: `allow_sntp_resync` ALWAYS
                                // requires 2 agreeing distinct-IP servers (even when DNS returned
                                // only 1 IP or earlier peer(s) failed/timed out).
                                self.sntp_server_cursor = self.sntp_server_cursor.wrapping_add(1);
                                out.sntp = SntpEvent::Failed(SntpError::Unsynchronized);
                                out.made_progress = true;
                                return;
                            }

                            Self::emit_sntp_sample(meta.standalone, sample, out);
                            return;
                        }
                        // Ignore spoofed / corrupted / mismatched-cookie packet; keep waiting until timeout.
                    }
                }

                // Transmit initial request or retransmit every 1 s.
                let should_tx = sntp
                    .last_tx_ms
                    .is_none_or(|prev| now_ms.saturating_sub(prev) >= SNTP_RETRANSMIT_MS);
                if should_tx
                    && udp_sock.can_send()
                    && udp_sock.send_slice(&sntp.packet, expected_remote).is_ok()
                {
                    sntp.last_tx_ms = Some(now_ms);
                    out.made_progress = true;
                }

                self.sntp_job = Some(SntpJob {
                    meta,
                    stage: SntpStage::Active(sntp),
                });
                out.sntp = SntpEvent::InProgress;
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn step_tcp(&mut self, unix_time_secs: Option<u64>, now_ms: u64, out: &mut PollStep) {
        let Some(job) = self.tcp_job.take() else {
            return;
        };

        match job {
            TcpJob::HttpWaitingDns {
                method,
                req_wire,
                url,
                query,
                started_ms,
            } => match self.poll_dns_ipv4(query, started_ms, self.config.timeout_ms, now_ms) {
                DnsPoll::Resolved(ip) => {
                    match self.begin_http_tcp(method, req_wire, &url, ip, unix_time_secs, now_ms) {
                        Ok(active) => self.tcp_job = Some(TcpJob::HttpActive(Box::new(active))),
                        Err(err) => {
                            self.last_http_via_tls = false;
                            out.http = Some(Err(err));
                        }
                    }
                    out.made_progress = true;
                }
                DnsPoll::Pending => {
                    self.tcp_job = Some(TcpJob::HttpWaitingDns {
                        method,
                        req_wire,
                        url,
                        query,
                        started_ms,
                    });
                }
                DnsPoll::TimedOut => {
                    self.last_http_via_tls = false;
                    out.http = Some(Err(AcmeNetError::DnsTimedOut));
                    out.made_progress = true;
                }
                DnsPoll::Failed => {
                    self.last_http_via_tls = false;
                    out.http = Some(Err(AcmeNetError::DnsFailed));
                    out.made_progress = true;
                }
            },
            TcpJob::HttpActive(mut ex) => {
                if now_ms.saturating_sub(ex.started_ms) >= self.config.timeout_ms {
                    self.last_http_via_tls = false;
                    self.sockets.get_mut::<tcp::Socket>(self.tcp_handle).abort();
                    out.http = Some(Err(AcmeNetError::TimedOut));
                    out.made_progress = true;
                    return;
                }

                let res = poll_active_http(
                    &mut ex,
                    self.sockets.get_mut::<tcp::Socket>(self.tcp_handle),
                );
                match res {
                    Ok(Some(resp)) => {
                        self.last_http_via_tls = ex.tls.is_some();
                        self.sockets.get_mut::<tcp::Socket>(self.tcp_handle).close();
                        out.http = Some(Ok(resp));
                        out.made_progress = true;
                    }
                    Ok(None) => {
                        self.tcp_job = Some(TcpJob::HttpActive(ex));
                    }
                    Err(err) => {
                        self.last_http_via_tls = false;
                        self.sockets.get_mut::<tcp::Socket>(self.tcp_handle).abort();
                        out.http = Some(Err(err));
                        out.made_progress = true;
                    }
                }
            }
        }
    }
}

fn validate_sntp_candidate_inner<C: Clock>(
    allow_sntp_resync: bool,
    clock_trusted_via_tls: bool,
    tls_time_anchor: Option<(u64, u64)>,
    fallback_floor_unix_secs: u64,
    clock: &C,
    candidate_unix: u64,
) -> Result<(), SntpError> {
    if allow_sntp_resync && !clock_trusted_via_tls {
        validate_clock_resync(candidate_unix, fallback_floor_unix_secs)
    } else if candidate_unix < fallback_floor_unix_secs {
        Err(SntpError::TimestampBeforeUnixEpoch)
    } else {
        validate_clock_update(clock, candidate_unix)?;
        if clock_trusted_via_tls {
            // Helium #104 MED-1: fail closed if anchor or wall clock is missing, and bound
            // candidate strictly against the immutable TLS `(anchor_unix, anchor_ms)` anchor
            // so unauthenticated SNTP cannot cumulatively walk the clock ±300 s at a time.
            let (Some((anchor_unix, anchor_ms)), Some(cur)) =
                (tls_time_anchor, valid_wall_clock_secs(clock))
            else {
                return Err(SntpError::TimestampBeforeUnixEpoch);
            };
            let expected =
                anchor_unix.saturating_add(clock.now_ms().saturating_sub(anchor_ms) / 1000);
            if candidate_unix.abs_diff(cur) > MAX_POST_TLS_SNTP_STEP_SECS
                || candidate_unix.abs_diff(expected) > MAX_POST_TLS_SNTP_STEP_SECS
            {
                return Err(SntpError::TimestampBeforeUnixEpoch);
            }
        }
        Ok(())
    }
}

fn is_sane_unix_secs(unix_time_secs: Option<u64>) -> bool {
    unix_time_secs.is_some_and(|t| (MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS).contains(&t))
}

fn valid_wall_clock_secs<C: Clock>(clock: &C) -> Option<u64> {
    clock
        .unix_time_secs()
        .filter(|t| (MIN_SANE_UNIX_SECS..=MAX_SANE_UNIX_SECS).contains(t))
}

/// Generate a non-zero 8-byte RFC 4330 SNTP transmit cookie (`XAUD-02-R2-04`).
///
/// Rejects `[0u8; 8]` (redraws once, else fails closed with [`AcmeNetError::UnseededRng`]).
fn generate_nonzero_sntp_cookie<S: SymCrypto>(sym: &mut S) -> Result<[u8; 8], AcmeNetError> {
    let mut cookie = [0u8; 8];
    sym.fill_random(&mut cookie)
        .map_err(|_| AcmeNetError::UnseededRng)?;
    if cookie == [0u8; 8] {
        sym.fill_random(&mut cookie)
            .map_err(|_| AcmeNetError::UnseededRng)?;
        if cookie == [0u8; 8] {
            return Err(AcmeNetError::UnseededRng);
        }
    }
    Ok(cookie)
}

fn next_sntp_packet<S: SymCrypto>(
    meta: &SntpJobMeta,
    sym: &mut S,
) -> Result<([u8; SNTP_PACKET_LEN], bool), AcmeNetError> {
    if meta.first_sample.is_none() {
        Ok((meta.prebuilt_packet, !meta.standalone))
    } else {
        let cookie = generate_nonzero_sntp_cookie(sym)?;
        Ok((build_request(cookie), false))
    }
}

fn has_distinct_peer(peers: &[SntpPeer], current_ip: [u8; 4]) -> bool {
    peers.iter().any(|p| match p {
        SntpPeer::Ip(ip, _) => *ip != current_ip,
        SntpPeer::Host(_, _) => true,
    })
}

fn parse_origin(url: &str) -> Option<(bool, String, u16)> {
    let parsed = ParsedUrl::parse(url).ok()?;
    Some((parsed.use_tls, parsed.host.to_ascii_lowercase(), parsed.port))
}

#[cold]
#[inline(never)]
fn poll_active_http(
    ex: &mut ActiveHttp,
    sock: &mut tcp::Socket<'_>,
) -> Result<Option<OwnedHttpResponse>, AcmeNetError> {
    if sock.may_send() {
        ex.connected = true;
    }

    let mut peer_closed = false;

    let (eof_ready, tls_stalled_rx) = if let Some(tls) = &mut ex.tls {
        // 1. Drain ciphertext from TCP socket, strictly bounded at `MAX_TLS_RX_CIPHER_BYTES` (`MED-3`).
        while sock.can_recv() && ex.rx_cipher.len() < MAX_TLS_RX_CIPHER_BYTES {
            let max_read = (MAX_TLS_RX_CIPHER_BYTES.saturating_sub(ex.rx_cipher.len())).min(1024);
            if max_read == 0 {
                break;
            }
            let mut tmp = [0u8; 1024];
            match sock.recv_slice(&mut tmp[..max_read]) {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    ex.rx_cipher
                        .try_reserve(n)
                        .map_err(|_| AcmeNetError::Tls(TlsClientError::RecordError))?;
                    ex.rx_cipher.extend_from_slice(&tmp[..n]);
                }
            }
        }

        let rx_before = ex.rx_cipher.len();

        // 2. Drive rustls UnbufferedClientConnection once TCP is connected (or already handshaking).
        if ex.connected || !ex.rx_cipher.is_empty() {
            let mut remaining = &ex.req_wire[ex.req_sent..];
            let before = remaining.len();
            let status = tls.poll_io(
                &mut ex.rx_cipher,
                &mut ex.tx_cipher,
                &mut remaining,
                &mut ex.app_rx,
            )?;
            ex.req_sent += before - remaining.len();
            if status == TlsIoStatus::PeerClosed {
                peer_closed = true;
            }
        }

        // 3. Flush encoded TLS records to TCP socket.
        if !ex.tx_cipher.is_empty() && sock.can_send() {
            if let Ok(n) = sock.send_slice(&ex.tx_cipher) {
                ex.tx_cipher.drain(..n);
            }
        }

        // 4. Feed decrypted plaintext into HTTP/1.1 parser.
        if !ex.app_rx.is_empty() {
            let done = ex.parser.feed(&ex.app_rx)?;
            ex.app_rx.clear();
            if done {
                return Ok(Some(ex.parser.take_response()?));
            }
        }
        (
            ex.rx_cipher.is_empty(),
            !peer_closed && !ex.rx_cipher.is_empty() && ex.rx_cipher.len() == rx_before,
        )
    } else {
        #[cfg(all(target_os = "none", not(feature = "insecure-http")))]
        return Err(AcmeNetError::OriginMismatch);
        #[cfg(not(all(target_os = "none", not(feature = "insecure-http"))))]
        {
            // Plain HTTP/1.1 (host tests or explicit `insecure-http` feature only).
            if ex.connected && ex.req_sent < ex.req_wire.len() && sock.can_send() {
                if let Ok(n) = sock.send_slice(&ex.req_wire[ex.req_sent..]) {
                    ex.req_sent += n;
                }
            }

            while sock.can_recv() {
                let mut tmp = [0u8; 1024];
                match sock.recv_slice(&mut tmp) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if ex.parser.feed(&tmp[..n])? {
                            return Ok(Some(ex.parser.take_response()?));
                        }
                    }
                }
            }
            (true, false)
        }
    };

    // Handle clean TLS close_notify or TCP EOF.
    let tcp_eof = !sock.is_open() || (ex.connected && !sock.may_recv() && !sock.can_recv());
    if tcp_eof && tls_stalled_rx {
        // Peer closed TCP mid-record; rustls cannot consume remaining bytes (`MED-4`).
        return Err(AcmeNetError::TcpClosed);
    }
    // MED-R2: When TLS is active, require authenticated `close_notify` (`peer_closed`) before
    // treating EOF as a complete `UntilEof` response (RFC 8446 §6.1 truncation protection).
    if peer_closed || (ex.tls.is_none() && tcp_eof && eof_ready) {
        if ex.parser.on_eof()? {
            return Ok(Some(ex.parser.take_response()?));
        }
        return Err(AcmeNetError::TcpClosed);
    }
    if tcp_eof && eof_ready {
        return Err(AcmeNetError::TcpClosed);
    }

    Ok(None)
}

// ---------------------------------------------------------------------------
// Zero-alloc `NetDevice` -> `smoltcp::phy::Device` bridge
// ---------------------------------------------------------------------------

const ETH_TYPE_IPV4: u16 = 0x0800;
const ETH_TYPE_ARP: u16 = 0x0806;
const IP_PROTO_TCP: u8 = 6;
const IP_PROTO_UDP: u8 = 17;
const ARP_OPCODE_REPLY: u16 = 2;

#[inline]
fn is_arp_reply(frame: &[u8]) -> bool {
    frame.len() >= 22
        && u16::from_be_bytes([frame[12], frame[13]]) == ETH_TYPE_ARP
        && u16::from_be_bytes([frame[20], frame[21]]) == ARP_OPCODE_REPLY
}

struct BorrowedNetDevice<'a, N: NetDevice> {
    net: &'a mut N,
    rx_buf: &'a mut [u8; MAX_FRAME_LEN],
    tx_buf: &'a mut [u8; MAX_FRAME_LEN],
    suppress_arp_reply: bool,
    prefetched_rx_len: Option<usize>,
}

struct BorrowedRx<'a> {
    buf: &'a mut [u8],
}

impl RxToken for BorrowedRx<'_> {
    fn consume<R, F>(self, f: F) -> R
    where
        F: FnOnce(&[u8]) -> R,
    {
        f(self.buf)
    }
}

struct BorrowedTx<'a, N: NetDevice> {
    net: &'a mut N,
    buf: &'a mut [u8; MAX_FRAME_LEN],
    suppress_arp_reply: bool,
}

impl<N: NetDevice> TxToken for BorrowedTx<'_, N> {
    fn consume<R, F>(self, len: usize, f: F) -> R
    where
        F: FnOnce(&mut [u8]) -> R,
    {
        let clamped = len.min(MAX_FRAME_LEN);
        let slice = &mut self.buf[..clamped];
        let res = f(slice);
        if !(self.suppress_arp_reply && is_arp_reply(slice)) {
            let _ = self.net.send_frame(slice);
        }
        res
    }
}

impl<N: NetDevice> Device for BorrowedNetDevice<'_, N> {
    type RxToken<'a>
        = BorrowedRx<'a>
    where
        Self: 'a;
    type TxToken<'a>
        = BorrowedTx<'a, N>
    where
        Self: 'a;

    fn receive(&mut self, _timestamp: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
        let len = match self.prefetched_rx_len.take() {
            Some(prefetched) => prefetched,
            None => self.net.recv_frame(&mut self.rx_buf[..])?,
        };
        if len == 0 || len > MAX_FRAME_LEN {
            return None;
        }
        Some((
            BorrowedRx {
                buf: &mut self.rx_buf[..len],
            },
            BorrowedTx {
                net: self.net,
                buf: self.tx_buf,
                suppress_arp_reply: self.suppress_arp_reply,
            },
        ))
    }

    fn transmit(&mut self, _timestamp: Instant) -> Option<Self::TxToken<'_>> {
        if !self.net.tx_ready() {
            return None;
        }
        Some(BorrowedTx {
            net: self.net,
            buf: self.tx_buf,
            suppress_arp_reply: self.suppress_arp_reply,
        })
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = self.net.mtu().saturating_add(14).min(MAX_FRAME_LEN);
        caps.max_burst_size = Some(1);
        caps
    }
}

// ---------------------------------------------------------------------------
// Zero-alloc L2 Ethernet Demuxer sharing ONE `NetDevice` between
// `BaoWebServer` (Port 443 + Port 80) and `AcmeNetRunner` (DNS + SNTP + ACME TCP)
// ---------------------------------------------------------------------------

const UDP_DNS_PORT: u16 = 53;
const UDP_MDNS_PORT: u16 = 5353;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SplitRoute {
    ServerOnly,
    OutboundOnly,
    /// Routed strictly to the SSH `NetDevice` view (`ssh_rx`) when `ssh_port` is configured.
    SshOnly,
    /// Delivered to all active L2 consumers (`server_rx` + `outbound_rx`, plus `ssh_rx` when
    /// SSH routing is enabled).
    Both,
    /// Explicitly dropped at L2 demux (e.g. unsolicited UDP or mDNS port 5353).
    Drop,
}

/// Compact RX queue capacity (16 frames) allocated lazily for [`SharedNetDemux`] only when
/// SSH port routing is enabled (`ssh_port.is_some()`).
pub const DEFAULT_SSH_QUEUE_FRAMES: usize = 16;

/// Strict inbound IPv4 UDP allowlist for [`SharedNetDemux`] (`NET-02`).
///
/// Only accepts inbound UDP from `(dns_server_ip, 53)` or active `(sntp_ip, sntp_port)`.
/// Explicitly drops `src_port == 5353` (blocks `smoltcp::socket::dns` mDNS bypass) and all
/// unsolicited UDP datagrams.
#[derive(Debug, Clone)]
pub struct OutboundUdpFilter {
    pub dns_servers: Vec<[u8; 4]>,
    pub active_sntp: Option<([u8; 4], u16)>,
}

impl OutboundUdpFilter {
    pub fn new(dns_servers: Vec<[u8; 4]>, active_sntp: Option<([u8; 4], u16)>) -> Self {
        Self {
            dns_servers,
            active_sntp,
        }
    }
}

/// Classify an incoming L2 Ethernet frame between `BaoWebServer` and `AcmeNetRunner`.
///
/// Backward-compatible wrapper around [`classify_split_frame_with_ssh`] with `ssh_port = None`.
///
/// - ARP -> `Both`
/// - IPv4 UDP -> **strictly filtered** (`NET-02`): explicitly drops `src_port == 5353`, allows
///   `OutboundOnly` ONLY from `(dns_server_ip, 53)` or active `(sntp_ip, sntp_port)`, and drops
///   all other UDP (`SplitRoute::Drop`).
/// - IPv4 TCP with `dst_port` in `[outbound_tcp_min..=outbound_tcp_max]` -> `OutboundOnly`
/// - Everything else (Port 443, Port 80, ICMP) -> `ServerOnly`
pub fn classify_split_frame(
    frame: &[u8],
    outbound_tcp_min: u16,
    outbound_tcp_max: u16,
    udp_filter: &OutboundUdpFilter,
) -> SplitRoute {
    classify_split_frame_with_ssh(frame, outbound_tcp_min, outbound_tcp_max, udp_filter, None)
}

/// Classify an incoming L2 Ethernet frame between `BaoWebServer`, `AcmeNetRunner`, and an
/// optional SSH listener (`ssh_port`, e.g. Port 22).
///
/// - ARP -> `Both` (delivered to `server_rx`, `outbound_rx`, and `ssh_rx` when enabled)
/// - IPv4 UDP -> **strictly filtered** (`NET-02`): explicitly drops `src_port == 5353`, allows
///   `OutboundOnly` ONLY from `(dns_server_ip, 53)` or active `(sntp_ip, sntp_port)`, and drops
///   all other UDP (`SplitRoute::Drop`).
/// - IPv4 TCP with `dst_port` in `[outbound_tcp_min..=outbound_tcp_max]` -> `OutboundOnly`
/// - IPv4 TCP with `Some(dst_port) == ssh_port` (excluding port `0` and Port `443`, and never
///   overlapping `outbound_tcp_min..=outbound_tcp_max`) -> `SshOnly`
/// - Everything else (Port 443, Port 80, ICMP) -> `ServerOnly`
pub fn classify_split_frame_with_ssh(
    frame: &[u8],
    outbound_tcp_min: u16,
    outbound_tcp_max: u16,
    udp_filter: &OutboundUdpFilter,
    ssh_port: Option<u16>,
) -> SplitRoute {
    if frame.len() < 14 {
        return SplitRoute::Drop;
    }
    let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
    match ethertype {
        ETH_TYPE_ARP => SplitRoute::Both,
        ETH_TYPE_IPV4 => {
            if frame.len() < 34 {
                return SplitRoute::Drop;
            }
            let version = frame[14] >> 4;
            let ihl = ((frame[14] & 0x0f) as usize) * 4;
            if version != 4 || ihl < 20 {
                return SplitRoute::Drop;
            }
            // Reject IPv4 fragments (MF bit 0x2000 or non-zero Fragment Offset 0x1fff) so
            // fragmented payloads cannot spoof L4 ports or bypass UDP filtering (`XAUD-02-09`).
            let frag_field = u16::from_be_bytes([frame[20], frame[21]]);
            if (frag_field & 0x3fff) != 0 {
                return SplitRoute::Drop;
            }
            // Reject declared IPv4 Total Length smaller than IHL or exceeding the frame; no
            // `total_len == 0` exemption (`MED-7`).
            let total_len = u16::from_be_bytes([frame[16], frame[17]]) as usize;
            if total_len < ihl || 14usize.saturating_add(total_len) > frame.len() {
                return SplitRoute::Drop;
            }
            let proto = frame[14 + 9];
            let l4_off = 14 + ihl;
            if proto == IP_PROTO_UDP {
                if total_len < ihl + 8 {
                    return SplitRoute::Drop;
                }
                let src_ip = [frame[26], frame[27], frame[28], frame[29]];
                let src_port = u16::from_be_bytes([frame[l4_off], frame[l4_off + 1]]);
                // Explicitly drop mDNS (port 5353) to block unauthenticated mDNS injection (`NET-02`).
                if src_port == UDP_MDNS_PORT {
                    return SplitRoute::Drop;
                }
                if src_port == UDP_DNS_PORT && udp_filter.dns_servers.contains(&src_ip) {
                    return SplitRoute::OutboundOnly;
                }
                if udp_filter.active_sntp == Some((src_ip, src_port)) {
                    return SplitRoute::OutboundOnly;
                }
                return SplitRoute::Drop;
            }
            if proto == IP_PROTO_TCP {
                if total_len < ihl + 4 {
                    return SplitRoute::Drop;
                }
                let dst_port = u16::from_be_bytes([frame[l4_off + 2], frame[l4_off + 3]]);
                if dst_port >= outbound_tcp_min && dst_port <= outbound_tcp_max {
                    return SplitRoute::OutboundOnly;
                }
                if let Some(ssh_p) = ssh_port {
                    if ssh_p != 0 && ssh_p != 443 && dst_port == ssh_p {
                        return SplitRoute::SshOnly;
                    }
                }
            }
            SplitRoute::ServerOnly
        }
        _ => SplitRoute::ServerOnly,
    }
}

struct SshRxQueue {
    queue: FrameQueue,
    pending: usize,
}

impl SshRxQueue {
    fn new(capacity: usize) -> Self {
        Self {
            queue: FrameQueue::new(capacity),
            pending: 0,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }

    #[inline]
    fn pending(&self) -> usize {
        self.pending
    }

    #[inline]
    fn push(&mut self, frame: &[u8]) -> bool {
        if self.queue.push(frame) {
            self.pending += 1;
            true
        } else {
            false
        }
    }

    #[inline]
    fn pop(&mut self, out: &mut [u8]) -> Option<usize> {
        if self.queue.is_empty() {
            self.pending = 0;
            return None;
        }
        // `FrameQueue::pop` consumes one slot whenever non-empty (even if `out` is too small).
        let res = self.queue.pop(out);
        self.pending = if self.queue.is_empty() {
            0
        } else {
            self.pending.saturating_sub(1)
        };
        res
    }
}

/// Zero-allocation L2 frame splitter letting `BaoWebServer`, `AcmeNetRunner`, and an optional
/// SSH server cleanly share a single physical `NetDevice` with strict UDP filtering (`NET-02`)
/// and non-blocking outbound/SSH overflow drop (`NET-05`).
pub struct SharedNetDemux<N: NetDevice> {
    inner: N,
    server_rx: FrameQueue,
    outbound_rx: FrameQueue,
    ssh_port: Option<u16>,
    ssh_rx: Option<SshRxQueue>,
    scratch: Box<[u8; MAX_FRAME_LEN]>,
    outbound_tcp_min: u16,
    outbound_tcp_max: u16,
    udp_filter: OutboundUdpFilter,
    outbound_dropped: u64,
    ssh_dropped: u64,
    udp_filtered: u64,
}

impl<N: NetDevice> SharedNetDemux<N> {
    pub fn new(
        inner: N,
        outbound_tcp_min: u16,
        outbound_tcp_max: u16,
        udp_filter: OutboundUdpFilter,
        queue_frames: usize,
    ) -> Self {
        Self::new_with_queue_sizes(
            inner,
            outbound_tcp_min,
            outbound_tcp_max,
            udp_filter,
            queue_frames,
            queue_frames,
        )
    }

    /// Construct a [`SharedNetDemux`] with independent server/outbound RX queue depths
    /// (`OPT-4A`: when using [`Self::direct_server_net`], `server_queue_frames = 2` saves ~46 KiB
    /// of SRAM because incoming server frames bypass `server_rx` completely).
    pub fn new_with_queue_sizes(
        inner: N,
        outbound_tcp_min: u16,
        outbound_tcp_max: u16,
        udp_filter: OutboundUdpFilter,
        server_queue_frames: usize,
        outbound_queue_frames: usize,
    ) -> Self {
        Self {
            inner,
            server_rx: FrameQueue::new(server_queue_frames),
            outbound_rx: FrameQueue::new(outbound_queue_frames),
            ssh_port: None,
            ssh_rx: None,
            scratch: Box::new([0u8; MAX_FRAME_LEN]),
            outbound_tcp_min,
            outbound_tcp_max,
            udp_filter,
            outbound_dropped: 0,
            ssh_dropped: 0,
            udp_filtered: 0,
        }
    }

    /// Enable TCP port routing for SSH (e.g. Port 22), lazily allocating a compact
    /// [`DEFAULT_SSH_QUEUE_FRAMES`]-frame RX queue.
    pub fn with_ssh_port(mut self, port: u16) -> Self {
        self.set_ssh_port(Some(port));
        self
    }

    /// Enable (`Some(port)`) or disable (`None`) SSH TCP port routing.
    ///
    /// Lazily allocates a [`DEFAULT_SSH_QUEUE_FRAMES`]-frame RX queue on enable and frees it
    /// on `None` so non-SSH builds allocate 0 extra heap bytes.
    pub fn set_ssh_port(&mut self, port: Option<u16>) {
        self.ssh_port = port;
        if port.is_some() {
            self.ssh_rx
                .get_or_insert_with(|| SshRxQueue::new(DEFAULT_SSH_QUEUE_FRAMES));
        } else {
            self.ssh_rx = None;
        }
    }

    #[inline]
    pub fn ssh_port(&self) -> Option<u16> {
        self.ssh_port
    }

    pub fn set_dns_servers(&mut self, dns_servers: Vec<[u8; 4]>) {
        self.udp_filter.dns_servers = dns_servers;
    }

    pub fn set_active_sntp(&mut self, active_sntp: Option<([u8; 4], u16)>) {
        self.udp_filter.active_sntp = active_sntp;
    }

    pub fn udp_filter(&self) -> &OutboundUdpFilter {
        &self.udp_filter
    }

    pub fn outbound_dropped(&self) -> u64 {
        self.outbound_dropped
    }

    pub fn ssh_dropped(&self) -> u64 {
        self.ssh_dropped
    }

    pub fn udp_filtered(&self) -> u64 {
        self.udp_filtered
    }

    pub fn inner(&self) -> &N {
        &self.inner
    }

    pub fn inner_mut(&mut self) -> &mut N {
        &mut self.inner
    }

    #[inline]
    pub fn outbound_rx_is_empty(&self) -> bool {
        self.outbound_rx.is_empty()
    }

    #[inline]
    pub fn server_rx_is_empty(&self) -> bool {
        self.server_rx.is_empty()
    }

    #[inline]
    pub fn ssh_rx_is_empty(&self) -> bool {
        self.ssh_rx.as_ref().is_none_or(SshRxQueue::is_empty)
    }

    #[inline]
    pub fn ssh_rx_pending(&self) -> usize {
        self.ssh_rx.as_ref().map_or(0, SshRxQueue::pending)
    }

    #[inline]
    fn dispatch_non_server(
        route: SplitRoute,
        frame: &[u8],
        outbound_rx: &mut FrameQueue,
        ssh_rx: &mut Option<SshRxQueue>,
        outbound_dropped: &mut u64,
        ssh_dropped: &mut u64,
        udp_filtered: &mut u64,
    ) -> bool {
        match route {
            SplitRoute::ServerOnly => true,
            SplitRoute::Both => {
                if !outbound_rx.push(frame) {
                    *outbound_dropped = outbound_dropped.saturating_add(1);
                }
                if let Some(ssh) = ssh_rx.as_mut() {
                    if !ssh.push(frame) {
                        *ssh_dropped = ssh_dropped.saturating_add(1);
                    }
                }
                true
            }
            SplitRoute::OutboundOnly => {
                if !outbound_rx.push(frame) {
                    *outbound_dropped = outbound_dropped.saturating_add(1);
                }
                false
            }
            SplitRoute::SshOnly => {
                if let Some(ssh) = ssh_rx.as_mut() {
                    if !ssh.push(frame) {
                        *ssh_dropped = ssh_dropped.saturating_add(1);
                    }
                }
                false
            }
            SplitRoute::Drop => {
                *udp_filtered = udp_filtered.saturating_add(1);
                false
            }
        }
    }

    /// Drain up to `max_frames` incoming L2 Ethernet frames and route to `server_rx` /
    /// `outbound_rx` / `ssh_rx`.
    ///
    /// NEVER stops draining the NIC when `outbound_rx` or `ssh_rx` is full (`NET-05`): excess
    /// outbound/SSH frames are dropped cleanly so floods can never stall Port 443 HTTPS traffic.
    pub fn pump_rx(&mut self, max_frames: usize) -> usize {
        let mut moved = 0;
        for _ in 0..max_frames {
            if self.server_rx.is_full() {
                break;
            }
            let Some(len) = self.inner.recv_frame(&mut self.scratch[..]) else {
                break;
            };
            if len == 0 || len > MAX_FRAME_LEN {
                continue;
            }
            let frame = &self.scratch[..len];
            let route = classify_split_frame_with_ssh(
                frame,
                self.outbound_tcp_min,
                self.outbound_tcp_max,
                &self.udp_filter,
                self.ssh_port,
            );
            if Self::dispatch_non_server(
                route,
                frame,
                &mut self.outbound_rx,
                &mut self.ssh_rx,
                &mut self.outbound_dropped,
                &mut self.ssh_dropped,
                &mut self.udp_filtered,
            ) {
                let _ = self.server_rx.push(frame);
            }
            moved += 1;
        }
        moved
    }

    pub fn server_net(&mut self) -> DemuxNetPort<'_, N> {
        DemuxNetPort {
            inner: &mut self.inner,
            rx: &mut self.server_rx,
        }
    }

    /// Zero-copy direct-pull server [`NetDevice`] view (`OPT-4A` / `XAUD-W4A-M01`): reads up to
    /// `32` total incoming Ethernet frames per tick straight from the underlying NIC into the
    /// caller's buffer (eliminating 2× 1.5 KiB frame copies per packet and preventing multiplicative
    /// `32 × 32` drain amplification under UDP/outbound floods).
    pub fn direct_server_net(&mut self) -> DirectDemuxServerPort<'_, N> {
        DirectDemuxServerPort {
            demux: self,
            nic_rx_budget: 32,
        }
    }

    pub fn outbound_net(&mut self) -> DemuxNetPort<'_, N> {
        DemuxNetPort {
            inner: &mut self.inner,
            rx: &mut self.outbound_rx,
        }
    }

    /// Borrowed [`NetDevice`] view for the SSH side of [`SharedNetDemux`].
    pub fn ssh_net(&mut self) -> DemuxSshPort<'_, N> {
        DemuxSshPort {
            inner: &mut self.inner,
            rx: self.ssh_rx.as_mut(),
        }
    }
}

/// Zero-copy direct-pull server [`NetDevice`] view over [`SharedNetDemux`] (`OPT-4A`).
pub struct DirectDemuxServerPort<'a, N: NetDevice> {
    demux: &'a mut SharedNetDemux<N>,
    /// Shared per-tick NIC RX drain budget across all `recv_frame` calls (`XAUD-W4A-M01`).
    nic_rx_budget: usize,
}

impl<N: NetDevice> NetDevice for DirectDemuxServerPort<'_, N> {
    fn mtu(&self) -> usize {
        self.demux.inner.mtu()
    }

    fn mac_addr(&self) -> [u8; 6] {
        self.demux.inner.mac_addr()
    }

    fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
        if let Some(len) = self.demux.server_rx.pop(buf) {
            return Some(len);
        }
        // Pull directly from NIC into `buf`, classifying in place under the shared per-tick
        // `nic_rx_budget` so interleaved UDP/outbound/SSH floods cannot amplify beyond 32 frames/tick.
        while self.nic_rx_budget > 0 {
            self.nic_rx_budget -= 1;
            let len = self.demux.inner.recv_frame(buf)?;
            if len == 0 || len > MAX_FRAME_LEN || len > buf.len() {
                continue;
            }
            let route = classify_split_frame_with_ssh(
                &buf[..len],
                self.demux.outbound_tcp_min,
                self.demux.outbound_tcp_max,
                &self.demux.udp_filter,
                self.demux.ssh_port,
            );
            if SharedNetDemux::<N>::dispatch_non_server(
                route,
                &buf[..len],
                &mut self.demux.outbound_rx,
                &mut self.demux.ssh_rx,
                &mut self.demux.outbound_dropped,
                &mut self.demux.ssh_dropped,
                &mut self.demux.udp_filtered,
            ) {
                return Some(len);
            }
        }
        None
    }

    fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
        self.demux.inner.send_frame(frame)
    }

    #[inline]
    fn tx_ready(&self) -> bool {
        self.demux.inner.tx_ready()
    }

    #[inline]
    fn send_tcp_frame_direct(
        &mut self,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<bool, NetError> {
        self.demux
            .inner
            .send_tcp_frame_direct(frame_len, hdr_words, tcp_partial_sum, p1, p2)
    }

    #[inline]
    fn poll_hw_io(&mut self) {
        self.demux.inner.poll_hw_io();
    }
}

/// Borrowed `NetDevice` view for the SSH side of [`SharedNetDemux`].
///
/// Implements the full [`NetDevice`] surface including zero-copy
/// [`NetDevice::send_tcp_frame_direct`] and [`NetDevice::poll_hw_io`] so `FastTcpPool` on
/// Port 22 shares the physical NIC's direct-to-DMA TX path while reading only frames routed
/// to `ssh_port` (plus ARP for peer MAC learning).
pub struct DemuxSshPort<'a, N: NetDevice> {
    inner: &'a mut N,
    rx: Option<&'a mut SshRxQueue>,
}

impl<N: NetDevice> NetDevice for DemuxSshPort<'_, N> {
    fn mtu(&self) -> usize {
        self.inner.mtu()
    }

    fn mac_addr(&self) -> [u8; 6] {
        self.inner.mac_addr()
    }

    fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
        self.rx.as_deref_mut()?.pop(buf)
    }

    fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
        self.inner.send_frame(frame)
    }

    #[inline]
    fn tx_ready(&self) -> bool {
        self.inner.tx_ready()
    }

    #[inline]
    fn send_tcp_frame_direct(
        &mut self,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<bool, NetError> {
        self.inner
            .send_tcp_frame_direct(frame_len, hdr_words, tcp_partial_sum, p1, p2)
    }

    #[inline]
    fn poll_hw_io(&mut self) {
        self.inner.poll_hw_io();
    }
}

/// Borrowed `NetDevice` view for either the server or outbound side of [`SharedNetDemux`].
pub struct DemuxNetPort<'a, N: NetDevice> {
    inner: &'a mut N,
    rx: &'a mut FrameQueue,
}

impl<N: NetDevice> NetDevice for DemuxNetPort<'_, N> {
    fn mtu(&self) -> usize {
        self.inner.mtu()
    }

    fn mac_addr(&self) -> [u8; 6] {
        self.inner.mac_addr()
    }

    fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
        self.rx.pop(buf)
    }

    fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
        self.inner.send_frame(frame)
    }

    #[inline]
    fn tx_ready(&self) -> bool {
        self.inner.tx_ready()
    }

    #[inline]
    fn poll_hw_io(&mut self) {
        self.inner.poll_hw_io();
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use std::collections::VecDeque;

    use acme_min::{DualSlotNvStore, MemFlash, NvLayout};
    use bao_server::BaoServerConfig;
    use bao_traits::{
        AsyncP256Sign, Clock, CryptoError, CryptoPoll, JobId, NetDevice, NetError, SymCrypto,
    };

    use super::*;

    struct DummyCrypto(u64);

    impl DummyCrypto {
        fn new(seed: u64) -> Self {
            Self(seed | 1)
        }
    }

    impl SymCrypto for DummyCrypto {
        fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
            for b in out.iter_mut() {
                self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
                *b = ((self.0 >> 32) as u8).max(1);
            }
            Ok(())
        }

        fn sha256(&self, _data: &[u8]) -> [u8; 32] {
            [0x42; 32]
        }

        fn aes128_gcm_encrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
        ) -> Result<[u8; 16], CryptoError> {
            Ok([0; 16])
        }

        fn aes128_gcm_decrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
            _tag: &[u8; 16],
        ) -> Result<(), CryptoError> {
            Ok(())
        }
    }

    impl AsyncP256Sign for DummyCrypto {
        fn public_key_sec1(&self) -> [u8; 65] {
            let mut pk = [0u8; 65];
            pk[0] = 0x04;
            pk
        }

        fn submit_p256_sign(&mut self, _digest: &[u8; 32]) -> Result<JobId, CryptoError> {
            Ok(JobId(1))
        }

        fn poll_p256_sign(&mut self, _id: JobId) -> CryptoPoll<[u8; 64]> {
            CryptoPoll::Ready(Ok([0x11; 64]))
        }

        fn cancel_p256_sign(&mut self, _id: JobId) {}
    }

    struct DummyNet {
        mac: [u8; 6],
        rx: VecDeque<Vec<u8>>,
        tx: Vec<Vec<u8>>,
        ready: bool,
    }

    impl DummyNet {
        fn new(mac: [u8; 6]) -> Self {
            Self {
                mac,
                rx: VecDeque::new(),
                tx: Vec::new(),
                ready: true,
            }
        }
    }

    impl NetDevice for DummyNet {
        fn mac_addr(&self) -> [u8; 6] {
            self.mac
        }

        fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
            let f = self.rx.pop_front()?;
            let n = f.len().min(buf.len());
            buf[..n].copy_from_slice(&f[..n]);
            Some(n)
        }

        fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
            if !self.ready {
                return Err(NetError::TxFull);
            }
            self.tx.push(frame.to_vec());
            Ok(())
        }

        fn tx_ready(&self) -> bool {
            self.ready
        }
    }

    struct ManualClock {
        now_ms: u64,
        unix_secs: Option<u64>,
    }

    impl Clock for ManualClock {
        fn now_ms(&self) -> u64 {
            self.now_ms
        }

        fn unix_time_secs(&self) -> Option<u64> {
            self.unix_secs
        }

        fn set_unix_time_secs(&mut self, secs: u64) {
            self.unix_secs = Some(secs);
        }
    }

    fn make_arp_request_frame(src_mac: [u8; 6], src_ip: [u8; 4], dst_ip: [u8; 4]) -> Vec<u8> {
        let mut f = vec![0u8; 42];
        f[0..6].copy_from_slice(&[0xff; 6]);
        f[6..12].copy_from_slice(&src_mac);
        f[12..14].copy_from_slice(&0x0806u16.to_be_bytes());
        f[14..16].copy_from_slice(&1u16.to_be_bytes()); // Ethernet
        f[16..18].copy_from_slice(&0x0800u16.to_be_bytes()); // IPv4
        f[18] = 6;
        f[19] = 4;
        f[20..22].copy_from_slice(&1u16.to_be_bytes()); // ARP request
        f[22..28].copy_from_slice(&src_mac);
        f[28..32].copy_from_slice(&src_ip);
        f[38..42].copy_from_slice(&dst_ip);
        f
    }

    #[test]
    fn demux_net_port_delegates_tx_ready_and_reports_empty_queues() {
        let mac = [0x02, 0xba, 0x01, 0x00, 0x00, 0x01];
        let nic = DummyNet::new(mac);
        let mut demux = SharedNetDemux::new(
            nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![[10, 77, 0, 1]], None),
            8,
        );

        assert!(demux.outbound_rx_is_empty());
        assert!(demux.server_rx_is_empty());
        assert!(demux.server_net().tx_ready());
        assert!(demux.outbound_net().tx_ready());

        demux.inner_mut().ready = false;
        assert!(!demux.server_net().tx_ready());
        assert!(!demux.outbound_net().tx_ready());

        demux.inner_mut().ready = true;
        assert!(demux.server_net().tx_ready());
        assert!(demux.outbound_net().tx_ready());
    }

    #[test]
    fn acme_runner_idle_gate_10hz_and_immediate_rx_and_sni_wake() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let gw_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x02];
        let dev_ip = [10, 77, 0, 2];
        let gw_ip = [10, 77, 0, 1];

        let nic = DummyNet::new(dev_mac);
        let mut demux = SharedNetDemux::new(
            nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![gw_ip], None),
            8,
        );

        let mut clock = ManualClock {
            now_ms: 1_000,
            unix_secs: Some(DEFAULT_FALLBACK_UNIX_SECS + 100),
        };
        let mut sym = DummyCrypto::new(0x1111);
        let mut acct_signer = DummyCrypto::new(0x2222);
        let mut leaf_signer = DummyCrypto::new(0x3333);
        let mut nv = DualSlotNvStore::new(MemFlash::new(16 * 1024), NvLayout::default_16k())
            .expect("nv store");

        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = dev_mac;
        srv_cfg.local_ip = dev_ip;
        srv_cfg.gateway_ip = Some(gw_ip);
        srv_cfg.max_https_conns = 2;
        srv_cfg.random_seed = 0xAC0E_1001_0001;

        let mut server = {
            let mut snet = demux.server_net();
            BaoWebServer::new(srv_cfg, &mut snet, &clock)
        };
        // Pre-sync server's SNTP driver via HTTP Date so `poll_sntp_request` is idle for 6 hours.
        server
            .on_http_date_fallback("Sat, 26 Dec 2026 12:00:00 GMT", &mut clock)
            .expect("sync sntp driver");

        let mut cfg = AcmeNetConfig::new(0xDEAD_BEEF_CAFE_BABEu64);
        cfg.mac_addr = dev_mac;
        cfg.ipv4_addr = dev_ip;
        cfg.gateway_ipv4 = Some(gw_ip);
        cfg.dns_servers = vec![gw_ip];
        cfg.suppress_arp_reply = true;

        let mut runner = {
            let mut onet = demux.outbound_net();
            AcmeNetRunner::new(cfg, &mut onet, clock.now_ms())
        };
        assert!(runner.is_idle());

        // Tick 0 at t = 1_000 ms: first idle poll runs 1x poll_smoltcp (Step 4 skipped since idle).
        {
            let mut onet = demux.outbound_net();
            let st = runner.drive_server(
                &mut server,
                &mut onet,
                &mut acct_signer,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            );
            assert!(!st.made_progress);
        }
        assert!(runner.is_idle());
        assert_eq!(runner.smoltcp_poll_count, 1);

        // Next 99 ms (t = 1_001..=1_099): completely idle -> 0 poll_smoltcp() calls!
        for t in 1_001..1_100u64 {
            clock.now_ms = t;
            let mut onet = demux.outbound_net();
            let st = runner.drive_server(
                &mut server,
                &mut onet,
                &mut acct_signer,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            );
            assert!(!st.made_progress);
        }
        assert_eq!(
            runner.smoltcp_poll_count, 1,
            "idle drive_server MUST skip poll_smoltcp for < 100 ms"
        );

        // At t = 1_100 ms (+100 ms): 10 Hz periodic idle poll runs exactly once!
        clock.now_ms = 1_100;
        {
            let mut onet = demux.outbound_net();
            let _ = runner.drive_server(
                &mut server,
                &mut onet,
                &mut acct_signer,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            );
        }
        assert_eq!(runner.smoltcp_poll_count, 2);

        // At t = 1_105 ms (+5 ms): inject an ARP frame into outbound_rx -> immediate 0-delay wake!
        clock.now_ms = 1_105;
        demux
            .inner_mut()
            .rx
            .push_back(make_arp_request_frame(gw_mac, gw_ip, dev_ip));
        demux.pump_rx(4);
        assert!(!demux.outbound_rx_is_empty());
        {
            let mut onet = demux.outbound_net();
            let _ = runner.drive_server(
                &mut server,
                &mut onet,
                &mut acct_signer,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            );
        }
        assert!(
            demux.outbound_rx_is_empty(),
            "queued outbound RX frame must be consumed immediately"
        );
        assert!(
            runner.smoltcp_poll_count >= 3,
            "queued outbound RX frame must wake poll_smoltcp immediately with 0 ms delay"
        );
    }

    #[test]
    fn low4_try_new_validates_ephemeral_port_bounds() {
        let mut net = DummyNet::new([0x02, 0xba, 0x0c, 0x10, 0x00, 0x01]);
        let mut cfg_zero = AcmeNetConfig::new(0x1234);
        cfg_zero.local_tcp_port_min = 0;
        assert_eq!(
            AcmeNetRunner::try_new(cfg_zero, &mut net, 0).err(),
            Some(AcmeNetError::InvalidConfig)
        );

        let mut cfg_inv = AcmeNetConfig::new(0x1234);
        cfg_inv.local_tcp_port_min = 50_000;
        cfg_inv.local_tcp_port_max = 49_999;
        assert_eq!(
            AcmeNetRunner::try_new(cfg_inv, &mut net, 0).err(),
            Some(AcmeNetError::InvalidConfig)
        );

        let mut cfg_eq = AcmeNetConfig::new(0x1234);
        cfg_eq.local_tcp_port_min = 50_000;
        cfg_eq.local_tcp_port_max = 50_000;
        let mut runner = AcmeNetRunner::try_new(cfg_eq, &mut net, 0).expect("min == max valid");
        assert_eq!(runner.alloc_tcp_port(), 50_000);
        assert_eq!(runner.alloc_tcp_port(), 50_000);
    }

    #[test]
    fn med7_classify_split_frame_enforces_total_len_and_probe_deadline_refreshes() {
        let filter = OutboundUdpFilter::new(vec![[10, 77, 0, 1]], None);
        let mut f = vec![0u8; 14 + 20 + 8];
        f[12..14].copy_from_slice(&ETH_TYPE_IPV4.to_be_bytes());
        f[14] = 0x45; // v4, IHL=20
        f[14 + 9] = IP_PROTO_UDP;
        f[26..30].copy_from_slice(&[10, 77, 0, 1]);
        f[34..36].copy_from_slice(&53u16.to_be_bytes());
        f[36..38].copy_from_slice(&50_000u16.to_be_bytes());

        // `total_len == 0` MUST be dropped (no exemption).
        assert_eq!(
            classify_split_frame(&f, 49_201, 49_999, &filter),
            SplitRoute::Drop
        );
        // UDP with `total_len = 24 < ihl + 8` MUST be dropped.
        f[16..18].copy_from_slice(&24u16.to_be_bytes());
        assert_eq!(
            classify_split_frame(&f, 49_201, 49_999, &filter),
            SplitRoute::Drop
        );
        // `14 + total_len > frame.len()` MUST be dropped.
        f[16..18].copy_from_slice(&29u16.to_be_bytes());
        assert_eq!(
            classify_split_frame(&f, 49_201, 49_999, &filter),
            SplitRoute::Drop
        );
        // Valid UDP `total_len = 28` passes.
        f[16..18].copy_from_slice(&28u16.to_be_bytes());
        assert_eq!(
            classify_split_frame(&f, 49_201, 49_999, &filter),
            SplitRoute::OutboundOnly
        );

        // TCP with `total_len = 23 < ihl + 4` MUST be dropped; `24` passes.
        f[14 + 9] = IP_PROTO_TCP;
        f[36..38].copy_from_slice(&49_500u16.to_be_bytes());
        f[16..18].copy_from_slice(&23u16.to_be_bytes());
        assert_eq!(
            classify_split_frame(&f, 49_201, 49_999, &filter),
            SplitRoute::Drop
        );
        f[16..18].copy_from_slice(&24u16.to_be_bytes());
        assert_eq!(
            classify_split_frame(&f, 49_201, 49_999, &filter),
            SplitRoute::OutboundOnly
        );
    }

    #[test]
    fn med6_start_sntp_inner_falls_back_to_ip_peer_when_dns_host_peer_fails() {
        let mut net = DummyNet::new([0x02, 0xba, 0x0c, 0x10, 0x00, 0x01]);
        let mut cfg = AcmeNetConfig::new(0x5555);
        // Invalid hostname forces `start_dns_a` (`StartQueryError::InvalidName`) to fail on peer 0.
        cfg.sntp_target = SntpTarget::Host(String::new(), SNTP_PORT);
        cfg.sntp_fallback_targets = vec![SntpTarget::Ip([162, 159, 200, 1], SNTP_PORT)];

        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 100).unwrap();
        let mut sym = DummyCrypto::new(0x77);
        runner
            .start_sntp_standalone(100, &mut sym)
            .expect("must fall back to IP peer when DNS peer fails");
        assert_eq!(
            runner.active_sntp_endpoint(),
            Some(([162, 159, 200, 1], SNTP_PORT))
        );
    }

    #[test]
    fn med4_poll_active_http_aborts_immediately_on_truncated_tls_record_plus_eof() {
        use alloc::sync::Arc;
        let _sym_lock = crate::tls_provider::TEST_ACTIVE_SYM_LOCK.lock();
        // Register dummy sym crypto so `TlsClient::new` succeeds.
        register_shared_sym_crypto(Arc::new(SymCryptoMutex::new(DummyCrypto::new(0x1234))));
        let tls = TlsClient::new(
            "acme.example.org",
            &TrustAnchors::isrg_x2(),
            DEFAULT_FALLBACK_UNIX_SECS,
        )
        .expect("TlsClient");
        let mut ex = ActiveHttp {
            req_wire: b"GET / HTTP/1.1\r\nHost: acme.example.org\r\n\r\n".to_vec(),
            req_sent: 0,
            tls: Some(tls),
            // Partial 3-byte TLS record header that rustls cannot consume + closed TCP socket.
            rx_cipher: vec![0x16, 0x03, 0x03],
            tx_cipher: Vec::new(),
            app_rx: Vec::new(),
            parser: HttpResponseParser::new(HttpMethod::Get),
            started_ms: 0,
            connected: true,
        };
        let mut closed_sock = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 128]),
            tcp::SocketBuffer::new(vec![0u8; 128]),
        );
        // Socket is closed (`!sock.is_open()` -> `tcp_eof == true`).
        assert_eq!(
            poll_active_http(&mut ex, &mut closed_sock),
            Err(AcmeNetError::TcpClosed)
        );
        clear_sym_crypto();
    }

    #[test]
    fn med1_tls13_new_session_ticket_http_response_close_notify_and_tcp_fin_in_one_burst() {
        use alloc::sync::Arc;
        use bao_sim_host::bio_sim_model::{BioCryptoSim, BioSimConfig};
        use p256::ecdsa::signature::Signer as _;
        use rustls::pki_types::CertificateDer;
        use rustls::server::{ResolvesServerCert, ServerConfig, UnbufferedServerConnection};
        use rustls::sign::{CertifiedKey, Signer as RustlsSigner, SigningKey as RustlsSigningKey};
        use rustls::unbuffered::{ConnectionState, EncodeError, EncryptError, UnbufferedStatus};
        use rustls::{SignatureAlgorithm, SignatureScheme, version};

        #[derive(Debug)]
        struct TestP256Signer {
            sk: p256::ecdsa::SigningKey,
        }
        impl RustlsSigner for TestP256Signer {
            fn sign(&self, message: &[u8]) -> Result<Vec<u8>, rustls::Error> {
                let sig: p256::ecdsa::DerSignature = self.sk.sign(message);
                Ok(sig.as_bytes().to_vec())
            }
            fn scheme(&self) -> SignatureScheme {
                SignatureScheme::ECDSA_NISTP256_SHA256
            }
        }
        #[derive(Debug)]
        struct TestP256Key {
            sk: p256::ecdsa::SigningKey,
        }
        impl RustlsSigningKey for TestP256Key {
            fn choose_scheme(
                &self,
                offered: &[SignatureScheme],
            ) -> Option<Box<dyn RustlsSigner>> {
                offered
                    .contains(&SignatureScheme::ECDSA_NISTP256_SHA256)
                    .then(|| Box::new(TestP256Signer { sk: self.sk.clone() }) as Box<dyn RustlsSigner>)
            }
            fn algorithm(&self) -> SignatureAlgorithm {
                SignatureAlgorithm::ECDSA
            }
        }
        #[derive(Debug)]
        struct FixedCertResolver(Arc<CertifiedKey>);
        impl ResolvesServerCert for FixedCertResolver {
            fn resolve(
                &self,
                _client_hello: rustls::server::ClientHello<'_>,
            ) -> Option<Arc<CertifiedKey>> {
                Some(Arc::clone(&self.0))
            }
        }

        // Build a valid P-256 CA + leaf certificate chain for "acme.example.org" (rustls-webpki
        // enforces BasicConstraints cA=TRUE on CA and cA=FALSE on end-entity).
        let mut ca_sk_bytes = [0u8; 32];
        ca_sk_bytes[31] = 0x35;
        let ca_sk = p256::ecdsa::SigningKey::from_bytes(&ca_sk_bytes.into()).unwrap();
        let ca_pk: [u8; 65] = ca_sk
            .verifying_key()
            .to_encoded_point(false)
            .as_bytes()
            .try_into()
            .unwrap();

        let mut sk_bytes = [0u8; 32];
        sk_bytes[31] = 0x37;
        let sk = p256::ecdsa::SigningKey::from_bytes(&sk_bytes.into()).unwrap();
        let pk: [u8; 65] = sk
            .verifying_key()
            .to_encoded_point(false)
            .as_bytes()
            .try_into()
            .unwrap();

        let (ca_der, leaf_der) = {
            use acme_min::der::{DerWriter, OID_COMMON_NAME, OID_SUBJECT_ALT_NAME};
            const OID_BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
            const OID_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
            let write_cn = |w: &mut DerWriter, cn: &str| {
                w.write_sequence(|dn| {
                    dn.write_set(|rdn| {
                        rdn.write_sequence(|atv| {
                            atv.write_tlv(0x06, OID_COMMON_NAME);
                            atv.write_tlv(0x0c, cn.as_bytes());
                        });
                    });
                });
            };
            let mut ca_w = DerWriter::with_capacity(512);
            ca_w.write_sequence(|tbs| {
                tbs.write_context_constructed(0, |v| v.write_integer_u64(2));
                tbs.write_integer_u64(0x1001);
                tbs.write_ecdsa_sha256_alg_id();
                write_cn(tbs, "Test Root CA");
                tbs.write_sequence(|val| {
                    val.write_tlv(0x17, b"260101000000Z");
                    val.write_tlv(0x17, b"271231235959Z");
                });
                write_cn(tbs, "Test Root CA");
                tbs.write_p256_spki(&ca_pk).unwrap();
                tbs.write_context_constructed(3, |ext_wrap| {
                    ext_wrap.write_sequence(|exts| {
                        exts.write_sequence(|ext| {
                            ext.write_tlv(0x06, OID_BASIC_CONSTRAINTS);
                            ext.write_bool(true);
                            let mut bc = DerWriter::with_capacity(16);
                            bc.write_sequence(|s| s.write_bool(true));
                            ext.write_tlv(0x04, &bc.into_vec());
                        });
                        exts.write_sequence(|ext| {
                            ext.write_tlv(0x06, OID_KEY_USAGE);
                            ext.write_bool(true);
                            let mut ku = DerWriter::with_capacity(8);
                            ku.write_tlv(0x03, &[0x02, 0x04]); // keyCertSign
                            ext.write_tlv(0x04, &ku.into_vec());
                        });
                    });
                });
            });
            let ca_tbs = ca_w.into_vec();
            let ca_sig: p256::ecdsa::Signature = ca_sk.sign(&ca_tbs);
            let ca_sig_raw: [u8; 64] = ca_sig.to_bytes().into();
            let ca_der = acme_min::assemble_alpn01_cert(&ca_tbs, &ca_sig_raw);

            let mut leaf_w = DerWriter::with_capacity(512);
            leaf_w.write_sequence(|tbs| {
                tbs.write_context_constructed(0, |v| v.write_integer_u64(2));
                tbs.write_integer_u64(0x1002);
                tbs.write_ecdsa_sha256_alg_id();
                write_cn(tbs, "Test Root CA");
                tbs.write_sequence(|val| {
                    val.write_tlv(0x17, b"260101000000Z");
                    val.write_tlv(0x17, b"271231235959Z");
                });
                write_cn(tbs, "acme.example.org");
                tbs.write_p256_spki(&pk).unwrap();
                tbs.write_context_constructed(3, |ext_wrap| {
                    ext_wrap.write_sequence(|exts| {
                        exts.write_sequence(|ext| {
                            ext.write_tlv(0x06, OID_BASIC_CONSTRAINTS);
                            ext.write_bool(true);
                            let mut bc = DerWriter::with_capacity(8);
                            bc.write_sequence(|_| {});
                            ext.write_tlv(0x04, &bc.into_vec());
                        });
                        exts.write_sequence(|ext| {
                            ext.write_tlv(0x06, OID_KEY_USAGE);
                            ext.write_bool(true);
                            let mut ku = DerWriter::with_capacity(8);
                            ku.write_tlv(0x03, &[0x07, 0x80]); // digitalSignature
                            ext.write_tlv(0x04, &ku.into_vec());
                        });
                        exts.write_sequence(|ext| {
                            ext.write_tlv(0x06, OID_SUBJECT_ALT_NAME);
                            let mut san = DerWriter::with_capacity(32);
                            san.write_sequence(|s| s.write_context_primitive(2, b"acme.example.org"));
                            ext.write_tlv(0x04, &san.into_vec());
                        });
                    });
                });
            });
            let leaf_tbs = leaf_w.into_vec();
            let leaf_sig: p256::ecdsa::Signature = ca_sk.sign(&leaf_tbs);
            let leaf_sig_raw: [u8; 64] = leaf_sig.to_bytes().into();
            let leaf_der = acme_min::assemble_alpn01_cert(&leaf_tbs, &leaf_sig_raw);
            (ca_der, leaf_der)
        };

        let _sym_lock = crate::tls_provider::TEST_ACTIVE_SYM_LOCK.lock();
        let sim_cfg = BioSimConfig {
            x25519_latency_us: 0,
            p256_latency_us: 0,
            ..BioSimConfig::default()
        };
        let sim = BioCryptoSim::new_deterministic(sim_cfg, &sk_bytes, 0xCAFE_BABE).unwrap();
        register_shared_sym_crypto(Arc::new(SymCryptoMutex::new(sim)));

        let provider = Arc::new(acme_crypto_provider());
        let time = Arc::new(crate::tls_provider::SnapshotTimeProvider::new(
            DEFAULT_FALLBACK_UNIX_SECS,
        ));
        let ck = Arc::new(CertifiedKey::new(
            vec![CertificateDer::from(leaf_der)],
            Arc::new(TestP256Key { sk }),
        ));
        let mut srv_cfg = ServerConfig::builder_with_details(provider, time)
            .with_protocol_versions(&[&version::TLS13])
            .unwrap()
            .with_no_client_auth()
            .with_cert_resolver(Arc::new(FixedCertResolver(ck)));
        srv_cfg.send_tls13_tickets = 2;
        let mut server = UnbufferedServerConnection::new(Arc::new(srv_cfg)).unwrap();

        let anchors = TrustAnchors::from_der_certs(vec![ca_der]);
        let mut client =
            TlsClient::new("acme.example.org", &anchors, DEFAULT_FALLBACK_UNIX_SECS).unwrap();

        let mut c2s = Vec::new();
        let mut s2c = Vec::new();
        let req = b"GET /dir HTTP/1.1\r\nHost: acme.example.org\r\nConnection: close\r\n\r\n";
        let mut req_rem: &[u8] = req;
        let mut client_app_rx = Vec::new();
        let mut server_got_req = Vec::new();
        let mut server_replied = false;

        // Complete TLS 1.3 handshake and have server emit:
        // [NewSessionTicket x2] + [AppData(HTTP/1.1 200 UntilEof)] + [close_notify]
        // all into `s2c` as ONE combined ciphertext burst!
        for _ in 0..32 {
            // Stop feeding client once the client has sent its HTTP request and server has replied.
            if !server_replied {
                let _ = client.poll_io(&mut s2c, &mut c2s, &mut req_rem, &mut client_app_rx).unwrap();
            }

            // Advance server
            for _ in 0..16 {
                let UnbufferedStatus { mut discard, state } =
                    server.process_tls_records(&mut c2s);
                let mut brk = false;
                match state.unwrap() {
                    ConnectionState::EncodeTlsData(mut enc) => {
                        let mut tmp = vec![0u8; 4096];
                        let n = match enc.encode(&mut tmp) {
                            Ok(n) => n,
                            Err(EncodeError::InsufficientSize(r)) => {
                                tmp.resize(r.required_size, 0);
                                enc.encode(&mut tmp).unwrap()
                            }
                            Err(e) => panic!("encode err: {e:?}"),
                        };
                        s2c.extend_from_slice(&tmp[..n]);
                    }
                    ConnectionState::TransmitTlsData(tx) => tx.done(),
                    ConnectionState::ReadTraffic(mut rd) => {
                        while let Some(res) = rd.next_record() {
                            let rec = res.unwrap();
                            server_got_req.extend_from_slice(rec.payload);
                            discard += rec.discard;
                        }
                    }
                    ConnectionState::WriteTraffic(mut wr) => {
                        if !server_got_req.is_empty() && !server_replied {
                            let http_resp =
                                b"HTTP/1.1 200 OK\r\nConnection: close\r\n\r\nhello-med1-burst";
                            let mut tmp = vec![0u8; 256];
                            let n1 = match wr.encrypt(http_resp, &mut tmp) {
                                Ok(n) => n,
                                Err(EncryptError::InsufficientSize(r)) => {
                                    tmp.resize(r.required_size, 0);
                                    wr.encrypt(http_resp, &mut tmp).unwrap()
                                }
                                Err(e) => panic!("encrypt err: {e:?}"),
                            };
                            s2c.extend_from_slice(&tmp[..n1]);
                            let mut close_tmp = vec![0u8; 128];
                            let n2 = wr.queue_close_notify(&mut close_tmp).unwrap();
                            s2c.extend_from_slice(&close_tmp[..n2]);
                            server_replied = true;
                        }
                        brk = true;
                    }
                    ConnectionState::BlockedHandshake => brk = true,
                    _ => brk = true,
                }
                if discard > 0 {
                    c2s.drain(..discard);
                }
                if brk {
                    break;
                }
            }
            if server_replied {
                break;
            }
        }

        assert!(server_replied, "TLS 1.3 handshake + server burst must complete");
        assert!(req_rem.is_empty(), "client sent HTTP request");
        assert!(
            !s2c.is_empty(),
            "s2c holds NewSessionTicket + HTTP response + close_notify burst"
        );

        // Now deliver the ENTIRE burst (`NewSessionTicket` + HTTP `UntilEof` response + `close_notify`)
        // to `poll_active_http` with a CLOSED TCP socket (`tcp_eof == true`, simulating TCP FIN
        // arriving in the same burst!).
        let mut ex = ActiveHttp {
            req_wire: req.to_vec(),
            req_sent: req.len(),
            tls: Some(client),
            rx_cipher: s2c,
            tx_cipher: Vec::new(),
            app_rx: Vec::new(),
            parser: HttpResponseParser::new(HttpMethod::Get),
            started_ms: 0,
            connected: true,
        };
        let mut closed_sock = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0u8; 128]),
            tcp::SocketBuffer::new(vec![0u8; 128]),
        );

        let resp = poll_active_http(&mut ex, &mut closed_sock)
            .expect("MED-1: NewSessionTicket + HTTP response + close_notify + TCP FIN MUST succeed")
            .expect("MED-1: response must complete in the same burst");
        assert_eq!(resp.status, 200);
        assert_eq!(resp.body, b"hello-med1-burst");
        clear_sym_crypto();
    }

    #[test]
    fn med2_on_untrusted_tls_time_error_cancels_waiting_dns_query_slots() {
        let mut net = DummyNet::new([0x02, 0xba, 0x0c, 0x10, 0x00, 0x01]);
        let mut cfg = AcmeNetConfig::new(0x9999);
        cfg.sntp_target = SntpTarget::Host(String::from("ntp1.example.org"), SNTP_PORT);
        cfg.sntp_fallback_targets = vec![SntpTarget::Host(
            String::from("ntp2.example.org"),
            SNTP_PORT,
        )];
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 100).unwrap();
        let mut sym = DummyCrypto::new(0x44);
        let mut clock = ManualClock {
            now_ms: 100,
            unix_secs: Some(DEFAULT_FALLBACK_UNIX_SECS),
        };

        // Start initial DNS-backed SNTP job (consumes 1 of 2 smoltcp DNS query slots).
        runner
            .start_sntp_standalone(clock.now_ms, &mut sym)
            .expect("initial DNS SNTP");
        assert!(runner.is_sntp_busy());

        // Trigger on_untrusted_tls_time_error across the full 4-attempt budget (> 2 DNS slots!),
        // spacing calls by `UNTRUSTED_TLS_RESYNC_COOLDOWN_MS` (60 s, `HIGH-1`). Without MED-2
        // cancel, slot exhaustion would cause the 3rd+ call to fail with DnsFailed.
        for i in 1..=(MAX_UNTRUSTED_TLS_RESYNC_ATTEMPTS as u64) {
            clock.now_ms = 100 + i * UNTRUSTED_TLS_RESYNC_COOLDOWN_MS;
            assert!(runner.on_untrusted_tls_time_error(&mut clock, &mut sym));
            assert!(
                runner.is_sntp_busy(),
                "DNS query slot leaked on iteration {i}"
            );
            assert_eq!(
                clock.unix_time_secs(),
                Some(DEFAULT_FALLBACK_UNIX_SECS),
                "HIGH-1: clock MUST NOT be wiped to 0 on iteration {i}"
            );
        }
        // Budget exhausted -> 5th call returns false!
        clock.now_ms += UNTRUSTED_TLS_RESYNC_COOLDOWN_MS;
        assert!(!runner.on_untrusted_tls_time_error(&mut clock, &mut sym));
    }

    #[test]
    fn high1_certificate_time_invalid_preserves_clock_and_rate_limits_resync() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let mut net = DummyNet::new(dev_mac);
        let cfg = AcmeNetConfig::new(0x1357);
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 1_000).unwrap();
        let mut sym = DummyCrypto::new(0x31);
        let mut acct_signer = DummyCrypto::new(0x32);
        let mut leaf_signer = DummyCrypto::new(0x33);
        let synced_unix = DEFAULT_FALLBACK_UNIX_SECS + 500;
        let mut clock = ManualClock {
            now_ms: 1_000,
            unix_secs: Some(synced_unix),
        };
        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = dev_mac;
        srv_cfg.max_https_conns = 1;
        srv_cfg.random_seed = 0xAC0E_1002_0001;
        let mut server = BaoWebServer::new(srv_cfg, &mut net, &clock);

        // 1. Rogue `CertificateTimeInvalid` MUST keep clock intact (NEVER wipe to 0!) and
        //    trigger SNTP resync.
        clock.now_ms = 2_000;
        let mut step = AcmeNetStep::idle();
        runner.handle_http_result(
            Err(AcmeNetError::Tls(TlsClientError::CertificateTimeInvalid)),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step,
        );
        assert_eq!(
            clock.unix_time_secs(),
            Some(synced_unix),
            "HIGH-1: rogue CertificateTimeInvalid MUST NOT wipe synced clock to 0"
        );
        assert!(runner.is_sntp_resync_pending());
        assert!(runner.is_sntp_busy());

        // 2. Second `CertificateTimeInvalid` within 60 s cooldown MUST be rate-limited (returns false).
        clock.now_ms = 2_000 + UNTRUSTED_TLS_RESYNC_COOLDOWN_MS - 1;
        assert!(
            !runner.on_untrusted_tls_time_error(&mut clock, &mut sym),
            "HIGH-1: resync MUST be rate-limited within 60 s cooldown"
        );
        assert_eq!(clock.unix_time_secs(), Some(synced_unix));

        // 3. After 60 s cooldown, resync triggers again without wiping clock.
        clock.now_ms = 2_000 + UNTRUSTED_TLS_RESYNC_COOLDOWN_MS;
        assert!(runner.on_untrusted_tls_time_error(&mut clock, &mut sym));
        assert_eq!(clock.unix_time_secs(), Some(synced_unix));

        // 4. MED-9F-1: Terminal SNTP resync outcomes (TimedOut, Failed, Synced Err) MUST clear
        //    `allow_sntp_resync` so idle gate recovers and step-lock is never stuck open!
        for term in [
            SntpEvent::TimedOut,
            SntpEvent::Failed(SntpError::Unsynchronized),
            SntpEvent::Synced(SntpTimestamp {
                unix_secs: DEFAULT_FALLBACK_UNIX_SECS - 1,
                subsec_millis: 0,
                stratum: 2,
            }),
        ] {
            runner.allow_sntp_resync = true;
            let mut st = AcmeNetStep::idle();
            runner.handle_sntp_event(term, &mut server, &mut clock, &mut st);
            assert!(
                !runner.is_sntp_resync_pending(),
                "MED-9F-1: {term:?} MUST clear allow_sntp_resync"
            );
        }
    }

    #[test]
    fn med1_handle_http_result_enforces_floor_2xx_only_and_trusted_rollback_bound() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let mut net = DummyNet::new(dev_mac);
        let cfg = AcmeNetConfig::new(0x2468);
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 1_000).unwrap();
        let mut sym = DummyCrypto::new(0x41);
        let mut acct_signer = DummyCrypto::new(0x42);
        let mut leaf_signer = DummyCrypto::new(0x43);
        let initial_unix = DEFAULT_FALLBACK_UNIX_SECS + 16_400; // 1_798_286_400 (2026-12-26 12:00:00 GMT)
        let mut clock = ManualClock {
            now_ms: 1_000,
            unix_secs: Some(initial_unix),
        };
        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = dev_mac;
        srv_cfg.max_https_conns = 1;
        srv_cfg.random_seed = 0xAC0E_1003_0001;
        let mut server = BaoWebServer::new(srv_cfg, &mut net, &clock);

        // 1. HTTPS 200 with Date: BELOW fallback_floor_unix_secs (2026-12-26 05:51:24 GMT = 1_798_264_284 < 1_798_270_000)
        //    MUST be rejected without mutating clock or setting clock_trusted_via_tls!
        runner.last_http_via_tls = true;
        let mut step = AcmeNetStep::idle();
        runner.handle_http_result(
            Ok(OwnedHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some(String::from("Sat, 26 Dec 2026 05:51:24 GMT")),
                body: Vec::new(),
            }),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step,
        );
        assert_eq!(clock.unix_time_secs(), Some(initial_unix));
        assert!(!runner.is_clock_trusted_via_tls());

        // 2. HTTPS 500 (non-2xx) with Date: >= floor MUST be ignored!
        runner.last_http_via_tls = true;
        runner.handle_http_result(
            Ok(OwnedHttpResponse {
                status: 500,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some(String::from("Sat, 26 Dec 2026 13:00:00 GMT")),
                body: Vec::new(),
            }),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step,
        );
        assert_eq!(clock.unix_time_secs(), Some(initial_unix));
        assert!(!runner.is_clock_trusted_via_tls());

        // 3. HTTPS 200 with Date: >= floor establishes TLS trust and advances floor!
        runner.last_http_via_tls = true;
        runner.handle_http_result(
            Ok(OwnedHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some(String::from("Sat, 26 Dec 2026 13:00:00 GMT")), // 1_798_290_000
                body: Vec::new(),
            }),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step,
        );
        assert_eq!(clock.unix_time_secs(), Some(1_798_290_000));
        assert!(runner.is_clock_trusted_via_tls());

        // 4. Subsequent HTTPS 200 trying to roll already-trusted clock back by 1 hour (> 300 s) MUST be rejected!
        runner.last_http_via_tls = true;
        runner.handle_http_result(
            Ok(OwnedHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some(String::from("Sat, 26 Dec 2026 12:00:00 GMT")), // 1_798_286_400
                body: Vec::new(),
            }),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step,
        );
        assert_eq!(clock.unix_time_secs(), Some(1_798_290_000));
    }

    #[test]
    fn audit66_med01_plain_http_date_rejected_by_default_and_low07_tcp_port_seeded() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let mut net = DummyNet::new(dev_mac);
        let cfg = AcmeNetConfig::new(0x1122_3344_5566_7788);
        assert!(
            !cfg.allow_insecure_http_date_fallback,
            "Audit #66 MED-01: plain-HTTP Date fallback MUST default to false"
        );
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 1_000).unwrap();
        let mut sym = DummyCrypto::new(0x71);
        let mut acct_signer = DummyCrypto::new(0x72);
        let mut leaf_signer = DummyCrypto::new(0x73);
        let mut clock = ManualClock {
            now_ms: 1_000,
            unix_secs: None,
        };
        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = dev_mac;
        srv_cfg.max_https_conns = 1;
        srv_cfg.random_seed = 0xAC0E_1004_0001;
        let mut server = BaoWebServer::new(srv_cfg, &mut net, &clock);

        // 1. Plain HTTP (`last_http_via_tls == false`) with default config MUST NOT bootstrap
        //    an unsynced wall clock from an unauthenticated `Date:` header.
        runner.last_http_via_tls = false;
        let mut step = AcmeNetStep::idle();
        runner.handle_http_result(
            Ok(OwnedHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some(String::from("Sat, 26 Dec 2026 13:00:00 GMT")),
                body: Vec::new(),
            }),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step,
        );
        assert_eq!(
            clock.unix_time_secs(),
            None,
            "Audit #66 MED-01: unauthenticated plain-HTTP Date must NOT bootstrap clock by default"
        );
        assert!(!runner.is_clock_trusted_via_tls());

        // 2. Explicit opt-in (`allow_insecure_http_date_fallback = true`) allows mock-HTTP tests
        //    to bootstrap an unsynced clock, without marking `clock_trusted_via_tls`.
        let mut mock_cfg = AcmeNetConfig::new(0x8877_6655_4433_2211);
        mock_cfg.allow_insecure_http_date_fallback = true;
        let mut mock_runner = AcmeNetRunner::try_new(mock_cfg, &mut net, 1_000).unwrap();
        mock_runner.last_http_via_tls = false;
        let mut step2 = AcmeNetStep::idle();
        mock_runner.handle_http_result(
            Ok(OwnedHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some(String::from("Sat, 26 Dec 2026 13:00:00 GMT")),
                body: Vec::new(),
            }),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step2,
        );
        assert_eq!(clock.unix_time_secs(), Some(1_798_290_000));
        assert!(!mock_runner.is_clock_trusted_via_tls());

        // 3. Audit #66 LOW-07: Initial `next_tcp_port` is seeded from `config.random_seed`
        //    strictly within `local_tcp_port_min..=local_tcp_port_max` (not always `min`).
        let mut ports = Vec::new();
        for seed in [1u64, 2, 3, 4, 0xDEAD_BEEF, 0xCAFE_BABE_1234_5678] {
            let c = AcmeNetConfig::new(seed);
            let mut r = AcmeNetRunner::try_new(c, &mut net, 0).unwrap();
            let p = r.alloc_tcp_port();
            assert!(
                (DEFAULT_LOCAL_TCP_PORT_MIN..=DEFAULT_LOCAL_TCP_PORT_MAX).contains(&p),
                "port {p} out of range"
            );
            ports.push(p);
        }
        assert!(
            ports.iter().any(|&p| p != DEFAULT_LOCAL_TCP_PORT_MIN),
            "Audit #66 LOW-07: initial TCP port must not always start at local_tcp_port_min"
        );
        let first = ports[0];
        assert!(
            ports.iter().any(|&p| p != first),
            "Audit #66 LOW-07: distinct random_seed values must vary initial ephemeral TCP port"
        );
    }

    #[test]
    fn audit77_post_tls_sntp_jump_cap_and_fail_closed_plain_http() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let mut net = DummyNet::new(dev_mac);
        let cfg = AcmeNetConfig::new(0x7777_8888_9999_aaaa);
        assert!(!cfg.allow_insecure_http, "plain HTTP must default to false");
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 1_000).unwrap();

        // 1. Plain `http://` request rejected by default (even before any pin) and
        //    `pin_https_directory_url("http://...")` fails closed without clearing an HTTPS pin!
        let http_req = AcmeHttpRequest {
            method: HttpMethod::Get,
            url: String::from("http://acme.example.org/dir"),
            content_type: None,
            accept: None,
            body: Vec::new(),
        };
        assert_eq!(
            runner.start_http_request(&http_req, Some(DEFAULT_FALLBACK_UNIX_SECS), 1_000),
            Err(AcmeNetError::OriginMismatch)
        );
        runner
            .pin_https_directory_url("https://acme-v02.api.letsencrypt.org/directory")
            .unwrap();
        assert_eq!(
            runner.pin_https_directory_url("http://acme.example.org/directory"),
            Err(AcmeNetError::OriginMismatch)
        );
        assert_eq!(
            runner.pinned_origin,
            Some((true, String::from("acme-v02.api.letsencrypt.org"), 443)),
            "failed http:// pin MUST NOT clear existing HTTPS origin pin"
        );

        // 2. Once `clock_trusted_via_tls == true`, unauthenticated SNTP replies jumping > 300 s
        //    forward or backward MUST be rejected on both `Synced` and `RawReply`!
        let base_unix = DEFAULT_FALLBACK_UNIX_SECS + 10_000;
        let mut clock = ManualClock {
            now_ms: 1_000,
            unix_secs: Some(base_unix),
        };
        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = dev_mac;
        srv_cfg.max_https_conns = 1;
        srv_cfg.random_seed = 0xAC0E_1005_0001;
        let mut server = BaoWebServer::new(srv_cfg, &mut net, &clock);
        let mut sym = DummyCrypto::new(0x77);
        let pkt = server.poll_sntp_request(&clock, &mut sym).expect("sntp req");
        let cookie: [u8; 8] = pkt[40..48].try_into().unwrap();

        runner.clock_trusted_via_tls = true;
        runner.tls_time_anchor = Some((base_unix, clock.now_ms()));
        // +301 s forward jump via SntpEvent::Synced rejected!
        let mut step = AcmeNetStep::idle();
        runner.handle_sntp_event(
            SntpEvent::Synced(SntpTimestamp {
                unix_secs: base_unix + MAX_POST_TLS_SNTP_STEP_SECS + 1,
                subsec_millis: 0,
                stratum: 2,
            }),
            &mut server,
            &mut clock,
            &mut step,
        );
        assert_eq!(step.sntp_synced, None);
        assert_eq!(step.sntp_err, Some(SntpError::TimestampBeforeUnixEpoch));
        assert_eq!(clock.unix_time_secs(), Some(base_unix));

        // +3600 s forward jump via SntpEvent::RawReply rejected before reaching server!
        let mut raw_jump = [0u8; SNTP_PACKET_LEN];
        raw_jump[0] = (4 << 3) | 4;
        raw_jump[1] = 2;
        raw_jump[24..32].copy_from_slice(&cookie);
        let ntp_jump = (base_unix + 3_600 + acme_min::NTP_UNIX_EPOCH_DELTA) as u32;
        raw_jump[40..44].copy_from_slice(&ntp_jump.to_be_bytes());
        let mut step2 = AcmeNetStep::idle();
        runner.handle_sntp_event(
            SntpEvent::RawReply(raw_jump),
            &mut server,
            &mut clock,
            &mut step2,
        );
        assert_eq!(step2.sntp_synced, None);
        assert_eq!(step2.sntp_err, Some(SntpError::TimestampBeforeUnixEpoch));
        assert_eq!(clock.unix_time_secs(), Some(base_unix));

        // Small +60 s drift correction within 300 s succeeds!
        let mut step3 = AcmeNetStep::idle();
        runner.handle_sntp_event(
            SntpEvent::Synced(SntpTimestamp {
                unix_secs: base_unix + 60,
                subsec_millis: 0,
                stratum: 2,
            }),
            &mut server,
            &mut clock,
            &mut step3,
        );
        assert_eq!(clock.unix_time_secs(), Some(base_unix + 60));
        assert!(step3.sntp_synced.is_some());
    }

    #[test]
    fn helium104_med1_tls_time_anchor_blocks_cumulative_sntp_stepping_and_missing_anchor() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let mut net = DummyNet::new(dev_mac);
        let cfg = AcmeNetConfig::new(0x1040_0001);
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 10_000).unwrap();
        let mut sym = DummyCrypto::new(0x91);
        let mut acct_signer = DummyCrypto::new(0x92);
        let mut leaf_signer = DummyCrypto::new(0x93);
        let mut clock = ManualClock {
            now_ms: 10_000,
            unix_secs: Some(DEFAULT_FALLBACK_UNIX_SECS),
        };
        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = dev_mac;
        srv_cfg.max_https_conns = 1;
        srv_cfg.random_seed = 0xAC0E_1006_0001;
        let mut server = BaoWebServer::new(srv_cfg, &mut net, &clock);

        // 1. Missing anchor while `clock_trusted_via_tls == true` MUST fail closed!
        runner.clock_trusted_via_tls = true;
        runner.tls_time_anchor = None;
        assert_eq!(
            runner.validate_sntp_candidate(&clock, DEFAULT_FALLBACK_UNIX_SECS),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
        // Reset and establish genuine TLS time anchor via HTTPS 200 `Date:`.
        runner.clock_trusted_via_tls = false;
        runner.last_http_via_tls = true;
        let mut step = AcmeNetStep::idle();
        runner.handle_http_result(
            Ok(OwnedHttpResponse {
                status: 200,
                replay_nonce: None,
                location: None,
                retry_after_secs: None,
                date_header: Some(String::from("Sat, 26 Dec 2026 13:00:00 GMT")), // 1_798_290_000
                body: Vec::new(),
            }),
            &mut server,
            &mut net,
            &mut acct_signer,
            &mut leaf_signer,
            &mut sym,
            &mut clock,
            &mut step,
        );
        let anchor_unix = 1_798_290_000u64;
        assert!(runner.is_clock_trusted_via_tls());
        assert_eq!(runner.tls_time_anchor, Some((anchor_unix, 10_000)));

        // 2. First +250 s unauthenticated SNTP step succeeds (within ±300 s of anchor).
        let mut step1 = AcmeNetStep::idle();
        runner.handle_sntp_event(
            SntpEvent::Synced(SntpTimestamp {
                unix_secs: anchor_unix + 250,
                subsec_millis: 0,
                stratum: 2,
            }),
            &mut server,
            &mut clock,
            &mut step1,
        );
        assert!(step1.sntp_synced.is_some());
        assert_eq!(clock.unix_time_secs(), Some(anchor_unix + 250));
        // Immutable anchor MUST NOT move on unauthenticated SNTP!
        assert_eq!(runner.tls_time_anchor, Some((anchor_unix, 10_000)));

        // 3. Second +250 s step (now +500 s from immutable anchor, even though only +250 s from
        //    `clock.unix_time_secs()`) MUST be rejected!
        let mut step2 = AcmeNetStep::idle();
        runner.handle_sntp_event(
            SntpEvent::Synced(SntpTimestamp {
                unix_secs: anchor_unix + 500,
                subsec_millis: 0,
                stratum: 2,
            }),
            &mut server,
            &mut clock,
            &mut step2,
        );
        assert_eq!(step2.sntp_synced, None);
        assert_eq!(step2.sntp_err, Some(SntpError::TimestampBeforeUnixEpoch));
        assert_eq!(clock.unix_time_secs(), Some(anchor_unix + 250));

        // 4. Advance monotonic clock by 1_000 s (1_000_000 ms): `expected = anchor_unix + 1000`.
        //    A genuine SNTP sample at `anchor_unix + 1000` (even if clock had drifted +250 s earlier
        //    so diff from `cur` is +750 s -> wait: first step clock along normally, check expected!).
        clock.now_ms = 10_000 + 200_000; // +200 s monotonic elapsed => expected = anchor_unix + 200
        assert!(
            runner
                .validate_sntp_candidate(&clock, anchor_unix + 200 + MAX_POST_TLS_SNTP_STEP_SECS)
                .is_ok()
        );
        assert_eq!(
            runner.validate_sntp_candidate(
                &clock,
                anchor_unix + 200 + MAX_POST_TLS_SNTP_STEP_SECS + 1
            ),
            Err(SntpError::TimestampBeforeUnixEpoch)
        );
    }

    #[test]
    fn helium104_med2_allow_sntp_resync_rejects_single_sample_fallback() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let mut net = DummyNet::new(dev_mac);
        let cfg = AcmeNetConfig::new(0x1040_0002);
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 1_000).unwrap();
        let mut sym = DummyCrypto::new(0x94);

        let sample = FirstSntpSample {
            server_ip: [162, 159, 200, 1],
            ts: SntpTimestamp {
                unix_secs: DEFAULT_FALLBACK_UNIX_SECS + 500,
                subsec_millis: 0,
                stratum: 2,
            },
            raw_pkt: [0u8; SNTP_PACKET_LEN],
            uses_prebuilt_cookie: false,
        };
        let meta = SntpJobMeta {
            standalone: true,
            prebuilt_packet: [0u8; SNTP_PACKET_LEN],
            remaining_peers: Vec::new(),
            first_sample: Some(sample),
        };

        // During `allow_sntp_resync`, exhausting peers with only 1 sample MUST fail closed
        // (`SntpEvent::Failed(SntpError::Unsynchronized)`) instead of degrading to a single sample!
        runner.allow_sntp_resync = true;
        let mut out = PollStep {
            sntp: SntpEvent::Idle,
            http: None,
            made_progress: false,
        };
        runner.advance_sntp_to_next_peer(meta, &mut sym, 5_000, &mut out);
        assert_eq!(out.sntp, SntpEvent::Failed(SntpError::Unsynchronized));
        assert!(out.made_progress);

        // Outside `allow_sntp_resync` (e.g. initial boot with 2nd NTP server firewalled),
        // degrading to the 1 valid sample still works.
        runner.allow_sntp_resync = false;
        let sample2 = FirstSntpSample {
            server_ip: [162, 159, 200, 1],
            ts: SntpTimestamp {
                unix_secs: DEFAULT_FALLBACK_UNIX_SECS + 500,
                subsec_millis: 0,
                stratum: 2,
            },
            raw_pkt: [0u8; SNTP_PACKET_LEN],
            uses_prebuilt_cookie: false,
        };
        let meta2 = SntpJobMeta {
            standalone: true,
            prebuilt_packet: [0u8; SNTP_PACKET_LEN],
            remaining_peers: Vec::new(),
            first_sample: Some(sample2),
        };
        let mut out2 = PollStep {
            sntp: SntpEvent::Idle,
            http: None,
            made_progress: false,
        };
        runner.advance_sntp_to_next_peer(meta2, &mut sym, 5_000, &mut out2);
        assert_eq!(out2.sntp, SntpEvent::Synced(SntpTimestamp {
            unix_secs: DEFAULT_FALLBACK_UNIX_SECS + 500,
            subsec_millis: 0,
            stratum: 2,
        }));
    }

    #[test]
    fn helium104_low4_step_tcp_error_branches_clear_last_http_via_tls() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let mut net = DummyNet::new(dev_mac);
        let cfg = AcmeNetConfig::new(0x1040_0004);
        let mut runner = AcmeNetRunner::try_new(cfg, &mut net, 1_000).unwrap();

        // 1. DnsPoll::TimedOut clears `last_http_via_tls`.
        let q = runner.start_dns_a("acme.example.org").unwrap();
        runner.last_http_via_tls = true;
        runner.tcp_job = Some(TcpJob::HttpWaitingDns {
            method: HttpMethod::Get,
            req_wire: Vec::new(),
            url: ParsedUrl::parse("https://acme.example.org/dir").unwrap(),
            query: q,
            started_ms: 1_000,
        });
        let mut out = PollStep {
            sntp: SntpEvent::Idle,
            http: None,
            made_progress: false,
        };
        runner.step_tcp(Some(DEFAULT_FALLBACK_UNIX_SECS), 1_000 + DEFAULT_OUTBOUND_TIMEOUT_MS, &mut out);
        assert!(matches!(out.http, Some(Err(AcmeNetError::DnsTimedOut))));
        assert!(!runner.last_http_via_tls());

        // 2. HttpActive timeout clears `last_http_via_tls`.
        runner.last_http_via_tls = true;
        runner.tcp_job = Some(TcpJob::HttpActive(Box::new(ActiveHttp {
            req_wire: Vec::new(),
            req_sent: 0,
            tls: None,
            rx_cipher: Vec::new(),
            tx_cipher: Vec::new(),
            app_rx: Vec::new(),
            parser: HttpResponseParser::new(HttpMethod::Get),
            started_ms: 2_000,
            connected: false,
        })));
        let mut out2 = PollStep {
            sntp: SntpEvent::Idle,
            http: None,
            made_progress: false,
        };
        runner.step_tcp(Some(DEFAULT_FALLBACK_UNIX_SECS), 2_000 + DEFAULT_OUTBOUND_TIMEOUT_MS, &mut out2);
        assert!(matches!(out2.http, Some(Err(AcmeNetError::TimedOut))));
        assert!(!runner.last_http_via_tls());
    }

    fn make_ipv4_l4_frame(
        proto: u8,
        src_ip: [u8; 4],
        dst_ip: [u8; 4],
        src_port: u16,
        dst_port: u16,
        tag_byte: u8,
    ) -> Vec<u8> {
        let l4_len: usize = if proto == IP_PROTO_TCP { 20 } else { 8 };
        let total_len = (20 + l4_len) as u16;
        let mut f = vec![0u8; 14 + total_len as usize];
        f[0..6].copy_from_slice(&[0x02, 0xba, 0x0c, 0x10, 0x00, 0x01]);
        f[6..12].copy_from_slice(&[0x02, 0xba, 0x0c, 0x10, 0x00, 0x99]);
        f[12..14].copy_from_slice(&ETH_TYPE_IPV4.to_be_bytes());
        f[14] = 0x45; // IPv4, IHL = 20
        f[16..18].copy_from_slice(&total_len.to_be_bytes());
        f[14 + 9] = proto;
        f[26..30].copy_from_slice(&src_ip);
        f[30..34].copy_from_slice(&dst_ip);
        f[34..36].copy_from_slice(&src_port.to_be_bytes());
        f[36..38].copy_from_slice(&dst_port.to_be_bytes());
        // Distinct payload/header tag byte so tests can identify exact frames.
        f[38] = tag_byte;
        f
    }

    #[test]
    fn ssh3_classify_split_frame_with_ssh_routes_strictly_and_preserves_net02() {
        let dns_ip = [10, 77, 0, 1];
        let sntp_ip = [162, 159, 200, 1];
        let dev_ip = [10, 77, 0, 2];
        let peer_ip = [10, 77, 0, 99];
        let filter = OutboundUdpFilter::new(vec![dns_ip], Some((sntp_ip, SNTP_PORT)));

        let tcp_ssh = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 50_000, 22, 0x22);
        let tcp_https = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 50_001, 443, 0x44);
        let tcp_http = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 50_002, 80, 0x80);
        let tcp_out_lo = make_ipv4_l4_frame(
            IP_PROTO_TCP,
            peer_ip,
            dev_ip,
            443,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            0x01,
        );
        let tcp_out_hi = make_ipv4_l4_frame(
            IP_PROTO_TCP,
            peer_ip,
            dev_ip,
            443,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            0x02,
        );
        let arp = make_arp_request_frame([0x02, 0xba, 0x0c, 0x10, 0x00, 0x99], peer_ip, dev_ip);
        let udp_dns = make_ipv4_l4_frame(IP_PROTO_UDP, dns_ip, dev_ip, 53, 55_000, 0x53);
        let udp_sntp = make_ipv4_l4_frame(
            IP_PROTO_UDP,
            sntp_ip,
            dev_ip,
            SNTP_PORT,
            DEFAULT_LOCAL_SNTP_PORT,
            0x7b,
        );
        let udp_mdns = make_ipv4_l4_frame(IP_PROTO_UDP, dns_ip, dev_ip, 5353, 5353, 0x55);
        let udp_unsolicited = make_ipv4_l4_frame(IP_PROTO_UDP, peer_ip, dev_ip, 12_345, 22, 0x99);

        // With `ssh_port = Some(22)`:
        assert_eq!(
            classify_split_frame_with_ssh(
                &tcp_ssh,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::SshOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &tcp_https,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::ServerOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &tcp_http,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::ServerOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &tcp_out_lo,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::OutboundOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &tcp_out_hi,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::OutboundOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &arp,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::Both
        );
        // UDP filtering (`NET-02`) is 100% unchanged:
        assert_eq!(
            classify_split_frame_with_ssh(
                &udp_dns,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::OutboundOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &udp_sntp,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::OutboundOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &udp_mdns,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::Drop
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &udp_unsolicited,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::Drop
        );

        // Fragmented IPv4 TCP targeting Port 22 MUST still be dropped (`XAUD-02-09`).
        let mut frag_ssh = tcp_ssh.clone();
        frag_ssh[20..22].copy_from_slice(&0x2000u16.to_be_bytes());
        assert_eq!(
            classify_split_frame_with_ssh(
                &frag_ssh,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(22),
            ),
            SplitRoute::Drop
        );

        // Zero-overlap guarantees: Port 443 and outbound ephemeral range NEVER route to `SshOnly`.
        assert_eq!(
            classify_split_frame_with_ssh(
                &tcp_https,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(443),
            ),
            SplitRoute::ServerOnly
        );
        assert_eq!(
            classify_split_frame_with_ssh(
                &tcp_out_lo,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
                Some(DEFAULT_LOCAL_TCP_PORT_MIN),
            ),
            SplitRoute::OutboundOnly
        );

        // Legacy 4-argument `classify_split_frame` (`ssh_port == None`) routes Port 22 to `ServerOnly`.
        assert_eq!(
            classify_split_frame(
                &tcp_ssh,
                DEFAULT_LOCAL_TCP_PORT_MIN,
                DEFAULT_LOCAL_TCP_PORT_MAX,
                &filter,
            ),
            SplitRoute::ServerOnly
        );
    }

    #[test]
    fn ssh3_shared_net_demux_direct_and_pumped_routing_with_arp_fanout() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let peer_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x99];
        let dns_ip = [10, 77, 0, 1];
        let dev_ip = [10, 77, 0, 2];
        let peer_ip = [10, 77, 0, 99];

        let tcp_ssh = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 40_000, 22, 0xA1);
        let tcp_https = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 40_001, 443, 0xB2);
        let tcp_out = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 443, 49_500, 0xC3);
        let arp = make_arp_request_frame(peer_mac, peer_ip, dev_ip);
        let udp_dns = make_ipv4_l4_frame(IP_PROTO_UDP, dns_ip, dev_ip, 53, 55_001, 0xD4);
        let udp_mdns = make_ipv4_l4_frame(IP_PROTO_UDP, dns_ip, dev_ip, 5353, 5353, 0xE5);

        // 1. Direct-pull `direct_server_net()` zero-overhead path:
        let mut nic = DummyNet::new(dev_mac);
        nic.rx.push_back(tcp_ssh.clone());
        nic.rx.push_back(udp_mdns.clone());
        nic.rx.push_back(tcp_out.clone());
        nic.rx.push_back(tcp_https.clone());
        nic.rx.push_back(udp_dns.clone());
        nic.rx.push_back(arp.clone());

        let mut demux = SharedNetDemux::new(
            nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![dns_ip], None),
            8,
        )
        .with_ssh_port(22);

        assert_eq!(demux.ssh_port(), Some(22));
        assert!(demux.ssh_rx_is_empty());
        assert_eq!(demux.ssh_rx_pending(), 0);

        let mut buf = [0u8; 256];
        {
            let mut srv = demux.direct_server_net();
            // First pull skips `tcp_ssh`, `udp_mdns`, `tcp_out` and immediately yields `tcp_https`!
            let n1 = srv.recv_frame(&mut buf).expect("HTTPS frame");
            assert_eq!(&buf[..n1], tcp_https.as_slice());
            // Second pull skips `udp_dns` and yields `arp`!
            let n2 = srv.recv_frame(&mut buf).expect("ARP frame");
            assert_eq!(&buf[..n2], arp.as_slice());
            assert_eq!(srv.recv_frame(&mut buf), None);
        }

        // SSH side received strictly Port 22 + ARP:
        assert_eq!(demux.ssh_rx_pending(), 2);
        assert!(!demux.ssh_rx_is_empty());
        {
            let mut ssh = demux.ssh_net();
            let n1 = ssh.recv_frame(&mut buf).expect("SSH frame");
            assert_eq!(&buf[..n1], tcp_ssh.as_slice());
            let n2 = ssh.recv_frame(&mut buf).expect("ARP frame on SSH");
            assert_eq!(&buf[..n2], arp.as_slice());
            assert_eq!(ssh.recv_frame(&mut buf), None);
        }
        assert_eq!(demux.ssh_rx_pending(), 0);
        assert!(demux.ssh_rx_is_empty());

        // Outbound side received strictly ephemeral TCP + DNS UDP + ARP:
        {
            let mut out = demux.outbound_net();
            let n1 = out.recv_frame(&mut buf).expect("outbound TCP");
            assert_eq!(&buf[..n1], tcp_out.as_slice());
            let n2 = out.recv_frame(&mut buf).expect("DNS UDP");
            assert_eq!(&buf[..n2], udp_dns.as_slice());
            let n3 = out.recv_frame(&mut buf).expect("ARP on outbound");
            assert_eq!(&buf[..n3], arp.as_slice());
            assert_eq!(out.recv_frame(&mut buf), None);
        }
        assert_eq!(demux.udp_filtered(), 1);
        assert_eq!(demux.ssh_dropped(), 0);
        assert_eq!(demux.outbound_dropped(), 0);

        // 2. Queued `pump_rx` + `server_net()` path delivers identically:
        demux.inner_mut().rx.push_back(tcp_ssh.clone());
        demux.inner_mut().rx.push_back(tcp_https.clone());
        demux.inner_mut().rx.push_back(tcp_out.clone());
        demux.inner_mut().rx.push_back(arp.clone());
        assert_eq!(demux.pump_rx(16), 4);
        assert_eq!(demux.ssh_rx_pending(), 2);

        let n = demux.server_net().recv_frame(&mut buf).unwrap();
        assert_eq!(&buf[..n], tcp_https.as_slice());
        let n = demux.server_net().recv_frame(&mut buf).unwrap();
        assert_eq!(&buf[..n], arp.as_slice());
        assert_eq!(demux.server_net().recv_frame(&mut buf), None);

        let n = demux.ssh_net().recv_frame(&mut buf).unwrap();
        assert_eq!(&buf[..n], tcp_ssh.as_slice());
        let n = demux.ssh_net().recv_frame(&mut buf).unwrap();
        assert_eq!(&buf[..n], arp.as_slice());
        assert_eq!(demux.ssh_net().recv_frame(&mut buf), None);
        assert_eq!(demux.ssh_rx_pending(), 0);

        let n = demux.outbound_net().recv_frame(&mut buf).unwrap();
        assert_eq!(&buf[..n], tcp_out.as_slice());
        let n = demux.outbound_net().recv_frame(&mut buf).unwrap();
        assert_eq!(&buf[..n], arp.as_slice());
        assert_eq!(demux.outbound_net().recv_frame(&mut buf), None);
    }

    #[test]
    fn ssh3_ssh_queue_overflow_drops_cleanly_without_blocking_port_443() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let dev_ip = [10, 77, 0, 2];
        let peer_ip = [10, 77, 0, 99];

        let mut nic = DummyNet::new(dev_mac);
        let overflow_count = 4usize;
        let total_ssh = DEFAULT_SSH_QUEUE_FRAMES + overflow_count;
        for i in 0..total_ssh {
            nic.rx.push_back(make_ipv4_l4_frame(
                IP_PROTO_TCP,
                peer_ip,
                dev_ip,
                40_000 + i as u16,
                22,
                i as u8,
            ));
        }
        let tcp_https = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 45_000, 443, 0xFF);
        nic.rx.push_back(tcp_https.clone());

        let mut demux = SharedNetDemux::new(
            nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![[10, 77, 0, 1]], None),
            4,
        )
        .with_ssh_port(22);

        // `direct_server_net().recv_frame` must drain all 20 SSH frames (queuing 16, dropping 4)
        // and return the Port 443 frame immediately without stalling!
        let mut buf = [0u8; 256];
        let n = demux
            .direct_server_net()
            .recv_frame(&mut buf)
            .expect("Port 443 frame MUST bypass SSH overflow cleanly");
        assert_eq!(&buf[..n], tcp_https.as_slice());
        assert_eq!(demux.ssh_rx_pending(), DEFAULT_SSH_QUEUE_FRAMES);
        assert_eq!(demux.ssh_dropped(), overflow_count as u64);

        // First 16 SSH frames preserved in FIFO order, then queue is empty.
        for i in 0..DEFAULT_SSH_QUEUE_FRAMES {
            let n = demux.ssh_net().recv_frame(&mut buf).unwrap();
            assert_eq!(buf[38], i as u8);
            assert!(n >= 54);
        }
        assert_eq!(demux.ssh_net().recv_frame(&mut buf), None);
        assert_eq!(demux.ssh_rx_pending(), 0);
        assert!(demux.ssh_rx_is_empty());
    }

    #[test]
    fn ssh3_non_ssh_demux_preserves_legacy_port_22_routing_and_zero_allocation() {
        let dev_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let dev_ip = [10, 77, 0, 2];
        let peer_ip = [10, 77, 0, 99];
        let tcp_ssh = make_ipv4_l4_frame(IP_PROTO_TCP, peer_ip, dev_ip, 41_000, 22, 0x22);

        let mut nic = DummyNet::new(dev_mac);
        nic.rx.push_back(tcp_ssh.clone());

        let mut demux = SharedNetDemux::new(
            nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![[10, 77, 0, 1]], None),
            8,
        );

        // Default `SharedNetDemux::new` has `ssh_port == None` and `ssh_rx == None` (0 heap).
        assert_eq!(demux.ssh_port(), None);
        assert!(demux.ssh_rx.is_none());
        assert_eq!(demux.ssh_rx_pending(), 0);
        assert!(demux.ssh_rx_is_empty());

        let mut buf = [0u8; 256];
        // Port 22 routes to `ServerOnly` identically to before when SSH is disabled:
        let n = demux
            .direct_server_net()
            .recv_frame(&mut buf)
            .expect("Port 22 must route to ServerOnly when ssh_port == None");
        assert_eq!(&buf[..n], tcp_ssh.as_slice());
        assert_eq!(demux.ssh_net().recv_frame(&mut buf), None);

        // Dynamic toggle via `set_ssh_port`:
        demux.set_ssh_port(Some(22));
        assert!(demux.ssh_rx.is_some());
        demux.inner_mut().rx.push_back(tcp_ssh.clone());
        assert_eq!(demux.direct_server_net().recv_frame(&mut buf), None);
        assert_eq!(demux.ssh_rx_pending(), 1);
        let n = demux.ssh_net().recv_frame(&mut buf).expect("routed to SSH");
        assert_eq!(&buf[..n], tcp_ssh.as_slice());

        // Disabling releases `ssh_rx` back to `None` (0 extra heap bytes):
        demux.set_ssh_port(None);
        assert_eq!(demux.ssh_port(), None);
        assert!(demux.ssh_rx.is_none());
        assert_eq!(demux.ssh_rx_pending(), 0);
    }

    #[test]
    fn ssh3_demux_ssh_port_delegates_direct_tx_and_poll_hw_io() {
        struct RecordingNet {
            mac: [u8; 6],
            mtu: usize,
            ready: bool,
            sent: Vec<Vec<u8>>,
            direct_calls: usize,
            last_direct_len: usize,
            last_direct_sum: u32,
            poll_hw_calls: usize,
        }

        impl NetDevice for RecordingNet {
            fn mtu(&self) -> usize {
                self.mtu
            }

            fn mac_addr(&self) -> [u8; 6] {
                self.mac
            }

            fn recv_frame(&mut self, _buf: &mut [u8]) -> Option<usize> {
                None
            }

            fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
                if !self.ready {
                    return Err(NetError::TxFull);
                }
                self.sent.push(frame.to_vec());
                Ok(())
            }

            fn tx_ready(&self) -> bool {
                self.ready
            }

            fn send_tcp_frame_direct(
                &mut self,
                frame_len: usize,
                _hdr_words: &[u32],
                tcp_partial_sum: u32,
                _p1: &[u8],
                _p2: &[u8],
            ) -> Result<bool, NetError> {
                if !self.ready {
                    return Err(NetError::TxFull);
                }
                self.direct_calls += 1;
                self.last_direct_len = frame_len;
                self.last_direct_sum = tcp_partial_sum;
                Ok(true)
            }

            fn poll_hw_io(&mut self) {
                self.poll_hw_calls += 1;
            }
        }

        let mac = [0x02, 0xba, 0x0c, 0x22, 0x00, 0x01];
        let nic = RecordingNet {
            mac,
            mtu: 1480,
            ready: true,
            sent: Vec::new(),
            direct_calls: 0,
            last_direct_len: 0,
            last_direct_sum: 0,
            poll_hw_calls: 0,
        };
        let mut demux = SharedNetDemux::new(
            nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![[10, 77, 0, 1]], None),
            4,
        )
        .with_ssh_port(22);

        {
            let mut ssh = demux.ssh_net();
            assert_eq!(ssh.mtu(), 1480);
            assert_eq!(ssh.mac_addr(), mac);
            assert!(ssh.tx_ready());
            ssh.send_frame(&[0xAA, 0xBB, 0xCC]).unwrap();
            assert_eq!(
                ssh.send_tcp_frame_direct(128, &[1, 2, 3], 0x1234, b"hi", b"!"),
                Ok(true)
            );
            ssh.poll_hw_io();
        }
        assert_eq!(demux.inner().sent.len(), 1);
        assert_eq!(demux.inner().direct_calls, 1);
        assert_eq!(demux.inner().last_direct_len, 128);
        assert_eq!(demux.inner().last_direct_sum, 0x1234);
        assert_eq!(demux.inner().poll_hw_calls, 1);

        demux.inner_mut().ready = false;
        assert!(!demux.ssh_net().tx_ready());
        assert_eq!(
            demux
                .ssh_net()
                .send_tcp_frame_direct(64, &[], 0, &[], &[]),
            Err(NetError::TxFull)
        );
    }
}
