//! Offline E2E & unit tests for `bao1x-acme-net`:
//! 1. Full RFC 8555 ACME v2 issuance against `bao-mock-ca` over `smoltcp` (`LoopbackNic` +
//!    `SharedNetDemux` + `smoltcp::socket::dns::Socket` + `rustls`/`rustls-webpki` TLS 1.3):
//!    - HTTPS TLS 1.3 + `TLS-ALPN-01` (Port 443 ONLY — Port 80 disabled!)
//!    - HTTPS TLS 1.3 + `HTTP-01` (Port 80)
//!    - Plain `http://` + `TLS-ALPN-01`
//! 2. SNTP v4 UDP sync + `smoltcp::socket::dns::Socket` A-record resolution over `LoopbackNic`.
//! 3. `OnDemandSniGuard`: FQDN validation, anti-SSRF IPv4 filter, 16-slot negative cache + 60 s
//!    global throttle, port-443-only `ClientHello` nonce self-check (`ALPN = "acme-tls/1"`),
//!    domain locking after issuance, and `Port443HairpinOrPublicIpMatch` fallback.
//! 4. HTTP/1.1 streaming response parser (`Content-Length`, `chunked`, `HEAD`, malformed inputs).

use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex, Once, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use acme_min::{
    AcmeConfig, ChallengeKind, DualSlotNvStore, MemFlash, NTP_UNIX_EPOCH_DELTA, NvLayout,
    SNTP_PACKET_LEN, SntpError, build_request, parse_pem_cert_chain,
};
use bao1x_acme_net::{
    AcmeNetConfig, AcmeNetError, AcmeNetRunner, BoundedChainServerVerifier,
    DEFAULT_LOCAL_TCP_PORT_MAX, DEFAULT_LOCAL_TCP_PORT_MIN, HttpError, HttpResponseParser,
    MAX_CERT_CHAIN_LEN, OutboundUdpFilter, ParsedUrl, SharedNetDemux, SntpEvent,
    SntpTarget, SplitRoute, SymCryptoMutex, TlsClientError, TrustAnchors, acme_crypto_provider,
    classify_split_frame, register_shared_sym_crypto,
};
use bao_server::{AcmeDriverEvent, BaoServerConfig, BaoWebServer};
use bao_sim_host::bio_sim_model::{BioCryptoSim, BioSimConfig};
use bao_sim_host::virtual_nic::{LoopbackNic, SmoltcpNetAdapter};
use bao_traits::{
    AsyncP256Sign, AsyncX25519, Clock, CryptoError, CryptoPoll, HttpMethod, JobId, NvStore, SlotId,
    SymCrypto,
};
use smoltcp::iface::{Config as IfaceConfig, Interface, SocketHandle, SocketSet, SocketStorage};
use smoltcp::socket::{tcp, udp};
use smoltcp::time::Instant as SmolInstant;
use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address};

const HOST_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
const DEV_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x02];
const HOST_IP: [u8; 4] = [10, 77, 0, 1];
const HOST_IP2: [u8; 4] = [10, 77, 0, 53];
const DEV_IP: [u8; 4] = [10, 77, 0, 2];

struct ChildGuard(Child);
impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct RealClock {
    start: Instant,
    unix_secs: Option<u64>,
}

impl RealClock {
    fn new(unix_secs: Option<u64>) -> Self {
        Self {
            start: Instant::now(),
            unix_secs,
        }
    }
}

impl Clock for RealClock {
    fn now_ms(&self) -> u64 {
        self.start.elapsed().as_millis() as u64
    }
    fn unix_time_secs(&self) -> Option<u64> {
        self.unix_secs
    }
    fn set_unix_time_secs(&mut self, secs: u64) {
        self.unix_secs = Some(secs);
    }
}

struct FastCrypto(BioCryptoSim);

impl FastCrypto {
    fn new(seed: u64, key_byte: u8) -> Self {
        let cfg = BioSimConfig {
            x25519_latency_us: 0,
            p256_latency_us: 0,
            ..BioSimConfig::default()
        };
        let mut priv_key = [0u8; 32];
        priv_key[31] = key_byte;
        Self(BioCryptoSim::new_deterministic(cfg, &priv_key, seed).expect("bio sim"))
    }
}

impl AsyncX25519 for FastCrypto {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        self.0.generate_ephemeral()
    }
    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.0.submit_x25519(sk, peer_pk)
    }
    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
        self.0.poll_x25519(id)
    }
    fn cancel_x25519(&mut self, id: JobId) {
        self.0.cancel_x25519(id)
    }
    fn queue_depth(&self) -> usize {
        self.0.queue_depth()
    }
    fn queue_capacity(&self) -> usize {
        self.0.queue_capacity()
    }
}

impl AsyncP256Sign for FastCrypto {
    fn public_key_sec1(&self) -> [u8; 65] {
        self.0.public_key_sec1()
    }
    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.0.submit_p256_sign(digest)
    }
    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        self.0.poll_p256_sign(id)
    }
    fn cancel_p256_sign(&mut self, id: JobId) {
        self.0.cancel_p256_sign(id)
    }
}

impl SymCrypto for FastCrypto {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        self.0.fill_random(out)
    }
    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        self.0.sha256(data)
    }
    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        self.0.aes128_gcm_encrypt_in_place(key, nonce, aad, buf)
    }
    fn aes128_gcm_decrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        self.0.aes128_gcm_decrypt_in_place(key, nonce, aad, buf, tag)
    }
}

fn free_tcp_port() -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral");
    listener.local_addr().unwrap().port()
}

fn mock_ca_binary_path() -> PathBuf {
    static BIN_PATH: OnceLock<PathBuf> = OnceLock::new();
    BIN_PATH
        .get_or_init(|| {
            let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../tools/ravenna-deploy/net_setup/mock_ca")
                .canonicalize()
                .expect("tools/ravenna-deploy/net_setup/mock_ca source directory exists");
            let out_dir = option_env!("CARGO_TARGET_TMPDIR")
                .map(PathBuf::from)
                .unwrap_or_else(std::env::temp_dir);
            fs::create_dir_all(&out_dir).expect("create target tmp dir for bao-mock-ca");
            let out_path = out_dir.join("bao-mock-ca");
            let tmp_path = out_dir.join(format!("bao-mock-ca.{}.tmp", std::process::id()));
            let status = Command::new("go")
                .args(["build", "-o"])
                .arg(&tmp_path)
                .arg(".")
                .current_dir(&src_dir)
                .status()
                .expect("invoke `go build` for bao-mock-ca");
            assert!(
                status.success(),
                "failed to build bao-mock-ca from {}",
                src_dir.display()
            );
            fs::rename(&tmp_path, &out_path).expect("atomically install bao-mock-ca binary");
            out_path
        })
        .clone()
}

fn spawn_mock_ca(
    listen_port: u16,
    base_url: &str,
    http01_cb_port: u16,
    alpn01_cb_port: u16,
    use_tls: bool,
    ca_out: Option<&PathBuf>,
) -> ChildGuard {
    let mut cmd = Command::new(mock_ca_binary_path());
    cmd.args([
        "-listen",
        &format!("127.0.0.1:{listen_port}"),
        "-base-url",
        base_url,
        "-target-host",
        "127.0.0.1",
        "-http01-port",
        &http01_cb_port.to_string(),
        "-alpn01-port",
        &alpn01_cb_port.to_string(),
        "-delay-ms",
        "40",
        "-verbose=false",
    ]);
    if use_tls {
        cmd.arg("-tls");
    }
    if let Some(p) = ca_out {
        cmd.args(["-ca-out", p.to_str().unwrap()]);
    }
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn bao-mock-ca");

    let stdout = child.stdout.take().expect("mock-ca stdout");
    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    reader.read_line(&mut line).expect("read mock-ca READY");
    assert!(line.starts_with("READY "), "unexpected READY line: {line:?}");
    ChildGuard(child)
}

/// Minimal host-side simulated gateway on `10.77.0.1`:
/// - UDP port 53: responds to DNS A queries for `dns_records`
/// - UDP port 123: responds to SNTP v4 queries with `sntp_unix_secs`
/// - TCP port `acme_port`: proxies `10.77.0.1:<acme_port>` <-> `127.0.0.1:<acme_port>` (`bao-mock-ca`)
/// - Host TCP listeners (`cb_http_port`, `cb_alpn_port`): proxies `bao-mock-ca` validation callbacks
///   into `10.77.0.2:80` / `10.77.0.2:443` (`BaoWebServer`)!
/// - Optional TCP listener on `10.77.0.1:443` (`selfcheck_sink`) to capture outbound self-check
///   `ClientHello` probes and deliver them into `OnDemandSniGuard`!
struct HostGateway {
    dev: SmoltcpNetAdapter<LoopbackNic>,
    iface: Interface,
    sockets: SocketSet<'static>,
    dns_h: SocketHandle,
    sntp_h: SocketHandle,
    acme_slots: Vec<(SocketHandle, Option<TcpStream>, bool)>,
    acme_port: Option<u16>,
    cb_http_listener: Option<TcpListener>,
    cb_http_stream: Option<TcpStream>,
    cb_http_sock_h: Option<SocketHandle>,
    cb_alpn_listener: Option<TcpListener>,
    cb_alpn_stream: Option<TcpStream>,
    cb_alpn_sock_h: Option<SocketHandle>,
    selfcheck_h: Option<SocketHandle>,
    selfcheck_rx: Vec<u8>,
    next_ephemeral: u16,
    dns_records: Vec<(String, [u8; 4])>,
    sntp_unix_secs: u64,
    sntp_enabled: bool,
    sntp_queries_seen: usize,
    dns_queries_seen: usize,
}

impl HostGateway {
    fn new(
        host_nic: LoopbackNic,
        acme_port: Option<u16>,
        cb_http_port: Option<u16>,
        cb_alpn_port: Option<u16>,
        listen_selfcheck_443: bool,
        dns_records: Vec<(String, [u8; 4])>,
        sntp_unix_secs: u64,
    ) -> Self {
        let mut dev = SmoltcpNetAdapter::new(host_nic);
        let iface_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)));
        let mut iface = Interface::new(iface_cfg, &mut dev, SmolInstant::from_millis(0));
        iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::from_octets(HOST_IP)),
                24,
            ));
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::from_octets(HOST_IP2)),
                24,
            ));
        });

        let mut sockets = SocketSet::new(vec![
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
            SocketStorage::EMPTY,
        ]);

        // DNS UDP :53
        let mut dns_sock = udp::Socket::new(
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 2048]),
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 2048]),
        );
        dns_sock.bind(53).unwrap();
        let dns_h = sockets.add(dns_sock);

        // SNTP UDP :123
        let mut sntp_sock = udp::Socket::new(
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 1024]),
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 1024]),
        );
        sntp_sock.bind(123).unwrap();
        let sntp_h = sockets.add(sntp_sock);

        // ACME TCP proxy 4-socket listen backlog on 10.77.0.1:<acme_port>
        let mut acme_slots = Vec::new();
        if let Some(port) = acme_port {
            for _ in 0..4 {
                let mut s = tcp::Socket::new(
                    tcp::SocketBuffer::new(vec![0u8; 16384]),
                    tcp::SocketBuffer::new(vec![0u8; 16384]),
                );
                s.listen(port).unwrap();
                acme_slots.push((sockets.add(s), None, false));
            }
        }

        // HTTP-01 callback proxy (127.0.0.1:<cb_http_port> -> 10.77.0.2:80)
        let (cb_http_listener, cb_http_sock_h) = match cb_http_port {
            Some(p) => {
                let l = TcpListener::bind(("127.0.0.1", p)).unwrap();
                l.set_nonblocking(true).unwrap();
                let s = tcp::Socket::new(
                    tcp::SocketBuffer::new(vec![0u8; 8192]),
                    tcp::SocketBuffer::new(vec![0u8; 8192]),
                );
                (Some(l), Some(sockets.add(s)))
            }
            None => (None, None),
        };

        // TLS-ALPN-01 callback proxy (127.0.0.1:<cb_alpn_port> -> 10.77.0.2:443)
        let (cb_alpn_listener, cb_alpn_sock_h) = match cb_alpn_port {
            Some(p) => {
                let l = TcpListener::bind(("127.0.0.1", p)).unwrap();
                l.set_nonblocking(true).unwrap();
                let s = tcp::Socket::new(
                    tcp::SocketBuffer::new(vec![0u8; 16384]),
                    tcp::SocketBuffer::new(vec![0u8; 16384]),
                );
                (Some(l), Some(sockets.add(s)))
            }
            None => (None, None),
        };

        // Optional port-443 self-check sink on 10.77.0.1:443
        let selfcheck_h = if listen_selfcheck_443 {
            let mut s = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0u8; 4096]),
                tcp::SocketBuffer::new(vec![0u8; 4096]),
            );
            s.listen(443).unwrap();
            Some(sockets.add(s))
        } else {
            None
        };

        Self {
            dev,
            iface,
            sockets,
            dns_h,
            sntp_h,
            acme_slots,
            acme_port,
            cb_http_listener,
            cb_http_stream: None,
            cb_http_sock_h,
            cb_alpn_listener,
            cb_alpn_stream: None,
            cb_alpn_sock_h,
            selfcheck_h,
            selfcheck_rx: Vec::new(),
            next_ephemeral: 51_000,
            dns_records,
            sntp_unix_secs,
            sntp_enabled: true,
            sntp_queries_seen: 0,
            dns_queries_seen: 0,
        }
    }

    fn poll(&mut self, now_ms: u64) {
        let ts = SmolInstant::from_millis(now_ms as i64);
        self.iface.poll(ts, &mut self.dev, &mut self.sockets);

        // 1. Serve DNS A queries.
        {
            let sock = self.sockets.get_mut::<udp::Socket>(self.dns_h);
            while sock.can_recv() {
                let mut pkt = [0u8; 512];
                if let Ok((n, meta)) = sock.recv_slice(&mut pkt) {
                    if let Some(reply) = build_dns_a_reply(&pkt[..n], &self.dns_records) {
                        self.dns_queries_seen += 1;
                        let _ = sock.send_slice(&reply, meta.endpoint);
                    }
                }
            }
        }

        // 2. Serve SNTP v4 replies (when enabled).
        {
            let sock = self.sockets.get_mut::<udp::Socket>(self.sntp_h);
            while sock.can_recv() {
                let mut req = [0u8; 96];
                if let Ok((n, meta)) = sock.recv_slice(&mut req) {
                    if n >= SNTP_PACKET_LEN {
                        self.sntp_queries_seen += 1;
                        if self.sntp_enabled {
                            let mut resp = [0u8; SNTP_PACKET_LEN];
                            resp[0] = (4 << 3) | 4; // VN=4, Mode=4 (Server)
                            resp[1] = 2; // Stratum 2
                            resp[24..32].copy_from_slice(&req[40..48]); // Originate = client Transmit
                            let ntp_secs = (self.sntp_unix_secs + NTP_UNIX_EPOCH_DELTA) as u32;
                            resp[32..36].copy_from_slice(&ntp_secs.to_be_bytes());
                            resp[40..44].copy_from_slice(&ntp_secs.to_be_bytes());
                            let _ = sock.send_slice(&resp, meta);
                        }
                    }
                }
            }
        }

        // 3. Proxy ACME TCP (Baochip -> bao-mock-ca) across 4-socket listen backlog.
        if let Some(port) = self.acme_port {
            for (h, upstream, closing) in &mut self.acme_slots {
                let sock = self.sockets.get_mut::<tcp::Socket>(*h);
                if !*closing
                    && sock.is_active()
                    && sock.state() != tcp::State::Listen
                    && upstream.is_none()
                {
                    if let Ok(stream) = TcpStream::connect(("127.0.0.1", port)) {
                        let _ = stream.set_nonblocking(true);
                        *upstream = Some(stream);
                    }
                }
                if let Some(up) = upstream.as_mut() {
                    while sock.can_recv() {
                        let mut buf = [0u8; 2048];
                        match sock.recv_slice(&mut buf) {
                            Ok(0) => break,
                            Ok(n) => {
                                let _ = up.write_all(&buf[..n]);
                            }
                            Err(_) => break,
                        }
                    }
                    if sock.can_send() {
                        let mut buf = [0u8; 2048];
                        match up.read(&mut buf) {
                            Ok(0) => {
                                sock.close();
                                *upstream = None;
                                *closing = true;
                            }
                            Ok(n) => {
                                let _ = sock.send_slice(&buf[..n]);
                            }
                            Err(_) => {}
                        }
                    }
                    if !sock.is_open() {
                        *upstream = None;
                        *closing = true;
                    }
                }
                if *closing
                    && sock.send_queue() == 0
                    && matches!(
                        sock.state(),
                        tcp::State::Closed
                            | tcp::State::TimeWait
                            | tcp::State::CloseWait
                            | tcp::State::FinWait2
                            | tcp::State::Closing
                            | tcp::State::LastAck
                    )
                {
                    sock.abort();
                    let _ = sock.listen(port);
                    *closing = false;
                } else if !sock.is_open() && upstream.is_none() {
                    sock.abort();
                    let _ = sock.listen(port);
                    *closing = false;
                }
            }
        }

        // 4. Proxy HTTP-01 callback (bao-mock-ca -> BaoWebServer:80).
        if let (Some(listener), Some(h)) = (&self.cb_http_listener, self.cb_http_sock_h) {
            Self::pump_callback(
                listener,
                &mut self.cb_http_stream,
                self.sockets.get_mut::<tcp::Socket>(h),
                self.iface.context(),
                80,
                &mut self.next_ephemeral,
            );
        }

        // 5. Proxy TLS-ALPN-01 callback (bao-mock-ca -> BaoWebServer:443).
        if let (Some(listener), Some(h)) = (&self.cb_alpn_listener, self.cb_alpn_sock_h) {
            Self::pump_callback(
                listener,
                &mut self.cb_alpn_stream,
                self.sockets.get_mut::<tcp::Socket>(h),
                self.iface.context(),
                443,
                &mut self.next_ephemeral,
            );
        }

        // 6. Capture outbound port-443 self-check ClientHello.
        if let Some(h) = self.selfcheck_h {
            let sock = self.sockets.get_mut::<tcp::Socket>(h);
            while sock.can_recv() {
                let mut buf = [0u8; 512];
                if let Ok(n) = sock.recv_slice(&mut buf) {
                    if n == 0 {
                        break;
                    }
                    self.selfcheck_rx.extend_from_slice(&buf[..n]);
                } else {
                    break;
                }
            }
        }

        self.iface.poll(ts, &mut self.dev, &mut self.sockets);
    }

    fn pump_callback(
        listener: &TcpListener,
        stream_slot: &mut Option<TcpStream>,
        sock: &mut tcp::Socket<'_>,
        cx: &mut smoltcp::iface::Context,
        dst_port: u16,
        next_port: &mut u16,
    ) {
        if stream_slot.is_none() {
            if let Ok((s, _)) = listener.accept() {
                let _ = s.set_nonblocking(true);
                *stream_slot = Some(s);
                sock.abort();
                let local_p = *next_port;
                *next_port = next_port.wrapping_add(1).max(51_000);
                let remote = IpEndpoint::new(
                    IpAddress::Ipv4(Ipv4Address::from_octets(DEV_IP)),
                    dst_port,
                );
                let _ = sock.connect(cx, remote, local_p);
            }
        }

        if let Some(st) = stream_slot.as_mut() {
            if sock.can_send() {
                let mut buf = [0u8; 2048];
                match st.read(&mut buf) {
                    Ok(0) => {
                        sock.close();
                    }
                    Ok(n) => {
                        let _ = sock.send_slice(&buf[..n]);
                    }
                    Err(_) => {}
                }
            }
            while sock.can_recv() {
                let mut buf = [0u8; 2048];
                match sock.recv_slice(&mut buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        let _ = st.write_all(&buf[..n]);
                    }
                    Err(_) => break,
                }
            }
            if !sock.is_open() {
                *stream_slot = None;
            }
        }
    }
}

/// Tiny RFC 1035 DNS A-record responder for our test gateway (only in test harness!).
fn build_dns_a_reply(req: &[u8], records: &[(String, [u8; 4])]) -> Option<Vec<u8>> {
    if req.len() < 12 {
        return None;
    }
    let mut pos = 12usize;
    let mut labels = Vec::new();
    while pos < req.len() {
        let len = req[pos] as usize;
        pos += 1;
        if len == 0 {
            break;
        }
        let end = pos + len;
        if end > req.len() {
            return None;
        }
        labels.push(core::str::from_utf8(&req[pos..end]).ok()?);
        pos = end;
    }
    if pos + 4 > req.len() {
        return None;
    }
    let qname = labels.join(".");
    let q_end = pos + 4;

    let ip = records
        .iter()
        .find(|(name, _)| name.eq_ignore_ascii_case(&qname))
        .map(|(_, ip)| *ip);

    let mut resp = Vec::with_capacity(q_end + 16);
    resp.extend_from_slice(&req[..2]); // txid
    if let Some(ip) = ip {
        resp.extend_from_slice(&[0x81, 0x80]); // QR=1, RD=1, RA=1, NOERROR
        resp.extend_from_slice(&[0, 1, 0, 1, 0, 0, 0, 0]);
        resp.extend_from_slice(&req[12..q_end]);
        // Answer using RFC 1035 pointer compression (0xC00C -> offset 12)
        resp.extend_from_slice(&[0xc0, 0x0c, 0x00, 0x01, 0x00, 0x01]);
        resp.extend_from_slice(&60u32.to_be_bytes());
        resp.extend_from_slice(&[0x00, 0x04]);
        resp.extend_from_slice(&ip);
    } else {
        resp.extend_from_slice(&[0x81, 0x83]); // NXDOMAIN
        resp.extend_from_slice(&[0, 1, 0, 0, 0, 0, 0, 0]);
        resp.extend_from_slice(&req[12..q_end]);
    }
    Some(resp)
}

// ===========================================================================
// 1. Offline E2E against `bao-mock-ca`: TLS-ALPN-01 (port 443 ONLY!) + HTTP-01
// ===========================================================================

fn ensure_test_sym_crypto() -> std::sync::MutexGuard<'static, ()> {
    // `with_active_sym` intentionally uses `try_lock()` so single-core RV32 re-entrancy fails
    // closed instead of deadlocking (`HIGH-3`). Serialize host E2E tests that share the global
    // `ACTIVE_SYM` handle so parallel test threads never spuriously collide on `try_lock()`.
    static TLS_E2E_LOCK: Mutex<()> = Mutex::new(());
    let guard = TLS_E2E_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        register_shared_sym_crypto(Arc::new(SymCryptoMutex::new(FastCrypto::new(0x594d, 0x59))));
    });
    guard
}

fn run_e2e_mock_ca(use_tls: bool, challenge: ChallengeKind) {
    let _tls_lock = ensure_test_sym_crypto();
    let acme_port = free_tcp_port();
    let cb_http_port = free_tcp_port();
    let cb_alpn_port = free_tcp_port();
    let scheme = if use_tls { "https" } else { "http" };
    let acme_host = "acme.bao.local";
    let base_url = format!("{scheme}://{acme_host}:{acme_port}");

    let tmp_dir = std::env::temp_dir().join(format!(
        "bao1x_acme_net_{}_{:?}_{}",
        std::process::id(),
        challenge,
        acme_port
    ));
    let _ = fs::create_dir_all(&tmp_dir);
    let ca_pem_path = tmp_dir.join("mock_ca_root.pem");

    let _ca = spawn_mock_ca(
        acme_port,
        &base_url,
        cb_http_port,
        cb_alpn_port,
        use_tls,
        if use_tls { Some(&ca_pem_path) } else { None },
    );

    let anchors = if use_tls {
        let pem = fs::read(&ca_pem_path).expect("read mock CA PEM");
        let chain = parse_pem_cert_chain(&pem).expect("parse mock CA PEM");
        assert!(!chain.is_empty());
        TrustAnchors::from_der_certs(chain)
    } else {
        TrustAnchors::isrg_x2()
    };

    let (dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 64);
    let now_unix = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();

    let mut gw = HostGateway::new(
        host_nic,
        Some(acme_port),
        if challenge == ChallengeKind::Http01 {
            Some(cb_http_port)
        } else {
            None
        },
        if challenge == ChallengeKind::TlsAlpn01 {
            Some(cb_alpn_port)
        } else {
            None
        },
        false,
        vec![(acme_host.to_string(), HOST_IP)],
        now_unix,
    );

    let mut demux = SharedNetDemux::new(
        dev_nic,
        DEFAULT_LOCAL_TCP_PORT_MIN,
        DEFAULT_LOCAL_TCP_PORT_MAX,
        OutboundUdpFilter::new(vec![HOST_IP], Some((HOST_IP, 123))),
        64,
    );

    let mut clock = RealClock::new(Some(now_unix));
    let mut x25519 = FastCrypto::new(0x1001, 0x11);
    let mut leaf_signer = FastCrypto::new(0x2002, 0x22);
    let mut acct_signer = FastCrypto::new(0x3003, 0x33);
    let mut sym = FastCrypto::new(0x4004, 0x44);
    let mut nv =
        DualSlotNvStore::new(MemFlash::new(16 * 1024), NvLayout::default_16k()).expect("nv store");

    let mut srv_cfg = BaoServerConfig::default();
    srv_cfg.mac_addr = DEV_MAC;
    srv_cfg.local_ip = DEV_IP;
    srv_cfg.gateway_ip = Some(HOST_IP);
    srv_cfg.max_https_conns = 8;
    srv_cfg.random_seed = 0xAC0E_0001_0001;

    let mut server = {
        let mut snet = demux.server_net();
        BaoWebServer::new(srv_cfg, &mut snet, &clock)
    };

    // Install a self-signed boot cert so BaoWebServer's TLS stack is ready for TLS-ALPN-01.
    let leaf_pk = leaf_signer.public_key_sec1();
    let boot_cert = acme_min::build_alpn01_cert_sync(
        &leaf_pk,
        "boot.invalid",
        &[0u8; 32],
        now_unix,
        |d| sym.sha256(d),
        |dig| {
            let id = leaf_signer.submit_p256_sign(dig)?;
            loop {
                if let CryptoPoll::Ready(r) = leaf_signer.poll_p256_sign(id) {
                    return r;
                }
            }
        },
    )
    .unwrap();
    server
        .install_cert_chain(vec![boot_cert], now_unix - 60, now_unix + 3600, None)
        .unwrap();

    server.set_acme_config(AcmeConfig {
        directory_url: format!("{base_url}/directory"),
        domains: vec!["bao.andres.systems".into()],
        contact_email: Some("admin@example.com".into()),
        challenge_kind: challenge,
        account_url: None,
    });
    assert!(server.trigger_acme_renewal());

    let mut net_cfg = AcmeNetConfig::from_sym(&mut sym).expect("trng seed");
    net_cfg.mac_addr = DEV_MAC;
    net_cfg.ipv4_addr = DEV_IP;
    net_cfg.gateway_ipv4 = Some(HOST_IP);
    net_cfg.dns_servers = vec![HOST_IP];
    net_cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);
    net_cfg.sntp_fallback_targets = vec![SntpTarget::Ip(HOST_IP2, 123)];
    net_cfg.trust_anchors = anchors;
    net_cfg.allow_insecure_http = !use_tls;
    net_cfg.suppress_arp_reply = true;

    let mut runner = {
        let mut onet = demux.outbound_net();
        AcmeNetRunner::new(net_cfg, &mut onet, clock.now_ms())
    };

    let deadline = Instant::now() + Duration::from_secs(12);
    let mut renewed = false;
    while Instant::now() < deadline {
        gw.poll(clock.now_ms());
        demux.pump_rx(32);

        {
            let mut snet = demux.server_net();
            let _ = server.poll_step(
                &mut snet,
                &mut x25519,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            );
        }

        let step = {
            let mut onet = demux.outbound_net();
            runner.drive_server(
                &mut server,
                &mut onet,
                &mut acct_signer,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            )
        };

        if let Some(err) = step.http_transport_err {
            panic!("unexpected ACME transport error: {err:?}");
        }
        if let AcmeDriverEvent::CertRenewed {
            not_before_unix,
            not_after_unix,
            nv_persisted,
        } = step.acme_event
        {
            assert!(nv_persisted, "cert + account must persist to NvStore");
            assert!(not_after_unix > not_before_unix);
            renewed = true;
            break;
        }
        if let AcmeDriverEvent::Failed { err, .. } = step.acme_event {
            panic!("ACME failed: {err:?}");
        }

        std::thread::sleep(Duration::from_millis(2));
    }

    assert!(
        renewed,
        "ACME issuance (use_tls={use_tls}, challenge={challenge:?}) timed out!"
    );
    assert!(
        gw.dns_queries_seen >= 1,
        "must have resolved acme.bao.local via smoltcp::socket::dns!"
    );
    assert!(!server.certs().chain().is_empty());

    // Verify cert bundle + ACME account were persisted to DualSlotNvStore!
    let mut scratch = vec![0u8; 8192];
    assert!(
        nv.load(SlotId::CertBundle, &mut scratch)
            .unwrap()
            .is_some()
    );
    assert!(
        nv.load(SlotId::AcmeAccount, &mut scratch)
            .unwrap()
            .is_some()
    );

    let _ = fs::remove_dir_all(&tmp_dir);
    eprintln!(
        "[OFFLINE MOCK-CA E2E] OK: use_tls={use_tls}, challenge={challenge:?}, dns_queries={}, chain_certs={}",
        gw.dns_queries_seen,
        server.certs().chain().len()
    );
}

#[test]
fn e2e_mock_ca_https_tls13_alpn01_port443_only() {
    run_e2e_mock_ca(true, ChallengeKind::TlsAlpn01);
}

#[test]
fn e2e_mock_ca_plain_http_alpn01() {
    run_e2e_mock_ca(false, ChallengeKind::TlsAlpn01);
}

// ===========================================================================
// 2. SNTP v4 UDP + `smoltcp::socket::dns::Socket` over `LoopbackNic`
// ===========================================================================

#[test]
fn e2e_sntp_with_smoltcp_dns_over_loopback() {
    let (mut dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 32);
    let expected_unix = 1_798_274_000u64;
    let mut gw = HostGateway::new(
        host_nic,
        None,
        None,
        None,
        false,
        vec![("time.cloudflare.com".into(), HOST_IP)],
        expected_unix,
    );

    let mut cfg = AcmeNetConfig::new(0x1234_5678_9abc_def0);
    cfg.mac_addr = DEV_MAC;
    cfg.ipv4_addr = DEV_IP;
    cfg.gateway_ipv4 = Some(HOST_IP);
    cfg.dns_servers = vec![HOST_IP];
    cfg.sntp_target = SntpTarget::Host("time.cloudflare.com".into(), 123);

    let clock = RealClock::new(None);
    let mut sym = FastCrypto::new(0x5555, 0x55);
    let mut runner = AcmeNetRunner::new(cfg, &mut dev_nic, clock.now_ms());
    runner
        .start_sntp_standalone(clock.now_ms(), &mut sym)
        .unwrap();

    let deadline = Instant::now() + Duration::from_secs(5);
    let mut synced = None;
    while Instant::now() < deadline {
        gw.poll(clock.now_ms());
        let step = runner.poll_step(&mut dev_nic, &mut sym, &clock);
        if let SntpEvent::Synced(ts) = step.sntp {
            synced = Some(ts);
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }

    let ts = synced.expect("SNTP sync via smoltcp::socket::dns");
    assert_eq!(ts.unix_secs, expected_unix);
    assert!(gw.dns_queries_seen >= 1);
    eprintln!(
        "[SNTP + SMOLTCP DNS] OK: resolved time.cloudflare.com -> synced unix={}",
        ts.unix_secs
    );
}

// ===========================================================================
// 3. HTTP/1.1 parser & URL parser edge-case tests
// ===========================================================================

#[test]
fn unit_http_parser_content_length_chunked_head_and_malformed() {
    // URL parsing
    let u = ParsedUrl::parse("https://acme-staging-v02.api.letsencrypt.org/directory").unwrap();
    assert!(u.use_tls && u.port == 443 && u.host == "acme-staging-v02.api.letsencrypt.org" && u.path == "/directory");
    let u2 = ParsedUrl::parse("http://10.77.0.1:14000/new-nonce").unwrap();
    assert!(!u2.use_tls && u2.port == 14000 && u2.ipv4_literal() == Some([10, 77, 0, 1]));
    assert_eq!(ParsedUrl::parse("ftp://bad"), Err(HttpError::InvalidUrl));

    // HEAD response with Content-Length > 0 must complete immediately with empty body
    let mut p = HttpResponseParser::new(HttpMethod::Head);
    assert!(
        p.feed(b"HTTP/1.1 200 OK\r\nReplay-Nonce: abc123\r\nContent-Length: 999\r\n\r\n")
            .unwrap()
    );
    let r = p.take_response().unwrap();
    assert_eq!(r.status, 200);
    assert_eq!(r.replay_nonce.as_deref(), Some("abc123"));
    assert!(r.body.is_empty());

    // Chunked transfer encoding split across arbitrary byte boundaries
    let mut p = HttpResponseParser::new(HttpMethod::Post);
    let raw = b"HTTP/1.1 201 Created\r\nLocation: https://ca/acct/1\r\nRetry-After: 5\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n";
    let mut done = false;
    for byte in raw.chunks(3) {
        done = p.feed(byte).unwrap();
    }
    assert!(done);
    let r = p.take_response().unwrap();
    assert_eq!(r.status, 201);
    assert_eq!(r.location.as_deref(), Some("https://ca/acct/1"));
    assert_eq!(r.retry_after_secs, Some(5));
    assert_eq!(r.body, b"hello world");

    // Malformed garbage never panics
    let mut bad = HttpResponseParser::new(HttpMethod::Get);
    assert_eq!(bad.feed(b"NOTHTTP\r\n\r\n"), Err(HttpError::MalformedResponse));
}

// ===========================================================================
// 5. Security Audit Regression Tests (REV-1 / REV-3: NET-01, NET-02, NET-05,
//    F-04/F-09, F-10, F-15, DEP-01)
// ===========================================================================

fn build_eth_ipv4_l4_frame(
    proto: u8,
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    src_port: u16,
    dst_port: u16,
) -> Vec<u8> {
    let mut f = vec![0u8; 14 + 20 + 8];
    f[12..14].copy_from_slice(&0x0800u16.to_be_bytes()); // IPv4
    f[14] = 0x45; // v4, IHL=5 (20 bytes)
    f[16..18].copy_from_slice(&28u16.to_be_bytes()); // IPv4 Total Length = 20 + 8
    f[14 + 9] = proto;
    f[14 + 12..14 + 16].copy_from_slice(&src_ip);
    f[14 + 16..14 + 20].copy_from_slice(&dst_ip);
    f[34..36].copy_from_slice(&src_port.to_be_bytes());
    f[36..38].copy_from_slice(&dst_port.to_be_bytes());
    f
}

#[test]
fn security_net01_unseeded_random_seed_rejected() {
    let (mut dev_nic, _host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 8);
    let zero_cfg = AcmeNetConfig::new(0);
    assert_eq!(
        AcmeNetRunner::try_new(zero_cfg, &mut dev_nic, 100).err(),
        Some(AcmeNetError::UnseededRng)
    );
}

#[test]
fn security_net02_and_net05_strict_udp_filter_and_non_stalling_demux() {
    let filter = OutboundUdpFilter::new(vec![[10, 77, 0, 1]], Some(([162, 159, 200, 1], 123)));

    // Allowed: configured DNS server port 53
    let dns_ok = build_eth_ipv4_l4_frame(17, [10, 77, 0, 1], DEV_IP, 53, 55000);
    assert_eq!(
        classify_split_frame(
            &dns_ok,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::OutboundOnly
    );

    // Allowed: active SNTP server port 123
    let sntp_ok = build_eth_ipv4_l4_frame(17, [162, 159, 200, 1], DEV_IP, 123, 49200);
    assert_eq!(
        classify_split_frame(
            &sntp_ok,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::OutboundOnly
    );

    // Explicitly DROPPED: mDNS port 5353 (even from DNS server IP!)
    let mdns = build_eth_ipv4_l4_frame(17, [10, 77, 0, 1], DEV_IP, 5353, 5353);
    assert_eq!(
        classify_split_frame(
            &mdns,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );

    // DROPPED: spoofed DNS from non-configured IP
    let dns_spoof = build_eth_ipv4_l4_frame(17, [1, 2, 3, 4], DEV_IP, 53, 55000);
    assert_eq!(
        classify_split_frame(
            &dns_spoof,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );

    // DROPPED: spoofed SNTP from wrong IP or wrong port
    let sntp_spoof_ip = build_eth_ipv4_l4_frame(17, [10, 77, 0, 99], DEV_IP, 123, 49200);
    let sntp_spoof_port = build_eth_ipv4_l4_frame(17, [162, 159, 200, 1], DEV_IP, 124, 49200);
    assert_eq!(
        classify_split_frame(
            &sntp_spoof_ip,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );
    assert_eq!(
        classify_split_frame(
            &sntp_spoof_port,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );

    // NET-05: Flooding outbound_rx (4-slot queue) MUST NOT stall Port 443 server_rx!
    use bao_traits::NetDevice;
    let (dev_nic, mut host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 32);
    for _ in 0..10 {
        host_nic.send_frame(&dns_ok).unwrap();
    }
    let https_syn = build_eth_ipv4_l4_frame(6, [93, 184, 216, 34], DEV_IP, 40000, 443);
    host_nic.send_frame(&https_syn).unwrap();

    let mut demux = SharedNetDemux::new(
        dev_nic,
        DEFAULT_LOCAL_TCP_PORT_MIN,
        DEFAULT_LOCAL_TCP_PORT_MAX,
        filter,
        4,
    );
    let moved = demux.pump_rx(32);
    assert_eq!(moved, 11, "must drain all 11 frames without stalling!");
    assert_eq!(demux.outbound_dropped(), 6, "excess 6 outbound frames dropped");
    let mut buf = [0u8; 128];
    let n = demux
        .server_net()
        .recv_frame(&mut buf)
        .expect("Port 443 frame MUST reach server_rx even when outbound_rx is full!");
    assert_eq!(&buf[..n], https_syn.as_slice());
}

#[test]
fn security_net05_sntp_ignores_spoofed_packets_and_keeps_waiting() {
    let (mut dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 32);
    let expected_unix = 1_798_274_123u64;

    let mut dev = SmoltcpNetAdapter::new(host_nic);
    let iface_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)));
    let mut iface = Interface::new(iface_cfg, &mut dev, SmolInstant::from_millis(0));
    iface.update_ip_addrs(|addrs| {
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::from_octets(HOST_IP)),
            24,
        ));
    });
    let mut sockets = SocketSet::new(vec![SocketStorage::EMPTY, SocketStorage::EMPTY]);
    let mut sntp_sock = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
    );
    sntp_sock.bind(123).unwrap();
    let sntp_h = sockets.add(sntp_sock);

    let mut wrong_port_sock = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
    );
    wrong_port_sock.bind(9999).unwrap();
    let wrong_h = sockets.add(wrong_port_sock);

    let mut cfg = AcmeNetConfig::new(0xabcd_ef01_2345_6789);
    cfg.mac_addr = DEV_MAC;
    cfg.ipv4_addr = DEV_IP;
    cfg.gateway_ipv4 = Some(HOST_IP);
    cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);

    let clock = RealClock::new(None);
    let mut sym = FastCrypto::new(0x1337, 0x37);
    let mut runner = AcmeNetRunner::new(cfg, &mut dev_nic, clock.now_ms());
    runner
        .start_sntp_standalone(clock.now_ms(), &mut sym)
        .unwrap();
    assert_eq!(runner.active_sntp_endpoint(), Some((HOST_IP, 123)));

    let mut sent_spoofs = false;
    let mut synced = None;
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        let ts = SmolInstant::from_millis(clock.now_ms() as i64);
        iface.poll(ts, &mut dev, &mut sockets);
        {
            let sock = sockets.get_mut::<udp::Socket>(sntp_h);
            if sock.can_recv() {
                let mut req = [0u8; 96];
                if let Ok((n, meta)) = sock.recv_slice(&mut req) {
                    if n >= SNTP_PACKET_LEN && !sent_spoofs {
                        sent_spoofs = true;
                        // 1. Send spoofed packet with bad cookie from real :123!
                        let mut bad_cookie = [0u8; SNTP_PACKET_LEN];
                        bad_cookie[0] = (4 << 3) | 4;
                        bad_cookie[1] = 2;
                        bad_cookie[24..32].copy_from_slice(&[0xde; 8]);
                        let ntp_secs = (expected_unix + NTP_UNIX_EPOCH_DELTA) as u32;
                        bad_cookie[40..44].copy_from_slice(&ntp_secs.to_be_bytes());
                        let _ = sock.send_slice(&bad_cookie, meta.endpoint);

                        // 2. Send valid-cookie packet from WRONG source port (9999)!
                        let mut good_pkt = [0u8; SNTP_PACKET_LEN];
                        good_pkt[0] = (4 << 3) | 4;
                        good_pkt[1] = 2;
                        good_pkt[24..32].copy_from_slice(&req[40..48]);
                        good_pkt[40..44].copy_from_slice(&ntp_secs.to_be_bytes());
                        let ws = sockets.get_mut::<udp::Socket>(wrong_h);
                        let _ = ws.send_slice(&good_pkt, meta.endpoint);

                        // 3. Finally send legitimate packet from real :123!
                        let sock = sockets.get_mut::<udp::Socket>(sntp_h);
                        let _ = sock.send_slice(&good_pkt, meta.endpoint);
                    }
                }
            }
        }
        iface.poll(ts, &mut dev, &mut sockets);
        let step = runner.poll_step(&mut dev_nic, &mut sym, &clock);
        assert!(
            !matches!(step.sntp, SntpEvent::Failed(_)),
            "spoofed SNTP packets MUST be ignored, never aborting sntp_job!"
        );
        if let SntpEvent::Synced(s) = step.sntp {
            synced = Some(s);
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }

    assert!(sent_spoofs);
    assert_eq!(synced.expect("valid SNTP sync after spoofs").unix_secs, expected_unix);
}

#[test]
fn security_f10_registered_sym_crypto_supplies_random() {
    let _tls_lock = ensure_test_sym_crypto();
    let provider = acme_crypto_provider();
    let mut buf = [0u8; 32];
    provider
        .secure_random
        .fill(&mut buf)
        .expect("registered SymCrypto supplies RNG");
    assert_ne!(buf, [0u8; 32]);
}

#[test]
fn security_f15_crlf_path_and_https_origin_pinning() {
    // Reject CR/LF/whitespace/control chars in ParsedUrl::path
    for bad_url in [
        "https://acme.bao.local/dir\r\nX-Injected: 1",
        "https://acme.bao.local/dir\nEvil",
        "https://acme.bao.local/dir HTTP/1.1",
        "https://acme.bao.local/dir\tfoo",
        "https://acme.bao.local/dir\x7f",
    ] {
        assert_eq!(
            ParsedUrl::parse(bad_url),
            Err(HttpError::InvalidUrl),
            "must reject control/whitespace in path: {bad_url:?}"
        );
    }

    // HTTPS origin pinning rejects http:// downgrade and cross-origin host/port!
    let (mut dev_nic, _host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 8);
    let cfg = AcmeNetConfig::new(0x0102_0304_0506_0708);
    let mut runner = AcmeNetRunner::new(cfg, &mut dev_nic, 100);
    runner
        .pin_https_directory_url("https://acme-staging-v02.api.letsencrypt.org/directory")
        .unwrap();

    for bad_target in [
        "http://acme-staging-v02.api.letsencrypt.org/acme/new-nonce", // downgrade!
        "https://evil.attacker.org/acme/new-nonce",                   // cross-host!
        "https://acme-staging-v02.api.letsencrypt.org:8443/acme/new-nonce", // port mismatch!
    ] {
        let req = acme_min::AcmeHttpRequest {
            method: HttpMethod::Head,
            url: bad_target.into(),
            content_type: None,
            accept: None,
            body: Vec::new(),
        };
        assert_eq!(
            runner.start_http_request(&req, Some(1_798_274_000), 100),
            Err(AcmeNetError::OriginMismatch),
            "pinned HTTPS origin MUST reject {bad_target}"
        );
    }
}

#[test]
fn security_dep01_cert_chain_length_capped_at_5() {
    use rustls::client::danger::ServerCertVerifier;
    use rustls::pki_types::{CertificateDer, ServerName, UnixTime};

    let verifier =
        BoundedChainServerVerifier::new(&TrustAnchors::isrg_x2()).expect("build verifier");

    let dummy_leaf = CertificateDer::from(vec![0x30u8; 64]);
    let five_intermediates: Vec<CertificateDer<'_>> = (0..MAX_CERT_CHAIN_LEN)
        .map(|_| CertificateDer::from(vec![0x30u8; 64]))
        .collect(); // 1 leaf + 5 intermediates = 6 certs (> MAX_CERT_CHAIN_LEN = 5!)
    let sni = ServerName::try_from("acme-staging-v02.api.letsencrypt.org").unwrap();
    let now = UnixTime::since_unix_epoch(Duration::from_secs(1_798_274_000));

    let err = verifier
        .verify_server_cert(&dummy_leaf, &five_intermediates, &sni, &[], now)
        .expect_err("6-cert chain MUST be rejected before rustls-webpki!");
    assert!(
        matches!(
            err,
            rustls::Error::InvalidCertificate(rustls::CertificateError::BadEncoding)
        ),
        "unexpected error: {err:?}"
    );
}

#[test]
fn xaud02_09_classify_split_frame_drops_truncated_and_fragmented_ipv4() {
    let filter = OutboundUdpFilter::new(vec![[10, 77, 0, 1]], Some(([162, 159, 200, 1], 123)));

    // Truncated Ethernet (< 14 B) and truncated IPv4 (< 34 B) MUST be dropped, not ServerOnly!
    assert_eq!(
        classify_split_frame(
            &[0u8; 10],
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );
    let mut short_v4 = vec![0u8; 20];
    short_v4[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
    short_v4[14] = 0x45;
    assert_eq!(
        classify_split_frame(
            &short_v4,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );

    // Truncated L4 header (IPv4 options push l4_off past frame end) -> Drop
    let mut opt_trunc = build_eth_ipv4_l4_frame(6, [1, 2, 3, 4], DEV_IP, 12345, 443);
    opt_trunc[14] = 0x4f; // IHL=15 (60 bytes) -> l4_off=74 > 42
    assert_eq!(
        classify_split_frame(
            &opt_trunc,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );

    // Non-first IPv4 fragment (frag_offset > 0) from DNS server IP spoofing port 53 -> Drop!
    let mut frag_offset = build_eth_ipv4_l4_frame(17, [10, 77, 0, 1], DEV_IP, 53, 55000);
    frag_offset[20..22].copy_from_slice(&0x0001u16.to_be_bytes()); // offset = 1 (8 bytes)
    assert_eq!(
        classify_split_frame(
            &frag_offset,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );

    // First IPv4 fragment (MF bit 0x2000 set) -> Drop!
    let mut frag_mf = build_eth_ipv4_l4_frame(17, [10, 77, 0, 1], DEV_IP, 53, 55000);
    frag_mf[20..22].copy_from_slice(&0x2000u16.to_be_bytes()); // MF=1
    assert_eq!(
        classify_split_frame(
            &frag_mf,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::Drop
    );

    // Normal unfragmented packet with DF bit (0x4000) set MUST still pass!
    let mut df_ok = build_eth_ipv4_l4_frame(17, [10, 77, 0, 1], DEV_IP, 53, 55000);
    df_ok[20..22].copy_from_slice(&0x4000u16.to_be_bytes()); // DF=1, MF=0, offset=0
    assert_eq!(
        classify_split_frame(
            &df_ok,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            &filter
        ),
        SplitRoute::OutboundOnly
    );
}

#[test]
fn xaud02_02_standalone_sntp_rejects_unvalidated_1970_and_2104_replies() {
    let (mut dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 32);
    let good_unix = 1_798_274_000u64;

    let mut dev = SmoltcpNetAdapter::new(host_nic);
    let iface_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)));
    let mut iface = Interface::new(iface_cfg, &mut dev, SmolInstant::from_millis(0));
    iface.update_ip_addrs(|addrs| {
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::from_octets(HOST_IP)),
            24,
        ));
    });
    let mut sockets = SocketSet::new(vec![SocketStorage::EMPTY]);
    let mut sntp_sock = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
    );
    sntp_sock.bind(123).unwrap();
    let sntp_h = sockets.add(sntp_sock);

    let mut cfg = AcmeNetConfig::new(0x1122_3344_5566_7788);
    cfg.mac_addr = DEV_MAC;
    cfg.ipv4_addr = DEV_IP;
    cfg.gateway_ipv4 = Some(HOST_IP);
    cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);

    // Start with clock synced to `good_unix`.
    let clock = RealClock::new(Some(good_unix));
    let mut sym = FastCrypto::new(0x9191, 0x91);
    let mut runner = AcmeNetRunner::new(cfg, &mut dev_nic, clock.now_ms());
    runner
        .start_sntp_standalone(clock.now_ms(), &mut sym)
        .unwrap();

    let mut sent = false;
    let mut synced = None;
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        let ts = SmolInstant::from_millis(clock.now_ms() as i64);
        iface.poll(ts, &mut dev, &mut sockets);
        {
            let sock = sockets.get_mut::<udp::Socket>(sntp_h);
            if sock.can_recv() {
                let mut req = [0u8; 96];
                if let Ok((n, meta)) = sock.recv_slice(&mut req) {
                    if n >= SNTP_PACKET_LEN && !sent {
                        sent = true;
                        let make_reply = |unix_secs: u64| -> [u8; SNTP_PACKET_LEN] {
                            let mut r = [0u8; SNTP_PACKET_LEN];
                            r[0] = (4 << 3) | 4;
                            r[1] = 2;
                            r[24..32].copy_from_slice(&req[40..48]);
                            let ntp = unix_secs.wrapping_add(NTP_UNIX_EPOCH_DELTA) as u32;
                            r[40..44].copy_from_slice(&ntp.to_be_bytes());
                            r
                        };
                        // 1. Spoofed 1970 reply (matching cookie!) -> MUST be ignored!
                        let _ = sock.send_slice(&make_reply(10), meta.endpoint);
                        // 2. Spoofed 2100 Era-1 reply (matching cookie!) -> MUST be ignored!
                        let _ = sock.send_slice(&make_reply(4_102_444_800), meta.endpoint);
                        // 3. Spoofed +10-day forward jump (matching cookie!) -> MUST be ignored!
                        let _ = sock.send_slice(&make_reply(good_unix + 10 * 86_400), meta.endpoint);
                        // 4. Legitimate +5s correction -> MUST be accepted!
                        let _ = sock.send_slice(&make_reply(good_unix + 5), meta.endpoint);
                    }
                }
            }
        }
        iface.poll(ts, &mut dev, &mut sockets);
        let step = runner.poll_step(&mut dev_nic, &mut sym, &clock);
        if let SntpEvent::Synced(s) = step.sntp {
            synced = Some(s);
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }

    assert!(sent);
    assert_eq!(
        synced.expect("valid +5s SNTP reply accepted after rejecting 1970/2100/+10d").unix_secs,
        good_unix + 5
    );
}

// ===========================================================================
// 6. XAUD-02-R2 Security Audit Regression Tests (R2-01, R2-02, R2-04)
// ===========================================================================

#[test]
fn xaud02_r2_01_two_server_sntp_quorum_rejects_spoof_and_accepts_agreement() {
    let host_ip_2: [u8; 4] = [10, 77, 0, 3];
    let (mut dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 64);

    let mut dev = SmoltcpNetAdapter::new(host_nic);
    let iface_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)));
    let mut iface = Interface::new(iface_cfg, &mut dev, SmolInstant::from_millis(0));
    iface.update_ip_addrs(|addrs| {
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::from_octets(HOST_IP)),
            24,
        ));
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::from_octets(host_ip_2)),
            24,
        ));
    });

    let mut sockets = SocketSet::new(vec![SocketStorage::EMPTY, SocketStorage::EMPTY]);
    let mut sntp1 = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
    );
    sntp1
        .bind(IpEndpoint::new(
            IpAddress::Ipv4(Ipv4Address::from_octets(HOST_IP)),
            123,
        ))
        .unwrap();
    let h1 = sockets.add(sntp1);

    let mut sntp2 = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 512]),
    );
    sntp2
        .bind(IpEndpoint::new(
            IpAddress::Ipv4(Ipv4Address::from_octets(host_ip_2)),
            123,
        ))
        .unwrap();
    let h2 = sockets.add(sntp2);

    let mut cfg = AcmeNetConfig::new(0x5152_5354_5556_5758);
    cfg.mac_addr = DEV_MAC;
    cfg.ipv4_addr = DEV_IP;
    cfg.gateway_ipv4 = Some(HOST_IP);
    cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);
    cfg.sntp_fallback_targets = vec![SntpTarget::Ip(host_ip_2, 123)];

    let clock = RealClock::new(None);
    let mut sym = FastCrypto::new(0xa1a2, 0x21);
    let mut runner = AcmeNetRunner::new(cfg, &mut dev_nic, clock.now_ms());

    let reply_with = |sock: &mut udp::Socket<'_>, unix_secs: u64| -> bool {
        if sock.can_recv() {
            let mut req = [0u8; 96];
            if let Ok((n, meta)) = sock.recv_slice(&mut req) {
                if n >= SNTP_PACKET_LEN {
                    let mut r = [0u8; SNTP_PACKET_LEN];
                    r[0] = (4 << 3) | 4;
                    r[1] = 2;
                    r[24..32].copy_from_slice(&req[40..48]);
                    let ntp = unix_secs.wrapping_add(NTP_UNIX_EPOCH_DELTA) as u32;
                    r[40..44].copy_from_slice(&ntp.to_be_bytes());
                    let _ = sock.send_slice(&r, meta.endpoint);
                    return true;
                }
            }
        }
        false
    };

    // Phase 1: Server 1 sends poisoned 2037-06-01, Server 2 sends real 1_798_274_000 (diff > 30 s).
    // 2-server initial-boot quorum MUST reject both with `SntpError::Unsynchronized`!
    let poisoned_unix = 2_127_427_200u64;
    let genuine_unix = 1_798_274_000u64;
    runner
        .start_sntp_standalone(clock.now_ms(), &mut sym)
        .unwrap();

    let mut hit1 = 0usize;
    let mut hit2 = 0usize;
    let mut phase1_err = None;
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        let ts = SmolInstant::from_millis(clock.now_ms() as i64);
        iface.poll(ts, &mut dev, &mut sockets);
        if reply_with(sockets.get_mut::<udp::Socket>(h1), poisoned_unix) {
            hit1 += 1;
        }
        if reply_with(sockets.get_mut::<udp::Socket>(h2), genuine_unix) {
            hit2 += 1;
        }
        iface.poll(ts, &mut dev, &mut sockets);
        let step = runner.poll_step(&mut dev_nic, &mut sym, &clock);
        match step.sntp {
            SntpEvent::Failed(err) => {
                phase1_err = Some(err);
                break;
            }
            SntpEvent::Synced(s) => {
                panic!("disagreeing 2-server SNTP MUST NOT succeed, got {s:?}");
            }
            _ => {}
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    assert_eq!(hit1, 1, "must query primary NTP server");
    assert_eq!(hit2, 1, "must query secondary NTP server");
    assert_eq!(
        phase1_err,
        Some(SntpError::Unsynchronized),
        "2-server disagreement (>30s) must fail closed"
    );

    // Phase 2: Both servers reply within <= 30 s (15 s skew) -> quorum succeeds!
    runner
        .start_sntp_standalone(clock.now_ms(), &mut sym)
        .unwrap();
    let mut p2_hit1 = 0usize;
    let mut p2_hit2 = 0usize;
    let mut phase2_ts = None;
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        let ts = SmolInstant::from_millis(clock.now_ms() as i64);
        iface.poll(ts, &mut dev, &mut sockets);
        if reply_with(sockets.get_mut::<udp::Socket>(h1), genuine_unix) {
            p2_hit1 += 1;
        }
        if reply_with(sockets.get_mut::<udp::Socket>(h2), genuine_unix + 15) {
            p2_hit2 += 1;
        }
        iface.poll(ts, &mut dev, &mut sockets);
        let step = runner.poll_step(&mut dev_nic, &mut sym, &clock);
        if let SntpEvent::Synced(s) = step.sntp {
            phase2_ts = Some(s);
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    assert!(p2_hit1 >= 1, "phase 2 must query server 1");
    assert!(p2_hit2 >= 1, "phase 2 must query server 2");
    let synced = phase2_ts.expect("agreeing 2-server SNTP quorum must succeed");
    assert!(synced.unix_secs >= genuine_unix && synced.unix_secs <= genuine_unix + 15);
}

#[test]
fn xaud02_r2_01_spoofed_sntp_tls_time_err_resets_untrusted_clock_and_recovers() {
    let _tls_lock = ensure_test_sym_crypto();
    let acme_port = free_tcp_port();
    let cb_http_port = free_tcp_port();
    let cb_alpn_port = free_tcp_port();
    let base_url = format!("https://acme.bao.local:{acme_port}");

    let tmp_dir = std::env::temp_dir().join(format!("bao-r2-01-{}", acme_port));
    let _ = fs::create_dir_all(&tmp_dir);
    let ca_pem_path = tmp_dir.join("ca.pem");
    let _ca = spawn_mock_ca(
        acme_port,
        &base_url,
        cb_http_port,
        cb_alpn_port,
        true,
        Some(&ca_pem_path),
    );

    let ca_pem = fs::read(&ca_pem_path).expect("read mock-ca CA PEM");
    let ca_der = parse_pem_cert_chain(&ca_pem).expect("parse mock-ca CA PEM");
    let anchors = TrustAnchors::from_der_certs(ca_der);

    let real_unix = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time")
        .as_secs();
    let poisoned_unix = 2_127_427_200u64; // 2037-06-01 (cert expired at this timestamp!)

    let (dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 64);
    let mut gw = HostGateway::new(
        host_nic,
        Some(acme_port),
        None,
        Some(cb_alpn_port),
        false,
        vec![("acme.bao.local".into(), HOST_IP)],
        poisoned_unix, // First SNTP reply poisons the untrusted clock to 2037-06-01!
    );
    gw.iface.update_ip_addrs(|addrs| {
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::from_octets(HOST_IP2)),
            24,
        ));
    });

    let mut demux = SharedNetDemux::new(
        dev_nic,
        DEFAULT_LOCAL_TCP_PORT_MIN,
        DEFAULT_LOCAL_TCP_PORT_MAX,
        OutboundUdpFilter::new(vec![HOST_IP, HOST_IP2], Some((HOST_IP, 123))),
        64,
    );

    // Boot with unsynced wall clock (`None`).
    let mut clock = RealClock::new(None);
    let mut x25519 = FastCrypto::new(0x1011, 0x11);
    let mut leaf_signer = FastCrypto::new(0x2012, 0x22);
    let mut acct_signer = FastCrypto::new(0x3013, 0x33);
    let mut sym = FastCrypto::new(0x4014, 0x44);
    let mut nv =
        DualSlotNvStore::new(MemFlash::new(16 * 1024), NvLayout::default_16k()).expect("nv store");

    let mut srv_cfg = BaoServerConfig::default();
    srv_cfg.mac_addr = DEV_MAC;
    srv_cfg.local_ip = DEV_IP;
    srv_cfg.gateway_ip = Some(HOST_IP);
    srv_cfg.max_https_conns = 8;
    srv_cfg.random_seed = 0xAC0E_0002_0001;

    let mut server = {
        let mut snet = demux.server_net();
        BaoWebServer::new(srv_cfg, &mut snet, &clock)
    };

    let leaf_pk = leaf_signer.public_key_sec1();
    let boot_cert = acme_min::build_alpn01_cert_sync(
        &leaf_pk,
        "boot.invalid",
        &[0u8; 32],
        real_unix,
        |d| sym.sha256(d),
        |dig| {
            let id = leaf_signer.submit_p256_sign(dig)?;
            loop {
                if let CryptoPoll::Ready(r) = leaf_signer.poll_p256_sign(id) {
                    return r;
                }
            }
        },
    )
    .unwrap();
    server
        .install_cert_chain(vec![boot_cert], real_unix - 60, real_unix + 3600, None)
        .unwrap();

    server.set_acme_config(AcmeConfig {
        directory_url: format!("https://acme.bao.local:{acme_port}/directory"),
        domains: vec!["bao.andres.systems".into()],
        contact_email: Some("admin@example.com".into()),
        challenge_kind: ChallengeKind::TlsAlpn01,
        account_url: None,
    });
    assert!(server.trigger_acme_renewal());

    let mut net_cfg = AcmeNetConfig::from_sym(&mut sym).expect("trng seed");
    net_cfg.mac_addr = DEV_MAC;
    net_cfg.ipv4_addr = DEV_IP;
    net_cfg.gateway_ipv4 = Some(HOST_IP);
    net_cfg.dns_servers = vec![HOST_IP];
    net_cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);
    net_cfg.sntp_fallback_targets = vec![SntpTarget::Ip(HOST_IP2, 123)];
    net_cfg.trust_anchors = anchors;
    net_cfg.suppress_arp_reply = true;

    let mut runner = {
        let mut onet = demux.outbound_net();
        AcmeNetRunner::new(net_cfg, &mut onet, clock.now_ms())
    };

    let mut saw_poisoned_sync = false;
    let mut saw_tls_time_err = false;
    let mut saw_recovered_sync = false;
    let mut renewed = false;

    let deadline = Instant::now() + Duration::from_secs(12);
    while Instant::now() < deadline {
        demux.set_active_sntp(runner.active_sntp_endpoint());
        gw.poll(clock.now_ms());
        demux.pump_rx(32);

        {
            let mut snet = demux.server_net();
            let _ = server.poll_step(
                &mut snet,
                &mut x25519,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            );
        }

        let step = {
            let mut onet = demux.outbound_net();
            runner.drive_server(
                &mut server,
                &mut onet,
                &mut acct_signer,
                &mut leaf_signer,
                &mut sym,
                &mut nv,
                &mut clock,
            )
        };

        if let Some(ts) = step.sntp_synced {
            if ts.unix_secs == poisoned_unix {
                saw_poisoned_sync = true;
                assert!(
                    !runner.is_clock_trusted_via_tls(),
                    "unauthenticated SNTP must NOT set clock_trusted_via_tls"
                );
            } else if ts.unix_secs == real_unix {
                saw_recovered_sync = true;
                assert!(
                    !runner.is_sntp_resync_pending(),
                    "resync flag must clear after genuine SNTP recovery"
                );
                // Re-trigger ACME immediately (bypassing 60s test backoff) to prove full recovery!
                assert!(server.trigger_acme_renewal());
            }
        }

        if let Some(err) = step.http_transport_err {
            assert_eq!(
                err,
                AcmeNetError::Tls(TlsClientError::CertificateTimeInvalid),
                "poisoned 2037 clock MUST fail TLS with CertificateTimeInvalid, got {err:?}"
            );
            saw_tls_time_err = true;
            assert_eq!(
                clock.unix_time_secs(),
                Some(poisoned_unix),
                "HIGH-1: unverified CertificateTimeInvalid MUST preserve existing clock (not wipe to 0) while SNTP resync runs"
            );
            assert!(
                runner.is_sntp_resync_pending(),
                "allow_sntp_resync MUST be armed after untrusted TLS time error"
            );
            assert!(
                runner.is_sntp_busy(),
                "fresh SNTP resync MUST be triggered immediately"
            );
            // Switch NTP server to genuine real UTC time for the resync!
            gw.sntp_unix_secs = real_unix;
        }

        if let AcmeDriverEvent::CertRenewed { nv_persisted, .. } = step.acme_event {
            assert!(nv_persisted);
            renewed = true;
            break;
        }

        std::thread::sleep(Duration::from_millis(2));
    }

    assert!(saw_poisoned_sync, "must observe initial spoofed 2037 SNTP sync");
    assert!(saw_tls_time_err, "must observe TLS CertificateTimeInvalid from poisoned 2037 clock");
    assert!(saw_recovered_sync, "must recover via fresh SNTP resync stepping back from 2037 to real time");
    assert!(renewed, "ACME TLS 1.3 issuance must succeed after clock recovery!");
    assert!(
        runner.is_clock_trusted_via_tls(),
        "HTTPS Date: over verified TLS 1.3 MUST mark clock_trusted_via_tls = true"
    );
    // Once TLS-authenticated, `on_untrusted_tls_time_error` MUST refuse to reset the trusted clock!
    assert!(
        !runner.on_untrusted_tls_time_error(&mut clock, &mut sym),
        "trusted TLS clock must NEVER be cleared by on_untrusted_tls_time_error"
    );
    assert_ne!(clock.unix_time_secs(), Some(0));

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn xaud02_r2_02_sntp_runs_before_outbound_acme_tls_and_require_sntp_flag() {
    let _tls_lock = ensure_test_sym_crypto();
    let acme_port = free_tcp_port();
    let cb_http_port = free_tcp_port();
    let cb_alpn_port = free_tcp_port();
    let base_url = format!("https://acme.bao.local:{acme_port}");

    let tmp_dir = std::env::temp_dir().join(format!("bao-r2-02-{}", acme_port));
    let _ = fs::create_dir_all(&tmp_dir);
    let ca_pem_path = tmp_dir.join("ca.pem");
    let _ca = spawn_mock_ca(
        acme_port,
        &base_url,
        cb_http_port,
        cb_alpn_port,
        true,
        Some(&ca_pem_path),
    );

    let ca_pem = fs::read(&ca_pem_path).expect("read mock-ca CA PEM");
    let ca_der = parse_pem_cert_chain(&ca_pem).expect("parse mock-ca CA PEM");
    let anchors = TrustAnchors::from_der_certs(ca_der);

    let real_unix = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time")
        .as_secs();

    // --- Subtest A: Unsynced boot (`clock = None`) defers outbound ACME HTTPS until SNTP completes! ---
    {
        let (dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 64);
        let mut gw = HostGateway::new(
            host_nic,
            Some(acme_port),
            None,
            Some(cb_alpn_port),
            false,
            vec![("acme.bao.local".into(), HOST_IP)],
            real_unix,
        );
        // Delay SNTP reply initially so we can prove outbound ACME DNS/TLS does NOT fire on tick 1!
        gw.sntp_enabled = false;

        let mut demux = SharedNetDemux::new(
            dev_nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![HOST_IP], Some((HOST_IP, 123))),
            64,
        );

        let mut clock = RealClock::new(None);
        let mut x25519 = FastCrypto::new(0x1021, 0x11);
        let mut leaf_signer = FastCrypto::new(0x2022, 0x22);
        let mut acct_signer = FastCrypto::new(0x3023, 0x33);
        let mut sym = FastCrypto::new(0x4024, 0x44);
        let mut nv = DualSlotNvStore::new(MemFlash::new(16 * 1024), NvLayout::default_16k())
            .expect("nv store");

        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = DEV_MAC;
        srv_cfg.local_ip = DEV_IP;
        srv_cfg.gateway_ip = Some(HOST_IP);
        srv_cfg.max_https_conns = 8;
        srv_cfg.random_seed = 0xAC0E_0003_0001;

        let mut server = {
            let mut snet = demux.server_net();
            BaoWebServer::new(srv_cfg, &mut snet, &clock)
        };
        let leaf_pk = leaf_signer.public_key_sec1();
        let boot_cert = acme_min::build_alpn01_cert_sync(
            &leaf_pk,
            "boot.invalid",
            &[0u8; 32],
            real_unix,
            |d| sym.sha256(d),
            |dig| {
                let id = leaf_signer.submit_p256_sign(dig)?;
                loop {
                    if let CryptoPoll::Ready(r) = leaf_signer.poll_p256_sign(id) {
                        return r;
                    }
                }
            },
        )
        .unwrap();
        server
            .install_cert_chain(vec![boot_cert], real_unix - 60, real_unix + 3600, None)
            .unwrap();
        server.set_acme_config(AcmeConfig {
            directory_url: format!("https://acme.bao.local:{acme_port}/directory"),
            domains: vec!["bao.andres.systems".into()],
            contact_email: Some("admin@example.com".into()),
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        });
        assert!(server.trigger_acme_renewal());

        let mut net_cfg = AcmeNetConfig::from_sym(&mut sym).expect("trng seed");
        net_cfg.mac_addr = DEV_MAC;
        net_cfg.ipv4_addr = DEV_IP;
        net_cfg.gateway_ipv4 = Some(HOST_IP);
        net_cfg.dns_servers = vec![HOST_IP];
        net_cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);
    net_cfg.sntp_fallback_targets = vec![SntpTarget::Ip(HOST_IP2, 123)];
        net_cfg.trust_anchors = anchors.clone();
        net_cfg.suppress_arp_reply = true;

        let mut runner = {
            let mut onet = demux.outbound_net();
            AcmeNetRunner::new(net_cfg, &mut onet, clock.now_ms())
        };

        let mut saw_deferred_before_sntp = false;
        let mut renewed = false;
        let deadline = Instant::now() + Duration::from_secs(12);
        while Instant::now() < deadline {
            demux.set_active_sntp(runner.active_sntp_endpoint());
            gw.poll(clock.now_ms());
            demux.pump_rx(32);

            {
                let mut snet = demux.server_net();
                let _ = server.poll_step(
                    &mut snet,
                    &mut x25519,
                    &mut leaf_signer,
                    &mut sym,
                    &mut nv,
                    &mut clock,
                );
            }
            let step = {
                let mut onet = demux.outbound_net();
                runner.drive_server(
                    &mut server,
                    &mut onet,
                    &mut acct_signer,
                    &mut leaf_signer,
                    &mut sym,
                    &mut nv,
                    &mut clock,
                )
            };

            if !gw.sntp_enabled && gw.sntp_queries_seen >= 1 && runner.is_https_deferred_for_sntp()
            {
                assert_eq!(
                    gw.dns_queries_seen, 0,
                    "outbound ACME DNS/TLS MUST NOT start before SNTP completes!"
                );
                saw_deferred_before_sntp = true;
                // Now unmute SNTP so the retransmit/reply populates the clock!
                gw.sntp_enabled = true;
            }
            if let Some(err) = step.http_transport_err {
                panic!("unexpected transport error: {err:?}");
            }
            if let AcmeDriverEvent::CertRenewed { .. } = step.acme_event {
                renewed = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }

        assert!(saw_deferred_before_sntp, "must defer outbound HTTPS until SNTP finishes");
        assert!(renewed, "deferred HTTPS ACME must complete once SNTP syncs");
        assert!(runner.is_clock_trusted_via_tls());
    }

    // --- Subtest B: `require_sntp_before_tls = true` fails closed (`ClockUnsynced`) when UDP/123 is blocked! ---
    {
        let (dev_nic, host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 32);
        let mut gw = HostGateway::new(
            host_nic,
            Some(acme_port),
            None,
            Some(cb_alpn_port),
            false,
            vec![("acme.bao.local".into(), HOST_IP)],
            real_unix,
        );
        gw.sntp_enabled = false; // Simulate UDP/123 blocked!

        let mut demux = SharedNetDemux::new(
            dev_nic,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            OutboundUdpFilter::new(vec![HOST_IP], Some((HOST_IP, 123))),
            32,
        );
        let mut clock = RealClock::new(None);
        let mut leaf_signer = FastCrypto::new(0x2032, 0x22);
        let mut acct_signer = FastCrypto::new(0x3033, 0x33);
        let mut sym = FastCrypto::new(0x4034, 0x44);
        let mut nv = DualSlotNvStore::new(MemFlash::new(16 * 1024), NvLayout::default_16k())
            .expect("nv store");

        let mut srv_cfg = BaoServerConfig::default();
        srv_cfg.mac_addr = DEV_MAC;
        srv_cfg.local_ip = DEV_IP;
        srv_cfg.gateway_ip = Some(HOST_IP);
        srv_cfg.random_seed = 0xAC0E_0004_0001;
        let mut server = {
            let mut snet = demux.server_net();
            BaoWebServer::new(srv_cfg, &mut snet, &clock)
        };
        server.set_acme_config(AcmeConfig {
            directory_url: format!("https://acme.bao.local:{acme_port}/directory"),
            domains: vec!["bao.andres.systems".into()],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        });
        assert!(server.trigger_acme_renewal());

        let mut net_cfg = AcmeNetConfig::from_sym(&mut sym).expect("trng seed");
        assert!(
            net_cfg.require_sntp_before_tls,
            "AcmeNetConfig MUST default to fail-closed require_sntp_before_tls = true (XAUD-02-R3-01)"
        );
        assert_eq!(
            net_cfg.sntp_initial_wait_ms, 12_000,
            "SNTP_INITIAL_WAIT_MS MUST default to 12_000 ms (> 2 * 5 s per-peer timeout, XAUD-02-R3-01)"
        );
        net_cfg.mac_addr = DEV_MAC;
        net_cfg.ipv4_addr = DEV_IP;
        net_cfg.gateway_ipv4 = Some(HOST_IP);
        net_cfg.dns_servers = vec![HOST_IP];
        net_cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);
    net_cfg.sntp_fallback_targets = vec![SntpTarget::Ip(HOST_IP2, 123)];
        net_cfg.trust_anchors = anchors.clone();
        net_cfg.suppress_arp_reply = true;
        net_cfg.sntp_initial_wait_ms = 120;

        let mut runner = {
            let mut onet = demux.outbound_net();
            AcmeNetRunner::new(net_cfg, &mut onet, clock.now_ms())
        };

        // Direct `start_http_request` with unsynced clock MUST also fail closed immediately.
        let direct_req = acme_min::AcmeHttpRequest {
            method: HttpMethod::Get,
            url: format!("https://acme.bao.local:{acme_port}/directory"),
            content_type: None,
            accept: None,
            body: Vec::new(),
        };
        assert_eq!(
            runner.start_http_request(&direct_req, None, clock.now_ms()),
            Err(AcmeNetError::ClockUnsynced)
        );
        assert_eq!(
            runner.start_http_request(&direct_req, Some(0), clock.now_ms()),
            Err(AcmeNetError::ClockUnsynced)
        );

        let mut got_clock_unsynced = false;
        let deadline = Instant::now() + Duration::from_secs(3);
        while Instant::now() < deadline {
            gw.poll(clock.now_ms());
            demux.pump_rx(32);
            let step = {
                let mut onet = demux.outbound_net();
                runner.drive_server(
                    &mut server,
                    &mut onet,
                    &mut acct_signer,
                    &mut leaf_signer,
                    &mut sym,
                    &mut nv,
                    &mut clock,
                )
            };
            if step.http_transport_err == Some(AcmeNetError::ClockUnsynced) {
                got_clock_unsynced = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(
            got_clock_unsynced,
            "require_sntp_before_tls=true MUST fail closed with ClockUnsynced when UDP/123 is blocked"
        );
        assert_eq!(
            gw.dns_queries_seen, 0,
            "strict mode must NEVER open outbound ACME DNS/TLS while unsynced"
        );
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn xaud02_r2_04_rejects_zero_sntp_cookie_with_single_redraw() {
    struct ScriptedRng {
        draws: Vec<[u8; 8]>,
        idx: usize,
    }
    impl SymCrypto for ScriptedRng {
        fn sha256(&self, _data: &[u8]) -> [u8; 32] {
            [0u8; 32]
        }
        fn aes128_gcm_encrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _in_out: &mut [u8],
        ) -> Result<[u8; 16], CryptoError> {
            Err(CryptoError::HardwareFault)
        }
        fn aes128_gcm_decrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _in_out: &mut [u8],
            _tag: &[u8; 16],
        ) -> Result<(), CryptoError> {
            Err(CryptoError::HardwareFault)
        }
        fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
            let draw = self.draws.get(self.idx).copied().unwrap_or([0u8; 8]);
            self.idx += 1;
            for (dst, src) in out.iter_mut().zip(draw.iter().cycle()) {
                *dst = *src;
            }
            Ok(())
        }
    }

    let (mut dev_nic, _host_nic) = LoopbackNic::pair(DEV_MAC, HOST_MAC, 8);
    let mut cfg = AcmeNetConfig::new(0x0123_4567_89ab_cdef);
    cfg.sntp_target = SntpTarget::Ip(HOST_IP, 123);

    // Case 1: Both draws return all-zero `[0; 8]` -> MUST fail closed with `UnseededRng`!
    let mut runner1 = AcmeNetRunner::new(cfg.clone(), &mut dev_nic, 100);
    let mut all_zero_rng = ScriptedRng {
        draws: vec![[0u8; 8], [0u8; 8]],
        idx: 0,
    };
    assert_eq!(
        runner1.start_sntp_standalone(100, &mut all_zero_rng),
        Err(AcmeNetError::UnseededRng)
    );
    assert_eq!(all_zero_rng.idx, 2, "must redraw exactly once before failing closed");
    assert!(!runner1.is_sntp_busy());

    // Case 2: 1st draw is `[0; 8]`, 2nd draw is non-zero -> redraws once and succeeds!
    let mut runner2 = AcmeNetRunner::new(cfg.clone(), &mut dev_nic, 100);
    let mut redraw_ok_rng = ScriptedRng {
        draws: vec![[0u8; 8], [0xaa, 0xbb, 0xcc, 0xdd, 0x11, 0x22, 0x33, 0x44]],
        idx: 0,
    };
    assert_eq!(runner2.start_sntp_standalone(100, &mut redraw_ok_rng), Ok(()));
    assert_eq!(redraw_ok_rng.idx, 2, "must redraw once on initial all-zero cookie");
    assert!(runner2.is_sntp_busy());

    // Case 3: `start_sntp_prebuilt` with all-zero transmit cookie `[0; 8]` also fails closed!
    let mut runner3 = AcmeNetRunner::new(cfg, &mut dev_nic, 100);
    let zero_pkt = build_request([0u8; 8]);
    assert_eq!(
        runner3.start_sntp_prebuilt(zero_pkt, 100),
        Err(AcmeNetError::UnseededRng)
    );
    assert!(!runner3.is_sntp_busy());
}
