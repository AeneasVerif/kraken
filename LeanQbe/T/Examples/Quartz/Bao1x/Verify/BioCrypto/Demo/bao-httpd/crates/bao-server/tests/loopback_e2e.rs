//! End-to-end integration tests for `BaoWebServer` over `bao-sim-host`'s `LoopbackNic`
//! using real OpenSSL 3.6.5 TLS 1.3 (`libssl` memory BIO), real 4-core async `BioCryptoSim`,
//! `DualSlotNvStore<MemFlash>`, and `smoltcp` client stack.

use std::ffi::{c_char, c_int, c_long, c_uchar, c_uint, c_void};
use std::process::Command;
use std::ptr::{null, null_mut};
use std::sync::OnceLock;

use acme_min::{
    AcmeConfig, AcmeHttpResponse, ChallengeKind, DualSlotNvStore, MemFlash, NTP_UNIX_EPOCH_DELTA,
    NvLayout, SntpError, build_alpn01_cert_sync, parse_x509_validity,
};
use bao_server::{
    AcmeDriverEvent, BaoServerConfig, BaoWebServer, ClientHelloAction, HttpsSlotState,
    MAX_HTTP_RX_BYTES,
};
use bao_sim_host::ManualClock;
use bao_sim_host::bio_sim_model::{BioCryptoSim, BioSimConfig};
use bao_sim_host::virtual_nic::{LoopbackNic, SmoltcpNetAdapter};
use bao_traits::{
    AcmeChallengeStore, AppHandler, AsyncP256Sign, AsyncX25519, Clock, HttpMethod, HttpRequestView,
    ResponseBody, ServerMetrics,
};
use smoltcp::iface::{Config as IfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::socket::tcp;
use smoltcp::time::Instant;
use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address};

// ---------------------------------------------------------------------------
// Minimal OpenSSL 3.x libssl/libcrypto FFI (memory BIO TLS 1.3 client)
// ---------------------------------------------------------------------------

const TLS1_3_VERSION: c_long = 0x0304;
const SSL_CTRL_SET_MIN_PROTO_VERSION: c_int = 123;
const SSL_CTRL_SET_MAX_PROTO_VERSION: c_int = 124;
const SSL_VERIFY_NONE: c_int = 0;
const SSL_VERIFY_PEER: c_int = 1;
const SSL_ERROR_WANT_READ: c_int = 2;
const SSL_ERROR_WANT_WRITE: c_int = 3;

#[link(name = "ssl")]
#[link(name = "crypto")]
unsafe extern "C" {
    fn TLS_client_method() -> *const c_void;
    fn SSL_CTX_new(meth: *const c_void) -> *mut c_void;
    fn SSL_CTX_free(ctx: *mut c_void);
    fn SSL_CTX_ctrl(ctx: *mut c_void, cmd: c_int, larg: c_long, parg: *mut c_void) -> c_long;
    fn SSL_CTX_set_verify(ctx: *mut c_void, mode: c_int, cb: *const c_void);
    fn SSL_CTX_get_cert_store(ctx: *const c_void) -> *mut c_void;
    fn X509_STORE_add_cert(store: *mut c_void, x: *mut c_void) -> c_int;
    fn d2i_X509(px: *mut *mut c_void, inp: *mut *const c_uchar, len: c_long) -> *mut c_void;
    fn i2d_X509(x: *mut c_void, out: *mut *mut c_uchar) -> c_int;
    fn X509_free(x: *mut c_void);
    fn CRYPTO_free(ptr: *mut c_void, file: *const c_char, line: c_int);

    fn SSL_new(ctx: *mut c_void) -> *mut c_void;
    fn SSL_free(ssl: *mut c_void);
    fn SSL_set_bio(ssl: *mut c_void, rbio: *mut c_void, wbio: *mut c_void);
    fn SSL_set_connect_state(ssl: *mut c_void);
    fn SSL_set_alpn_protos(ssl: *mut c_void, protos: *const c_uchar, protos_len: c_uint) -> c_int;
    fn SSL_get0_alpn_selected(
        ssl: *const c_void,
        data: *mut *const c_uchar,
        len: *mut c_uint,
    );
    fn SSL_get1_peer_certificate(ssl: *const c_void) -> *mut c_void;
    fn SSL_do_handshake(ssl: *mut c_void) -> c_int;
    fn SSL_read(ssl: *mut c_void, buf: *mut c_void, num: c_int) -> c_int;
    fn SSL_write(ssl: *mut c_void, buf: *const c_void, num: c_int) -> c_int;
    fn SSL_shutdown(ssl: *mut c_void) -> c_int;
    fn SSL_get_error(ssl: *const c_void, ret: c_int) -> c_int;
    fn SSL_get1_session(ssl: *mut c_void) -> *mut c_void;
    fn SSL_set_session(ssl: *mut c_void, session: *mut c_void) -> c_int;
    fn SSL_SESSION_free(ses: *mut c_void);
    fn SSL_session_reused(ssl: *const c_void) -> c_long;

    fn BIO_s_mem() -> *const c_void;
    fn BIO_new(bio_type: *const c_void) -> *mut c_void;
    fn BIO_read(b: *mut c_void, data: *mut c_void, dlen: c_int) -> c_int;
    fn BIO_write(b: *mut c_void, data: *const c_void, dlen: c_int) -> c_int;
    fn BIO_ctrl_pending(b: *mut c_void) -> usize;
}

// ---------------------------------------------------------------------------
// Test P-256 keypair + self-signed X.509 DER certificate (generated once via openssl)
// ---------------------------------------------------------------------------

struct TestCertKey {
    priv_key_32: [u8; 32],
    cert_der: Vec<u8>,
    cert_pem: String,
    not_before: u64,
    not_after: u64,
}

fn generate_p256_cert_key(cn: &str) -> TestCertKey {
    let dir = std::env::temp_dir().join(format!(
        "bao_server_test_{}_{}",
        std::process::id(),
        cn.replace('.', "_")
    ));
    let _ = std::fs::create_dir_all(&dir);
    let key_pem = dir.join("key.pem");
    let cert_pem_path = dir.join("cert.pem");
    let cert_der_path = dir.join("cert.der");

    let status = Command::new("openssl")
        .args([
            "req",
            "-x509",
            "-newkey",
            "ec",
            "-pkeyopt",
            "ec_paramgen_curve:prime256v1",
            "-nodes",
            "-keyout",
            key_pem.to_str().unwrap(),
            "-out",
            cert_pem_path.to_str().unwrap(),
            "-days",
            "90",
            "-subj",
            &format!("/CN={cn}"),
        ])
        .status()
        .expect("openssl req failed");
    assert!(status.success(), "openssl req exited non-zero");

    let status2 = Command::new("openssl")
        .args([
            "x509",
            "-in",
            cert_pem_path.to_str().unwrap(),
            "-outform",
            "DER",
            "-out",
            cert_der_path.to_str().unwrap(),
        ])
        .status()
        .expect("openssl x509 der failed");
    assert!(status2.success());

    // Extract raw 32-byte P-256 private scalar from `openssl ec -text -noout`.
    let out = Command::new("openssl")
        .args(["ec", "-in", key_pem.to_str().unwrap(), "-text", "-noout"])
        .output()
        .expect("openssl ec text failed");
    assert!(out.status.success());
    let txt = String::from_utf8(out.stdout).unwrap();
    let mut priv_bytes = Vec::new();
    let mut in_priv = false;
    for line in txt.lines() {
        if line.starts_with("priv:") {
            in_priv = true;
            continue;
        }
        if in_priv {
            if !line.starts_with(' ') && !line.starts_with('\t') {
                break;
            }
            for tok in line.trim().split(':') {
                if !tok.is_empty() {
                    priv_bytes.push(u8::from_str_radix(tok, 16).unwrap());
                }
            }
        }
    }
    // OpenSSL may prepend a leading 0x00 byte if MSB is set.
    while priv_bytes.len() > 32 && priv_bytes[0] == 0 {
        priv_bytes.remove(0);
    }
    while priv_bytes.len() < 32 {
        priv_bytes.insert(0, 0);
    }
    let mut priv_key_32 = [0u8; 32];
    priv_key_32.copy_from_slice(&priv_bytes[..32]);

    let cert_der = std::fs::read(&cert_der_path).unwrap();
    let cert_pem = std::fs::read_to_string(&cert_pem_path).unwrap();
    let (not_before, not_after) = parse_x509_validity(&cert_der).unwrap();

    let _ = std::fs::remove_dir_all(&dir);
    TestCertKey {
        priv_key_32,
        cert_der,
        cert_pem,
        not_before,
        not_after,
    }
}

fn default_test_cert() -> &'static TestCertKey {
    static CELL: OnceLock<TestCertKey> = OnceLock::new();
    CELL.get_or_init(|| generate_p256_cert_key("baochip.local"))
}

// ---------------------------------------------------------------------------
// Test Rig: Server + Client smoltcp stack wired via LoopbackNic
// ---------------------------------------------------------------------------

const SRV_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
const CLI_MAC: [u8; 6] = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x02];
const SRV_IP: [u8; 4] = [10, 0, 0, 2];
const CLI_IP: [u8; 4] = [10, 0, 0, 1];

struct LoopbackHarness {
    server: BaoWebServer,
    srv_nic: LoopbackNic,
    bio: BioCryptoSim,
    nv: DualSlotNvStore<MemFlash>,
    clock: ManualClock,
    // Client side smoltcp stack
    cli_dev: SmoltcpNetAdapter<LoopbackNic>,
    cli_iface: Interface,
    cli_sockets: SocketSet<'static>,
    next_ephemeral_port: u16,
}

impl LoopbackHarness {
    fn new(mut cfg: BaoServerConfig, bio_cfg: BioSimConfig, cert: &TestCertKey) -> Self {
        if cfg.random_seed == 0 {
            cfg.random_seed = 0xBA01_FA57_C0DE_1234;
        }
        let (mut srv_nic, cli_nic) = LoopbackNic::pair(SRV_MAC, CLI_MAC, 128);
        let mut clock = ManualClock::new(1_000);
        // Set wall clock inside cert's validity window.
        clock.set_unix_time_secs(cert.not_before.saturating_add(3600));

        let mut bio = BioCryptoSim::new_deterministic(bio_cfg, &cert.priv_key_32, 0xdead_beef)
            .expect("valid test P-256 key");
        bio.set_time_us(clock.now_ms() * 1000);

        let layout = NvLayout::default_16k();
        let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
        server
            .install_cert_chain(
                vec![cert.cert_der.clone()],
                cert.not_before,
                cert.not_after,
                Some(&mut nv),
            )
            .unwrap();
        server.rotate_ticket_key(&mut bio).unwrap();

        let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
        let cli_iface_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(CLI_MAC)));
        let mut cli_iface = Interface::new(
            cli_iface_cfg,
            &mut cli_dev,
            Instant::from_millis(clock.now_ms() as i64),
        );
        cli_iface.update_ip_addrs(|addrs| {
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(Ipv4Address::new(CLI_IP[0], CLI_IP[1], CLI_IP[2], CLI_IP[3])),
                24,
            ));
        });

        Self {
            server,
            srv_nic,
            bio,
            nv,
            clock,
            cli_dev,
            cli_iface,
            cli_sockets: SocketSet::new(vec![]),
            next_ephemeral_port: 41_000,
        }
    }

    fn step_ms(&mut self, delta_ms: u64) {
        self.clock.advance_ms(delta_ms);
        self.bio.set_time_us(self.clock.now_ms() * 1000);
        let ts = Instant::from_millis(self.clock.now_ms() as i64);
        let _ = self.cli_iface.poll(ts, &mut self.cli_dev, &mut self.cli_sockets);
        self.server.poll_step_unified(
            &mut self.srv_nic,
            &mut self.bio,
            &mut self.nv,
            &mut self.clock,
        );
        let _ = self.cli_iface.poll(ts, &mut self.cli_dev, &mut self.cli_sockets);
    }

    fn open_client_tcp(&mut self, dst_port: u16) -> SocketHandle {
        let rx = tcp::SocketBuffer::new(vec![0u8; 32 * 1024]);
        let tx = tcp::SocketBuffer::new(vec![0u8; 16 * 1024]);
        let mut sock = tcp::Socket::new(rx, tx);
        sock.set_nagle_enabled(false);
        let local_port = self.next_ephemeral_port;
        self.next_ephemeral_port += 1;
        sock.connect(
            self.cli_iface.context(),
            (
                IpAddress::Ipv4(Ipv4Address::new(SRV_IP[0], SRV_IP[1], SRV_IP[2], SRV_IP[3])),
                dst_port,
            ),
            local_port,
        )
        .unwrap();
        self.cli_sockets.add(sock)
    }

    fn close_client_tcp(&mut self, handle: SocketHandle) {
        self.cli_sockets.get_mut::<tcp::Socket<'static>>(handle).close();
        for _ in 0..10 {
            self.step_ms(2);
        }
        self.cli_sockets.remove(handle);
    }
}

// ---------------------------------------------------------------------------
// OpenSSL 3.6.5 TLS 1.3 Client over smoltcp SocketHandle
// ---------------------------------------------------------------------------

struct OpenSslClient {
    ctx: *mut c_void,
    ssl: *mut c_void,
    rbio: *mut c_void,
    wbio: *mut c_void,
    sock: SocketHandle,
}

impl OpenSslClient {
    fn new(
        harness: &mut LoopbackHarness,
        trust_cert_der: Option<&[u8]>,
        alpn_wire: Option<&[u8]>,
        resume_session: *mut c_void,
    ) -> Self {
        let sock = harness.open_client_tcp(443);
        unsafe {
            let ctx = SSL_CTX_new(TLS_client_method());
            assert!(!ctx.is_null());
            assert_eq!(
                SSL_CTX_ctrl(ctx, SSL_CTRL_SET_MIN_PROTO_VERSION, TLS1_3_VERSION, null_mut()),
                1
            );
            assert_eq!(
                SSL_CTX_ctrl(ctx, SSL_CTRL_SET_MAX_PROTO_VERSION, TLS1_3_VERSION, null_mut()),
                1
            );

            if let Some(der) = trust_cert_der {
                let mut ptr = der.as_ptr();
                let x509 = d2i_X509(null_mut(), &mut ptr, der.len() as c_long);
                assert!(!x509.is_null(), "d2i_X509 failed");
                let store = SSL_CTX_get_cert_store(ctx);
                assert_eq!(X509_STORE_add_cert(store, x509), 1);
                X509_free(x509);
                SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, null());
            } else {
                SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, null());
            }

            let ssl = SSL_new(ctx);
            assert!(!ssl.is_null());
            let rbio = BIO_new(BIO_s_mem());
            let wbio = BIO_new(BIO_s_mem());
            SSL_set_bio(ssl, rbio, wbio);
            SSL_set_connect_state(ssl);

            if let Some(alpn) = alpn_wire {
                assert_eq!(SSL_set_alpn_protos(ssl, alpn.as_ptr(), alpn.len() as c_uint), 0);
            }
            if !resume_session.is_null() {
                assert_eq!(SSL_set_session(ssl, resume_session), 1);
            }

            Self {
                ctx,
                ssl,
                rbio,
                wbio,
                sock,
            }
        }
    }

    /// Pump bytes between OpenSSL memory BIOs and the client `smoltcp` TCP socket.
    fn pump_bio(&self, harness: &mut LoopbackHarness) {
        let mut buf = [0u8; 4096];
        // wbio -> smoltcp TX
        loop {
            let pending = unsafe { BIO_ctrl_pending(self.wbio) };
            if pending == 0 {
                break;
            }
            let sock = harness.cli_sockets.get_mut::<tcp::Socket<'static>>(self.sock);
            if !sock.can_send() {
                break;
            }
            let free = sock.send_capacity() - sock.send_queue();
            if free == 0 {
                break;
            }
            let want = pending.min(buf.len()).min(free);
            let n = unsafe { BIO_read(self.wbio, buf.as_mut_ptr() as *mut c_void, want as c_int) };
            if n <= 0 {
                break;
            }
            let sent = sock.send_slice(&buf[..n as usize]).unwrap();
            assert_eq!(sent, n as usize);
        }

        // smoltcp RX -> rbio
        loop {
            let sock = harness.cli_sockets.get_mut::<tcp::Socket<'static>>(self.sock);
            if !sock.can_recv() || sock.recv_queue() == 0 {
                break;
            }
            let n = sock.recv_slice(&mut buf).unwrap_or(0);
            if n == 0 {
                break;
            }
            let wrote = unsafe { BIO_write(self.rbio, buf.as_ptr() as *const c_void, n as c_int) };
            assert_eq!(wrote, n as c_int);
        }
    }

    fn handshake(&self, harness: &mut LoopbackHarness) {
        for _ in 0..500 {
            harness.step_ms(2);
            self.pump_bio(harness);
            let rc = unsafe { SSL_do_handshake(self.ssl) };
            self.pump_bio(harness);
            if rc == 1 {
                // Pump a couple ticks so server processes ClientFinished & emits NST.
                for _ in 0..8 {
                    harness.step_ms(2);
                    self.pump_bio(harness);
                }
                return;
            }
            let err = unsafe { SSL_get_error(self.ssl, rc) };
            assert!(
                err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE,
                "OpenSSL TLS 1.3 handshake failed with SSL error {err} (rc={rc})"
            );
        }
        panic!("OpenSSL TLS 1.3 handshake timed out");
    }

    fn selected_alpn(&self) -> String {
        unsafe {
            let mut ptr: *const c_uchar = null();
            let mut len: c_uint = 0;
            SSL_get0_alpn_selected(self.ssl, &mut ptr, &mut len);
            if ptr.is_null() || len == 0 {
                return String::new();
            }
            let slice = std::slice::from_raw_parts(ptr, len as usize);
            String::from_utf8_lossy(slice).into_owned()
        }
    }

    fn peer_cert_der(&self) -> Vec<u8> {
        unsafe {
            let x509 = SSL_get1_peer_certificate(self.ssl);
            assert!(!x509.is_null(), "missing peer cert");
            let mut out: *mut c_uchar = null_mut();
            let len = i2d_X509(x509, &mut out);
            assert!(len > 0 && !out.is_null());
            let der = std::slice::from_raw_parts(out, len as usize).to_vec();
            CRYPTO_free(out as *mut c_void, null(), 0);
            X509_free(x509);
            der
        }
    }

    fn is_resumed(&self) -> bool {
        unsafe { SSL_session_reused(self.ssl) != 0 }
    }

    fn get_session(&self) -> *mut c_void {
        unsafe { SSL_get1_session(self.ssl) }
    }

    fn write_all(&self, harness: &mut LoopbackHarness, data: &[u8]) {
        let mut off = 0;
        for _ in 0..500 {
            if off >= data.len() {
                break;
            }
            let rc = unsafe {
                SSL_write(
                    self.ssl,
                    data[off..].as_ptr() as *const c_void,
                    (data.len() - off) as c_int,
                )
            };
            self.pump_bio(harness);
            if rc > 0 {
                off += rc as usize;
            } else {
                let err = unsafe { SSL_get_error(self.ssl, rc) };
                assert!(err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE);
            }
            harness.step_ms(2);
            self.pump_bio(harness);
        }
        assert_eq!(off, data.len(), "SSL_write incomplete");
    }

    /// Read one complete HTTP/1.1 response (headers + Content-Length body, or header-only for HEAD/304).
    fn read_http_response(&self, harness: &mut LoopbackHarness, is_head: bool) -> Vec<u8> {
        let mut out = Vec::new();
        let mut tmp = [0u8; 4096];
        for _ in 0..1000 {
            harness.step_ms(2);
            self.pump_bio(harness);
            loop {
                let rc = unsafe { SSL_read(self.ssl, tmp.as_mut_ptr() as *mut c_void, tmp.len() as c_int) };
                self.pump_bio(harness);
                if rc > 0 {
                    out.extend_from_slice(&tmp[..rc as usize]);
                } else {
                    break;
                }
            }
            if let Some(hdr_end) = find_header_end(&out) {
                let hdr_str = std::str::from_utf8(&out[..hdr_end]).unwrap();
                let is_304 = hdr_str.starts_with("HTTP/1.1 304 ");
                if is_head || is_304 {
                    return out;
                }
                let content_len = parse_content_length_hdr(hdr_str).unwrap_or(0);
                if out.len() >= hdr_end + content_len {
                    return out;
                }
            }
        }
        panic!(
            "timed out reading HTTP response (got {} bytes): {:?}",
            out.len(),
            String::from_utf8_lossy(&out)
        );
    }

    fn shutdown(self, harness: &mut LoopbackHarness) {
        unsafe {
            let _ = SSL_shutdown(self.ssl);
        }
        self.pump_bio(harness);
        harness.close_client_tcp(self.sock);
    }
}

impl Drop for OpenSslClient {
    fn drop(&mut self) {
        unsafe {
            SSL_free(self.ssl);
            SSL_CTX_free(self.ctx);
        }
    }
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4)
        .position(|w| w == b"\r\n\r\n")
        .map(|i| i + 4)
}

fn parse_content_length_hdr(headers: &str) -> Option<usize> {
    for line in headers.split("\r\n") {
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                return v.trim().parse().ok();
            }
        }
    }
    None
}

fn extract_header_value<'a>(headers: &'a str, name: &str) -> Option<&'a str> {
    for line in headers.split("\r\n") {
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case(name) {
                return Some(v.trim());
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Test 1: Full TLS 1.3 HTTPS E2E (GET /, 304, HEAD, /badge.svg, POST /ping,
//         RRAM flush, /stats live metrics, Keep-Alive, & TLS 1.3 Resumption)
// ---------------------------------------------------------------------------

#[test]
fn e2e_https_full_suite_and_resumption_over_loopback_nic() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 16;
    cfg.max_handshakes = 4;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);

    // 1. Open real OpenSSL 3.6.5 TLS 1.3 client with strict X.509 verification + ALPN http/1.1.
    let alpn_http11 = b"\x08http/1.1";
    let client = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(alpn_http11), null_mut());
    client.handshake(&mut harness);
    assert_eq!(client.selected_alpn(), "http/1.1");
    assert!(!client.is_resumed());
    assert_eq!(harness.server.handshakes_in_use(), 0, "HandshakeSlot must be freed immediately!");

    // 2. GET / with Brotli encoding -> verify zero-copy streaming of XIP asset!
    client.write_all(
        &mut harness,
        b"GET / HTTP/1.1\r\nHost: baochip.local\r\nAccept-Encoding: br, gzip\r\n\r\n",
    );
    let resp_root = client.read_http_response(&mut harness, false);
    let hdr_end = find_header_end(&resp_root).unwrap();
    let hdr_root = std::str::from_utf8(&resp_root[..hdr_end]).unwrap();
    assert!(hdr_root.starts_with("HTTP/1.1 200 OK\r\n"), "hdr={hdr_root}");
    assert_eq!(extract_header_value(hdr_root, "content-encoding"), Some("br"));
    let etag = extract_header_value(hdr_root, "etag").expect("ETag missing");
    let expected_asset = http_core::lookup_static_asset("/").unwrap();
    assert_eq!(
        resp_root,
        expected_asset.response_get(http_core::Encoding::Brotli),
        "streamed response must match pre-baked XIP bytes identically"
    );

    // 3. Conditional GET / with If-None-Match -> 304 Not Modified on SAME keep-alive conn!
    let req_304 = format!(
        "GET / HTTP/1.1\r\nHost: baochip.local\r\nAccept-Encoding: br\r\nIf-None-Match: {etag}\r\n\r\n"
    );
    client.write_all(&mut harness, req_304.as_bytes());
    let resp_304 = client.read_http_response(&mut harness, false);
    let hdr_304 = std::str::from_utf8(&resp_304).unwrap();
    assert!(hdr_304.starts_with("HTTP/1.1 304 Not Modified\r\n"), "304={hdr_304}");

    // 4. HEAD / -> 200 OK with Content-Length > 0 and 0 body bytes on SAME keep-alive conn!
    client.write_all(
        &mut harness,
        b"HEAD / HTTP/1.1\r\nHost: baochip.local\r\nAccept-Encoding: gzip\r\n\r\n",
    );
    let resp_head = client.read_http_response(&mut harness, true);
    let head_end = find_header_end(&resp_head).unwrap();
    assert_eq!(resp_head.len(), head_end, "HEAD must not send body");
    let hdr_head = std::str::from_utf8(&resp_head).unwrap();
    assert!(hdr_head.starts_with("HTTP/1.1 200 OK\r\n"));
    assert!(parse_content_length_hdr(hdr_head).unwrap() > 0);

    // 5. GET /badge.svg -> live SVG telemetry badge!
    client.write_all(
        &mut harness,
        b"GET /badge.svg HTTP/1.1\r\nHost: baochip.local\r\n\r\n",
    );
    let resp_badge = client.read_http_response(&mut harness, false);
    let b_end = find_header_end(&resp_badge).unwrap();
    let b_hdr = std::str::from_utf8(&resp_badge[..b_end]).unwrap();
    let b_body = std::str::from_utf8(&resp_badge[b_end..]).unwrap();
    assert!(b_hdr.starts_with("HTTP/1.1 200 OK\r\n"));
    assert_eq!(extract_header_value(b_hdr, "content-type"), Some("image/svg+xml"));
    assert!(b_body.starts_with("<svg ") && b_body.contains("Baochip-1x"));

    // 6. GET /stats -> live telemetry JSON including read-only boot_diag!
    harness.server.app_mut().set_boot_diag("silicon-ok");
    client.write_all(
        &mut harness,
        b"GET /stats HTTP/1.1\r\nHost: baochip.local\r\n\r\n",
    );
    let resp_stats = client.read_http_response(&mut harness, false);
    let s_end = find_header_end(&resp_stats).unwrap();
    let stats_json: serde_json::Value = serde_json::from_slice(&resp_stats[s_end..]).unwrap();
    assert_eq!(stats_json["handshakes_full"], 1);
    assert_eq!(stats_json["handshakes_resumed"], 0);
    assert_eq!(stats_json["boot_diag"], "silicon-ok");
    assert_eq!(stats_json["cert_expires_unix"], cert.not_after);
    assert!(stats_json["requests_total"].as_u64().unwrap() >= 4);
    assert!(stats_json["bytes_tx_total"].as_u64().unwrap() > 1000);

    // 7. POST /ping -> strictly read-only http-core rejects POST with 405 Method Not Allowed (Connection: close)!
    client.write_all(
        &mut harness,
        b"POST /ping HTTP/1.1\r\nHost: baochip.local\r\nContent-Length: 8\r\n\r\nhello-hn",
    );
    let resp_post = client.read_http_response(&mut harness, false);
    let p_end = find_header_end(&resp_post).unwrap();
    let p_hdr = std::str::from_utf8(&resp_post[..p_end]).unwrap();
    assert!(p_hdr.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"), "got: {p_hdr}");

    // Save stateless TLS 1.3 NewSessionTicket for resumption test!
    let saved_session = client.get_session();
    assert!(!saved_session.is_null(), "server must issue stateless NewSessionTicket");
    client.shutdown(&mut harness);

    // 7. Second TLS 1.3 connection using saved session ticket -> proves stateless resumption!
    let client2 = OpenSslClient::new(
        &mut harness,
        Some(&cert.cert_der),
        Some(alpn_http11),
        saved_session,
    );
    client2.handshake(&mut harness);
    assert!(client2.is_resumed(), "TLS 1.3 stateless session ticket resumption must succeed");

    client2.write_all(
        &mut harness,
        b"GET /stats HTTP/1.1\r\nHost: baochip.local\r\nConnection: close\r\n\r\n",
    );
    let resp_stats2 = client2.read_http_response(&mut harness, false);
    let s2_end = find_header_end(&resp_stats2).unwrap();
    let stats2: serde_json::Value = serde_json::from_slice(&resp_stats2[s2_end..]).unwrap();
    assert_eq!(stats2["handshakes_full"], 1);
    assert_eq!(stats2["handshakes_resumed"], 1);
    assert_eq!(stats2["boot_diag"], "silicon-ok");

    unsafe {
        SSL_SESSION_free(saved_session);
    }
    client2.shutdown(&mut harness);
}

// ---------------------------------------------------------------------------
// Test 2: ACME TLS-ALPN-01 (`acme-tls/1`) Cert Switching over LoopbackNic
// ---------------------------------------------------------------------------

#[test]
fn e2e_acme_tls_alpn01_cert_switching() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 8;
    cfg.max_handshakes = 4;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);

    // Build a real RFC 8737 self-signed TLS-ALPN-01 cert signed with the server's P-256 key.
    let key_auth_hash = [0x5Au8; 32];
    let pub_sec1 = harness.bio.public_key_sec1();
    let alpn_cert_der = build_alpn01_cert_sync(
        &pub_sec1,
        "baochip.local",
        &key_auth_hash,
        harness.clock.unix_time_secs().unwrap(),
        |data| {
            use sha2::{Digest, Sha256};
            let d = Sha256::digest(data);
            let mut out = [0u8; 32];
            out.copy_from_slice(&d);
            out
        },
        |digest| -> Result<[u8; 64], ()> {
            let id = harness.bio.submit_p256_sign(digest).unwrap();
            harness.bio.advance_us(10_000);
            match harness.bio.poll_p256_sign(id) {
                bao_traits::CryptoPoll::Ready(Ok(sig)) => Ok(sig),
                _ => Err(()),
            }
        },
    )
    .unwrap();
    harness
        .server
        .challenges_mut()
        .set_alpn01_cert_der(&alpn_cert_der);

    // Client offering ALPN `acme-tls/1` MUST receive the ACME validation cert!
    let alpn_acme = b"\x0aacme-tls/1";
    let acme_cli = OpenSslClient::new(&mut harness, None, Some(alpn_acme), null_mut());
    acme_cli.handshake(&mut harness);
    assert_eq!(acme_cli.selected_alpn(), "acme-tls/1");
    assert_eq!(
        acme_cli.peer_cert_der(),
        alpn_cert_der,
        "acme-tls/1 must switch to ACME validation certificate"
    );
    acme_cli.shutdown(&mut harness);

    // Regular browser client offering ALPN `http/1.1` MUST still receive the normal server cert!
    let alpn_http = b"\x08http/1.1";
    let web_cli = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(alpn_http), null_mut());
    web_cli.handshake(&mut harness);
    assert_eq!(web_cli.selected_alpn(), "http/1.1");
    assert_eq!(web_cli.peer_cert_der(), cert.cert_der);
    web_cli.shutdown(&mut harness);
}

// ---------------------------------------------------------------------------
// Test 4: HN Overload Hygiene — Slowloris BIO Job Cancellation & Early Shedding
// ---------------------------------------------------------------------------

#[test]
fn e2e_hn_overload_bio_cancellation_and_early_shedding() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 16;
    cfg.max_handshakes = 2; // Small handshake pool to test early shedding
    cfg.hygiene.handshake_timeout_ms = 3_000;

    // Make BIO X25519 take 10 seconds so the handshake stays PendingX25519 when 3s timeout fires!
    let mut bio_cfg = BioSimConfig::default();
    bio_cfg.x25519_latency_us = 10_000_000;

    let mut harness = LoopbackHarness::new(cfg, bio_cfg, cert);

    // Part A: Start 1 TLS handshake; verify BIO job is queued (`queue_depth == 1`),
    // then let slowloris 3s deadline expire -> BIO job MUST be cancelled!
    let slow_cli = OpenSslClient::new(&mut harness, None, Some(b"\x08http/1.1"), null_mut());
    for _ in 0..30 {
        harness.step_ms(2);
        slow_cli.pump_bio(&mut harness);
        let _ = unsafe { SSL_do_handshake(slow_cli.ssl) };
        slow_cli.pump_bio(&mut harness);
        if harness.bio.queue_depth() == 1 {
            break;
        }
    }
    assert_eq!(harness.bio.queue_depth(), 1, "expected in-flight async BIO X25519 job");
    assert_eq!(harness.server.handshakes_in_use(), 1);

    // Advance past 3s handshake timeout without completing handshake!
    harness.step_ms(3_100);
    assert_eq!(
        harness.bio.queue_depth(),
        0,
        "timed-out handshake MUST cancel its BIO X25519 job!"
    );
    assert_eq!(harness.server.handshakes_in_use(), 0);
    assert!(harness.bio.stats().x25519_cancelled >= 1);
    assert!(harness.server.total_bio_jobs_cancelled() >= 1);
    assert!(harness.server.metrics(&harness.clock, &harness.bio).handshakes_timed_out >= 1);
    slow_cli.shutdown(&mut harness);

    // Part B: Open 4 concurrent idle TCP connections when `max_handshakes == 2` -> once they
    // stall past the 250 ms pre-CH grace (`OPT-2B`), Pass 1c MUST shed >= 2!
    let mut handles = Vec::new();
    for _ in 0..4 {
        handles.push(harness.open_client_tcp(443));
    }
    for _ in 0..40 {
        harness.step_ms(10);
    }
    let m = harness.server.metrics(&harness.clock, &harness.bio);
    assert!(
        m.handshakes_shed >= 2,
        "expected >= 2 shed handshakes with max_handshakes=2, got {}",
        m.handshakes_shed
    );
    assert!(harness.server.handshakes_in_use() <= 2);
    for h in handles {
        harness.close_client_tcp(h);
    }
}

// ---------------------------------------------------------------------------
// Test 5: Sans-IO SNTP Sync + ACME Renewal Hot-Reload + DualSlotNvStore Reboot
// ---------------------------------------------------------------------------

#[test]
fn e2e_sntp_and_acme_renewal_hot_reload_and_nv_reboot() {
    // Generate one leaf P-256 keypair and sign both cert_v1 (90d) and cert_v2 (120d) with it
    // (required by `XAUD-02-01` SPKI verification on renewed ACME certificates).
    let (cert_v1, cert_v2) = {
        let dir = std::env::temp_dir().join(format!("bao_server_acme_renew_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let key_pem = dir.join("leaf.key.pem");
        assert!(Command::new("openssl")
            .args(["ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", key_pem.to_str().unwrap()])
            .status()
            .unwrap()
            .success());
        let txt = String::from_utf8(
            Command::new("openssl")
                .args(["ec", "-in", key_pem.to_str().unwrap(), "-text", "-noout"])
                .output()
                .unwrap()
                .stdout,
        )
        .unwrap();
        let mut priv_bytes = Vec::new();
        let mut in_priv = false;
        for line in txt.lines() {
            if line.starts_with("priv:") {
                in_priv = true;
                continue;
            }
            if in_priv {
                if !line.starts_with(' ') && !line.starts_with('\t') {
                    break;
                }
                for tok in line.trim().split(':') {
                    let t = tok.trim();
                    if !t.is_empty() {
                        priv_bytes.push(u8::from_str_radix(t, 16).unwrap());
                    }
                }
            }
        }
        let mut priv_key_32 = [0u8; 32];
        let src = if priv_bytes.len() > 32 { &priv_bytes[priv_bytes.len() - 32..] } else { &priv_bytes[..] };
        priv_key_32[32 - src.len()..].copy_from_slice(src);

        let sign_cert = |name: &str, days: &str, cn: &str| -> TestCertKey {
            let pem_p = dir.join(format!("{name}.pem"));
            let der_p = dir.join(format!("{name}.der"));
            assert!(Command::new("openssl")
                .args([
                    "req",
                    "-x509",
                    "-key",
                    key_pem.to_str().unwrap(),
                    "-out",
                    pem_p.to_str().unwrap(),
                    "-days",
                    days,
                    "-subj",
                    &format!("/CN={cn}"),
                    "-addext",
                    &format!("subjectAltName=DNS:{cn}"),
                ])
                .status()
                .unwrap()
                .success());
            assert!(Command::new("openssl")
                .args(["x509", "-in", pem_p.to_str().unwrap(), "-outform", "DER", "-out", der_p.to_str().unwrap()])
                .status()
                .unwrap()
                .success());
            let cert_der = std::fs::read(&der_p).unwrap();
            let cert_pem = std::fs::read_to_string(&pem_p).unwrap();
            let (not_before, not_after) = acme_min::der::parse_x509_validity(&cert_der).unwrap();
            TestCertKey { priv_key_32, cert_der, cert_pem, not_before, not_after }
        };
        let c1 = sign_cert("v1", "90", "baochip.local");
        let c2 = sign_cert("v2", "120", "renewed.baochip.local");
        let _ = std::fs::remove_dir_all(&dir);
        (c1, c2)
    };

    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 8;
    cfg.max_handshakes = 4;

    let mut harness = LoopbackHarness::new(cfg.clone(), BioSimConfig::default(), &cert_v1);

    // 1. Test SNTP request/response hook updating wall-clock within bounded forward-step limit (`XAUD-02-02`).
    let target_unix = cert_v1.not_after.saturating_sub(86_400); // 1 day before expiry -> triggers renewal!
    harness.clock.set_unix_time_secs(target_unix - 3_600);
    let sntp_req = harness
        .server
        .poll_sntp_request(&harness.clock, &mut harness.bio)
        .expect("initial SNTP packet should be due");
    let mut sntp_resp = [0u8; 48];
    sntp_resp[0] = (4 << 3) | 4; // VN=4, Mode=4 (Server)
    sntp_resp[1] = 2; // Stratum 2
    sntp_resp[24..32].copy_from_slice(&sntp_req[40..48]); // echo cookie
    let ntp_secs = (target_unix + NTP_UNIX_EPOCH_DELTA) as u32;
    sntp_resp[40..44].copy_from_slice(&ntp_secs.to_be_bytes());

    let ts = harness
        .server
        .on_sntp_response(&sntp_resp, &mut harness.clock)
        .unwrap();
    assert_eq!(ts.unix_secs, target_unix);
    assert_eq!(harness.clock.unix_time_secs(), Some(target_unix));

    // 2. Drive full sans-IO ACME v2 renewal via `poll_acme` + `on_acme_http_response`!
    harness.server.set_acme_config(AcmeConfig {
        directory_url: String::from("https://acme.mock/dir"),
        domains: vec![String::from("renewed.baochip.local")],
        contact_email: Some(String::from("mailto:ops@baochip.local")),
        challenge_kind: ChallengeKind::Http01,
        account_url: None,
    });

    let mut acct_bio = BioCryptoSim::new_default_deterministic();
    let mut renewed = false;
    let mut http01_seen = false;

    for _ in 0..80 {
        harness.clock.advance_ms(50);
        harness.bio.set_time_us(harness.clock.now_ms() * 1000);
        acct_bio.set_time_us(harness.clock.now_ms() * 1000);

        // Separate leaf signer vs sym using an identical deterministic bio for account signing
        // and `harness.bio` via a helper copy? `poll_acme` needs `&mut acct`, `&mut leaf`, `&sym`.
        let sym_ref = BioCryptoSim::new_default_deterministic();
        let ev = harness.server.poll_acme(
            &mut acct_bio,
            &mut harness.bio,
            &sym_ref,
            &harness.clock,
            &mut harness.nv,
        );

        match ev {
            AcmeDriverEvent::SendHttp(req) => {
                let (status, loc, body): (u16, Option<&str>, Vec<u8>) = match req.url.as_str() {
                    "https://acme.mock/dir" => (
                        200,
                        None,
                        br#"{"newNonce":"https://acme.mock/nonce","newAccount":"https://acme.mock/acct","newOrder":"https://acme.mock/order"}"#.to_vec(),
                    ),
                    "https://acme.mock/nonce" => {
                        assert_eq!(req.method, HttpMethod::Head);
                        (200, None, Vec::new())
                    }
                    "https://acme.mock/acct" => {
                        (201, Some("https://acme.mock/acct/42"), br#"{"status":"valid"}"#.to_vec())
                    }
                    "https://acme.mock/order" => (
                        201,
                        Some("https://acme.mock/order/99"),
                        br#"{"status":"pending","authorizations":["https://acme.mock/authz/1"],"finalize":"https://acme.mock/finalize/99"}"#.to_vec(),
                    ),
                    "https://acme.mock/authz/1" => (
                        200,
                        None,
                        br#"{"status":"pending","identifier":{"type":"dns","value":"renewed.baochip.local"},"challenges":[{"type":"http-01","url":"https://acme.mock/chall/1","token":"renew-tok-777","status":"pending"}]}"#.to_vec(),
                    ),
                    "https://acme.mock/chall/1" => {
                        // Verify HTTP-01 challenge was armed inside BaoWebServer's SingleChallengeStore!
                        if harness
                            .server
                            .challenges()
                            .get_http01(b"renew-tok-777")
                            .is_some()
                        {
                            http01_seen = true;
                        }
                        (200, None, br#"{"status":"valid"}"#.to_vec())
                    }
                    "https://acme.mock/finalize/99" => (
                        200,
                        None,
                        br#"{"status":"valid","certificate":"https://acme.mock/cert/99"}"#.to_vec(),
                    ),
                    "https://acme.mock/cert/99" => (200, None, cert_v2.cert_pem.as_bytes().to_vec()),
                    other => panic!("unexpected ACME URL: {other}"),
                };

                harness.server.on_acme_http_response(
                    AcmeHttpResponse {
                        status,
                        replay_nonce: Some("fresh-nonce-1"),
                        location: loc,
                        retry_after_secs: None,
                        date_header: None,
                        body: &body,
                    },
                    &acct_bio,
                    &mut harness.bio,
                    &sym_ref,
                    &mut harness.clock,
                );
            }
            AcmeDriverEvent::WaitUntilMs(target) => {
                harness.clock.set_ms(target);
            }
            AcmeDriverEvent::PendingCrypto => {}
            AcmeDriverEvent::CertRenewed {
                not_before_unix,
                not_after_unix,
                nv_persisted,
            } => {
                assert!(nv_persisted);
                assert_eq!(not_before_unix, cert_v2.not_before);
                assert_eq!(not_after_unix, cert_v2.not_after);
                renewed = true;
                break;
            }
            AcmeDriverEvent::Failed { err, .. } => panic!("ACME failed: {err:?}"),
            AcmeDriverEvent::Idle => panic!("ACME went idle unexpectedly"),
        }
    }

    assert!(http01_seen, "HTTP-01 token must be armed during ACME validation");
    assert!(renewed, "ACME renewal must complete");
    assert_eq!(harness.server.certs().chain()[0], cert_v2.cert_der);
    assert!(
        harness
            .server
            .challenges()
            .get_http01(b"renew-tok-777")
            .is_none(),
        "challenges must be cleared after renewal"
    );

    // 3. Simulate power-cycle reboot: create fresh BaoWebServer and verify `load_from_nv` restores
    //    the renewed cert bundle AND ACME account URL!
    let (mut srv_nic2, _cli_nic2) = LoopbackNic::pair(SRV_MAC, CLI_MAC, 16);
    if cfg.random_seed == 0 {
        cfg.random_seed = 0xBA01_FA57_C0DE_1235;
    }
    let mut rebooted = BaoWebServer::new(cfg, &mut srv_nic2, &harness.clock);
    let (_counters_ok, certs_ok, acct_ok) = rebooted.load_from_nv(&harness.nv);
    assert!(certs_ok, "renewed cert must survive reboot via DualSlotNvStore");
    assert!(acct_ok, "ACME account URL must survive reboot via DualSlotNvStore");
    assert_eq!(rebooted.certs().chain()[0], cert_v2.cert_der);
    assert_eq!(rebooted.certs().not_after_unix(), cert_v2.not_after);
}

// ---------------------------------------------------------------------------
// Test 6: Default 128-Connection RAM Footprint Verification (< 1.2 MiB Budget)
// ---------------------------------------------------------------------------

#[test]
fn default_128_conn_ram_footprint_fits_1_2_mib_budget() {
    let cfg = BaoServerConfig::default();
    let https_pool = bao_server::FastHttpsPool::new_for_test(cfg.https_pool_config(), 0);
    let https_bd = https_pool.memory_breakdown();

    let est_conn_bytes = core::mem::size_of::<tls_slim::EstablishedConn>();
    let hs_slot_bytes = core::mem::size_of::<tls_slim::HandshakeSlot>();
    let https_slot_bytes = core::mem::size_of::<HttpsSlotState>();
    let record_scratch_bytes = core::mem::size_of::<tls_slim::RecordScratch>();

    let total_est_bytes = https_bd.total_bytes
        + (cfg.max_https_conns * https_slot_bytes)
        + (cfg.max_handshakes * hs_slot_bytes)
        + record_scratch_bytes
        + bao_server::HTTP_SCRATCH_LEN
        + bao_server::IO_SCRATCH_LEN
        + bao_server::MAX_FRAME_LEN;

    println!(
        "RAM breakdown (host 64-bit, 128 HTTPS fast-tcp + 16 Handshakes): \
         https_pool={} B, https_slots={} B ({} B/slot, EstablishedConn={} B), \
         handshakes={} B ({} B/slot), scratches={} B => TOTAL={} B ({:.1} KiB / {:.1} KiB cap)",
        https_bd.total_bytes,
        cfg.max_https_conns * https_slot_bytes,
        https_slot_bytes,
        est_conn_bytes,
        cfg.max_handshakes * hs_slot_bytes,
        hs_slot_bytes,
        record_scratch_bytes
            + bao_server::HTTP_SCRATCH_LEN
            + bao_server::IO_SCRATCH_LEN
            + bao_server::MAX_FRAME_LEN,
        total_est_bytes,
        total_est_bytes as f64 / 1024.0,
        bao_sim_host::capped_alloc::DEFAULT_HEAP_LIMIT_BYTES as f64 / 1024.0,
    );

    assert_eq!(est_conn_bytes, 140);
    assert!(
        total_est_bytes < bao_sim_host::capped_alloc::DEFAULT_HEAP_LIMIT_BYTES,
        "128-conn BaoWebServer RAM ({total_est_bytes} B) exceeded 1.2 MiB budget ({} B)!",
        bao_sim_host::capped_alloc::DEFAULT_HEAP_LIMIT_BYTES
    );
}

// ---------------------------------------------------------------------------
// Test 7: Multi-Chunk Zero-Copy XIP Streaming Over Tiny 1 KiB TCP TX Ring
// ---------------------------------------------------------------------------

#[test]
fn e2e_multichunk_zerocopy_streaming_over_1k_tx_ring() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 4;
    cfg.max_handshakes = 2;
    // Deliberately shrink TCP TX ring to 1024 B so Identity `GET /` MUST stream across
    // many TLS 1.3 records + multiple poll_step ticks straight from `&'static [u8]`!
    cfg.https_tx_buf = 1024;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);
    let client = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut());
    client.handshake(&mut harness);

    // Request uncompressed Identity `/` (no Accept-Encoding header).
    client.write_all(
        &mut harness,
        b"GET / HTTP/1.1\r\nHost: baochip.local\r\n\r\n",
    );
    let resp = client.read_http_response(&mut harness, false);
    let expected = http_core::lookup_static_asset("/")
        .unwrap()
        .response_get(http_core::Encoding::Identity);
    assert!(expected.len() > 2048, "expected multi-record static response (len={})", expected.len());
    assert_eq!(resp, expected, "multi-chunk zero-copy streamed response must match XIP byte-for-byte");

    // Verify keep-alive still works cleanly after multi-chunk stream!
    client.write_all(
        &mut harness,
        b"GET /stats HTTP/1.1\r\nHost: baochip.local\r\nConnection: close\r\n\r\n",
    );
    let stats_resp = client.read_http_response(&mut harness, false);
    assert!(std::str::from_utf8(&stats_resp).unwrap().starts_with("HTTP/1.1 200 OK\r\n"));
    client.shutdown(&mut harness);
}

// ---------------------------------------------------------------------------
// Test 8: 4-Core Async BIO Parallel Handshakes (Non-Blocking Concurrency)
// ---------------------------------------------------------------------------

#[test]
fn e2e_4core_parallel_async_bio_handshakes() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 16;
    cfg.max_handshakes = 8;

    // Default 4-core BIO: 10.433 ms X25519 + 1.0 ms SCE P-256.
    // 4 parallel handshakes must finish in ~14-24 ms simulated time (NOT 4 * 11.4 ms = 46 ms)!
    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);
    let start_ms = harness.clock.now_ms();

    let clients: Vec<OpenSslClient> = (0..4)
        .map(|_| OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut()))
        .collect();
    let mut done = [false; 4];

    for _ in 0..200 {
        harness.step_ms(1);
        for (i, c) in clients.iter().enumerate() {
            if done[i] {
                continue;
            }
            c.pump_bio(&mut harness);
            let rc = unsafe { SSL_do_handshake(c.ssl) };
            c.pump_bio(&mut harness);
            if rc == 1 {
                done[i] = true;
            }
        }
        if done.iter().all(|&d| d) {
            break;
        }
    }
    let elapsed_ms = harness.clock.now_ms() - start_ms;
    assert!(done.iter().all(|&d| d), "all 4 parallel TLS 1.3 handshakes must complete");
    // Pump 5 ms so server processes all 4 ClientFinished records.
    for _ in 0..5 {
        harness.step_ms(1);
        for c in &clients {
            c.pump_bio(&mut harness);
        }
    }
    assert!(
        elapsed_ms < 30,
        "4 parallel BIO handshakes took {elapsed_ms} ms (expected < 30 ms for 4-core parallelism!)"
    );
    assert_eq!(harness.server.handshakes_in_use(), 0);
    assert_eq!(harness.server.metrics(&harness.clock, &harness.bio).handshakes_full, 4);

    for c in clients {
        c.shutdown(&mut harness);
    }
}

// ---------------------------------------------------------------------------
// Test 9: Adversarial Untrusted Input (Zero-Panic on Garbage TLS & Bad HTTP)
// ---------------------------------------------------------------------------

#[test]
fn e2e_adversarial_untrusted_inputs_zero_panic() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 8;
    cfg.max_handshakes = 4;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);

    // 1. Inject truncated & malformed L2 Ethernet frames straight into server NIC.
    let _ = harness.srv_nic.inject_rx_frame(&[0xffu8; 7]);
    let _ = harness.srv_nic.inject_rx_frame(&[0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x08, 0x00, 0x45]);
    harness.step_ms(2);

    // 2. Send plaintext HTTP garbage to Port 443 -> server sends TLS alert & cleans up slot.
    let bad_tls = harness.open_client_tcp(443);
    for _ in 0..40 {
        harness.step_ms(2);
        if harness.cli_sockets.get::<tcp::Socket<'static>>(bad_tls).may_send() {
            break;
        }
    }
    harness
        .cli_sockets
        .get_mut::<tcp::Socket<'static>>(bad_tls)
        .send_slice(b"GET / HTTP/1.1\r\nHost: evil\r\n\r\n")
        .unwrap();
    for _ in 0..30 {
        harness.step_ms(2);
    }
    assert_eq!(harness.server.handshakes_in_use(), 0, "bad TLS handshake must free HandshakeSlot");
    harness.close_client_tcp(bad_tls);

    // 3. Send smuggling / path-traversal HTTP over valid TLS 1.3 -> clean 400 Bad Request!
    let cli = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut());
    cli.handshake(&mut harness);
    cli.write_all(
        &mut harness,
        b"GET /../../etc/passwd HTTP/1.1\r\nHost: baochip.local\r\n\r\n",
    );
    let resp = cli.read_http_response(&mut harness, false);
    let resp_str = std::str::from_utf8(&resp).unwrap();
    assert!(resp_str.starts_with("HTTP/1.1 400 Bad Request\r\n"), "got: {resp_str}");
    cli.shutdown(&mut harness);
}

// ---------------------------------------------------------------------------
// Test 10: F-05 Post-TLS Slowloris Non-Resettable 3s Header Deadline
// ---------------------------------------------------------------------------

#[test]
fn e2e_f05_post_tls_slowloris_trickler_aborted_at_3s() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 8;
    cfg.max_handshakes = 4;
    cfg.request_header_timeout_ms = 3_000;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);
    let cli = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut());
    cli.handshake(&mut harness);
    assert_eq!(harness.server.https_pool().active_conns(), 1);

    // Trickle 1 byte every 900 ms (well below 5s active_stall_timeout_ms and 8s keepalive_idle!).
    // Non-resettable 3,000 ms per-request deadline MUST abort the socket cleanly!
    let trickle = b"GET / HTTP/1.1\r\nHost: slow";
    let mut aborted = false;
    for &byte in trickle.iter().take(6) {
        cli.write_all(&mut harness, &[byte]);
        for _ in 0..9 {
            harness.clock.advance_ms(100);
            harness.bio.set_time_us(harness.clock.now_ms() * 1000);
            let ts = Instant::from_millis(harness.clock.now_ms() as i64);
            let _ = harness.cli_iface.poll(ts, &mut harness.cli_dev, &mut harness.cli_sockets);
            let s = harness.server.poll_step_unified(
                &mut harness.srv_nic,
                &mut harness.bio,
                &mut harness.nv,
                &mut harness.clock,
            );
            let _ = harness.cli_iface.poll(ts, &mut harness.cli_dev, &mut harness.cli_sockets);
            if s.slowloris_aborted_step > 0 {
                aborted = true;
                break;
            }
        }
        if aborted {
            break;
        }
    }

    assert!(aborted, "F-05: 1-byte/900ms post-TLS slowloris MUST abort at 3,000 ms deadline!");
    assert_eq!(
        harness.server.https_pool().active_conns(),
        0,
        "aborted slowloris socket must recycle immediately back to Listening"
    );
    cli.shutdown(&mut harness);
}

// ---------------------------------------------------------------------------
// Test 11: F-07 Pipelined Tail Overflow Forces Connection Close (Zero Desync)
// ---------------------------------------------------------------------------

#[test]
fn e2e_f07_pipelined_tail_overflow_forces_close() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 8;
    cfg.max_handshakes = 4;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);
    let cli = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut());
    cli.handshake(&mut harness);

    // Send a valid HTTP/1.1 keep-alive request PLUS a > MAX_HTTP_RX_BYTES trailing pipelined tail
    // inside a SINGLE TLS 1.3 record (total ~3.2 KiB <= MAX_TLS_RECORD_REASM = 4096 B).
    let mut payload = b"GET /stats HTTP/1.1\r\nHost: baochip.local\r\n\r\n".to_vec();
    let tail_len = MAX_HTTP_RX_BYTES + 200;
    payload.extend(std::iter::repeat_n(b'X', tail_len));
    assert!(payload.len() < 4000);

    cli.write_all(&mut harness, &payload);
    let resp = cli.read_http_response(&mut harness, false);
    let hdr_end = find_header_end(&resp).unwrap();
    let hdr = std::str::from_utf8(&resp[..hdr_end]).unwrap();
    assert!(hdr.starts_with("HTTP/1.1 200 OK\r\n"), "first response must succeed: {hdr}");

    // Pump ticks so TLS close_notify + TCP FIN propagate to client; server MUST close instead of
    // keeping a desynchronized keep-alive connection open!
    for _ in 0..40 {
        harness.step_ms(5);
        cli.pump_bio(&mut harness);
    }
    let mut dummy = [0u8; 16];
    let rc = unsafe { SSL_read(cli.ssl, dummy.as_mut_ptr() as *mut c_void, dummy.len() as c_int) };
    assert!(
        rc <= 0,
        "F-07: connection must close after oversized pipelined tail (SSL_read rc={rc})"
    );
    cli.shutdown(&mut harness);
}

// ---------------------------------------------------------------------------
// Test 12: F-08 SNTP Off-Path Spoofing Fails Closed When No Request In Flight
// ---------------------------------------------------------------------------

#[test]
fn e2e_f08_sntp_fails_closed_without_inflight_cookie() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 4;
    cfg.max_handshakes = 2;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);
    let orig_unix = harness.clock.unix_time_secs();

    // Craft a syntactically valid SNTP v4 server reply pointing to a bogus far-future timestamp.
    let mut spoofed = [0u8; 48];
    spoofed[0] = (4 << 3) | 4; // VN=4, Mode=4
    spoofed[1] = 2; // Stratum 2
    let bogus_unix = 2_000_000_000u64;
    let ntp_secs = (bogus_unix + NTP_UNIX_EPOCH_DELTA) as u32;
    spoofed[40..44].copy_from_slice(&ntp_secs.to_be_bytes());

    // 1. Unsolicited reply before any `poll_sntp_request` MUST fail closed!
    assert_eq!(
        harness.server.on_sntp_response(&spoofed, &mut harness.clock),
        Err(SntpError::OriginMismatch)
    );
    assert_eq!(harness.clock.unix_time_secs(), orig_unix);

    // 2. Issue a real request and deliver one genuine matching reply -> succeeds.
    let req = harness
        .server
        .poll_sntp_request(&harness.clock, &mut harness.bio)
        .unwrap();
    let mut genuine = [0u8; 48];
    genuine[0] = (4 << 3) | 4;
    genuine[1] = 2;
    genuine[24..32].copy_from_slice(&req[40..48]);
    let good_unix = cert.not_before + 7200;
    genuine[40..44].copy_from_slice(&((good_unix + NTP_UNIX_EPOCH_DELTA) as u32).to_be_bytes());
    let ts = harness
        .server
        .on_sntp_response(&genuine, &mut harness.clock)
        .unwrap();
    assert_eq!(ts.unix_secs, good_unix);

    // 3. Replay / unsolicited follow-up reply once cookie is consumed MUST fail closed!
    assert_eq!(
        harness.server.on_sntp_response(&spoofed, &mut harness.clock),
        Err(SntpError::OriginMismatch)
    );
    assert_eq!(harness.clock.unix_time_secs(), Some(good_unix));
}

// ---------------------------------------------------------------------------
// Test 13: Custom `AppHandler` via `poll_step_with_app` / `poll_step_with_hooks`
// ---------------------------------------------------------------------------

struct MockStatusSnapshots<'s> {
    home_http: &'s [u8],
    big_status_http: &'s [u8],
}

impl<'s> AppHandler for MockStatusSnapshots<'s> {
    fn handle<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        _acme: &dyn AcmeChallengeStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        match req.path {
            "/" => ResponseBody::Prebaked(self.home_http),
            "/status" => ResponseBody::Prebaked(self.big_status_http),
            "/custom-dyn" => {
                let body = format!("req_total={}", metrics.requests_total);
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
                    body.len(),
                    body
                );
                let n = resp.len().min(scratch.len());
                scratch[..n].copy_from_slice(&resp.as_bytes()[..n]);
                ResponseBody::Dynamic(n)
            }
            _ => ResponseBody::Prebaked(b"HTTP/1.1 404 Not Found\r\nContent-Length: 9\r\nConnection: close\r\n\r\nnot found"),
        }
    }
}

#[test]
fn e2e_custom_app_handler_poll_step_with_app_borrowed_prebaked() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 4;
    cfg.max_handshakes = 2;
    // Tiny 1024 B TX ring forces `/status` (1,500 B borrowed Prebaked) to spill tail cleanly!
    cfg.https_tx_buf = 1024;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);
    let home_body = "<!doctype html><title>Baochip-1x</title><h1>Status Home</h1>";
    let home_http = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: text/html; charset=utf-8\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
        home_body.len(),
        home_body
    )
    .into_bytes();

    let big_body = "S".repeat(1500);
    let big_status_http = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
        big_body.len(),
        big_body
    )
    .into_bytes();

    let mut app = MockStatusSnapshots {
        home_http: &home_http,
        big_status_http: &big_status_http,
    };

    let cli = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut());

    // Step helper using `poll_step_unified_with_hooks` (exercises `poll_step_with_hooks` + `AppHandler`).
    let step_with_app = |h: &mut LoopbackHarness, a: &mut MockStatusSnapshots<'_>| {
        h.clock.advance_ms(2);
        h.bio.set_time_us(h.clock.now_ms() * 1000);
        let ts = Instant::from_millis(h.clock.now_ms() as i64);
        let _ = h.cli_iface.poll(ts, &mut h.cli_dev, &mut h.cli_sockets);
        h.server.poll_step_unified_with_hooks(
            &mut h.srv_nic,
            &mut h.bio,
            &mut h.nv,
            &mut h.clock,
            a,
            |_, _| ClientHelloAction::Continue,
        );
        let _ = h.cli_iface.poll(ts, &mut h.cli_dev, &mut h.cli_sockets);
    };

    // Complete TLS 1.3 handshake via custom-app poll loop.
    for _ in 0..400 {
        step_with_app(&mut harness, &mut app);
        cli.pump_bio(&mut harness);
        let rc = unsafe { SSL_do_handshake(cli.ssl) };
        cli.pump_bio(&mut harness);
        if rc == 1 {
            for _ in 0..8 {
                step_with_app(&mut harness, &mut app);
                cli.pump_bio(&mut harness);
            }
            break;
        }
    }

    let send_and_read = |h: &mut LoopbackHarness, a: &mut MockStatusSnapshots<'_>, req: &[u8]| -> Vec<u8> {
        let mut off = 0;
        for _ in 0..200 {
            if off >= req.len() {
                break;
            }
            let rc = unsafe {
                SSL_write(
                    cli.ssl,
                    req[off..].as_ptr() as *const c_void,
                    (req.len() - off) as c_int,
                )
            };
            cli.pump_bio(h);
            if rc > 0 {
                off += rc as usize;
            }
            step_with_app(h, a);
            cli.pump_bio(h);
        }
        assert_eq!(off, req.len());

        let mut out = Vec::new();
        let mut tmp = [0u8; 4096];
        for _ in 0..400 {
            step_with_app(h, a);
            cli.pump_bio(h);
            loop {
                let rc = unsafe { SSL_read(cli.ssl, tmp.as_mut_ptr() as *mut c_void, tmp.len() as c_int) };
                cli.pump_bio(h);
                if rc > 0 {
                    out.extend_from_slice(&tmp[..rc as usize]);
                } else {
                    break;
                }
            }
            if let Some(he) = find_header_end(&out) {
                let hs = std::str::from_utf8(&out[..he]).unwrap();
                let cl = parse_content_length_hdr(hs).unwrap_or(0);
                if out.len() >= he + cl {
                    return out;
                }
            }
        }
        panic!("timeout reading custom app response");
    };

    // 1. Fast-path borrowed Prebaked `/` (fits in 1 KiB TX ring in 1 shot, 0 alloc!).
    let r1 = send_and_read(&mut harness, &mut app, b"GET / HTTP/1.1\r\nHost: baochip.local\r\n\r\n");
    assert_eq!(r1, home_http);

    // 2. Multi-chunk borrowed Prebaked `/status` (> 1 KiB TX ring -> streams + spills tail cleanly!).
    let r2 = send_and_read(&mut harness, &mut app, b"GET /status HTTP/1.1\r\nHost: baochip.local\r\n\r\n");
    assert_eq!(r2, big_status_http);

    // 3. Dynamic route `/custom-dyn` seeing live `ServerMetrics`!
    let r3 = send_and_read(
        &mut harness,
        &mut app,
        b"GET /custom-dyn HTTP/1.1\r\nHost: baochip.local\r\nConnection: close\r\n\r\n",
    );
    let r3_str = std::str::from_utf8(&r3).unwrap();
    assert!(r3_str.ends_with("req_total=2"), "got: {r3_str}");
    cli.shutdown(&mut harness);
}

// ---------------------------------------------------------------------------
// Test 14: Incoming `ClientHello` Hook Intercepts Self-Check With ZERO Crypto
// ---------------------------------------------------------------------------

#[test]
fn e2e_client_hello_hook_closes_selfcheck_with_zero_crypto_even_without_cert() {
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.random_seed = 0xBA01_FA57_C0DE_1236;
    cfg.max_https_conns = 8;
    cfg.max_handshakes = 4;

    // Boot server with ZERO certificates loaded (fresh unprovisioned Baochip-1x!).
    let (mut srv_nic, cli_nic) = LoopbackNic::pair(SRV_MAC, CLI_MAC, 64);
    let mut clock = ManualClock::new(1_000);
    let mut bio = BioCryptoSim::new_deterministic(BioSimConfig::default(), &cert.priv_key_32, 42).unwrap();
    let layout = NvLayout::default_16k();
    let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
    let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);
    assert!(server.certs().is_empty());

    let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
    let cli_iface_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(CLI_MAC)));
    let mut cli_iface = Interface::new(
        cli_iface_cfg,
        &mut cli_dev,
        Instant::from_millis(clock.now_ms() as i64),
    );
    cli_iface.update_ip_addrs(|addrs| {
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::new(CLI_IP[0], CLI_IP[1], CLI_IP[2], CLI_IP[3])),
            24,
        ));
    });
    let mut cli_sockets = SocketSet::new(vec![]);
    let rx = tcp::SocketBuffer::new(vec![0u8; 4096]);
    let tx = tcp::SocketBuffer::new(vec![0u8; 4096]);
    let mut sock = tcp::Socket::new(rx, tx);
    sock.set_nagle_enabled(false);
    sock.connect(
        cli_iface.context(),
        (IpAddress::Ipv4(Ipv4Address::new(SRV_IP[0], SRV_IP[1], SRV_IP[2], SRV_IP[3])), 443),
        45_001,
    )
    .unwrap();
    let cli_handle = cli_sockets.add(sock);

    // Synthesize a minimal valid TLS record header + ClientHello body carrying a 32-byte probe nonce.
    let probe_nonce = [0xABu8; 32];
    let mut ch_body = vec![
        0x01, 0x00, 0x00, 41, // HandshakeType::ClientHello (body len = 2 + 32 + 7 = 41)
        0x03, 0x03, // legacy_version
    ];
    ch_body.extend_from_slice(&probe_nonce);
    ch_body.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]); // sid=0, cipher=0x1301, comp=0
    let mut tls_rec = vec![0x16, 0x03, 0x01, 0x00, ch_body.len() as u8];
    tls_rec.extend_from_slice(&ch_body);

    let mut sent = false;
    let mut hook_saw_probe = false;
    let mut closed_by_hook = 0u32;

    for _ in 0..80 {
        clock.advance_ms(2);
        bio.set_time_us(clock.now_ms() * 1000);
        let ts = Instant::from_millis(clock.now_ms() as i64);
        let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);

        if !sent {
            let s = cli_sockets.get_mut::<tcp::Socket<'static>>(cli_handle);
            if s.may_send() && s.can_send() {
                s.send_slice(&tls_rec).unwrap();
                sent = true;
            }
        }

        let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
        let summary = server.poll_step_unified_with_client_hello(
            &mut srv_nic,
            &mut bio,
            &mut nv,
            &mut clock,
            |record, _now_ms| {
                if record == tls_rec.as_slice() {
                    hook_saw_probe = true;
                    ClientHelloAction::CloseImmediate
                } else {
                    ClientHelloAction::Continue
                }
            },
        );
        closed_by_hook += summary.client_hello_closed_step;
        let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
        if hook_saw_probe {
            break;
        }
    }

    assert!(hook_saw_probe, "ClientHello hook MUST receive exact raw TLS record");
    assert_eq!(closed_by_hook, 1);
    assert_eq!(bio.stats().x25519_submitted, 0, "MUST execute 0 X25519 ops for self-check probe");
    assert_eq!(bio.stats().p256_submitted, 0, "MUST execute 0 P-256 ops for self-check probe");
    assert_eq!(server.handshakes_in_use(), 0);
    assert_eq!(server.https_pool().active_conns(), 0);
}

#[test]
fn e2e_diff5_fragmented_ch_hook_and_config_hardening() {
    // 1. `DIFF-5-07`: BaoServerConfig redacts secrets in Debug.
    let mut cfg_check = BaoServerConfig::default();
    cfg_check.ticket_key = Some([0xDEu8; 16]);
    cfg_check.random_seed = 0x1234_5678_9abc_def0;
    let dbg_str = format!("{cfg_check:?}");
    assert!(dbg_str.contains("[REDACTED]"));
    assert!(!dbg_str.contains("222, 222"), "Debug must never leak raw ticket_key bytes");
    assert!(!dbg_str.contains("1311768467463790320"), "Debug must never leak random_seed");

    // 2. `DIFF-5-03`: Fragmenting a ClientHello across 5 separate TLS records (including a 1-byte
    //    first record!) MUST still deliver the complete reassembled ClientHello to `on_client_hello`
    //    with 0 asymmetric crypto!
    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.random_seed = 0xBA01_FA57_C0DE_1237;
    cfg.max_https_conns = 8;
    cfg.max_handshakes = 4;

    let (mut srv_nic, cli_nic) = LoopbackNic::pair(SRV_MAC, CLI_MAC, 64);
    let mut clock = ManualClock::new(1_000);
    let mut bio =
        BioCryptoSim::new_deterministic(BioSimConfig::default(), &cert.priv_key_32, 99).unwrap();
    let layout = NvLayout::default_16k();
    let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();
    let mut server = BaoWebServer::new(cfg, &mut srv_nic, &clock);

    let mut cli_dev = SmoltcpNetAdapter::new(cli_nic);
    let cli_iface_cfg = IfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(CLI_MAC)));
    let mut cli_iface = Interface::new(
        cli_iface_cfg,
        &mut cli_dev,
        Instant::from_millis(clock.now_ms() as i64),
    );
    cli_iface.update_ip_addrs(|addrs| {
        let _ = addrs.push(IpCidr::new(
            IpAddress::Ipv4(Ipv4Address::new(CLI_IP[0], CLI_IP[1], CLI_IP[2], CLI_IP[3])),
            24,
        ));
    });
    let mut cli_sockets = SocketSet::new(vec![]);
    let mut sock = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0u8; 4096]),
        tcp::SocketBuffer::new(vec![0u8; 4096]),
    );
    sock.set_nagle_enabled(false);
    sock.connect(
        cli_iface.context(),
        (IpAddress::Ipv4(Ipv4Address::new(SRV_IP[0], SRV_IP[1], SRV_IP[2], SRV_IP[3])), 443),
        45_002,
    )
    .unwrap();
    let cli_handle = cli_sockets.add(sock);

    let probe_nonce = [0xCDu8; 32];
    let mut ch_msg = vec![0x01, 0x00, 0x00, 41, 0x03, 0x03];
    ch_msg.extend_from_slice(&probe_nonce);
    ch_msg.extend_from_slice(&[0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00]);
    let mut expected_rec = vec![0x16, 0x03, 0x01, 0x00, ch_msg.len() as u8];
    expected_rec.extend_from_slice(&ch_msg);

    // Fragment into 1-byte first record + 10-byte chunks!
    let mut fragmented = Vec::new();
    fragmented.extend_from_slice(&[0x16, 0x03, 0x01, 0x00, 0x01, ch_msg[0]]);
    for chunk in ch_msg[1..].chunks(10) {
        fragmented.extend_from_slice(&[0x16, 0x03, 0x03, 0x00, chunk.len() as u8]);
        fragmented.extend_from_slice(chunk);
    }

    let mut sent = false;
    let mut saw_full_reassembled = false;
    for _ in 0..80 {
        clock.advance_ms(2);
        bio.set_time_us(clock.now_ms() * 1000);
        let ts = Instant::from_millis(clock.now_ms() as i64);
        let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
        if !sent {
            let s = cli_sockets.get_mut::<tcp::Socket<'static>>(cli_handle);
            if s.may_send() && s.can_send() {
                s.send_slice(&fragmented).unwrap();
                sent = true;
            }
        }
        let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
        let _ = server.poll_step_unified_with_client_hello(
            &mut srv_nic,
            &mut bio,
            &mut nv,
            &mut clock,
            |record, _| {
                if record == expected_rec.as_slice() {
                    saw_full_reassembled = true;
                    ClientHelloAction::CloseImmediate
                } else {
                    ClientHelloAction::Continue
                }
            },
        );
        let _ = cli_iface.poll(ts, &mut cli_dev, &mut cli_sockets);
        if saw_full_reassembled {
            break;
        }
    }
    assert!(
        saw_full_reassembled,
        "1-byte fragmented ClientHello MUST be reassembled before on_client_hello hook!"
    );
    assert_eq!(bio.stats().x25519_submitted, 0);
    assert_eq!(bio.stats().p256_submitted, 0);
}

#[test]
fn xaud02_r3_02_boot_cert_1_1_validity_bypasses_autoparse_and_retries_acme() {
    let cert_v1 = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 2;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert_v1);
    // Installing boot cert with `(1, 1)` MUST NOT trigger `(0, 0)` DER auto-parse sentinel
    // (`XAUD-02-R3-02`), so RenewalScheduler retries with exponential backoff once synced!
    harness
        .server
        .install_cert_chain(vec![cert_v1.cert_der.clone()], 1, 1, None)
        .unwrap();
    assert_eq!(harness.server.certs().validity(), Some((1, 1)));

    harness.server.set_acme_config(AcmeConfig {
        directory_url: String::from("https://acme.mock/dir"),
        domains: vec![String::from("boot-retry.baochip.local")],
        contact_email: None,
        challenge_kind: ChallengeKind::TlsAlpn01,
        account_url: None,
    });

    let mut acct_bio = BioCryptoSim::new_default_deterministic();
    let sym_ref = BioCryptoSim::new_default_deterministic();

    // While clock is unsynced (`None`), RenewalScheduler stays Idle (never races SNTP!).
    harness.clock.set_unix_time_secs(0);
    assert_eq!(harness.clock.unix_time_secs(), None);
    let ev_unsynced = harness.server.poll_acme(
        &mut acct_bio,
        &mut harness.bio,
        &sym_ref,
        &harness.clock,
        &mut harness.nv,
    );
    assert_eq!(ev_unsynced, AcmeDriverEvent::Idle);

    // Once clock is synced, `(1, 1)` validity triggers ACME renewal immediately!
    harness.clock.set_unix_time_secs(1_798_274_000);
    let ev_synced = harness.server.poll_acme(
        &mut acct_bio,
        &mut harness.bio,
        &sym_ref,
        &harness.clock,
        &mut harness.nv,
    );
    assert!(
        matches!(ev_synced, AcmeDriverEvent::SendHttp(_)),
        "expected SendHttp renewal trigger for (1, 1) boot cert once synced, got {ev_synced:?}"
    );

    // Simulate transient failure -> backoff schedules retry; after backoff elapses, retries again!
    let backoff_ms = harness.server.on_acme_transport_error(&harness.clock);
    assert!(backoff_ms > 0);
    harness.clock.advance_ms(backoff_ms + 10);
    let ev_retry = harness.server.poll_acme(
        &mut acct_bio,
        &mut harness.bio,
        &sym_ref,
        &harness.clock,
        &mut harness.nv,
    );
    assert!(
        matches!(ev_retry, AcmeDriverEvent::SendHttp(_)),
        "expected automatic ACME retry after transient failure backoff, got {ev_retry:?}"
    );
}

#[test]
fn xaud02_r3_04_clear_acme_account_drops_stale_persisted_kid() {
    use bao_traits::NvStore;

    let cert_v1 = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 2;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert_v1);
    let stale_acct = acme_min::StoredAcmeAccount {
        account_url: String::from("https://acme.mock/acct/stale-key-999"),
    };
    let encoded = stale_acct.encode();
    harness
        .nv
        .store(bao_traits::SlotId::AcmeAccount, &encoded)
        .unwrap();

    let (_c, _certs, acct_ok) = harness.server.load_from_nv(&harness.nv);
    assert!(acct_ok);
    assert_eq!(
        harness.server.acme_account_url(),
        Some("https://acme.mock/acct/stale-key-999")
    );

    // After key recovery (`RecoveredToRram`), calling `clear_acme_account()` MUST discard
    // the stale `SlotId::AcmeAccount` URL so `set_acme_config` starts fresh with `None`.
    harness.server.clear_acme_account();
    harness.server.set_acme_config(AcmeConfig {
        directory_url: String::from("https://acme.mock/dir"),
        domains: vec![String::from("acct-recover.baochip.local")],
        contact_email: None,
        challenge_kind: ChallengeKind::TlsAlpn01,
        account_url: None,
    });
    assert_eq!(harness.server.acme_account_url(), None);
}

#[test]
fn e2e_fast_tcp_single_port_tiered_12mss_keepalive_and_bulk_stream() {
    use bao_traits::{AcmeChallengeStore, AppHandler, HttpRequestView, ResponseBody, ServerMetrics};

    // Static 48 KiB bulk response (> LARGE_STREAM_THRESHOLD) to exercise tiered 12-MSS TX bursts.
    const BODY_LEN: usize = 48 * 1024;
    let bulk_resp: &'static [u8] = Box::leak(
        {
            let hdr = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: {BODY_LEN}\r\nConnection: close\r\n\r\n"
            );
            let mut v = hdr.into_bytes();
            for i in 0..BODY_LEN {
                v.push(((i * 31 + 7) & 0xff) as u8);
            }
            v
        }
        .into_boxed_slice(),
    );
    let expected_body = &bulk_resp[bulk_resp.len() - BODY_LEN..];

    struct BulkApp(&'static [u8]);
    impl AppHandler for BulkApp {
        fn handle<'a>(
            &'a mut self,
            req: &HttpRequestView<'_>,
            _metrics: &ServerMetrics,
            _acme: &dyn AcmeChallengeStore,
            _scratch: &mut [u8],
        ) -> ResponseBody<'a> {
            if req.path == "/bulk" {
                ResponseBody::Static(self.0)
            } else {
                ResponseBody::Static(
                    b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 4\r\nConnection: keep-alive\r\n\r\nfast",
                )
            }
        }
    }

    let cert = default_test_cert();
    let mut cfg = BaoServerConfig::default();
    cfg.max_https_conns = 128;
    cfg.max_handshakes = 16;
    cfg.https_rx_buf = 2048;
    cfg.https_tx_buf = 7_300;
    cfg.https_tx_buf_fast = 17_520; // 12 MSS tiered fast TX slots
    cfg.https_fast_tx_slots = 16;
    cfg.random_seed = 0xBA01_FA57_C0DE_0001;

    let mut harness = LoopbackHarness::new(cfg, BioSimConfig::default(), cert);
    let bd = harness.server.https_pool().memory_breakdown();
    assert_eq!(bd.num_sockets, 128);
    assert_eq!(bd.rx_slab_bytes, 128 * 2048);
    assert_eq!(bd.tx_slab_bytes, 16 * 17_520 + 112 * 7_300);
    assert!(
        bd.slots_total_bytes + bd.hash_table_bytes < 20 * 1024,
        "FastTcpPool metadata for 128 sockets must stay < 20 KiB, got {} B",
        bd.slots_total_bytes + bd.hash_table_bytes
    );
    assert_eq!(
        harness.server.https_pool().socket(0).unwrap().send_capacity(),
        17_520
    );
    assert_eq!(
        harness.server.https_pool().socket(16).unwrap().send_capacity(),
        7_300
    );

    // 1. Real OpenSSL TLS 1.3 connection + 10 consecutive HTTP/1.1 keep-alive requests.
    let cli = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut());
    cli.handshake(&mut harness);
    for _ in 0..10 {
        cli.write_all(&mut harness, b"GET /robots.txt HTTP/1.1\r\nHost: bao.local\r\n\r\n");
        let resp = cli.read_http_response(&mut harness, false);
        let s = String::from_utf8(resp).unwrap();
        assert!(s.starts_with("HTTP/1.1 200 OK\r\n"), "unexpected resp: {s}");
        assert!(s.contains("User-agent:"), "unexpected /robots.txt body: {s}");
    }
    cli.shutdown(&mut harness);

    // 2. Real OpenSSL TLS 1.3 multi-segment 48 KiB bulk download on a tiered 12-MSS slot.
    let mut app = BulkApp(bulk_resp);
    let cli2 = OpenSslClient::new(&mut harness, Some(&cert.cert_der), Some(b"\x08http/1.1"), null_mut());
    for _ in 0..200 {
        harness.clock.advance_ms(1);
        harness.bio.set_time_us(harness.clock.now_ms() * 1000);
        let ts = Instant::from_millis(harness.clock.now_ms() as i64);
        let _ = harness.cli_iface.poll(ts, &mut harness.cli_dev, &mut harness.cli_sockets);
        cli2.pump_bio(&mut harness);
        let rc = unsafe { SSL_do_handshake(cli2.ssl) };
        cli2.pump_bio(&mut harness);
        let _ = harness.cli_iface.poll(ts, &mut harness.cli_dev, &mut harness.cli_sockets);
        let _ = harness.server.poll_step_unified_with_hooks(
            &mut harness.srv_nic,
            &mut harness.bio,
            &mut harness.nv,
            &mut harness.clock,
            &mut app,
            |_, _| ClientHelloAction::Continue,
        );
        if rc == 1 {
            break;
        }
    }
    let req = b"GET /bulk HTTP/1.1\r\nHost: bao.local\r\nConnection: close\r\n\r\n";
    let written = unsafe { SSL_write(cli2.ssl, req.as_ptr().cast(), req.len() as c_int) };
    assert_eq!(written as usize, req.len());

    let mut received = Vec::with_capacity(bulk_resp.len());
    let mut chunk = [0u8; 4096];
    for _ in 0..800 {
        harness.clock.advance_ms(1);
        harness.bio.set_time_us(harness.clock.now_ms() * 1000);
        let ts = Instant::from_millis(harness.clock.now_ms() as i64);
        cli2.pump_bio(&mut harness);
        let _ = harness.cli_iface.poll(ts, &mut harness.cli_dev, &mut harness.cli_sockets);
        let _ = harness.server.poll_step_unified_with_hooks(
            &mut harness.srv_nic,
            &mut harness.bio,
            &mut harness.nv,
            &mut harness.clock,
            &mut app,
            |_, _| ClientHelloAction::Continue,
        );
        let _ = harness.cli_iface.poll(ts, &mut harness.cli_dev, &mut harness.cli_sockets);
        cli2.pump_bio(&mut harness);
        loop {
            let n = unsafe { SSL_read(cli2.ssl, chunk.as_mut_ptr().cast(), chunk.len() as c_int) };
            if n > 0 {
                received.extend_from_slice(&chunk[..n as usize]);
            } else {
                break;
            }
        }
        if received.len() >= bulk_resp.len() {
            break;
        }
    }
    assert_eq!(received.len(), bulk_resp.len());
    assert_eq!(&received[received.len() - BODY_LEN..], expected_body);

    let c = harness.server.https_pool().counters();
    assert!(c.rx_arp_replies >= 1, "expected ARP reply from FastTcpPool");
    assert_eq!(c.syn_accepted, 2);
    assert_eq!(c.handshakes_completed, 2);
    assert_eq!(c.rx_dropped_bad_checksum, 0);
    assert!(c.tx_frames >= 35, "expected multi-MSS bulk TX burst, got {}", c.tx_frames);
    assert!(
        harness.server.metrics(&harness.clock, &harness.bio).requests_total >= 11,
        "expected >= 11 served requests"
    );
}
