//! LIVE integration test against REAL Let's Encrypt Staging:
//!   https://acme-staging-v02.api.letsencrypt.org/directory
//!
//! Uses our exact `#![no_std]` open-source TLS 1.3 client (`rustls` 0.23 + `rustls-webpki` 0.103
//! + `p384` + `p256` + `TLS13_AES_128_GCM_SHA256` + `X25519`), pinned ONLY to `ISRG Root X2`
//! (543 B DER, ZERO RSA!), our HTTP/1.1 glue, and `acme-min::AcmeClient`.

use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::{Arc, Mutex, Once};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use acme_min::{
    AcmeAction, AcmeClient, AcmeConfig, AcmeHttpRequest, ChallengeKind, SingleChallengeStore,
    parse_http_date,
};
use bao1x_acme_net::{
    HttpResponseParser, OwnedHttpResponse, ParsedUrl, SymCryptoMutex, TlsClient, TlsClientError,
    TlsIoStatus, TrustAnchors, format_acme_http1, register_shared_sym_crypto,
};
use bao_sim_host::bio_sim_model::{BioCryptoSim, BioSimConfig};
use bao_traits::{Clock, CryptoError, HttpMethod, SymCrypto};

fn ensure_test_sym_crypto() -> std::sync::MutexGuard<'static, ()> {
    static TLS_LIVE_LOCK: Mutex<()> = Mutex::new(());
    let guard = TLS_LIVE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        let sym = fresh_random_p256_signer(0x7379_6d5f_726e_6701);
        register_shared_sym_crypto(Arc::new(SymCryptoMutex::new(sym)));
    });
    guard
}

struct HostClock {
    start: Instant,
    unix_secs: Option<u64>,
}

impl HostClock {
    fn now() -> Self {
        let secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time")
            .as_secs();
        Self {
            start: Instant::now(),
            unix_secs: Some(secs),
        }
    }
}

impl Clock for HostClock {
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

/// Drive a single HTTPS request through our exact `#![no_std]` `TlsClient` + `HttpResponseParser`
/// over a host `TcpStream` (no host TLS stack involved!).
fn execute_https_with_nostd_tls(
    req: &AcmeHttpRequest,
    anchors: &TrustAnchors,
    unix_secs: u64,
) -> Result<OwnedHttpResponse, String> {
    let url = ParsedUrl::parse(&req.url).map_err(|e| format!("bad url: {e:?}"))?;
    assert!(url.use_tls, "expected https:// URL, got {}", req.url);

    let mut tls = TlsClient::new(&url.host, anchors, unix_secs)
        .map_err(|e| format!("TlsClient::new failed: {e:?}"))?;

    let mut stream = TcpStream::connect((url.host.as_str(), url.port))
        .map_err(|e| format!("TCP connect {}:{}: {e}", url.host, url.port))?;
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .map_err(|e| e.to_string())?;
    stream
        .set_write_timeout(Some(Duration::from_secs(10)))
        .map_err(|e| e.to_string())?;

    let req_wire = format_acme_http1(req, &url);
    let mut req_sent = 0usize;
    let mut rx_cipher = Vec::new();
    let mut tx_cipher = Vec::new();
    let mut app_rx = Vec::new();
    let mut parser = HttpResponseParser::new(req.method);

    loop {
        let mut remaining = &req_wire[req_sent..];
        let before = remaining.len();
        let status = tls
            .poll_io(&mut rx_cipher, &mut tx_cipher, &mut remaining, &mut app_rx)
            .map_err(|e| format!("TLS error: {e:?}"))?;
        req_sent += before - remaining.len();

        if !tx_cipher.is_empty() {
            stream
                .write_all(&tx_cipher)
                .map_err(|e| format!("TCP write: {e}"))?;
            tx_cipher.clear();
        }

        if !app_rx.is_empty() {
            let done = parser
                .feed(&app_rx)
                .map_err(|e| format!("HTTP parse: {e:?}"))?;
            app_rx.clear();
            if done {
                return parser
                    .take_response()
                    .map_err(|e| format!("take_response: {e:?}"));
            }
        }

        if status == TlsIoStatus::PeerClosed {
            parser
                .on_eof()
                .map_err(|e| format!("HTTP EOF: {e:?}"))?;
            return parser
                .take_response()
                .map_err(|e| format!("take_response: {e:?}"));
        }

        // Read more ciphertext from the live server.
        let mut buf = [0u8; 4096];
        match stream.read(&mut buf) {
            Ok(0) => {
                parser
                    .on_eof()
                    .map_err(|e| format!("HTTP TCP EOF: {e:?}"))?;
                return parser
                    .take_response()
                    .map_err(|e| format!("take_response: {e:?}"));
            }
            Ok(n) => rx_cipher.extend_from_slice(&buf[..n]),
            Err(e) => return Err(format!("TCP read: {e}")),
        }
    }
}

fn fresh_random_p256_signer(seed_tag: u64) -> BioCryptoSim {
    // Mix wall-clock nanoseconds so every test run creates a brand-new LE Staging account!
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("time")
        .as_nanos();
    let mut key = [0u8; 32];
    let n_bytes = nanos.to_le_bytes();
    key[..16].copy_from_slice(&n_bytes);
    key[16..24].copy_from_slice(&seed_tag.to_le_bytes());
    key[24..32].copy_from_slice(&0x5a3c_91e7_4201_babeu64.to_le_bytes());
    // Ensure key is strictly non-zero and < P-256 curve order n.
    key[0] &= 0x7f;
    key[31] |= 0x01;
    let cfg = BioSimConfig {
        x25519_latency_us: 0,
        p256_latency_us: 0,
        ..BioSimConfig::default()
    };
    BioCryptoSim::new_deterministic(cfg, &key, (nanos as u64) ^ seed_tag).expect("bio sim")
}

#[test]
fn live_letsencrypt_staging_directory_nonce_and_new_account() {
    let _tls_lock = ensure_test_sym_crypto();
    let mut clock = HostClock::now();
    let unix_secs = clock.unix_time_secs().unwrap();
    let anchors = TrustAnchors::isrg_x2();
    assert_eq!(
        anchors.len(),
        1,
        "must pin ONLY ISRG Root X2 (543 B DER, zero RSA)"
    );

    let mut account_signer = fresh_random_p256_signer(0x1111_2222_3333_4444);
    let mut leaf_signer = fresh_random_p256_signer(0x5555_6666_7777_8888);
    let sym = fresh_random_p256_signer(0x9999_aaaa_bbbb_cccc);
    let mut challenges = SingleChallengeStore::new();

    let mut client = AcmeClient::new(AcmeConfig {
        directory_url: "https://acme-staging-v02.api.letsencrypt.org/directory".into(),
        domains: vec!["bao-staging-test.example.invalid".into()],
        contact_email: None,
        challenge_kind: ChallengeKind::TlsAlpn01,
        account_url: None,
    });

    // Step 1: GET /directory
    let req1 = match client.poll(&mut account_signer, &mut leaf_signer, &sym, &mut challenges, &clock)
    {
        AcmeAction::SendHttp(r) => r,
        other => panic!("expected SendHttp(GET /directory), got {other:?}"),
    };
    assert_eq!(req1.method, HttpMethod::Get);
    assert_eq!(
        req1.url,
        "https://acme-staging-v02.api.letsencrypt.org/directory"
    );
    let resp1 = execute_https_with_nostd_tls(&req1, &anchors, unix_secs)
        .expect("LIVE LE Staging GET /directory must verify P-384 chain up to ISRG Root X2");
    assert_eq!(resp1.status, 200);
    let dir_str = core::str::from_utf8(&resp1.body).expect("UTF-8 directory JSON");
    assert!(
        dir_str.contains("newNonce") && dir_str.contains("newAccount"),
        "unexpected directory body: {dir_str}"
    );
    let date_hdr = resp1
        .date_header
        .as_deref()
        .expect("LE Staging returns Date header");
    let parsed_unix = parse_http_date(date_hdr).expect("parse LE Staging HTTP Date");
    assert!(
        parsed_unix > 1_700_000_000,
        "unexpected parsed Date: {date_hdr} -> {parsed_unix}"
    );
    eprintln!(
        "[LIVE LE STAGING] Step 1 OK: GET /directory -> HTTP {} ({} B, Date: {})",
        resp1.status,
        resp1.body.len(),
        date_hdr
    );
    client.on_http_response(
        resp1.as_acme_response(),
        &account_signer,
        &mut leaf_signer,
        &sym,
        &mut challenges,
        &mut clock,
    );

    // Step 2: HEAD /acme/new-nonce
    let req2 = match client.poll(&mut account_signer, &mut leaf_signer, &sym, &mut challenges, &clock)
    {
        AcmeAction::SendHttp(r) => r,
        other => panic!("expected SendHttp(HEAD /new-nonce), got {other:?}"),
    };
    assert_eq!(req2.method, HttpMethod::Head);
    assert!(req2.url.contains("new-nonce"), "unexpected url: {}", req2.url);
    let resp2 = execute_https_with_nostd_tls(&req2, &anchors, unix_secs)
        .expect("LIVE LE Staging HEAD /new-nonce");
    assert_eq!(resp2.status, 200);
    let nonce1 = resp2
        .replay_nonce
        .as_deref()
        .expect("HEAD /new-nonce must return Replay-Nonce");
    assert!(!nonce1.is_empty());
    eprintln!(
        "[LIVE LE STAGING] Step 2 OK: HEAD {} -> HTTP {} (Replay-Nonce: {}..)",
        req2.url,
        resp2.status,
        &nonce1[..nonce1.len().min(16)]
    );
    client.on_http_response(
        resp2.as_acme_response(),
        &account_signer,
        &mut leaf_signer,
        &sym,
        &mut challenges,
        &mut clock,
    );

    // Step 3: POST /acme/new-acct (ES256 JWS signed with fresh P-256 key!)
    let req3 = loop {
        match client.poll(&mut account_signer, &mut leaf_signer, &sym, &mut challenges, &clock) {
            AcmeAction::PendingCrypto => continue,
            AcmeAction::SendHttp(r) => break r,
            other => panic!("expected SendHttp(POST /new-acct), got {other:?}"),
        }
    };
    assert_eq!(req3.method, HttpMethod::Post);
    assert!(req3.url.contains("new-acct"), "unexpected url: {}", req3.url);
    let resp3 = execute_https_with_nostd_tls(&req3, &anchors, unix_secs)
        .expect("LIVE LE Staging POST /new-acct");
    assert_eq!(
        resp3.status,
        201,
        "expected HTTP 201 Created from LE Staging, got {} body={}",
        resp3.status,
        String::from_utf8_lossy(&resp3.body)
    );
    let acct_loc = resp3
        .location
        .as_deref()
        .expect("POST /new-acct must return Location header");
    assert!(
        acct_loc.starts_with("https://acme-staging-v02.api.letsencrypt.org/acme/acct/"),
        "unexpected account Location: {acct_loc}"
    );
    let nonce2 = resp3
        .replay_nonce
        .as_deref()
        .expect("POST /new-acct must return fresh Replay-Nonce");
    assert!(!nonce2.is_empty() && nonce2 != nonce1);
    eprintln!(
        "[LIVE LE STAGING] Step 3 OK: POST {} -> HTTP 201 Created! Location: {} | Replay-Nonce: {}..",
        req3.url,
        acct_loc,
        &nonce2[..nonce2.len().min(16)]
    );
}

#[test]
fn live_letsencrypt_staging_rejects_wrong_trust_anchor() {
    let _tls_lock = ensure_test_sym_crypto();
    let clock = HostClock::now();
    let unix_secs = clock.unix_time_secs().unwrap();
    let sym = fresh_random_p256_signer(0xdead_beef_cafe_1234);

    // Build a self-signed dummy P-256 cert using acme-min's ALPN cert builder (not ISRG Root X2!).
    let mut dummy_signer = fresh_random_p256_signer(0x4242_4242_4242_4242);
    let pubkey = bao_traits::AsyncP256Sign::public_key_sec1(&dummy_signer);
    let dummy_cert = acme_min::build_alpn01_cert_sync(
        &pubkey,
        "wrong-root.example",
        &[0x11; 32],
        unix_secs,
        |data| sym.sha256(data),
        |digest| -> Result<[u8; 64], CryptoError> {
            use bao_traits::{AsyncP256Sign, CryptoPoll};
            let id = dummy_signer.submit_p256_sign(digest)?;
            loop {
                if let CryptoPoll::Ready(res) = dummy_signer.poll_p256_sign(id) {
                    return res;
                }
            }
        },
    )
    .expect("build dummy cert");
    let wrong_anchors = TrustAnchors::from_der_certs(vec![dummy_cert]);

    let req = AcmeHttpRequest {
        method: HttpMethod::Get,
        url: "https://acme-staging-v02.api.letsencrypt.org/directory".into(),
        content_type: None,
        accept: None,
        body: Vec::new(),
    };

    let url = ParsedUrl::parse(&req.url).unwrap();
    let mut tls = TlsClient::new(&url.host, &wrong_anchors, unix_secs).unwrap();
    let mut stream = TcpStream::connect((url.host.as_str(), url.port)).expect("TCP connect");
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();

    let mut rx_cipher = Vec::new();
    let mut tx_cipher = Vec::new();
    let mut app_rx = Vec::new();
    let mut app_tx: &[u8] = b"";

    let err = loop {
        match tls.poll_io(&mut rx_cipher, &mut tx_cipher, &mut app_tx, &mut app_rx) {
            Err(e) => break e,
            Ok(_) => {
                if !tx_cipher.is_empty() {
                    stream.write_all(&tx_cipher).unwrap();
                    tx_cipher.clear();
                }
                let mut buf = [0u8; 4096];
                let n = stream.read(&mut buf).expect("read");
                assert!(n > 0, "unexpected EOF before cert rejection");
                rx_cipher.extend_from_slice(&buf[..n]);
            }
        }
    };
    assert_eq!(
        err,
        TlsClientError::CertificateRejected,
        "rustls-webpki MUST reject LE Staging chain when pinned to wrong root!"
    );
    eprintln!("[LIVE LE STAGING] Negative pin test OK: rejected with {err:?}");
}

#[allow(dead_code)]
fn _check_error_type(_: CryptoError) {}
