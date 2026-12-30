use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use acme_min::{
    AcmeAction, AcmeClient, AcmeConfig, AcmeError, AcmeHttpRequest, AcmeHttpResponse,
    ChallengeKind, DerError, DualSlotNvStore, IssuedCertificate, MAX_RETRY_AFTER_SECS, MemFlash,
    NTP_UNIX_EPOCH_DELTA, NvLayout, RECORD_OVERHEAD, RenewalPolicy, RenewalScheduler,
    SNTP_PACKET_LEN, SingleChallengeStore, StoredAcmeAccount, StoredCertBundle,
    build_alpn01_cert_sync, build_csr_sync, build_request, parse_http_date, parse_response,
    parse_x509_validity, sync_clock_from_sntp,
};
use bao_traits::{
    AcmeChallengeStore, AsyncP256Sign, Clock, CryptoError, CryptoPoll, HttpMethod, JobId, NvError,
    NvStore, SlotId, SymCrypto,
};
use p256::ecdsa::signature::hazmat::PrehashSigner;
use p256::ecdsa::{Signature, SigningKey};
use p256::pkcs8::EncodePrivateKey;
use sha2::{Digest, Sha256};

// --- Software test implementations of bao-traits ---

struct SoftSymCrypto;

impl SymCrypto for SoftSymCrypto {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        for (i, b) in out.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(37).wrapping_add(0x5a);
        }
        Ok(())
    }

    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(data);
        h.finalize().into()
    }

    fn aes128_gcm_encrypt_in_place(
        &self,
        _key: &[u8; 16],
        _nonce: &[u8; 12],
        _aad: &[u8],
        _buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        Err(CryptoError::HardwareFault)
    }

    fn aes128_gcm_decrypt_in_place(
        &self,
        _key: &[u8; 16],
        _nonce: &[u8; 12],
        _aad: &[u8],
        _buf: &mut [u8],
        _tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        Err(CryptoError::HardwareFault)
    }
}

/// Software P-256 signer implementing `AsyncP256Sign` with simulated 1-tick async latency
/// to exercise `CryptoPoll::Pending` paths in `AcmeClient`.
struct SoftAsyncP256 {
    key: SigningKey,
    next_id: u32,
    jobs: HashMap<u32, (u8, [u8; 64])>,
}

impl SoftAsyncP256 {
    fn from_seed(seed: [u8; 32]) -> Self {
        let key = SigningKey::from_bytes(&seed.into()).expect("valid P-256 secret scalar");
        Self {
            key,
            next_id: 1,
            jobs: HashMap::new(),
        }
    }

    fn pkcs8_pem(&self) -> String {
        self.key
            .to_pkcs8_pem(p256::pkcs8::LineEnding::LF)
            .expect("pkcs8 pem")
            .to_string()
    }

    fn sign_prehash_raw64(&self, digest: &[u8; 32]) -> [u8; 64] {
        let sig: Signature = self
            .key
            .sign_prehash(digest)
            .expect("P-256 sign_prehash");
        let sig_norm = sig.normalize_s().unwrap_or(sig);
        let bytes = sig_norm.to_bytes();
        let mut out = [0u8; 64];
        out.copy_from_slice(&bytes);
        out
    }
}

impl AsyncP256Sign for SoftAsyncP256 {
    fn public_key_sec1(&self) -> [u8; 65] {
        let ep = self.key.verifying_key().to_encoded_point(false);
        let mut out = [0u8; 65];
        out.copy_from_slice(ep.as_bytes());
        out
    }

    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        let sig = self.sign_prehash_raw64(digest);
        let id = self.next_id;
        self.next_id += 1;
        // Require 1 Pending poll before returning Ready
        self.jobs.insert(id, (1, sig));
        Ok(JobId(id))
    }

    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        match self.jobs.get_mut(&id.0) {
            Some((rem, _)) if *rem > 0 => {
                *rem -= 1;
                CryptoPoll::Pending
            }
            Some(_) => {
                let (_, sig) = self.jobs.remove(&id.0).unwrap();
                CryptoPoll::Ready(Ok(sig))
            }
            None => CryptoPoll::Ready(Err(CryptoError::UnknownJob)),
        }
    }

    fn cancel_p256_sign(&mut self, id: JobId) {
        self.jobs.remove(&id.0);
    }
}

struct TestClock {
    start: Instant,
    unix_secs: Option<u64>,
}

impl TestClock {
    fn new(unix_secs: Option<u64>) -> Self {
        Self {
            start: Instant::now(),
            unix_secs,
        }
    }
}

impl Clock for TestClock {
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

/// Shared challenge store bridge between the sans-IO ACME client and our HTTP-01 server thread.
struct SharedChallengeStore(Arc<Mutex<SingleChallengeStore>>);

impl AcmeChallengeStore for SharedChallengeStore {
    fn set_http01(&mut self, token: &[u8], key_auth: &[u8]) {
        self.0.lock().unwrap().set_http01(token, key_auth);
    }
    fn clear_http01(&mut self) {
        self.0.lock().unwrap().clear_http01();
    }
    fn get_http01(&self, _token: &[u8]) -> Option<&[u8]> {
        None
    }
    fn set_alpn01_cert_der(&mut self, cert_der: &[u8]) {
        self.0.lock().unwrap().set_alpn01_cert_der(cert_der);
    }
    fn clear_alpn01_cert(&mut self) {
        self.0.lock().unwrap().clear_alpn01_cert();
    }
    fn get_alpn01_cert_der(&self) -> Option<&[u8]> {
        None
    }
}

// --- Minimal std HTTP/1.1 client for driving sans-IO AcmeHttpRequest ---

struct OwnedHttpResponse {
    status: u16,
    replay_nonce: Option<String>,
    location: Option<String>,
    retry_after_secs: Option<u64>,
    date_header: Option<String>,
    body: Vec<u8>,
}

fn execute_http(req: &AcmeHttpRequest) -> OwnedHttpResponse {
    let rest = req
        .url
        .strip_prefix("http://")
        .expect("local test CA uses http://");
    let (host_port, path) = match rest.find('/') {
        Some(idx) => (&rest[..idx], &rest[idx..]),
        None => (rest, "/"),
    };

    let mut stream = TcpStream::connect(host_port).expect("connect to mock CA");
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();

    let method = match req.method {
        HttpMethod::Get => "GET",
        HttpMethod::Head => "HEAD",
        HttpMethod::Post => "POST",
    };

    let mut wire = format!("{method} {path} HTTP/1.1\r\nHost: {host_port}\r\nConnection: close\r\n");
    if let Some(ct) = req.content_type {
        wire.push_str(&format!("Content-Type: {ct}\r\n"));
    }
    if let Some(acc) = req.accept {
        wire.push_str(&format!("Accept: {acc}\r\n"));
    }
    if !req.body.is_empty() || matches!(req.method, HttpMethod::Post) {
        wire.push_str(&format!("Content-Length: {}\r\n", req.body.len()));
    }
    wire.push_str("\r\n");

    stream.write_all(wire.as_bytes()).unwrap();
    if !req.body.is_empty() {
        stream.write_all(&req.body).unwrap();
    }
    stream.flush().unwrap();

    let mut raw = Vec::new();
    stream.read_to_end(&mut raw).unwrap();

    let hdr_end = raw
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .expect("HTTP header terminator");
    let hdr_str = std::str::from_utf8(&raw[..hdr_end]).unwrap();
    let mut body = raw[hdr_end + 4..].to_vec();

    let mut lines = hdr_str.lines();
    let status_line = lines.next().expect("status line");
    let status: u16 = status_line
        .split_whitespace()
        .nth(1)
        .unwrap()
        .parse()
        .unwrap();

    let mut replay_nonce = None;
    let mut location = None;
    let mut retry_after_secs = None;
    let mut date_header = None;
    let mut is_chunked = false;

    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            let k_low = k.trim().to_ascii_lowercase();
            let v_trim = v.trim();
            match k_low.as_str() {
                "replay-nonce" => replay_nonce = Some(v_trim.to_string()),
                "location" => location = Some(v_trim.to_string()),
                "retry-after" => retry_after_secs = v_trim.parse().ok(),
                "date" => date_header = Some(v_trim.to_string()),
                "transfer-encoding" if v_trim.to_ascii_lowercase().contains("chunked") => {
                    is_chunked = true;
                }
                _ => {}
            }
        }
    }

    if is_chunked {
        body = decode_chunked(&body);
    }

    OwnedHttpResponse {
        status,
        replay_nonce,
        location,
        retry_after_secs,
        date_header,
        body,
    }
}

fn decode_chunked(mut data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let Some(crlf) = data.windows(2).position(|w| w == b"\r\n") else {
            break;
        };
        let len_str = std::str::from_utf8(&data[..crlf])
            .unwrap()
            .split(';')
            .next()
            .unwrap()
            .trim();
        let len = usize::from_str_radix(len_str, 16).unwrap_or(0);
        data = &data[crlf + 2..];
        if len == 0 || data.len() < len {
            break;
        }
        out.extend_from_slice(&data[..len]);
        data = &data[len..];
        if data.starts_with(b"\r\n") {
            data = &data[2..];
        }
    }
    out
}

// --- Go mock CA process helper ---

struct MockCaProc {
    child: Child,
    base_url: String,
    bin_path: PathBuf,
}

impl Drop for MockCaProc {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = std::fs::remove_file(&self.bin_path);
    }
}

fn spawn_mock_ca(http01_port: u16, alpn01_port: u16, inject_bad_nonce: bool) -> MockCaProc {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let src = manifest_dir.join("tests/mock_ca/main.go");
    let pid = std::process::id();
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let bin_path = std::env::temp_dir().join(format!("acme_mock_ca_{pid}_{ts}"));

    let build = Command::new("go")
        .arg("build")
        .arg("-o")
        .arg(&bin_path)
        .arg(&src)
        .status()
        .expect("go build mock_ca");
    assert!(build.success(), "go build mock_ca failed");

    let mut cmd = Command::new(&bin_path);
    cmd.arg("-http01-port")
        .arg(http01_port.to_string())
        .arg("-alpn01-port")
        .arg(alpn01_port.to_string());
    if inject_bad_nonce {
        cmd.arg("-inject-bad-nonce");
    }
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .expect("spawn mock_ca");

    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    reader.read_line(&mut line).expect("read READY line");
    let base_url = line
        .trim()
        .strip_prefix("READY ")
        .expect("expected READY <url>")
        .to_string();

    MockCaProc {
        child,
        base_url,
        bin_path,
    }
}

/// Start a real HTTP-01 responder thread backed by `SingleChallengeStore`.
fn start_http01_server(store: Arc<Mutex<SingleChallengeStore>>) -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let store = Arc::clone(&store);
            thread::spawn(move || {
                let mut stream = stream;
                let mut buf = [0u8; 2048];
                if let Ok(n) = stream.read(&mut buf) {
                    let req = String::from_utf8_lossy(&buf[..n]);
                    let path = req
                        .lines()
                        .next()
                        .and_then(|l| l.split_whitespace().nth(1))
                        .unwrap_or("");
                    if let Some(tok) = path.strip_prefix("/.well-known/acme-challenge/") {
                        let guard = store.lock().unwrap();
                        if let Some(ka) = guard.get_http01(tok.as_bytes()) {
                            let resp = format!(
                                "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                                ka.len()
                            );
                            let _ = stream.write_all(resp.as_bytes());
                            let _ = stream.write_all(ka);
                            return;
                        }
                    }
                    let _ = stream.write_all(
                        b"HTTP/1.1 404 Not Found\r\nContent-Length: 9\r\nConnection: close\r\n\r\nNot Found",
                    );
                }
            });
        }
    });
    port
}

fn der_to_pem(label: &str, der: &[u8]) -> String {
    const STD: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut b64 = String::with_capacity((der.len() * 4).div_ceil(3) + 16);
    let mut i = 0;
    while i < der.len() {
        let b0 = der[i];
        let b1 = if i + 1 < der.len() { der[i + 1] } else { 0 };
        let b2 = if i + 2 < der.len() { der[i + 2] } else { 0 };
        let n = ((b0 as u32) << 16) | ((b1 as u32) << 8) | (b2 as u32);
        b64.push(STD[((n >> 18) & 0x3f) as usize] as char);
        b64.push(STD[((n >> 12) & 0x3f) as usize] as char);
        b64.push(if i + 1 < der.len() {
            STD[((n >> 6) & 0x3f) as usize] as char
        } else {
            '='
        });
        b64.push(if i + 2 < der.len() {
            STD[(n & 0x3f) as usize] as char
        } else {
            '='
        });
        i += 3;
    }
    let mut pem = format!("-----BEGIN {label}-----\n");
    for chunk in b64.as_bytes().chunks(64) {
        pem.push_str(std::str::from_utf8(chunk).unwrap());
        pem.push('\n');
    }
    pem.push_str(&format!("-----END {label}-----\n"));
    pem
}

fn drive_acme_http01(
    directory_url: String,
    domains: Vec<String>,
    account_signer: &mut SoftAsyncP256,
    leaf_signer: &mut SoftAsyncP256,
    challenges: &mut SharedChallengeStore,
    clock: &mut TestClock,
) -> IssuedCertificate {
    let sym = SoftSymCrypto;
    let mut client = AcmeClient::new(AcmeConfig {
        directory_url,
        domains,
        contact_email: Some("mailto:ops@baochip.test".to_string()),
        challenge_kind: ChallengeKind::Http01,
        account_url: None,
    });

    for _ in 0..200 {
        match client.poll(account_signer, leaf_signer, &sym, challenges, clock) {
            AcmeAction::SendHttp(req) => {
                let resp = execute_http(&req);
                client.on_http_response(
                    AcmeHttpResponse {
                        status: resp.status,
                        replay_nonce: resp.replay_nonce.as_deref(),
                        location: resp.location.as_deref(),
                        retry_after_secs: resp.retry_after_secs,
                        date_header: resp.date_header.as_deref(),
                        body: &resp.body,
                    },
                    account_signer,
                    leaf_signer,
                    &sym,
                    challenges,
                    clock,
                );
            }
            AcmeAction::WaitUntilMs(target) => {
                let now = clock.now_ms();
                if target > now {
                    // Cap sleep slightly faster in test while respecting target
                    thread::sleep(Duration::from_millis((target - now).min(120)));
                    // If still waiting, wait remainder
                    while clock.now_ms() < target {
                        thread::sleep(Duration::from_millis(20));
                    }
                }
            }
            AcmeAction::PendingCrypto => {
                // Cooperative yield for async P-256 hardware queue simulation
            }
            AcmeAction::Done(issued) => return issued,
            AcmeAction::Failed(err) => panic!("ACME HTTP-01 issuance failed: {err:?}"),
        }
    }
    panic!("ACME state machine exceeded max steps");
}

#[test]
fn e2e_acme_http01_issuance_openssl_verify_and_nvstore() {
    let shared_store = Arc::new(Mutex::new(SingleChallengeStore::new()));
    let http01_port = start_http01_server(Arc::clone(&shared_store));

    // Start Go strict RFC 8555 CA with badNonce injection enabled!
    let ca = spawn_mock_ca(http01_port, 0, true);

    let mut account_signer = SoftAsyncP256::from_seed([0x11; 32]);
    let mut leaf_signer = SoftAsyncP256::from_seed([0x22; 32]);
    let mut challenges = SharedChallengeStore(Arc::clone(&shared_store));
    // Start with NO wall-clock time to prove HTTP Date: fallback bootstraps clock!
    let mut clock = TestClock::new(None);

    let issued = drive_acme_http01(
        format!("{}/directory", ca.base_url),
        vec!["bao.example.test".to_string(), "www.bao.example.test".to_string()],
        &mut account_signer,
        &mut leaf_signer,
        &mut challenges,
        &mut clock,
    );

    // 1. Verify HTTP Date: fallback bootstrapped the clock automatically
    let synced_unix = clock
        .unix_time_secs()
        .expect("clock should have been bootstrapped from HTTP Date header");
    assert!(synced_unix > 1_700_000_000, "unexpected synced unix time: {synced_unix}");

    // 2. Verify issued certificate chain has leaf + CA root and valid parsed timestamps
    assert_eq!(issued.cert_chain_der.len(), 2, "expected leaf + CA root chain");
    assert!(!issued.account_url.is_empty());
    let (nb, na) = parse_x509_validity(&issued.cert_chain_der[0]).unwrap();
    assert_eq!(nb, issued.not_before_unix);
    assert_eq!(na, issued.not_after_unix);
    assert!(na > nb && (na - nb) >= 89 * 86_400);

    // 3. Verify issued leaf cert & chain using `/usr/bin/openssl x509` and `/usr/bin/openssl verify`!
    let tmp = std::env::temp_dir();
    let pid = std::process::id();
    let leaf_path = tmp.join(format!("bao_leaf_{pid}.pem"));
    let ca_path = tmp.join(format!("bao_ca_{pid}.pem"));
    std::fs::write(&leaf_path, der_to_pem("CERTIFICATE", &issued.cert_chain_der[0])).unwrap();
    std::fs::write(&ca_path, der_to_pem("CERTIFICATE", &issued.cert_chain_der[1])).unwrap();

    // 3a. OpenSSL chain verification against CA root
    let verify_out = Command::new("/usr/bin/openssl")
        .args(["verify", "-CAfile"])
        .arg(&ca_path)
        .arg(&leaf_path)
        .output()
        .expect("run openssl verify");
    assert!(
        verify_out.status.success(),
        "openssl verify failed: {}",
        String::from_utf8_lossy(&verify_out.stderr)
    );

    // 3b. OpenSSL x509 -text check for SANs and ECDSA P-256 public key match
    let text_out = Command::new("/usr/bin/openssl")
        .args(["x509", "-in"])
        .arg(&leaf_path)
        .args(["-noout", "-text"])
        .output()
        .expect("run openssl x509 -text");
    assert!(text_out.status.success());
    let cert_text = String::from_utf8_lossy(&text_out.stdout);
    assert!(cert_text.contains("DNS:bao.example.test"), "missing primary SAN:\n{cert_text}");
    assert!(cert_text.contains("DNS:www.bao.example.test"), "missing secondary SAN:\n{cert_text}");
    assert!(cert_text.contains("prime256v1"), "expected P-256 curve:\n{cert_text}");

    // 3c. Extract uncompressed SEC1 public key from leaf cert via openssl and compare byte-for-byte!
    let pub_out = Command::new("/usr/bin/openssl")
        .args(["x509", "-in"])
        .arg(&leaf_path)
        .args(["-noout", "-pubkey"])
        .output()
        .expect("extract pubkey");
    assert!(pub_out.status.success());
    let pub_path = tmp.join(format!("bao_pub_{pid}.pem"));
    std::fs::write(&pub_path, &pub_out.stdout).unwrap();
    let pub_der = Command::new("/usr/bin/openssl")
        .args(["pkey", "-pubin", "-in"])
        .arg(&pub_path)
        .args(["-outform", "DER"])
        .output()
        .expect("convert pubkey to DER");
    assert!(pub_der.status.success());
    // SPKI for P-256 ends with the exact 65-byte uncompressed SEC1 public key!
    let spki = &pub_der.stdout;
    assert!(spki.len() >= 65);
    assert_eq!(
        &spki[spki.len() - 65..],
        &leaf_signer.public_key_sec1(),
        "issued leaf certificate public key does not match our leaf P-256 key!"
    );

    let _ = std::fs::remove_file(&leaf_path);
    let _ = std::fs::remove_file(&ca_path);
    let _ = std::fs::remove_file(&pub_path);

    // 4. Persist issued cert bundle + account into DualSlotNvStore and test power-loss torn-write recovery!
    let layout = NvLayout::default_16k();
    let mut nv = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

    let bundle_v1 = StoredCertBundle {
        not_before_unix: issued.not_before_unix,
        not_after_unix: issued.not_after_unix,
        chain_der: issued.cert_chain_der.clone(),
    };
    let encoded_v1 = bundle_v1.encode();
    nv.store(SlotId::CertBundle, &encoded_v1).unwrap();

    let acct_blob = StoredAcmeAccount {
        account_url: issued.account_url.clone(),
    }
    .encode();
    nv.store(SlotId::AcmeAccount, &acct_blob).unwrap();

    // Simulate power loss mid-write of a renewed bundle v2 (halfway through payload & at header & at commit magic)
    let mut bundle_v2 = bundle_v1.clone();
    bundle_v2.not_after_unix += 86_400;
    let encoded_v2 = bundle_v2.encode();

    for cut in [
        0,
        4,
        20,
        24,
        encoded_v2.len() / 2,
        RECORD_OVERHEAD + encoded_v2.len() - 5,
        RECORD_OVERHEAD + encoded_v2.len() - 1,
    ] {
        let mut torn_flash = nv.flash().clone();
        torn_flash.fail_after_bytes = Some(cut);
        let mut torn_nv = DualSlotNvStore::new(torn_flash, layout).unwrap();
        assert_eq!(
            torn_nv.store(SlotId::CertBundle, &encoded_v2),
            Err(NvError::WriteFailed)
        );
        let mut scratch = vec![0u8; 6144];
        let n = torn_nv
            .load(SlotId::CertBundle, &mut scratch)
            .unwrap()
            .expect("v1 cert bundle must survive torn write");
        let recovered = StoredCertBundle::decode(&scratch[..n]).unwrap();
        assert_eq!(recovered, bundle_v1);
    }

    // Verify renewal scheduler says newly issued 90-day cert does NOT need renewal now,
    // and DOES need renewal at 60 days elapsed (2/3 lifetime / 30 days remaining).
    let sched = RenewalScheduler::new(RenewalPolicy::default());
    assert!(!sched.should_renew(Some(synced_unix), 0, Some((nb, na))));
    assert!(sched.should_renew(Some(na - 29 * 86_400), 0, Some((nb, na))));

    println!(
        "E2E HTTP-01 PASS: chain={} certs (leaf={} B, ca={} B), nv_bundle={} B, account_url={}",
        issued.cert_chain_der.len(),
        issued.cert_chain_der[0].len(),
        issued.cert_chain_der[1].len(),
        encoded_v1.len(),
        issued.account_url,
    );
}

#[test]
fn e2e_acme_tls_alpn01_issuance_and_der_size_audit() {
    let sym = SoftSymCrypto;
    let leaf_signer = SoftAsyncP256::from_seed([0x33; 32]);
    let leaf_pk = leaf_signer.public_key_sec1();

    // 1. Audit single-domain DER CSR size & verify cryptographically with `/usr/bin/openssl req -verify`!
    let csr_der = build_csr_sync(
        &leaf_pk,
        &["bao.example.com"],
        |d| sym.sha256(d),
        |dig| Ok::<_, ()>(leaf_signer.sign_prehash_raw64(dig)),
    )
    .unwrap();
    println!("Single-domain PKCS#10 DER CSR size: {} bytes", csr_der.len());
    assert!(csr_der.len() <= 245, "CSR unexpectedly large: {}", csr_der.len());

    let tmp = std::env::temp_dir();
    let pid = std::process::id();
    let csr_path = tmp.join(format!("bao_csr_{pid}.der"));
    std::fs::write(&csr_path, &csr_der).unwrap();
    let csr_out = Command::new("/usr/bin/openssl")
        .args(["req", "-inform", "DER", "-in"])
        .arg(&csr_path)
        .args(["-verify", "-noout", "-text"])
        .output()
        .expect("run openssl req -verify");
    let _ = std::fs::remove_file(&csr_path);
    assert!(
        csr_out.status.success(),
        "openssl req -verify failed: {}",
        String::from_utf8_lossy(&csr_out.stderr)
    );
    let csr_text = String::from_utf8_lossy(&csr_out.stdout);
    assert!(csr_text.contains("DNS:bao.example.com"));

    // 2. Audit TLS-ALPN-01 self-signed DER X.509 cert size & verify with `/usr/bin/openssl x509` + `verify`!
    let dummy_ka_digest = sym.sha256(b"test-token.test-thumbprint");
    let now_unix = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let alpn_der = build_alpn01_cert_sync(
        &leaf_pk,
        "bao.example.com",
        &dummy_ka_digest,
        now_unix,
        |d| sym.sha256(d),
        |dig| Ok::<_, ()>(leaf_signer.sign_prehash_raw64(dig)),
    )
    .unwrap();
    println!("TLS-ALPN-01 DER X.509 cert size: {} bytes", alpn_der.len());

    let alpn_path = tmp.join(format!("bao_alpn_{pid}.pem"));
    std::fs::write(&alpn_path, der_to_pem("CERTIFICATE", &alpn_der)).unwrap();
    let alpn_text_out = Command::new("/usr/bin/openssl")
        .args(["x509", "-in"])
        .arg(&alpn_path)
        .args(["-noout", "-text"])
        .output()
        .expect("openssl x509 alpn");
    assert!(alpn_text_out.status.success());
    let alpn_text = String::from_utf8_lossy(&alpn_text_out.stdout);
    assert!(
        alpn_text.contains("DNS:bao.example.com"),
        "missing SAN in ALPN cert:\n{alpn_text}"
    );
    assert!(
        alpn_text.contains("1.3.6.1.5.5.7.1.31: critical")
            || alpn_text.contains("acmeIdentifier: critical"),
        "missing critical acmeValidation-v1 OID:\n{alpn_text}"
    );
    // RFC 8737 Section 3 security check: standard verifier MUST reject unhandled critical acmeIdentifier,
    // while `-ignore_critical` verifies the cryptographic ECDSA P-256 self-signature!
    let alpn_strict = Command::new("/usr/bin/openssl")
        .args(["verify", "-CAfile"])
        .arg(&alpn_path)
        .arg(&alpn_path)
        .output()
        .expect("openssl verify strict");
    assert!(
        !alpn_strict.status.success()
            && String::from_utf8_lossy(&alpn_strict.stderr).contains("unhandled critical extension"),
        "RFC 8737 cert must be rejected as unhandled critical extension by standard verifiers"
    );
    let alpn_verify = Command::new("/usr/bin/openssl")
        .args(["verify", "-ignore_critical", "-CAfile"])
        .arg(&alpn_path)
        .arg(&alpn_path)
        .output()
        .expect("openssl verify alpn self-signed");
    let _ = std::fs::remove_file(&alpn_path);
    assert!(
        alpn_verify.status.success(),
        "openssl self-signature verify failed: {}",
        String::from_utf8_lossy(&alpn_verify.stderr)
    );

    // 3. LIVE E2E TLS-ALPN-01 issuance against Go mock CA using OpenSSL `s_server -alpn acme-tls/1`!
    // Pick a free port for the TLS-ALPN-01 responder
    let free_port = {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        l.local_addr().unwrap().port()
    };
    let ca = spawn_mock_ca(0, free_port, false);

    let mut account_signer = SoftAsyncP256::from_seed([0x44; 32]);
    let mut leaf_signer_live = SoftAsyncP256::from_seed([0x55; 32]);
    let mut challenges = SingleChallengeStore::new();
    let mut clock = TestClock::new(Some(now_unix));

    let mut client = AcmeClient::new(AcmeConfig {
        directory_url: format!("{}/directory", ca.base_url),
        domains: vec!["alpn.bao.test".to_string()],
        contact_email: None,
        challenge_kind: ChallengeKind::TlsAlpn01,
        account_url: None,
    });

    let mut s_server_child: Option<Child> = None;
    let live_cert_path = tmp.join(format!("bao_alpn_live_cert_{pid}.pem"));
    let live_key_path = tmp.join(format!("bao_alpn_live_key_{pid}.pem"));

    let mut issued_opt = None;
    for _ in 0..200 {
        match client.poll(&mut account_signer, &mut leaf_signer_live, &sym, &mut challenges, &clock) {
            AcmeAction::SendHttp(req) => {
                // Once AcmeClient installs the TLS-ALPN-01 cert into AcmeChallengeStore,
                // start `openssl s_server` serving it with ALPN `acme-tls/1` before triggering validation!
                if s_server_child.is_none() {
                    if let Some(der) = challenges.get_alpn01_cert_der() {
                        std::fs::write(&live_cert_path, der_to_pem("CERTIFICATE", der)).unwrap();
                        std::fs::write(&live_key_path, leaf_signer_live.pkcs8_pem()).unwrap();
                        let mut child = Command::new("/usr/bin/openssl")
                            .args([
                                "s_server",
                                "-accept",
                                &format!("127.0.0.1:{free_port}"),
                                "-cert",
                            ])
                            .arg(&live_cert_path)
                            .arg("-key")
                            .arg(&live_key_path)
                            .args(["-alpn", "acme-tls/1", "-WWW"])
                            .stdin(Stdio::null())
                            .stdout(Stdio::piped())
                            .stderr(Stdio::null())
                            .spawn()
                            .expect("spawn openssl s_server");
                        // Wait until OpenSSL prints "ACCEPT", then keep draining stdout to avoid SIGPIPE
                        if let Some(stdout) = child.stdout.take() {
                            let mut rdr = BufReader::new(stdout);
                            let mut line = String::new();
                            for _ in 0..10 {
                                line.clear();
                                if rdr.read_line(&mut line).unwrap_or(0) == 0 {
                                    break;
                                }
                                if line.trim() == "ACCEPT" {
                                    break;
                                }
                            }
                            thread::spawn(move || {
                                let mut sink = Vec::new();
                                let _ = rdr.read_to_end(&mut sink);
                            });
                        }
                        s_server_child = Some(child);
                    }
                }
                let resp = execute_http(&req);
                client.on_http_response(
                    AcmeHttpResponse {
                        status: resp.status,
                        replay_nonce: resp.replay_nonce.as_deref(),
                        location: resp.location.as_deref(),
                        retry_after_secs: resp.retry_after_secs,
                        date_header: resp.date_header.as_deref(),
                        body: &resp.body,
                    },
                    &account_signer,
                    &mut leaf_signer_live,
                    &sym,
                    &mut challenges,
                    &mut clock,
                );
            }
            AcmeAction::WaitUntilMs(target) => {
                while clock.now_ms() < target {
                    thread::sleep(Duration::from_millis(20));
                }
            }
            AcmeAction::PendingCrypto => {}
            AcmeAction::Done(issued) => {
                issued_opt = Some(issued);
                break;
            }
            AcmeAction::Failed(err) => panic!("ACME TLS-ALPN-01 issuance failed: {err:?}"),
        }
    }

    if let Some(mut c) = s_server_child {
        let _ = c.kill();
        let _ = c.wait();
    }
    let _ = std::fs::remove_file(&live_cert_path);
    let _ = std::fs::remove_file(&live_key_path);

    let issued = issued_opt.expect("expected issued cert from TLS-ALPN-01");
    assert_eq!(issued.cert_chain_der.len(), 2);
    println!(
        "E2E TLS-ALPN-01 PASS: issued leaf={} B, ca={} B",
        issued.cert_chain_der[0].len(),
        issued.cert_chain_der[1].len()
    );
}

#[test]
fn sntp_v4_and_http_date_clock_sync() {
    let cookie = [0xde, 0xad, 0xbe, 0xef, 0x01, 0x02, 0x03, 0x04];
    let req = build_request(cookie);
    assert_eq!(req.len(), SNTP_PACKET_LEN);

    let mut reply = [0u8; 48];
    reply[0] = 0x24; // LI=0, VN=4, Mode=4 (Server)
    reply[1] = 1; // Stratum 1
    reply[24..32].copy_from_slice(&cookie);
    let unix_target = 1_798_264_284u64; // 2026-12-26T05:51:24Z
    let ntp_secs = (unix_target + NTP_UNIX_EPOCH_DELTA) as u32;
    reply[40..44].copy_from_slice(&ntp_secs.to_be_bytes());
    reply[44..48].copy_from_slice(&0x4000_0000u32.to_be_bytes()); // .250s

    let mut clock = TestClock::new(None);
    let ts = sync_clock_from_sntp(&mut clock, &reply, Some(cookie)).unwrap();
    assert_eq!(ts.unix_secs, unix_target);
    assert_eq!(ts.subsec_millis, 250);
    assert_eq!(clock.unix_time_secs(), Some(unix_target));

    // Also verify HTTP Date: parser matches exact same timestamp
    assert_eq!(
        parse_http_date("Sat, 26 Dec 2026 05:51:24 GMT").unwrap(),
        unix_target
    );
    assert!(parse_response(&reply[..47], None).is_err());
}

fn poll_until_http(
    client: &mut AcmeClient,
    acct: &mut SoftAsyncP256,
    leaf: &mut SoftAsyncP256,
    sym: &SoftSymCrypto,
    challenges: &mut SingleChallengeStore,
    clock: &TestClock,
) -> AcmeAction {
    for _ in 0..32 {
        match client.poll(acct, leaf, sym, challenges, clock) {
            AcmeAction::PendingCrypto => continue,
            other => return other,
        }
    }
    panic!("poll_until_http exceeded steps");
}

fn drive_to_new_order_response(
    challenge_kind: ChallengeKind,
    domains: Vec<String>,
    dir_url: &str,
    acct: &mut SoftAsyncP256,
    leaf: &mut SoftAsyncP256,
    sym: &SoftSymCrypto,
    challenges: &mut SingleChallengeStore,
    clock: &mut TestClock,
) -> AcmeClient {
    let base = dir_url.strip_suffix("/directory").unwrap();
    let mut client = AcmeClient::new(AcmeConfig {
        directory_url: dir_url.to_string(),
        domains,
        contact_email: None,
        challenge_kind,
        account_url: Some(format!("{base}/acct/1")),
    });
    // 1. GET /directory
    assert!(matches!(
        poll_until_http(&mut client, acct, leaf, sym, challenges, clock),
        AcmeAction::SendHttp(_)
    ));
    let dir_body = format!(
        r#"{{"newNonce":"{base}/new-nonce","newAccount":"{base}/new-acct","newOrder":"{base}/new-order"}}"#
    );
    client.on_http_response(
        AcmeHttpResponse {
            status: 200,
            replay_nonce: None,
            location: None,
            retry_after_secs: None,
            date_header: Some("Sat, 26 Dec 2026 05:51:24 GMT"),
            body: dir_body.as_bytes(),
        },
        acct,
        leaf,
        sym,
        challenges,
        clock,
    );
    // 2. HEAD /new-nonce
    assert!(matches!(
        poll_until_http(&mut client, acct, leaf, sym, challenges, clock),
        AcmeAction::SendHttp(_)
    ));
    client.on_http_response(
        AcmeHttpResponse {
            status: 200,
            replay_nonce: Some("nonce-1"),
            location: None,
            retry_after_secs: None,
            date_header: None,
            body: b"",
        },
        acct,
        leaf,
        sym,
        challenges,
        clock,
    );
    // 3. POST /new-order
    assert!(matches!(
        poll_until_http(&mut client, acct, leaf, sym, challenges, clock),
        AcmeAction::SendHttp(_)
    ));
    client
}

#[test]
fn xaud02_01_rejects_mismatched_leaf_spki_and_oversized_cert_chain() {
    let sym = SoftSymCrypto;
    let mut acct = SoftAsyncP256::from_seed([0x11; 32]);
    let mut leaf = SoftAsyncP256::from_seed([0x22; 32]);
    let other_leaf = SoftAsyncP256::from_seed([0x99; 32]);
    let mut challenges = SingleChallengeStore::new();
    let mut clock = TestClock::new(Some(1_798_264_284));

    let base = "https://acme.example.org";
    let dir_url = format!("{base}/directory");

    // Helper: reach DownloadCert state with an already-valid order.
    let reach_download = |acct: &mut SoftAsyncP256,
                          leaf: &mut SoftAsyncP256,
                          challenges: &mut SingleChallengeStore,
                          clock: &mut TestClock| {
        let mut client = drive_to_new_order_response(
            ChallengeKind::TlsAlpn01,
            vec!["bao.example.org".into()],
            &dir_url,
            acct,
            leaf,
            &sym,
            challenges,
            clock,
        );
        let order_body = format!(
            r#"{{"status":"valid","authorizations":[],"finalize":"{base}/fin/1","certificate":"{base}/cert/1"}}"#
        );
        client.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("nonce-2"),
                location: Some(&format!("{base}/order/1")),
                retry_after_secs: None,
                date_header: None,
                body: order_body.as_bytes(),
            },
            acct,
            leaf,
            &sym,
            challenges,
            clock,
        );
        assert!(matches!(
            poll_until_http(&mut client, acct, leaf, &sym, challenges, clock),
            AcmeAction::SendHttp(_)
        ));
        client
    };

    // Case A: Downloaded leaf cert carries `other_leaf`'s SPKI (mismatch!) -> MUST fail!
    let mut client = reach_download(&mut acct, &mut leaf, &mut challenges, &mut clock);
    let wrong_cert_der = build_alpn01_cert_sync(
        &other_leaf.public_key_sec1(),
        "bao.example.org",
        &[0xaa; 32],
        1_798_264_284,
        |d| sym.sha256(d),
        |dig| Ok::<_, ()>(other_leaf.sign_prehash_raw64(dig)),
    )
    .unwrap();
    let wrong_pem = der_to_pem("CERTIFICATE", &wrong_cert_der);
    client.on_http_response(
        AcmeHttpResponse {
            status: 200,
            replay_nonce: Some("nonce-3"),
            location: None,
            retry_after_secs: None,
            date_header: None,
            body: wrong_pem.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    assert_eq!(
        client.poll(&mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::Failed(AcmeError::Der(DerError::InvalidPublicKey))
    );

    // Case B: Chain of 5 certs (> MAX_ISSUED_CERT_CHAIN_LEN = 4) -> MUST fail!
    let mut client = reach_download(&mut acct, &mut leaf, &mut challenges, &mut clock);
    let good_cert_der = build_alpn01_cert_sync(
        &leaf.public_key_sec1(),
        "bao.example.org",
        &[0xbb; 32],
        1_798_264_284,
        |d| sym.sha256(d),
        |dig| Ok::<_, ()>(leaf.sign_prehash_raw64(dig)),
    )
    .unwrap();
    let single_pem = der_to_pem("CERTIFICATE", &good_cert_der);
    let five_pem = single_pem.repeat(5);
    client.on_http_response(
        AcmeHttpResponse {
            status: 200,
            replay_nonce: Some("nonce-4"),
            location: None,
            retry_after_secs: None,
            date_header: None,
            body: five_pem.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    assert_eq!(
        client.poll(&mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::Failed(AcmeError::Der(DerError::InvalidPem))
    );
}

#[test]
fn xaud02_04_and_07_authz_caps_token_validation_origin_pinning_and_retry_cap() {
    let sym = SoftSymCrypto;
    let mut acct = SoftAsyncP256::from_seed([0x11; 32]);
    let mut leaf = SoftAsyncP256::from_seed([0x22; 32]);
    let mut challenges = SingleChallengeStore::new();
    let mut clock = TestClock::new(Some(1_798_264_284));
    let base = "https://acme.example.org";
    let dir_url = format!("{base}/directory");

    // 1. XAUD-02-04: > 8 authorizations rejected in NewOrder.
    let mut client = drive_to_new_order_response(
        ChallengeKind::TlsAlpn01,
        vec!["bao.example.org".into()],
        &dir_url,
        &mut acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    let authzs: Vec<String> = (0..9).map(|i| format!("\"{base}/authz/{i}\"")).collect();
    let big_order = format!(
        r#"{{"status":"pending","authorizations":[{}],"finalize":"{base}/fin/1"}}"#,
        authzs.join(",")
    );
    client.on_http_response(
        AcmeHttpResponse {
            status: 201,
            replay_nonce: Some("nonce-2"),
            location: Some(&format!("{base}/order/1")),
            retry_after_secs: None,
            date_header: None,
            body: big_order.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    assert_eq!(
        client.poll(&mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::Failed(AcmeError::BadOrder)
    );

    // 2. XAUD-02-04: Untrusted identifier.value (not in config.domains) or non-dns identifier
    //    MUST fail with BadAuthz without arming TLS-ALPN-01!
    for bad_authz in [
        format!(
            r#"{{"status":"pending","identifier":{{"type":"dns","value":"evil.attacker.org"}},"challenges":[{{"type":"tls-alpn-01","url":"{base}/ch/1","token":"ValidToken1234567890"}}]}} "#
        ),
        format!(
            r#"{{"status":"pending","identifier":{{"type":"ip","value":"bao.example.org"}},"challenges":[{{"type":"tls-alpn-01","url":"{base}/ch/1","token":"ValidToken1234567890"}}]}} "#
        ),
    ] {
        let mut client = drive_to_new_order_response(
            ChallengeKind::TlsAlpn01,
            vec!["bao.example.org".into()],
            &dir_url,
            &mut acct,
            &mut leaf,
            &sym,
            &mut challenges,
            &mut clock,
        );
        let ord = format!(
            r#"{{"status":"pending","authorizations":["{base}/authz/1"],"finalize":"{base}/fin/1"}}"#
        );
        client.on_http_response(
            AcmeHttpResponse {
                status: 201,
                replay_nonce: Some("nonce-2"),
                location: Some(&format!("{base}/order/1")),
                retry_after_secs: None,
                date_header: None,
                body: ord.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut challenges,
            &mut clock,
        );
        assert!(matches!(
            poll_until_http(&mut client, &mut acct, &mut leaf, &sym, &mut challenges, &clock),
            AcmeAction::SendHttp(_)
        ));
        client.on_http_response(
            AcmeHttpResponse {
                status: 200,
                replay_nonce: Some("nonce-3"),
                location: None,
                retry_after_secs: None,
                date_header: None,
                body: bad_authz.as_bytes(),
            },
            &acct,
            &mut leaf,
            &sym,
            &mut challenges,
            &mut clock,
        );
        assert_eq!(
            client.poll(&mut acct, &mut leaf, &sym, &mut challenges, &clock),
            AcmeAction::Failed(AcmeError::BadAuthz)
        );
        assert!(challenges.get_alpn01_cert_der().is_none());
    }

    // 3. XAUD-02-04: Malformed token (path traversal `../`) MUST fail with Der(InvalidLength)!
    let mut client = drive_to_new_order_response(
        ChallengeKind::Http01,
        vec!["bao.example.org".into()],
        &dir_url,
        &mut acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    let ord = format!(
        r#"{{"status":"pending","authorizations":["{base}/authz/1"],"finalize":"{base}/fin/1"}}"#
    );
    client.on_http_response(
        AcmeHttpResponse {
            status: 201,
            replay_nonce: Some("nonce-2"),
            location: Some(&format!("{base}/order/1")),
            retry_after_secs: None,
            date_header: None,
            body: ord.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    assert!(matches!(
        poll_until_http(&mut client, &mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::SendHttp(_)
    ));
    let bad_tok_authz = format!(
        r#"{{"status":"pending","identifier":{{"type":"dns","value":"bao.example.org"}},"challenges":[{{"type":"http-01","url":"{base}/ch/1","token":"../../etc/passwd"}}]}} "#
    );
    client.on_http_response(
        AcmeHttpResponse {
            status: 200,
            replay_nonce: Some("nonce-3"),
            location: None,
            retry_after_secs: None,
            date_header: None,
            body: bad_tok_authz.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    assert_eq!(
        client.poll(&mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::Failed(AcmeError::Der(DerError::InvalidLength))
    );

    // 4. XAUD-02-07: Non-HTTPS or cross-origin challenge URL rejected inside AcmeClient!
    let mut client = drive_to_new_order_response(
        ChallengeKind::Http01,
        vec!["bao.example.org".into()],
        &dir_url,
        &mut acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    let downgrade_ord = r#"{"status":"pending","authorizations":["http://acme.example.org/authz/1"],"finalize":"https://acme.example.org/fin/1"}"#;
    client.on_http_response(
        AcmeHttpResponse {
            status: 201,
            replay_nonce: Some("nonce-2"),
            location: Some(&format!("{base}/order/1")),
            retry_after_secs: None,
            date_header: None,
            body: downgrade_ord.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    assert_eq!(
        client.poll(&mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::Failed(AcmeError::OriginMismatch)
    );

    // 5. XAUD-02-07: Hostile Retry-After (10 years) MUST be clamped to <= MAX_RETRY_AFTER_SECS!
    let mut client = drive_to_new_order_response(
        ChallengeKind::Http01,
        vec!["bao.example.org".into()],
        &dir_url,
        &mut acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    let ord = format!(
        r#"{{"status":"pending","authorizations":["{base}/authz/1"],"finalize":"{base}/fin/1"}}"#
    );
    client.on_http_response(
        AcmeHttpResponse {
            status: 201,
            replay_nonce: Some("nonce-2"),
            location: Some(&format!("{base}/order/1")),
            retry_after_secs: None,
            date_header: None,
            body: ord.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    assert!(matches!(
        poll_until_http(&mut client, &mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::SendHttp(_)
    ));
    let good_authz = format!(
        r#"{{"status":"pending","identifier":{{"type":"dns","value":"bao.example.org"}},"challenges":[{{"type":"http-01","url":"{base}/ch/1","token":"ValidToken_1234567890"}}]}} "#
    );
    client.on_http_response(
        AcmeHttpResponse {
            status: 200,
            replay_nonce: Some("nonce-3"),
            location: None,
            retry_after_secs: None,
            date_header: None,
            body: good_authz.as_bytes(),
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    // Trigger challenge POST
    assert!(matches!(
        poll_until_http(&mut client, &mut acct, &mut leaf, &sym, &mut challenges, &clock),
        AcmeAction::SendHttp(_)
    ));
    let before_ms = clock.now_ms();
    client.on_http_response(
        AcmeHttpResponse {
            status: 200,
            replay_nonce: Some("nonce-4"),
            location: None,
            retry_after_secs: Some(315_360_000), // 10 years!
            date_header: None,
            body: br#"{"status":"processing"}"#,
        },
        &acct,
        &mut leaf,
        &sym,
        &mut challenges,
        &mut clock,
    );
    let wake_ms = match client.poll(&mut acct, &mut leaf, &sym, &mut challenges, &clock) {
        AcmeAction::WaitUntilMs(ms) => ms,
        other => panic!("expected WaitUntilMs, got {other:?}"),
    };
    let delta_ms = wake_ms.saturating_sub(before_ms);
    assert!(
        delta_ms <= MAX_RETRY_AFTER_SECS * 1000 + 50,
        "Retry-After was NOT clamped! delta_ms={delta_ms}"
    );

    // 6. XAUD-02-12: StoredAcmeAccount::try_encode rejects > u16::MAX url.
    let huge_acct = StoredAcmeAccount {
        account_url: "a".repeat(70_000),
    };
    assert_eq!(huge_acct.try_encode(), Err(NvError::BufferTooSmall));
}
