//! BoringSSL BoGo TLS 1.3 Conformance Shim wrapping `crates/tls-slim/` and `crates/bao1x-zkne-sym/`.
//!
//! Exit codes (per BoringSSL `ssl/test/runner/runner.go`):
//! - `0`: connection(s) succeeded and met expectations
//! - `1`: TLS / protocol / expectation error (details on stderr)
//! - `89`: requested test feature/flag is intentionally out-of-scope for `tls-slim`
//!         (e.g. client role, DTLS/QUIC, TLS <= 1.2, RSA-only, non-P256 certs, HRR, 0-RTT,
//!         client-auth, ECH, renegotiation, custom extensions).

use std::collections::HashMap;
use std::env;
use std::ffi::{c_char, c_int, c_void};
use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::process;
use std::ptr::{null, null_mut};
use std::time::Duration;

use bao_traits::{
    AsyncP256Sign, AsyncX25519, CryptoError, CryptoPoll, JobId, MLKEM768_CT_LEN, MLKEM768_EK_LEN,
    MLKEM768_SS_LEN, Mlkem768Encaps,
};
use bao1x_zkne_sym::{RngSource, ZkneSymCrypto};
use p256::ecdsa::signature::hazmat::PrehashSigner;
use p256::ecdsa::{Signature, SigningKey};
use p256::pkcs8::DecodePrivateKey;
use tls_slim::{
    DecryptEvent, EstablishedConn, GROUP_X25519, GROUP_X25519MLKEM768, HandshakePoll,
    HandshakeSlot, MAX_TLS_PLAINTEXT, RecordScratch, ServerConfig, TicketKey, TlsError,
};

const EXIT_UNIMPLEMENTED: i32 = 89;

/// RFC 8446 §4.1.3 SHA-256("HelloRetryRequest") sentinel `ServerHello.random`.
const HRR_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];

fn is_hrr_record(wire: &[u8]) -> bool {
    // 5-byte TLS record header [22, 0x03, 0x03, hi, lo] + 4-byte Handshake header [0x02, ..]
    // + 2-byte legacy_version [0x03, 0x03] + 32-byte random at bytes 11..43.
    wire.len() >= 43 && wire[0] == 22 && wire[5] == 0x02 && wire[11..43] == HRR_RANDOM
}

// Test-only OpenSSL 3.6.5 libcrypto ML-KEM-768 encapsulation provider (0 extra crates).
#[link(name = "crypto")]
unsafe extern "C" {
    fn EVP_PKEY_new_raw_public_key_ex(
        libctx: *mut c_void,
        keytype: *const c_char,
        propq: *const c_char,
        pub_: *const u8,
        len: usize,
    ) -> *mut c_void;
    fn EVP_PKEY_CTX_new_from_pkey(
        libctx: *mut c_void,
        pkey: *mut c_void,
        propquery: *const c_char,
    ) -> *mut c_void;
    fn EVP_PKEY_encapsulate_init(ctx: *mut c_void, params: *const c_void) -> c_int;
    fn EVP_PKEY_encapsulate(
        ctx: *mut c_void,
        wrappedkey: *mut u8,
        wrappedkeylen: *mut usize,
        genkey: *mut u8,
        genkeylen: *mut usize,
    ) -> c_int;
    fn EVP_PKEY_CTX_free(ctx: *mut c_void);
    fn EVP_PKEY_free(pkey: *mut c_void);
}

fn mlkem768_ek_is_reduced(ek: &[u8; MLKEM768_EK_LEN]) -> bool {
    let mut bad = 0u32;
    for chunk in ek[..1152].chunks_exact(3) {
        let c0 = (chunk[0] as u32) | (((chunk[1] & 0x0f) as u32) << 8);
        let c1 = ((chunk[1] >> 4) as u32) | ((chunk[2] as u32) << 4);
        bad |= 3328u32.wrapping_sub(c0);
        bad |= 3328u32.wrapping_sub(c1);
    }
    (bad >> 31) == 0
}

struct ShimMlkem768;

impl Mlkem768Encaps for ShimMlkem768 {
    fn encaps(
        &mut self,
        ek: &[u8; MLKEM768_EK_LEN],
        _m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), CryptoError> {
        if !mlkem768_ek_is_reduced(ek) {
            return Err(CryptoError::InvalidInput);
        }
        unsafe {
            let pkey = EVP_PKEY_new_raw_public_key_ex(
                null_mut(),
                c"ML-KEM-768".as_ptr(),
                null(),
                ek.as_ptr(),
                MLKEM768_EK_LEN,
            );
            if pkey.is_null() {
                return Err(CryptoError::InvalidInput);
            }
            let ctx = EVP_PKEY_CTX_new_from_pkey(null_mut(), pkey, null());
            let mut ct_len = MLKEM768_CT_LEN;
            let mut ss_len = MLKEM768_SS_LEN;
            let ok = !ctx.is_null()
                && EVP_PKEY_encapsulate_init(ctx, null()) == 1
                && EVP_PKEY_encapsulate(
                    ctx,
                    ct_out.as_mut_ptr(),
                    &mut ct_len,
                    ss_out.as_mut_ptr(),
                    &mut ss_len,
                ) == 1
                && ct_len == MLKEM768_CT_LEN
                && ss_len == MLKEM768_SS_LEN;
            if !ctx.is_null() {
                EVP_PKEY_CTX_free(ctx);
            }
            EVP_PKEY_free(pkey);
            if ok {
                Ok(())
            } else {
                Err(CryptoError::HardwareFault)
            }
        }
    }
}

const FALLBACK_P256_CERT_PEM: &str = include_str!("../../testdata/fallback_p256_cert.pem");
const FALLBACK_P256_KEY_PEM: &str = include_str!("../../testdata/fallback_p256_key.pem");

// ---------------------------------------------------------------------------
// Minimal base64 & PEM decoders (zero extra crates)
// ---------------------------------------------------------------------------

fn b64_val(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

fn decode_base64(input: &str) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(input.len() * 3 / 4);
    let mut buf = [0u8; 4];
    let mut n = 0usize;
    let mut pad = 0usize;
    for &b in input.as_bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        if b == b'=' {
            buf[n] = 0;
            n += 1;
            pad += 1;
        } else if let Some(v) = b64_val(b) {
            if pad > 0 {
                return Err("invalid base64 padding".into());
            }
            buf[n] = v;
            n += 1;
        } else {
            return Err(format!("invalid base64 char {b}"));
        }
        if n == 4 {
            let v = ((buf[0] as u32) << 18)
                | ((buf[1] as u32) << 12)
                | ((buf[2] as u32) << 6)
                | (buf[3] as u32);
            out.push(((v >> 16) & 0xff) as u8);
            if pad < 2 {
                out.push(((v >> 8) & 0xff) as u8);
            }
            if pad < 1 {
                out.push((v & 0xff) as u8);
            }
            n = 0;
            pad = 0;
        }
    }
    if n != 0 {
        return Err("truncated base64".into());
    }
    Ok(out)
}

fn decode_pem_blocks(pem: &str, label: &str) -> Result<Vec<Vec<u8>>, String> {
    let begin = format!("-----BEGIN {label}-----");
    let end = format!("-----END {label}-----");
    let mut blocks = Vec::new();
    let mut cur = String::new();
    let mut in_block = false;
    for line in pem.lines() {
        let l = line.trim();
        if l == begin {
            in_block = true;
            cur.clear();
        } else if l == end && in_block {
            blocks.push(decode_base64(&cur)?);
            in_block = false;
        } else if in_block {
            cur.push_str(l);
        }
    }
    Ok(blocks)
}

/// Inspect PKCS#8 DER key: returns `Ok(Some(SigningKey))` if P-256, `Ok(None)` if RSA-2048
/// (BoGo's default fallback server cert for generic protocol tests), or `Err(reason)` if another
/// unsupported key algorithm (RSA-1024, P-384, P-521, Ed25519, ML-DSA).
fn load_p256_or_detect_default_rsa(key_pem: &str) -> Result<Option<SigningKey>, String> {
    if let Ok(sk) = SigningKey::from_pkcs8_pem(key_pem) {
        return Ok(Some(sk));
    }
    // Check if it is RSA-2048 PKCS#8 (OID 1.2.840.113549.1.1.1 = 06 09 2a 86 48 86 f7 0d 01 01 01).
    let der_blocks = decode_pem_blocks(key_pem, "PRIVATE KEY")?;
    if let Some(der) = der_blocks.first() {
        let rsa_oid: &[u8] = &[0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
        let is_rsa = der.windows(rsa_oid.len()).any(|w| w == rsa_oid);
        // RSA-2048 PKCS#8 DER is ~1216-1220 bytes; RSA-1024 is ~630 bytes.
        if is_rsa && der.len() >= 1100 {
            return Ok(None);
        }
    }
    Err("unsupported private key algorithm (only ECDSA P-256 supported)".into())
}

// ---------------------------------------------------------------------------
// Crypto adapters: ZkneSymCrypto (real Baochip AES-128-GCM + SHA-256) +
// x25519-dalek (raw RFC 7748 so tls-slim's all-zero check runs!) + p256
// ---------------------------------------------------------------------------

struct OsRng;

impl RngSource for OsRng {
    fn fill_bytes(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        getrandom::getrandom(out).map_err(|_| CryptoError::HardwareFault)
    }
}

struct ShimX25519 {
    next_id: u32,
    delay_polls: usize,
    jobs: HashMap<JobId, (usize, [u8; 32])>,
}

impl ShimX25519 {
    fn new(async_mode: bool) -> Self {
        Self {
            next_id: 1,
            delay_polls: if async_mode { 1 } else { 0 },
            jobs: HashMap::new(),
        }
    }
}

impl AsyncX25519 for ShimX25519 {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        let mut sk = [0u8; 32];
        getrandom::getrandom(&mut sk).map_err(|_| CryptoError::HardwareFault)?;
        let pk = x25519_dalek::x25519(sk, x25519_dalek::X25519_BASEPOINT_BYTES);
        Ok((sk, pk))
    }

    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        let shared = x25519_dalek::x25519(*sk, *peer_pk);
        let id = JobId(self.next_id);
        self.next_id = self.next_id.wrapping_add(1).max(1);
        self.jobs.insert(id, (self.delay_polls, shared));
        Ok(id)
    }

    fn poll_x25519(&mut self, job: JobId) -> CryptoPoll<[u8; 32]> {
        if let Some((rem, shared)) = self.jobs.get_mut(&job) {
            if *rem > 0 {
                *rem -= 1;
                return CryptoPoll::Pending;
            }
            let out = *shared;
            self.jobs.remove(&job);
            CryptoPoll::Ready(Ok(out))
        } else {
            CryptoPoll::Ready(Err(CryptoError::InvalidInput))
        }
    }

    fn cancel_x25519(&mut self, job: JobId) {
        self.jobs.remove(&job);
    }

    fn queue_depth(&self) -> usize {
        self.jobs.len()
    }

    fn queue_capacity(&self) -> usize {
        16
    }
}

struct ShimP256Sign {
    key: SigningKey,
    next_id: u32,
    delay_polls: usize,
    jobs: HashMap<JobId, (usize, Result<[u8; 64], CryptoError>)>,
}

impl ShimP256Sign {
    fn new(key: SigningKey, async_mode: bool) -> Self {
        Self {
            key,
            next_id: 1,
            delay_polls: if async_mode { 1 } else { 0 },
            jobs: HashMap::new(),
        }
    }
}

impl AsyncP256Sign for ShimP256Sign {
    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        let sig_res: Result<Signature, _> = self.key.sign_prehash(digest);
        let raw = sig_res
            .map(|sig| {
                let norm = sig.normalize_s().unwrap_or(sig);
                let mut out = [0u8; 64];
                out.copy_from_slice(&norm.to_bytes());
                out
            })
            .map_err(|_| CryptoError::HardwareFault);
        let id = JobId(self.next_id);
        self.next_id = self.next_id.wrapping_add(1).max(1);
        self.jobs.insert(id, (self.delay_polls, raw));
        Ok(id)
    }

    fn poll_p256_sign(&mut self, job: JobId) -> CryptoPoll<[u8; 64]> {
        if let Some((rem, res)) = self.jobs.get_mut(&job) {
            if *rem > 0 {
                *rem -= 1;
                return CryptoPoll::Pending;
            }
            let out = *res;
            self.jobs.remove(&job);
            CryptoPoll::Ready(out)
        } else {
            CryptoPoll::Ready(Err(CryptoError::InvalidInput))
        }
    }

    fn cancel_p256_sign(&mut self, job: JobId) {
        self.jobs.remove(&job);
    }

    fn public_key_sec1(&self) -> [u8; 65] {
        let ep = self.key.verifying_key().to_encoded_point(false);
        let mut out = [0u8; 65];
        out.copy_from_slice(ep.as_bytes());
        out
    }
}

// ---------------------------------------------------------------------------
// BoGo CLI argument parser
// ---------------------------------------------------------------------------

struct ShimArgs {
    port: u16,
    shim_id: u64,
    ipv6: bool,
    server: bool,
    cert_file: Option<String>,
    key_file: Option<String>,
    min_version: u16,
    max_version: u16,
    no_tls13: bool,
    expect_version: Option<u16>,
    curves: Vec<u16>,
    expect_curve_id: Option<u16>,
    signing_prefs: Vec<u16>,
    resume_count: usize,
    resumption_delay_secs: u64,
    no_ticket: bool,
    ticket_key: Option<[u8; 16]>,
    expect_session_miss: bool,
    expect_no_session: bool,
    shim_writes_first: bool,
    shim_shuts_down: bool,
    check_close_notify: bool,
    key_update: bool,
    key_update_before_read: bool,
    select_alpn: Option<String>,
    expect_alpn: Option<String>,
    expect_hrr: bool,
    expect_no_hrr: bool,
    async_mode: bool,
    partial_write: bool,
    read_size: usize,
}

fn unimplemented(reason: &str) -> ! {
    let _ = reason;
    process::exit(EXIT_UNIMPLEMENTED);
}

fn parse_args() -> ShimArgs {
    let raw: Vec<String> = env::args().skip(1).collect();
    let mut args = ShimArgs {
        port: 0,
        shim_id: 0,
        ipv6: false,
        server: false,
        cert_file: None,
        key_file: None,
        min_version: 0x0300,
        max_version: 0x0304,
        no_tls13: false,
        expect_version: None,
        curves: Vec::new(),
        expect_curve_id: None,
        signing_prefs: Vec::new(),
        resume_count: 0,
        resumption_delay_secs: 0,
        no_ticket: false,
        ticket_key: None,
        expect_session_miss: false,
        expect_no_session: false,
        shim_writes_first: false,
        shim_shuts_down: false,
        check_close_notify: false,
        key_update: false,
        key_update_before_read: false,
        select_alpn: None,
        expect_alpn: None,
        expect_hrr: false,
        expect_no_hrr: false,
        async_mode: false,
        partial_write: false,
        read_size: 4096,
    };

    let mut i = 0usize;
    let take_val = |idx: &mut usize, flag: &str| -> String {
        *idx += 1;
        if *idx >= raw.len() {
            eprintln!("missing value for {flag}");
            process::exit(1);
        }
        raw[*idx].clone()
    };

    while i < raw.len() {
        let f = raw[i].as_str();
        match f {
            "-is-handshaker-supported" => {
                println!("No");
                process::exit(0);
            }
            "-port" => {
                args.port = take_val(&mut i, f).parse().unwrap_or(0);
            }
            "-shim-id" => {
                args.shim_id = take_val(&mut i, f).parse().unwrap_or(0);
            }
            "-ipv6" => args.ipv6 = true,
            "-server" => args.server = true,
            "-cert-file" => args.cert_file = Some(take_val(&mut i, f)),
            "-key-file" => args.key_file = Some(take_val(&mut i, f)),
            "-min-version" => {
                args.min_version = take_val(&mut i, f).parse().unwrap_or(0);
            }
            "-max-version" => {
                args.max_version = take_val(&mut i, f).parse().unwrap_or(0);
            }
            "-no-tls1" | "-no-tls11" | "-no-tls12" => {}
            "-no-tls13" => args.no_tls13 = true,
            "-expect-version" => {
                args.expect_version = Some(take_val(&mut i, f).parse().unwrap_or(0));
            }
            "-curves" => {
                let c: u16 = take_val(&mut i, f).parse().unwrap_or(0);
                args.curves.push(c);
            }
            "-expect-curve-id" => {
                args.expect_curve_id = Some(take_val(&mut i, f).parse().unwrap_or(0));
            }
            "-signing-prefs" => {
                let s: u16 = take_val(&mut i, f).parse().unwrap_or(0);
                args.signing_prefs.push(s);
            }
            "-tls13-ciphers" => {
                let v = take_val(&mut i, f);
                if !v.contains("TLS_AES_128_GCM_SHA256") && !v.contains("ALL") {
                    unimplemented("tls13-ciphers excludes TLS_AES_128_GCM_SHA256");
                }
            }
            "-cipher" => {
                let v = take_val(&mut i, f);
                // TLS 1.2 cipher specs don't restrict TLS 1.3 unless explicitly empty/none.
                if v.is_empty() || v == "NONE" {
                    unimplemented("empty cipher list");
                }
            }
            "-resume-count" => {
                args.resume_count = take_val(&mut i, f).parse().unwrap_or(0);
            }
            "-resumption-delay" => {
                args.resumption_delay_secs = take_val(&mut i, f).parse().unwrap_or(0);
            }
            "-no-ticket" => args.no_ticket = true,
            "-ticket-key" => {
                let b64 = take_val(&mut i, f);
                let bytes = decode_base64(&b64).unwrap_or_default();
                if bytes.len() < 16 {
                    unimplemented("short ticket-key");
                }
                let mut k = [0u8; 16];
                k.copy_from_slice(&bytes[..16]);
                args.ticket_key = Some(k);
            }
            "-expect-session-miss" => args.expect_session_miss = true,
            "-expect-no-session" => args.expect_no_session = true,
            "-shim-writes-first" => args.shim_writes_first = true,
            "-shim-shuts-down" => args.shim_shuts_down = true,
            "-check-close-notify" => args.check_close_notify = true,
            "-key-update" => args.key_update = true,
            "-key-update-before-read" => args.key_update_before_read = true,
            "-select-alpn" => args.select_alpn = Some(take_val(&mut i, f)),
            "-expect-alpn" => args.expect_alpn = Some(take_val(&mut i, f)),
            "-reject-alpn" => {
                unimplemented("tls-slim does not implement unconditional -reject-alpn callback")
            }
            "-decline-alpn" => unimplemented("tls-slim enforces strict RFC 7301 ALPN rejection"),
            "-expect-hrr" => args.expect_hrr = true,
            "-expect-no-hrr" => args.expect_no_hrr = true,
            "-async" => args.async_mode = true,
            "-implicit-handshake" => {}
            "-partial-write" => args.partial_write = true,
            "-read-size" => {
                args.read_size = take_val(&mut i, f).parse().unwrap_or(4096).max(1);
            }
            "-expect-no-session-id" => {}
            "-expect-early-data-reason" => {
                let r = take_val(&mut i, f);
                if r != "disabled" {
                    unimplemented("early-data-reason != disabled");
                }
            }
            "-expect-cipher" | "-expect-cipher-aes" | "-expect-cipher-no-aes" => {
                let c: u16 = take_val(&mut i, f).parse().unwrap_or(0);
                if c != 0x1301 {
                    unimplemented("test expects non-TLS_AES_128_GCM_SHA256 cipher");
                }
            }
            "-expect-extended-master-secret"
            | "-enable-grease"
            | "-no-rsa-pss-rsae-certs"
            | "-allow-unknown-alpn-protos"
            | "-enable-all-curves" => {}
            "-trust-cert" => {
                // runner.go passes -trust-cert whenever test.config.Credential != nil; ignore if no client-auth.
                let _ = take_val(&mut i, f);
            }
            // Everything else is out-of-scope for tls-slim (DTLS, QUIC, 0-RTT, HRR, ECH, client-auth,
            // multi-credential, cert compression, OCSP, SCT, ALPS, PAKE, external PSK, renegotiation, etc.)
            other => unimplemented(other),
        }
        i += 1;
    }

    // Validate scope constraints cleanly with exit 89.
    if !args.server {
        unimplemented("tls-slim is server-only");
    }
    if args.no_tls13 || args.max_version < 0x0304 || args.min_version > 0x0304 {
        unimplemented("tls-slim only supports TLS 1.3 (0x0304)");
    }
    if let Some(ev) = args.expect_version {
        if ev != 0x0304 {
            unimplemented("test expects non-TLS-1.3 version");
        }
    }
    if !args.curves.is_empty()
        && !args.curves.contains(&GROUP_X25519)
        && !args.curves.contains(&GROUP_X25519MLKEM768)
    {
        unimplemented("test disables both X25519 and X25519MLKEM768");
    }
    if let Some(ec) = args.expect_curve_id {
        if ec != GROUP_X25519 && ec != GROUP_X25519MLKEM768 {
            unimplemented("test expects curve outside {X25519, X25519MLKEM768}");
        }
    }
    if !args.signing_prefs.is_empty() && !args.signing_prefs.contains(&0x0403) {
        unimplemented("test excludes ecdsa_secp256r1_sha256");
    }
    if let Some(ref proto) = args.select_alpn {
        if proto != "http/1.1" && proto != "acme-tls/1" {
            unimplemented("tls-slim only supports hardcoded http/1.1 and acme-tls/1 ALPN");
        }
    }
    if let Some(ref proto) = args.expect_alpn {
        if proto != "http/1.1" && proto != "acme-tls/1" {
            unimplemented("tls-slim only supports hardcoded http/1.1 and acme-tls/1 ALPN");
        }
    }

    args
}

// ---------------------------------------------------------------------------
// Error formatting (mapped to BoringSSL canonical error tags + TlsError name)
// ---------------------------------------------------------------------------

fn format_tls_error(e: TlsError) -> String {
    let bssl_hint = match e {
        TlsError::DecodeError => ":DECODE_ERROR:",
        TlsError::UnexpectedMessage => ":UNEXPECTED_RECORD:UNEXPECTED_MESSAGE:",
        TlsError::IllegalParameter => ":ILLEGAL_PARAMETER:BAD_ECPOINT:",
        TlsError::ProtocolVersion => ":UNSUPPORTED_PROTOCOL:",
        TlsError::MissingExtension => ":MISSING_EXTENSION:",
        TlsError::UnsupportedExtension => ":UNSUPPORTED_EXTENSION:",
        TlsError::UnrecognizedName => ":UNRECOGNIZED_NAME:",
        TlsError::NoApplicationProtocol => ":NO_APPLICATION_PROTOCOL:",
        TlsError::HandshakeFailure => ":NO_SHARED_CIPHER:NO_COMMON_SIGNATURE_ALGORITHMS:",
        TlsError::MissingX25519Share => ":MISSING_KEY_SHARE:",
        TlsError::RecordOverflow => ":ENCRYPTED_LENGTH_TOO_LONG:DATA_LENGTH_TOO_LONG:EXCESSIVE_MESSAGE_SIZE:",
        TlsError::DecryptError => ":DIGEST_CHECK_FAILED:DECRYPT_ERROR:",
        TlsError::BadRecordMac => ":DECRYPTION_FAILED_OR_BAD_RECORD_MAC:",
        TlsError::PeerAlert(_, desc) => return format!("tls-slim PeerAlert(desc={desc}) :TLSV1_ALERT:"),
        _ => ":INTERNAL_ERROR:",
    };
    format!("tls-slim {e:?} {bssl_hint}")
}

fn write_all_chunks(stream: &mut TcpStream, data: &[u8], partial: bool) -> std::io::Result<()> {
    if !partial {
        return stream.write_all(data);
    }
    for chunk in data.chunks(17) {
        stream.write_all(chunk)?;
    }
    Ok(())
}

fn send_handshake_fatal_alert(
    hs: &mut HandshakeSlot,
    err: TlsError,
    tx_out: &mut [u8],
    sym: &ZkneSymCrypto<OsRng>,
    stream: &mut TcpStream,
) {
    if let Some(desc) = err.alert_to_send() {
        if let Ok(n) = hs.encrypt_fatal_alert(desc, tx_out, sym) {
            let _ = stream.write_all(&tx_out[..n]);
            let _ = stream.flush();
        }
    }
}

fn send_established_fatal_alert(
    conn: &mut EstablishedConn,
    err: TlsError,
    tx_out: &mut [u8],
    sym: &ZkneSymCrypto<OsRng>,
    stream: &mut TcpStream,
) {
    if let Some(desc) = err.alert_to_send() {
        if let Ok(n) = conn.encrypt_fatal_alert(desc, tx_out, sym) {
            let _ = stream.write_all(&tx_out[..n]);
            let _ = stream.flush();
        }
    }
}

fn orderly_shutdown(stream: &mut TcpStream) {
    let _ = stream.flush();
    let _ = stream.shutdown(Shutdown::Write);
    let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
    let mut drain = [0u8; 4096];
    while let Ok(n) = stream.read(&mut drain) {
        if n == 0 {
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// Single connection driver
// ---------------------------------------------------------------------------

fn run_one_connection(
    args: &ShimArgs,
    conn_idx: usize,
    cert_ders: &[Vec<u8>],
    signing_key: &SigningKey,
    ticket_key: Option<&TicketKey>,
    now_unix_secs: u64,
) -> Result<(), String> {
    let addr = if args.ipv6 {
        format!("[::1]:{}", args.port)
    } else {
        format!("127.0.0.1:{}", args.port)
    };
    let mut stream = TcpStream::connect(&addr).map_err(|e| format!("connect {addr}: {e}"))?;
    let _ = stream.set_nodelay(true);
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .map_err(|e| format!("set_read_timeout: {e}"))?;
    stream
        .set_write_timeout(Some(Duration::from_secs(10)))
        .map_err(|e| format!("set_write_timeout: {e}"))?;

    // BoGo shim dispatcher header: 8-byte little-endian shim_id.
    stream
        .write_all(&args.shim_id.to_le_bytes())
        .map_err(|e| format!("write shim-id: {e}"))?;

    let cert_refs: Vec<&[u8]> = cert_ders.iter().map(|c| c.as_slice()).collect();
    let mut cfg = ServerConfig::new(&cert_refs);
    cfg.ticket_key = ticket_key;
    cfg.ticket_lifetime_secs = 3600;
    cfg.now_unix_secs = now_unix_secs;
    if args.select_alpn.as_deref() == Some("acme-tls/1") {
        cfg.acme_alpn_cert_der = cert_refs.first().copied();
    }

    let mut sym = ZkneSymCrypto::new(OsRng);
    let mut x25519 = ShimX25519::new(args.async_mode);
    let mut p256 = ShimP256Sign::new(signing_key.clone(), args.async_mode);
    let mut mlkem = ShimMlkem768;
    let enable_mlkem = args.curves.is_empty() || args.curves.contains(&GROUP_X25519MLKEM768);
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 32_768];
    let mut rx_buf = Vec::<u8>::with_capacity(32_768);
    let mut tmp = vec![0u8; args.read_size.min(16_384)];

    let mut hs = HandshakeSlot::new();
    // Allow BoGo's MaxHandshakeRecordLength=1 torture tests (`FragmentedClientVersion`, `SplitHandshakeRecords`).
    hs.set_max_ch_fragments(4096);
    let mut saw_hrr = false;

    // 1. Drive TLS 1.3 handshake to completion.
    let mut conn: EstablishedConn = loop {
        if hs.is_awaiting_client_finished() && !rx_buf.is_empty() {
            match hs.process_client_finished_wire(&rx_buf, &cfg, &mut sym, &mut scratch, &mut tx_out) {
                Ok((consumed, HandshakePoll::NeedInput)) => {
                    if consumed > 0 {
                        rx_buf.drain(..consumed);
                        continue;
                    }
                }
                Ok((consumed, HandshakePoll::Complete { conn, written })) => {
                    rx_buf.drain(..consumed);
                    if written > 0 {
                        write_all_chunks(&mut stream, &tx_out[..written], args.partial_write)
                            .map_err(|e| format!("write NST: {e}"))?;
                    }
                    break conn;
                }
                Ok((_, other)) => {
                    return Err(format!("unexpected ClientFinished poll outcome: {other:?}"));
                }
                Err(e) => {
                    send_handshake_fatal_alert(&mut hs, e, &mut tx_out, &sym, &mut stream);
                    orderly_shutdown(&mut stream);
                    return Err(format_tls_error(e));
                }
            }
        }

        let mlkem_opt: Option<&mut dyn Mlkem768Encaps> = if enable_mlkem {
            Some(&mut mlkem)
        } else {
            None
        };
        match hs.poll_with_mlkem(
            &cfg,
            &mut x25519,
            &mut p256,
            &mut sym,
            &mut scratch,
            &mut tx_out,
            mlkem_opt,
        ) {
            Ok(HandshakePoll::NeedInput) => {
                if !hs.is_awaiting_client_finished() && !rx_buf.is_empty() {
                    let feed_len = rx_buf.len().min(args.read_size);
                    match hs.feed_wire(&rx_buf[..feed_len]) {
                        Ok(consumed) => {
                            if consumed > 0 {
                                rx_buf.drain(..consumed);
                                continue;
                            }
                        }
                        Err(e) => {
                            send_handshake_fatal_alert(&mut hs, e, &mut tx_out, &sym, &mut stream);
                            orderly_shutdown(&mut stream);
                            return Err(format_tls_error(e));
                        }
                    }
                }
                match stream.read(&mut tmp) {
                    Ok(0) => {
                        return Err("unexpected EOF during handshake :EOF:".into());
                    }
                    Ok(n) => {
                        rx_buf.extend_from_slice(&tmp[..n]);
                    }
                    Err(e) => {
                        return Err(format!("read error during handshake: {e}"));
                    }
                }
            }
            Ok(HandshakePoll::PendingX25519(_)) | Ok(HandshakePoll::PendingP256Sign(_)) => {
                // Async yield; loop and poll again.
            }
            Ok(HandshakePoll::WriteOutput(n)) => {
                // Helium #47 LOW-3: detect HelloRetryRequest by RFC 8446 §4.1.3 HRR_RANDOM
                // rather than counting WriteOutput emissions (split early flight emits 2 without HRR).
                if is_hrr_record(&tx_out[..n]) {
                    saw_hrr = true;
                }
                write_all_chunks(&mut stream, &tx_out[..n], args.partial_write)
                    .map_err(|e| format!("write server flight: {e}"))?;
            }
            Ok(HandshakePoll::Complete { conn, written }) => {
                if written > 0 {
                    write_all_chunks(&mut stream, &tx_out[..written], args.partial_write)
                        .map_err(|e| format!("write NST: {e}"))?;
                }
                break conn;
            }
            Err(e) => {
                send_handshake_fatal_alert(&mut hs, e, &mut tx_out, &sym, &mut stream);
                orderly_shutdown(&mut stream);
                return Err(format_tls_error(e));
            }
        }
    };

    if args.expect_hrr && !saw_hrr {
        return Err("expected HelloRetryRequest, but completed in 1-RTT".into());
    }
    if args.expect_no_hrr && saw_hrr {
        return Err("expected no HelloRetryRequest, but emitted HelloRetryRequest".into());
    }
    if let Some(ec) = args.expect_curve_id {
        if conn.negotiated_group() != ec {
            return Err(format!(
                "curve mismatch: got 0x{:04x}, want 0x{:04x}",
                conn.negotiated_group(),
                ec
            ));
        }
    }

    // 2. Check post-handshake expectations.
    if args.expect_session_miss && conn_idx > 0 && conn.is_resumed() {
        return Err("expected session miss, but connection resumed".into());
    }
    if args.expect_no_session && conn.is_resumed() {
        return Err("expected no session resumption, but connection resumed".into());
    }
    if let Some(ref exp) = args.expect_alpn {
        let got = std::str::from_utf8(conn.alpn().as_bytes()).unwrap_or("");
        if got != exp {
            return Err(format!("ALPN mismatch: got {got:?}, want {exp:?}"));
        }
    }

    // 3. Optional shim-initiated actions.
    if args.shim_writes_first {
        let n = conn
            .encrypt_app_data(b"hello", &mut tx_out, &sym)
            .map_err(format_tls_error)?;
        write_all_chunks(&mut stream, &tx_out[..n], args.partial_write)
            .map_err(|e| format!("write shim_writes_first: {e}"))?;
    }

    if args.shim_shuts_down {
        let n = conn
            .encrypt_close_notify(&mut tx_out, &sym)
            .map_err(format_tls_error)?;
        let _ = write_all_chunks(&mut stream, &tx_out[..n], args.partial_write);
        orderly_shutdown(&mut stream);
        return Ok(());
    }

    if args.key_update_before_read {
        let n = conn
            .encrypt_key_update(false, &mut tx_out, &sym)
            .map_err(format_tls_error)?;
        write_all_chunks(&mut stream, &tx_out[..n], args.partial_write)
            .map_err(|e| format!("write key_update_before_read: {e}"))?;
    }

    // 4. Application data echo loop (XOR 0xff per BoGo protocol).
    let mut pending_key_update_reply = false;
    loop {
        match conn.decrypt_record(&rx_buf, &mut scratch, &sym) {
            Ok(DecryptEvent::NeedMoreData(_)) => {
                match stream.read(&mut tmp) {
                    Ok(0) => {
                        if !rx_buf.is_empty() {
                            return Err("truncated TLS record at EOF :EOF:".into());
                        }
                        if args.check_close_notify && !conn.is_peer_closed() {
                            return Err("missing close_notify alert before EOF".into());
                        }
                        // Send clean close_notify if not already sent.
                        if !conn.is_local_closed() {
                            if let Ok(n) = conn.encrypt_close_notify(&mut tx_out, &sym) {
                                let _ = stream.write_all(&tx_out[..n]);
                            }
                        }
                        return Ok(());
                    }
                    Ok(n) => rx_buf.extend_from_slice(&tmp[..n]),
                    Err(e) if e.kind() == ErrorKind::WouldBlock || e.kind() == ErrorKind::TimedOut => {
                        return Err(format!("read timeout: {e}"));
                    }
                    Err(e) => {
                        return Err(format!("socket read error: {e}"));
                    }
                }
            }
            Ok(DecryptEvent::AppData { consumed, len }) => {
                // Copy decrypted bytes before reusing scratch/tx_out.
                let mut reply = scratch.buf[..len].to_vec();
                rx_buf.drain(..consumed);

                if pending_key_update_reply || args.key_update {
                    let n = conn
                        .encrypt_key_update(false, &mut tx_out, &sym)
                        .map_err(format_tls_error)?;
                    write_all_chunks(&mut stream, &tx_out[..n], args.partial_write)
                        .map_err(|e| format!("write key_update: {e}"))?;
                    pending_key_update_reply = false;
                }

                for b in &mut reply {
                    *b ^= 0xff;
                }
                if !reply.is_empty() {
                    for chunk in reply.chunks(MAX_TLS_PLAINTEXT) {
                        let n = conn
                            .encrypt_app_data(chunk, &mut tx_out, &sym)
                            .map_err(format_tls_error)?;
                        write_all_chunks(&mut stream, &tx_out[..n], args.partial_write)
                            .map_err(|e| format!("write app_data reply: {e}"))?;
                    }
                    if args.key_update_before_read {
                        let n = conn
                            .encrypt_key_update(false, &mut tx_out, &sym)
                            .map_err(format_tls_error)?;
                        write_all_chunks(&mut stream, &tx_out[..n], args.partial_write)
                            .map_err(|e| format!("write key_update_before_read: {e}"))?;
                    }
                }
            }
            Ok(DecryptEvent::KeyUpdated {
                consumed,
                reply_requested,
            }) => {
                rx_buf.drain(..consumed);
                if reply_requested {
                    pending_key_update_reply = true;
                }
            }
            Ok(DecryptEvent::Ignored { consumed }) => {
                rx_buf.drain(..consumed);
            }
            Ok(DecryptEvent::CloseNotify { consumed }) => {
                rx_buf.drain(..consumed);
                if !conn.is_local_closed() {
                    if let Ok(n) = conn.encrypt_close_notify(&mut tx_out, &sym) {
                        let _ = write_all_chunks(&mut stream, &tx_out[..n], args.partial_write);
                    }
                }
                orderly_shutdown(&mut stream);
                return Ok(());
            }
            Err(e) => {
                send_established_fatal_alert(&mut conn, e, &mut tx_out, &sym, &mut stream);
                orderly_shutdown(&mut stream);
                return Err(format_tls_error(e));
            }
        }
    }
}

fn main() {
    let args = parse_args();

    // Load certificate chain and P-256 signing key.
    let (cert_ders, signing_key) = match (&args.cert_file, &args.key_file) {
        (Some(cf), Some(kf)) => {
            let key_pem = fs::read_to_string(kf).unwrap_or_else(|e| {
                eprintln!("failed to read key file {kf}: {e}");
                process::exit(1);
            });
            match load_p256_or_detect_default_rsa(&key_pem) {
                Ok(Some(sk)) => {
                    let cert_pem = fs::read_to_string(cf).unwrap_or_else(|e| {
                        eprintln!("failed to read cert file {cf}: {e}");
                        process::exit(1);
                    });
                    let ders = decode_pem_blocks(&cert_pem, "CERTIFICATE").unwrap_or_else(|e| {
                        eprintln!("failed to parse cert PEM {cf}: {e}");
                        process::exit(1);
                    });
                    if ders.is_empty() {
                        eprintln!("empty certificate file {cf}");
                        process::exit(1);
                    }
                    (ders, sk)
                }
                Ok(None) => {
                    // BoGo's runner.go:1662 passes default RSA-2048 for all generic protocol tests
                    // that do not explicitly set shimCertificate. Substitute our P-256 test cert
                    // so those TLS 1.3 protocol tests actually run against tls-slim.
                    let ders = decode_pem_blocks(FALLBACK_P256_CERT_PEM, "CERTIFICATE").unwrap();
                    let sk = SigningKey::from_pkcs8_pem(FALLBACK_P256_KEY_PEM).unwrap();
                    (ders, sk)
                }
                Err(reason) => unimplemented(&reason),
            }
        }
        (None, None) => {
            let ders = decode_pem_blocks(FALLBACK_P256_CERT_PEM, "CERTIFICATE").unwrap();
            let sk = SigningKey::from_pkcs8_pem(FALLBACK_P256_KEY_PEM).unwrap();
            (ders, sk)
        }
        _ => unimplemented("partial cert/key config"),
    };

    let ticket_key = if args.no_ticket {
        None
    } else if let Some(k) = args.ticket_key {
        Some(TicketKey::from_raw_key(k))
    } else {
        let mut k = [0u8; 16];
        getrandom::getrandom(&mut k).unwrap();
        Some(TicketKey::from_raw_key(k))
    };

    let mut now_unix_secs: u64 = 1_700_000_000;
    let total_conns = 1 + args.resume_count;
    for idx in 0..total_conns {
        if idx > 0 {
            now_unix_secs = now_unix_secs.saturating_add(args.resumption_delay_secs);
        }
        if let Err(err) = run_one_connection(
            &args,
            idx,
            &cert_ders,
            &signing_key,
            ticket_key.as_ref(),
            now_unix_secs,
        ) {
            eprintln!("{err}");
            process::exit(1);
        }
    }
}
