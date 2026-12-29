//! Comprehensive OpenSSL 3.6 `s_client -tls1_3` interop, PQ fragmented ClientHello,
//! stateless ticket resumption, ACME TLS-ALPN-01 cert switching, 4-core async BIO concurrency,
//! adversarial zero-panic fuzzing, and 256-connection RAM footprint tests for `tls-slim`.

use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_void};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::ptr::{null, null_mut};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use bao_traits::{
    AsyncP256Sign, AsyncX25519, CryptoError, CryptoPoll, JobId, MLKEM768_CT_LEN, MLKEM768_EK_LEN,
    MLKEM768_SS_LEN, Mlkem768Encaps, NoMlkem768, SymCrypto,
};
use tls_slim::sha256::{
    EMPTY_SHA256, Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, make_nonce,
    traffic_keys,
};
use tls_slim::{
    DecryptEvent, EstablishedConn, GROUP_X25519, GROUP_X25519MLKEM768, HandshakePoll,
    HandshakeSlot, RecordScratch, SelectedAlpn, ServerConfig, TicketKey, TlsError,
};

// ---------------------------------------------------------------------------
// Minimal OpenSSL libcrypto FFI implementing bao-traits (test harness only)
// ---------------------------------------------------------------------------

const EVP_PKEY_X25519: c_int = 1034;
const EVP_CTRL_GCM_SET_IVLEN: c_int = 0x9;
const EVP_CTRL_GCM_GET_TAG: c_int = 0x10;
const EVP_CTRL_GCM_SET_TAG: c_int = 0x11;

#[link(name = "crypto")]
unsafe extern "C" {
    fn RAND_bytes(buf: *mut u8, num: c_int) -> c_int;
    fn SHA256(d: *const u8, n: usize, md: *mut u8) -> *mut u8;

    fn EVP_CIPHER_CTX_new() -> *mut c_void;
    fn EVP_CIPHER_CTX_free(ctx: *mut c_void);
    fn EVP_aes_128_gcm() -> *const c_void;
    fn EVP_EncryptInit_ex(
        ctx: *mut c_void,
        cipher: *const c_void,
        impl_: *mut c_void,
        key: *const u8,
        iv: *const u8,
    ) -> c_int;
    fn EVP_EncryptUpdate(
        ctx: *mut c_void,
        out: *mut u8,
        outl: *mut c_int,
        in_: *const u8,
        inl: c_int,
    ) -> c_int;
    fn EVP_EncryptFinal_ex(ctx: *mut c_void, outm: *mut u8, outl: *mut c_int) -> c_int;
    fn EVP_DecryptInit_ex(
        ctx: *mut c_void,
        cipher: *const c_void,
        impl_: *mut c_void,
        key: *const u8,
        iv: *const u8,
    ) -> c_int;
    fn EVP_DecryptUpdate(
        ctx: *mut c_void,
        out: *mut u8,
        outl: *mut c_int,
        in_: *const u8,
        inl: c_int,
    ) -> c_int;
    fn EVP_DecryptFinal_ex(ctx: *mut c_void, outm: *mut u8, outl: *mut c_int) -> c_int;
    fn EVP_CIPHER_CTX_ctrl(ctx: *mut c_void, type_: c_int, arg: c_int, ptr: *mut c_void) -> c_int;

    fn EVP_PKEY_new_raw_private_key(
        type_: c_int,
        e: *mut c_void,
        priv_: *const u8,
        len: usize,
    ) -> *mut c_void;
    fn EVP_PKEY_new_raw_public_key(
        type_: c_int,
        e: *mut c_void,
        pub_: *const u8,
        len: usize,
    ) -> *mut c_void;
    fn EVP_PKEY_get_raw_public_key(pkey: *const c_void, pub_: *mut u8, len: *mut usize) -> c_int;
    fn EVP_PKEY_CTX_new(pkey: *mut c_void, e: *mut c_void) -> *mut c_void;
    fn EVP_PKEY_CTX_free(ctx: *mut c_void);
    fn EVP_PKEY_free(pkey: *mut c_void);
    fn EVP_PKEY_derive_init(ctx: *mut c_void) -> c_int;
    fn EVP_PKEY_derive_set_peer(ctx: *mut c_void, peer: *mut c_void) -> c_int;
    fn EVP_PKEY_derive(ctx: *mut c_void, key: *mut u8, keylen: *mut usize) -> c_int;

    fn BIO_new_mem_buf(buf: *const c_void, len: c_int) -> *mut c_void;
    fn BIO_free(bio: *mut c_void) -> c_int;
    fn PEM_read_bio_PrivateKey(
        bp: *mut c_void,
        x: *mut *mut c_void,
        cb: *const c_void,
        u: *mut c_void,
    ) -> *mut c_void;
    fn EVP_PKEY_sign_init(ctx: *mut c_void) -> c_int;
    fn EVP_PKEY_sign(
        ctx: *mut c_void,
        sig: *mut u8,
        siglen: *mut usize,
        tbs: *const u8,
        tbslen: usize,
    ) -> c_int;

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
}

/// FIPS 203 §7.2 ML-KEM-768 encapsulation key modulus `< 3329` check (branchless constant-time).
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

/// Test-only OpenSSL 3.6.5 `libcrypto` ML-KEM-768 encapsulation provider (0 extra crates!).
struct OpenSslMlkem768 {
    calls: usize,
}

impl OpenSslMlkem768 {
    fn new() -> Self {
        Self { calls: 0 }
    }
}

impl Mlkem768Encaps for OpenSslMlkem768 {
    fn encaps(
        &mut self,
        ek: &[u8; MLKEM768_EK_LEN],
        _m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), CryptoError> {
        self.calls += 1;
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

struct OpenSslSym;

impl SymCrypto for OpenSslSym {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        let rc = unsafe { RAND_bytes(out.as_mut_ptr(), out.len() as c_int) };
        if rc == 1 {
            Ok(())
        } else {
            Err(CryptoError::HardwareFault)
        }
    }

    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        unsafe {
            SHA256(data.as_ptr(), data.len(), out.as_mut_ptr());
        }
        out
    }

    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        unsafe {
            let ctx = EVP_CIPHER_CTX_new();
            assert!(!ctx.is_null());
            let ok = EVP_EncryptInit_ex(ctx, EVP_aes_128_gcm(), null_mut(), null(), null()) == 1
                && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_GCM_SET_IVLEN, 12, null_mut()) == 1
                && EVP_EncryptInit_ex(ctx, null(), null_mut(), key.as_ptr(), nonce.as_ptr()) == 1;
            let mut outl: c_int = 0;
            let ok = ok
                && (aad.is_empty()
                    || EVP_EncryptUpdate(ctx, null_mut(), &mut outl, aad.as_ptr(), aad.len() as c_int)
                        == 1)
                && (buf.is_empty()
                    || EVP_EncryptUpdate(
                        ctx,
                        buf.as_mut_ptr(),
                        &mut outl,
                        buf.as_ptr(),
                        buf.len() as c_int,
                    ) == 1);
            let mut final_out = [0u8; 16];
            let mut finl: c_int = 0;
            let ok = ok && EVP_EncryptFinal_ex(ctx, final_out.as_mut_ptr(), &mut finl) == 1;
            let mut tag = [0u8; 16];
            let ok = ok
                && EVP_CIPHER_CTX_ctrl(
                    ctx,
                    EVP_CTRL_GCM_GET_TAG,
                    16,
                    tag.as_mut_ptr() as *mut c_void,
                ) == 1;
            EVP_CIPHER_CTX_free(ctx);
            if ok {
                Ok(tag)
            } else {
                Err(CryptoError::HardwareFault)
            }
        }
    }

    fn aes128_gcm_decrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        unsafe {
            let ctx = EVP_CIPHER_CTX_new();
            assert!(!ctx.is_null());
            let mut tag_copy = *tag;
            let ok = EVP_DecryptInit_ex(ctx, EVP_aes_128_gcm(), null_mut(), null(), null()) == 1
                && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_GCM_SET_IVLEN, 12, null_mut()) == 1
                && EVP_DecryptInit_ex(ctx, null(), null_mut(), key.as_ptr(), nonce.as_ptr()) == 1;
            let mut outl: c_int = 0;
            let ok = ok
                && (aad.is_empty()
                    || EVP_DecryptUpdate(ctx, null_mut(), &mut outl, aad.as_ptr(), aad.len() as c_int)
                        == 1)
                && (buf.is_empty()
                    || EVP_DecryptUpdate(
                        ctx,
                        buf.as_mut_ptr(),
                        &mut outl,
                        buf.as_ptr(),
                        buf.len() as c_int,
                    ) == 1)
                && EVP_CIPHER_CTX_ctrl(
                    ctx,
                    EVP_CTRL_GCM_SET_TAG,
                    16,
                    tag_copy.as_mut_ptr() as *mut c_void,
                ) == 1;
            let mut final_out = [0u8; 16];
            let mut finl: c_int = 0;
            let ok = ok && EVP_DecryptFinal_ex(ctx, final_out.as_mut_ptr(), &mut finl) == 1;
            EVP_CIPHER_CTX_free(ctx);
            if ok {
                Ok(())
            } else {
                Err(CryptoError::AuthFailed)
            }
        }
    }
}

fn x25519_keygen() -> ([u8; 32], [u8; 32]) {
    let mut sk = [0u8; 32];
    unsafe {
        assert_eq!(RAND_bytes(sk.as_mut_ptr(), 32), 1);
        let pkey = EVP_PKEY_new_raw_private_key(EVP_PKEY_X25519, null_mut(), sk.as_ptr(), 32);
        assert!(!pkey.is_null());
        let mut pk = [0u8; 32];
        let mut pk_len = 32usize;
        assert_eq!(
            EVP_PKEY_get_raw_public_key(pkey, pk.as_mut_ptr(), &mut pk_len),
            1
        );
        EVP_PKEY_free(pkey);
        assert_eq!(pk_len, 32);
        (sk, pk)
    }
}

fn x25519_dh(sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<[u8; 32], CryptoError> {
    unsafe {
        let priv_key = EVP_PKEY_new_raw_private_key(EVP_PKEY_X25519, null_mut(), sk.as_ptr(), 32);
        let pub_key =
            EVP_PKEY_new_raw_public_key(EVP_PKEY_X25519, null_mut(), peer_pk.as_ptr(), 32);
        if priv_key.is_null() || pub_key.is_null() {
            if !priv_key.is_null() {
                EVP_PKEY_free(priv_key);
            }
            if !pub_key.is_null() {
                EVP_PKEY_free(pub_key);
            }
            return Err(CryptoError::InvalidInput);
        }
        let ctx = EVP_PKEY_CTX_new(priv_key, null_mut());
        let mut secret = [0u8; 32];
        let mut len = 32usize;
        let ok = !ctx.is_null()
            && EVP_PKEY_derive_init(ctx) == 1
            && EVP_PKEY_derive_set_peer(ctx, pub_key) == 1
            && EVP_PKEY_derive(ctx, secret.as_mut_ptr(), &mut len) == 1
            && len == 32;
        if !ctx.is_null() {
            EVP_PKEY_CTX_free(ctx);
        }
        EVP_PKEY_free(priv_key);
        EVP_PKEY_free(pub_key);
        if ok {
            Ok(secret)
        } else {
            Err(CryptoError::InvalidInput)
        }
    }
}

/// Async BIO Batch-4 X25519 simulator (yields `Pending` `delay_polls` times per job).
struct DelayedBioX25519 {
    next_id: u32,
    delay_polls: usize,
    capacity: usize,
    jobs: HashMap<JobId, (usize, Result<[u8; 32], CryptoError>)>,
    max_concurrent: usize,
    total_submitted: usize,
    cancelled: usize,
}

impl DelayedBioX25519 {
    fn new(delay_polls: usize, capacity: usize) -> Self {
        Self {
            next_id: 1,
            delay_polls,
            capacity,
            jobs: HashMap::new(),
            max_concurrent: 0,
            total_submitted: 0,
            cancelled: 0,
        }
    }
}

impl AsyncX25519 for DelayedBioX25519 {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        Ok(x25519_keygen())
    }

    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        if self.jobs.len() >= self.capacity {
            return Err(CryptoError::QueueFull);
        }
        let id = JobId(self.next_id);
        self.next_id += 1;
        let res = x25519_dh(sk, peer_pk);
        self.jobs.insert(id, (self.delay_polls, res));
        self.total_submitted += 1;
        self.max_concurrent = self.max_concurrent.max(self.jobs.len());
        Ok(id)
    }

    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
        let Some(entry) = self.jobs.get_mut(&id) else {
            return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
        };
        if entry.0 > 0 {
            entry.0 -= 1;
            return CryptoPoll::Pending;
        }
        let (_, res) = self.jobs.remove(&id).unwrap();
        CryptoPoll::Ready(res)
    }

    fn cancel_x25519(&mut self, id: JobId) {
        if self.jobs.remove(&id).is_some() {
            self.cancelled += 1;
        }
    }

    fn queue_depth(&self) -> usize {
        self.jobs.len()
    }

    fn queue_capacity(&self) -> usize {
        self.capacity
    }
}

/// Async P-256 ECDSA signer backed by real OpenSSL key from generated PEM.
struct DelayedP256Signer {
    pkey: *mut c_void,
    next_id: u32,
    delay_polls: usize,
    capacity: usize,
    jobs: HashMap<JobId, (usize, Result<[u8; 64], CryptoError>)>,
    total_signed: usize,
    cancelled: usize,
}

unsafe impl Send for DelayedP256Signer {}

impl DelayedP256Signer {
    fn from_pem(pem: &[u8], delay_polls: usize) -> Self {
        unsafe {
            let bio = BIO_new_mem_buf(pem.as_ptr() as *const c_void, pem.len() as c_int);
            assert!(!bio.is_null());
            let pkey = PEM_read_bio_PrivateKey(bio, null_mut(), null(), null_mut());
            BIO_free(bio);
            assert!(!pkey.is_null(), "failed to parse P-256 private key PEM");
            Self {
                pkey,
                next_id: 1000,
                delay_polls,
                capacity: usize::MAX,
                jobs: HashMap::new(),
                total_signed: 0,
                cancelled: 0,
            }
        }
    }

    fn queue_depth(&self) -> usize {
        self.jobs.len()
    }

    fn sign_raw64(&self, digest: &[u8; 32]) -> Result<[u8; 64], CryptoError> {
        unsafe {
            let ctx = EVP_PKEY_CTX_new(self.pkey, null_mut());
            assert!(!ctx.is_null());
            let mut der = [0u8; 80];
            let mut der_len = der.len();
            let ok = EVP_PKEY_sign_init(ctx) == 1
                && EVP_PKEY_sign(ctx, der.as_mut_ptr(), &mut der_len, digest.as_ptr(), 32) == 1;
            EVP_PKEY_CTX_free(ctx);
            if !ok {
                return Err(CryptoError::HardwareFault);
            }
            der_ecdsa_to_raw64(&der[..der_len]).ok_or(CryptoError::HardwareFault)
        }
    }
}

impl Drop for DelayedP256Signer {
    fn drop(&mut self) {
        unsafe {
            EVP_PKEY_free(self.pkey);
        }
    }
}

impl AsyncP256Sign for DelayedP256Signer {
    fn public_key_sec1(&self) -> [u8; 65] {
        [0u8; 65]
    }

    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        if self.jobs.len() >= self.capacity {
            return Err(CryptoError::QueueFull);
        }
        let id = JobId(self.next_id);
        self.next_id += 1;
        let res = self.sign_raw64(digest);
        self.jobs.insert(id, (self.delay_polls, res));
        self.total_signed += 1;
        Ok(id)
    }

    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        let Some(entry) = self.jobs.get_mut(&id) else {
            return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
        };
        if entry.0 > 0 {
            entry.0 -= 1;
            return CryptoPoll::Pending;
        }
        let (_, res) = self.jobs.remove(&id).unwrap();
        CryptoPoll::Ready(res)
    }

    fn cancel_p256_sign(&mut self, id: JobId) {
        if self.jobs.remove(&id).is_some() {
            self.cancelled += 1;
        }
    }
}

fn der_ecdsa_to_raw64(der: &[u8]) -> Option<[u8; 64]> {
    if der.len() < 8 || der[0] != 0x30 {
        return None;
    }
    let mut pos = 2usize;
    let mut out = [0u8; 64];
    for half in 0..2 {
        if pos + 2 > der.len() || der[pos] != 0x02 {
            return None;
        }
        let len = der[pos + 1] as usize;
        pos += 2;
        if pos + len > der.len() {
            return None;
        }
        let mut int = &der[pos..pos + len];
        pos += len;
        while int.len() > 32 && int[0] == 0 {
            int = &int[1..];
        }
        if int.len() > 32 {
            return None;
        }
        let dst_start = half * 32 + (32 - int.len());
        out[dst_start..half * 32 + 32].copy_from_slice(int);
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// Test PKI fixtures generated via /usr/bin/openssl
// ---------------------------------------------------------------------------

struct TestPki {
    key_pem: Vec<u8>,
    server_cert_der: Vec<u8>,
    server_cert_pem_path: PathBuf,
    acme_cert_der: Vec<u8>,
    tmp_dir: PathBuf,
}

fn pki() -> &'static TestPki {
    static PKI: OnceLock<TestPki> = OnceLock::new();
    PKI.get_or_init(|| {
        let dir = std::env::temp_dir().join(format!("tls_slim_pki_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let key_path = dir.join("server.key");
        let cert_pem = dir.join("server.pem");
        let cert_der = dir.join("server.der");
        let acme_pem = dir.join("acme.pem");
        let acme_der = dir.join("acme.der");

        assert!(
            Command::new("/usr/bin/openssl")
                .args([
                    "ecparam",
                    "-name",
                    "prime256v1",
                    "-genkey",
                    "-noout",
                    "-out",
                    key_path.to_str().unwrap(),
                ])
                .status()
                .unwrap()
                .success()
        );
        assert!(
            Command::new("/usr/bin/openssl")
                .args([
                    "req",
                    "-new",
                    "-x509",
                    "-key",
                    key_path.to_str().unwrap(),
                    "-out",
                    cert_pem.to_str().unwrap(),
                    "-days",
                    "7",
                    "-subj",
                    "/CN=bao-primary.localhost",
                ])
                .status()
                .unwrap()
                .success()
        );
        assert!(
            Command::new("/usr/bin/openssl")
                .args([
                    "x509",
                    "-in",
                    cert_pem.to_str().unwrap(),
                    "-outform",
                    "DER",
                    "-out",
                    cert_der.to_str().unwrap(),
                ])
                .status()
                .unwrap()
                .success()
        );
        assert!(
            Command::new("/usr/bin/openssl")
                .args([
                    "req",
                    "-new",
                    "-x509",
                    "-key",
                    key_path.to_str().unwrap(),
                    "-out",
                    acme_pem.to_str().unwrap(),
                    "-days",
                    "7",
                    "-subj",
                    "/CN=acme-alpn-challenge.localhost",
                ])
                .status()
                .unwrap()
                .success()
        );
        assert!(
            Command::new("/usr/bin/openssl")
                .args([
                    "x509",
                    "-in",
                    acme_pem.to_str().unwrap(),
                    "-outform",
                    "DER",
                    "-out",
                    acme_der.to_str().unwrap(),
                ])
                .status()
                .unwrap()
                .success()
        );

        TestPki {
            key_pem: std::fs::read(&key_path).unwrap(),
            server_cert_der: std::fs::read(&cert_der).unwrap(),
            server_cert_pem_path: cert_pem,
            acme_cert_der: std::fs::read(&acme_der).unwrap(),
            tmp_dir: dir,
        }
    })
}

/// Serve one TCP connection with `tls-slim`, optionally forcing tiny TCP read chunks
/// to exercise fragmented ClientHello / ClientFinished reassembly.
struct ServedStats {
    alpn: SelectedAlpn,
    resumed: bool,
    pending_x25519_yields: usize,
    pending_p256_yields: usize,
    simultaneous_x25519_and_p256: bool,
    x25519_ops: usize,
    p256_ops: usize,
    requests_handled: usize,
}

fn serve_one_tcp_conn(
    stream: TcpStream,
    config: &ServerConfig<'_>,
    key_pem: &[u8],
    max_read_chunk: usize,
    delay_polls: usize,
    response_body_len: usize,
) -> ServedStats {
    serve_one_tcp_conn_delays(
        stream,
        config,
        key_pem,
        max_read_chunk,
        delay_polls,
        delay_polls,
        response_body_len,
    )
}

fn serve_one_tcp_conn_delays(
    mut stream: TcpStream,
    config: &ServerConfig<'_>,
    key_pem: &[u8],
    max_read_chunk: usize,
    x25519_delay: usize,
    p256_delay: usize,
    response_body_len: usize,
) -> ServedStats {
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    let mut x25519 = DelayedBioX25519::new(x25519_delay, 8);
    let mut p256 = DelayedP256Signer::from_pem(key_pem, p256_delay);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_buf = vec![0u8; 16_896];

    let mut slot = Some(HandshakeSlot::new());
    let mut pending_x25519_yields = 0usize;
    let mut pending_p256_yields = 0usize;
    let mut simultaneous_x25519_and_p256 = false;
    let mut rx_buf = Vec::new();
    let mut tmp = vec![0u8; max_read_chunk];

    let mut conn: EstablishedConn = loop {
        let poll = slot
            .as_mut()
            .unwrap()
            .poll(config, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_buf)
            .expect("handshake poll failed");
        if x25519.queue_depth() == 1 && p256.queue_depth() == 1 {
            simultaneous_x25519_and_p256 = true;
        }
        match poll {
            HandshakePoll::NeedInput => {
                if !rx_buf.is_empty() {
                    let consumed = slot.as_mut().unwrap().feed_wire(&rx_buf).unwrap();
                    rx_buf.drain(..consumed);
                    if consumed > 0 {
                        continue;
                    }
                }
                let n = stream.read(&mut tmp).expect("tcp read during handshake");
                assert!(n > 0, "peer closed before handshake completed");
                rx_buf.extend_from_slice(&tmp[..n]);
                let consumed = slot.as_mut().unwrap().feed_wire(&rx_buf).unwrap();
                rx_buf.drain(..consumed);
            }
            HandshakePoll::PendingX25519(_) => {
                pending_x25519_yields += 1;
            }
            HandshakePoll::PendingP256Sign(_) => {
                pending_p256_yields += 1;
            }
            HandshakePoll::WriteOutput(n) => {
                stream.write_all(&tx_buf[..n]).unwrap();
                stream.flush().unwrap();
            }
            HandshakePoll::Complete { conn, written } => {
                if written > 0 {
                    stream.write_all(&tx_buf[..written]).unwrap();
                    stream.flush().unwrap();
                }
                // Release transient HandshakeSlot immediately!
                slot = None;
                break conn;
            }
        }
    };
    assert!(slot.is_none());

    // Handle application records until peer closes or sends close_notify.
    let mut requests_handled = 0usize;
    let payload = "B".repeat(response_body_len);
    loop {
        match conn
            .decrypt_record(&rx_buf, &mut scratch, &sym)
            .expect("app decrypt failed")
        {
            DecryptEvent::NeedMoreData(_) => match stream.read(&mut tmp) {
                Ok(0) => break,
                Ok(n) => rx_buf.extend_from_slice(&tmp[..n]),
                Err(_) => break,
            },
            DecryptEvent::AppData { consumed, len } => {
                let req = String::from_utf8_lossy(&scratch.buf[..len]).into_owned();
                rx_buf.drain(..consumed);
                if req.starts_with("GET ") {
                    requests_handled += 1;
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nX-Req: {}\r\n\r\n{}",
                        payload.len(),
                        requests_handled,
                        payload
                    );
                    let wire = conn
                        .encrypt_app_data_in_scratch(resp.as_bytes(), &mut scratch, &sym)
                        .unwrap();
                    stream.write_all(wire).unwrap();
                    stream.flush().unwrap();
                } else if req.starts_with("QUIT") {
                    let n = conn.encrypt_close_notify(&mut tx_buf, &sym).unwrap();
                    stream.write_all(&tx_buf[..n]).unwrap();
                    stream.flush().unwrap();
                    break;
                }
            }
            DecryptEvent::KeyUpdated {
                consumed,
                reply_requested,
            } => {
                rx_buf.drain(..consumed);
                if reply_requested {
                    let n = conn.encrypt_key_update(false, &mut tx_buf, &sym).unwrap();
                    stream.write_all(&tx_buf[..n]).unwrap();
                    stream.flush().unwrap();
                }
            }
            DecryptEvent::Ignored { consumed } => {
                rx_buf.drain(..consumed);
            }
            DecryptEvent::CloseNotify { consumed } => {
                rx_buf.drain(..consumed);
                let n = conn.encrypt_close_notify(&mut tx_buf, &sym).unwrap();
                let _ = stream.write_all(&tx_buf[..n]);
                break;
            }
        }
    }

    ServedStats {
        alpn: conn.alpn(),
        resumed: conn.is_resumed(),
        pending_x25519_yields,
        pending_p256_yields,
        simultaneous_x25519_and_p256,
        x25519_ops: x25519.total_submitted,
        p256_ops: p256.total_signed,
        requests_handled,
    }
}

// ---------------------------------------------------------------------------
// Test 1: SHA-256 vectors + exact struct sizes
// ---------------------------------------------------------------------------

#[test]
fn test_sha256_vectors_and_struct_sizes() {
    let sym = OpenSslSym;
    for msg in [
        &b""[..],
        b"abc",
        &[0x41u8; 55],
        &[0x42u8; 56],
        &[0x43u8; 63],
        &[0x44u8; 64],
        &[0x45u8; 65],
        &[0x5au8; 1024],
    ] {
        let expected = sym.sha256(msg);
        let mut h = Sha256::new();
        h.update(msg);
        assert_eq!(h.finalize_clone(), expected);

        // Incremental 7-byte chunks must produce identical digest.
        let mut h2 = Sha256::new();
        for chunk in msg.chunks(7) {
            h2.update(chunk);
        }
        assert_eq!(h2.finalize_clone(), expected);
    }
    assert_eq!(Sha256::new().finalize_clone(), EMPTY_SHA256);

    let conn_sz = core::mem::size_of::<EstablishedConn>();
    let opt_conn_sz = core::mem::size_of::<Option<EstablishedConn>>();
    let hs_sz = core::mem::size_of::<HandshakeSlot>();
    let scratch_sz = core::mem::size_of::<RecordScratch>();
    eprintln!(
        "[METRICS] size_of::<EstablishedConn>()={} B, Option<EstablishedConn>={} B, HandshakeSlot={} B, RecordScratch={} B",
        conn_sz, opt_conn_sz, hs_sz, scratch_sz
    );
    assert!(
        conn_sz <= 160,
        "EstablishedConn must remain compact (<= 160 B), got {conn_sz} B"
    );
    assert_eq!(
        opt_conn_sz, conn_sz,
        "Option<EstablishedConn> must remain niche-optimized"
    );
    assert_eq!(scratch_sz, 16_896);
}

// ---------------------------------------------------------------------------
// Test 2: Real OpenSSL s_client full handshake + multiple HTTP records
// ---------------------------------------------------------------------------

#[test]
fn test_openssl_full_handshake_multiple_records_and_close_notify() {
    let p = pki();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let cert_der = p.server_cert_der.clone();
    let key_pem = p.key_pem.clone();

    let server = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let chain = [cert_der.as_slice()];
        let tk = TicketKey::from_raw_key([0x11u8; 16]);
        let mut cfg = ServerConfig::new(&chain);
        cfg.ticket_key = Some(&tk);
        serve_one_tcp_conn(stream, &cfg, &key_pem, 64, 2, 8192)
    });

    let mut child = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-CAfile",
            p.server_cert_pem_path.to_str().unwrap(),
            "-alpn",
            "http/1.1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "X25519",
            "-ign_eof",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    {
        let mut stdin = child.stdin.take().unwrap();
        stdin
            .write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(80));
        stdin
            .write_all(b"GET /second HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(80));
        stdin.write_all(b"QUIT\n").unwrap();
        stdin.flush().unwrap();
    }

    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stats = server.join().unwrap();

    assert!(
        stdout.contains("TLSv1.3") && stdout.contains("TLS_AES_128_GCM_SHA256"),
        "expected TLS 1.3 AES-128-GCM:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(
        stdout.contains("ALPN protocol: http/1.1"),
        "expected ALPN http/1.1:\n{stdout}"
    );
    assert!(
        stdout.contains("X-Req: 1") && stdout.contains("X-Req: 2"),
        "expected both HTTP 200 OK responses:\n{stdout}"
    );
    assert_eq!(stats.alpn, SelectedAlpn::Http11);
    assert!(!stats.resumed);
    assert_eq!(stats.requests_handled, 2);
    // Parallel X25519 || P-256 hides P-256 latency completely behind X25519 when delays match (2 yields vs 4)!
    assert!(stats.simultaneous_x25519_and_p256);
    assert_eq!(stats.pending_x25519_yields, 2);
    assert_eq!(stats.pending_p256_yields, 0);
}

#[test]
fn test_openssl_key_update_in_band() {
    let p = pki();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let cert_der = p.server_cert_der.clone();
    let key_pem = p.key_pem.clone();

    let server = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        serve_one_tcp_conn(stream, &cfg, &key_pem, 256, 0, 32)
    });

    let mut child = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-alpn",
            "http/1.1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "X25519",
            "-ign_eof",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    {
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(b"GET /pre-ku HTTP/1.1\r\n\r\n").unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(60));
        // 'K' in openssl s_client triggers TLS 1.3 KeyUpdate(update_requested=1)!
        stdin.write_all(b"K\n").unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(60));
        stdin.write_all(b"GET /post-ku HTTP/1.1\r\n\r\n").unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(60));
        stdin.write_all(b"QUIT\n").unwrap();
    }

    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stats = server.join().unwrap();
    assert!(
        stdout.contains("X-Req: 1") && stdout.contains("X-Req: 2"),
        "expected HTTP 200 OK before AND after TLS 1.3 KeyUpdate:\n{stdout}"
    );
    assert_eq!(stats.requests_handled, 2);
}

// ---------------------------------------------------------------------------
// Test 3: PQ X25519MLKEM768 + X25519 fragmented ~2 KB ClientHello (0 HRR!)
// ---------------------------------------------------------------------------

#[test]
fn test_openssl_pq_x25519mlkem768_and_fragmented_client_hello() {
    let p = pki();

    // Part A: Real OpenSSL 3.6 with `*X25519MLKEM768:*X25519` (sends ~1.9 KB ClientHello
    // with BOTH 1216-byte MLKEM768 key share and 32-byte X25519 key share) over 96-byte reads!
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();

        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let chain = [cert_der.as_slice()];
            let cfg = ServerConfig::new(&chain);
            serve_one_tcp_conn(stream, &cfg, &key_pem, 96, 1, 64)
        });

        let mut child = Command::new("/usr/bin/openssl")
            .args([
                "s_client",
                "-tls1_3",
                "-connect",
                &format!("127.0.0.1:{port}"),
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "*X25519MLKEM768:*X25519",
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();

        {
            let mut stdin = child.stdin.take().unwrap();
            stdin
                .write_all(b"GET /pq HTTP/1.1\r\nHost: localhost\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(80));
            stdin.write_all(b"QUIT\n").unwrap();
        }
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stats = server.join().unwrap();

        assert!(
            stdout.contains("Peer Temp Key: X25519") && stdout.contains("HTTP/1.1 200 OK"),
            "OpenSSL PQ dual-key-share handshake failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
        assert_eq!(stats.requests_handled, 1);
    }

    // Part B: Explicit ~2.1 KB ClientHello containing a 1,216-byte X25519MLKEM768 (0x11ec)
    // key share + real 32-byte X25519 (0x001d) key share, split across 2 TLS Handshake records
    // AND fed across 5 TCP chunks, completing full TLS 1.3 handshake with ZERO HelloRetryRequest!
    let (client_sk, client_pk) = x25519_keygen();
    let ch_msg = build_pq_client_hello(&client_pk, Some(b"http/1.1"), None);
    assert!(
        ch_msg.len() >= 1800 && ch_msg.len() <= 2600,
        "ClientHello should be ~1.8-2.5 KB, got {}",
        ch_msg.len()
    );

    // Split ClientHello across TWO separate TLS Handshake records!
    let split = ch_msg.len() / 2;
    let mut wire_ch = Vec::new();
    wire_ch.extend_from_slice(&[
        22,
        0x03,
        0x01,
        (split >> 8) as u8,
        (split & 0xff) as u8,
    ]);
    wire_ch.extend_from_slice(&ch_msg[..split]);
    let rem = ch_msg.len() - split;
    wire_ch.extend_from_slice(&[22, 0x03, 0x03, (rem >> 8) as u8, (rem & 0xff) as u8]);
    wire_ch.extend_from_slice(&ch_msg[split..]);

    let chain = [p.server_cert_der.as_slice()];
    let cfg = ServerConfig::new(&chain);
    let mut x25519 = DelayedBioX25519::new(1, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 2);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 8192];
    let mut slot = HandshakeSlot::new();

    // Feed in 5 chunks (not aligned with TLS record boundary!).
    let chunk_sz = wire_ch.len() / 5 + 1;
    let mut total_consumed = 0usize;
    for chunk in wire_ch.chunks(chunk_sz) {
        let c = slot.feed_wire(chunk).unwrap();
        total_consumed += c;
    }
    assert_eq!(total_consumed, wire_ch.len());

    // Drive server through parallel X25519 || P-256 (X25519=1 tick, P256=2 ticks -> 2 total yields)!
    let mut saw_x25519 = false;
    let mut saw_p256 = false;
    let mut saw_both_inflight = false;
    let flight_len = loop {
        let poll = slot
            .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap();
        if x25519.queue_depth() == 1 && p256.queue_depth() == 1 {
            saw_both_inflight = true;
        }
        match poll {
            HandshakePoll::PendingX25519(_) => saw_x25519 = true,
            HandshakePoll::PendingP256Sign(_) => saw_p256 = true,
            HandshakePoll::WriteOutput(n) => break n,
            other => panic!("unexpected poll state: {other:?}"),
        }
    };
    assert!(saw_both_inflight && saw_x25519 && saw_p256);

    // Verify ServerHello is NOT a HelloRetryRequest (random != HRR sentinel) and complete client side!
    let (mut client_conn, client_fin_record) =
        client_process_server_flight(&sym, &ch_msg, &client_sk, &tx_out[..flight_len], None);

    // Pipeline ClientFinished + encrypted HTTP GET in ONE wire buffer to verify exact framing!
    let mut pipelined = client_fin_record;
    let app_offset = pipelined.len();
    let mut app_rec = vec![0u8; 256];
    let app_len = client_conn.encrypt_app(b"GET /frag HTTP/1.1\r\n\r\n", &mut app_rec, &sym);
    pipelined.extend_from_slice(&app_rec[..app_len]);

    let consumed = slot.feed_wire(&pipelined).unwrap();
    assert_eq!(
        consumed, app_offset,
        "HandshakeSlot must stop exactly at ClientFinished boundary, preserving pipelined GET"
    );
    let mut server_conn = match slot
        .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
        .unwrap()
    {
        HandshakePoll::Complete { conn, .. } => conn,
        other => panic!("expected Complete, got {other:?}"),
    };

    // Decrypt the pipelined GET on the EstablishedConn!
    match server_conn
        .decrypt_record(&pipelined[consumed..], &mut scratch, &sym)
        .unwrap()
    {
        DecryptEvent::AppData { len, .. } => {
            assert_eq!(&scratch.buf[..len], b"GET /frag HTTP/1.1\r\n\r\n");
        }
        other => panic!("expected AppData, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Test 4: Real OpenSSL session ticket resumption (psk_dhe_ke) + psk_ke test
// ---------------------------------------------------------------------------

#[test]
fn test_openssl_session_ticket_resumption_and_psk_ke() {
    let p = pki();
    let sess_file = p.tmp_dir.join("session.pem");
    let _ = std::fs::remove_file(&sess_file);

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let cert_der = p.server_cert_der.clone();
    let key_pem = p.key_pem.clone();
    let ticket_key_raw = [0x42u8; 16];

    let server = std::thread::spawn(move || {
        let chain = [cert_der.as_slice()];
        let tk1 = TicketKey::from_raw_key(ticket_key_raw);
        let tk2 = TicketKey::from_raw_key([0x43u8; 16]);
        let mut cfg1 = ServerConfig::new(&chain);
        cfg1.ticket_key = Some(&tk1);
        cfg1.now_unix_secs = 1_700_000_000;
        let (s1, _) = listener.accept().unwrap();
        let st1 = serve_one_tcp_conn(s1, &cfg1, &key_pem, 256, 0, 32);

        // Rotate primary ticket key to `tk2`, keeping `tk1` as `prev_ticket_key` (grace window)!
        let mut cfg2 = ServerConfig::new(&chain);
        cfg2.ticket_key = Some(&tk2);
        cfg2.prev_ticket_key = Some(&tk1);
        cfg2.now_unix_secs = 1_700_000_060;
        let (s2, _) = listener.accept().unwrap();
        let st2 = serve_one_tcp_conn(s2, &cfg2, &key_pem, 256, 0, 32);
        (st1, st2)
    });

    // Connection 1: full handshake, saves NewSessionTicket to sess_file.
    let mut c1 = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-alpn",
            "http/1.1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "X25519",
            "-sess_out",
            sess_file.to_str().unwrap(),
            "-ign_eof",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = c1.stdin.take().unwrap();
        stdin.write_all(b"GET /1 HTTP/1.1\r\n\r\n").unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(80));
        stdin.write_all(b"QUIT\n").unwrap();
    }
    let out1 = c1.wait_with_output().unwrap();
    assert!(
        String::from_utf8_lossy(&out1.stdout).contains("HTTP/1.1 200 OK"),
        "conn 1 failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );

    // Connection 2: resumes using saved ticket!
    let mut c2 = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-alpn",
            "http/1.1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "X25519",
            "-sess_in",
            sess_file.to_str().unwrap(),
            "-ign_eof",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = c2.stdin.take().unwrap();
        stdin.write_all(b"GET /resumed HTTP/1.1\r\n\r\n").unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(80));
        stdin.write_all(b"QUIT\n").unwrap();
    }
    let out2 = c2.wait_with_output().unwrap();
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let (st1, st2) = server.join().unwrap();

    assert!(
        stdout2.contains("Reused, TLSv1.3") && stdout2.contains("HTTP/1.1 200 OK"),
        "expected OpenSSL TLS 1.3 session resumption:\n{stdout2}"
    );
    assert!(!st1.resumed && st1.p256_ops == 1 && st1.x25519_ops == 1);
    assert!(
        st2.resumed && st2.p256_ops == 0 && st2.x25519_ops == 1,
        "psk_dhe_ke resumption must skip P-256 sign completely!"
    );

    // Verify PFS-only policy (`BSSL-DIFF-4` DIFF-01): a client offering ONLY `psk_ke` (0x00)
    // without `psk_dhe_ke` MUST NOT resume without DHE (receives HRR or full handshake with DHE).
    let chain = [p.server_cert_der.as_slice()];
    let tk = TicketKey::from_raw_key(ticket_key_raw);
    let mut cfg = ServerConfig::new(&chain);
    cfg.ticket_key = Some(&tk);
    cfg.now_unix_secs = 1_700_000_000;
    let mut sym = OpenSslSym;
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 4096];

    let psk = [0x99u8; 32];
    let ticket_blob = mint_test_ticket(&mut sym, &tk, &psk, 1_700_000_000, 3600);
    let (_c_sk, c_pk) = x25519_keygen();
    // Client sends `psk_ke` (0x00) ONLY + X25519 share -> MUST NOT resume; runs full P-256 handshake!
    let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), Some((&ticket_blob, &psk, false)));
    let mut wire = vec![22, 0x03, 0x03, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
    wire.extend_from_slice(&ch);

    let mut slot = HandshakeSlot::new();
    slot.feed_wire(&wire).unwrap();
    let flight_len = match slot
        .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
        .unwrap()
    {
        HandshakePoll::WriteOutput(n) => n,
        other => panic!("expected full handshake WriteOutput for psk_ke-only client, got {other:?}"),
    };
    assert_eq!(x25519.total_submitted, 1, "PFS-only must perform X25519 DHE");
    assert_eq!(p256.total_signed, 1, "psk_ke-only must fall back to full P-256 handshake");
    let (_cli, cf_rec) =
        client_process_server_flight(&sym, &ch, &_c_sk, &tx_out[..flight_len], None);
    slot.feed_wire(&cf_rec).unwrap();
    match slot
        .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
        .unwrap()
    {
        HandshakePoll::Complete { conn, written } => {
            assert!(!conn.is_resumed(), "psk_ke MUST NOT resume");
            assert_eq!(
                written, 0,
                "must NOT emit NewSessionTicket when client omitted psk_dhe_ke"
            );
        }
        other => panic!("expected Complete, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Test 5: Real OpenSSL `acme-tls/1` ALPN negotiation & cert switching
// ---------------------------------------------------------------------------

#[test]
fn test_openssl_acme_tls_alpn01_cert_switching() {
    let p = pki();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let cert_der = p.server_cert_der.clone();
    let acme_der = p.acme_cert_der.clone();
    let key_pem = p.key_pem.clone();

    let server = std::thread::spawn(move || {
        let chain = [cert_der.as_slice()];
        let mut cfg = ServerConfig::new(&chain);
        cfg.acme_alpn_cert_der = Some(&acme_der);
        let (s1, _) = listener.accept().unwrap();
        let st1 = serve_one_tcp_conn(s1, &cfg, &key_pem, 256, 0, 16);
        let (s2, _) = listener.accept().unwrap();
        let st2 = serve_one_tcp_conn(s2, &cfg, &key_pem, 256, 0, 16);
        (st1, st2)
    });

    // Conn 1: acme-tls/1 -> must negotiate acme-tls/1 AND serve CN=acme-alpn-challenge.localhost!
    let out_acme = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-alpn",
            "acme-tls/1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "X25519",
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let stdout_acme = String::from_utf8_lossy(&out_acme.stdout);

    // Conn 2: http/1.1 -> must negotiate http/1.1 AND serve CN=bao-primary.localhost!
    let out_http = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-alpn",
            "http/1.1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "X25519",
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let stdout_http = String::from_utf8_lossy(&out_http.stdout);
    let (st1, st2) = server.join().unwrap();

    assert!(
        stdout_acme.contains("ALPN protocol: acme-tls/1")
            && stdout_acme.contains("acme-alpn-challenge.localhost"),
        "expected ACME TLS-ALPN-01 cert switch:\n{stdout_acme}"
    );
    assert!(
        stdout_http.contains("ALPN protocol: http/1.1")
            && stdout_http.contains("bao-primary.localhost"),
        "expected primary cert for http/1.1:\n{stdout_http}"
    );
    assert_eq!(st1.alpn, SelectedAlpn::AcmeTls1);
    assert_eq!(st2.alpn, SelectedAlpn::Http11);
}

// ---------------------------------------------------------------------------
// Test 6: 4 concurrent BIO handshakes on 1 thread + cancel()
// ---------------------------------------------------------------------------

#[test]
fn test_four_parallel_bio_handshakes_and_cancel() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let cfg = ServerConfig::new(&chain);
    let mut x25519 = DelayedBioX25519::new(2, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 2);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 8192];

    let mut slots = [
        HandshakeSlot::new(),
        HandshakeSlot::new(),
        HandshakeSlot::new(),
        HandshakeSlot::new(),
    ];
    let mut clients = Vec::new();

    // Feed all 4 ClientHellos and poll once: ALL 4 must sit in PendingX25519 concurrently!
    for slot in &mut slots {
        let (c_sk, c_pk) = x25519_keygen();
        let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);
        slot.feed_wire(&wire).unwrap();
        let poll = slot
            .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap();
        assert!(matches!(poll, HandshakePoll::PendingX25519(_)));
        clients.push((c_sk, ch));
    }
    assert_eq!(x25519.max_concurrent, 4, "all 4 BIO cores ran in parallel!");
    assert_eq!(x25519.queue_depth(), 4);
    assert_eq!(p256.queue_depth(), 4, "all 4 P-256 sign jobs ran in parallel with X25519!");

    // Test cancelling slot #3 frees BOTH its BIO X25519 and P-256 slots cleanly!
    slots[3].cancel(&mut x25519, &mut p256);
    assert_eq!(x25519.cancelled, 1);
    assert_eq!(p256.cancelled, 1);
    assert_eq!(x25519.queue_depth(), 3);
    assert_eq!(p256.queue_depth(), 3);

    // Complete slots 0..3 concurrently!
    let mut flights: [Option<Vec<u8>>; 3] = [None, None, None];
    for _tick in 0..10 {
        for i in 0..3 {
            if flights[i].is_some() {
                continue;
            }
            if let HandshakePoll::WriteOutput(n) = slots[i]
                .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap()
            {
                flights[i] = Some(tx_out[..n].to_vec());
            }
        }
    }
    for i in 0..3 {
        let flight = flights[i].as_ref().expect("slot did not finish server flight");
        let (_cli, cf) =
            client_process_server_flight(&sym, &clients[i].1, &clients[i].0, flight, None);
        slots[i].feed_wire(&cf).unwrap();
        assert!(matches!(
            slots[i]
                .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap(),
            HandshakePoll::Complete { .. }
        ));
    }
}

// ---------------------------------------------------------------------------
// Test 6b: Parallel X25519 || P-256 latency hiding, dual cancel(), QueueFull retry
// ---------------------------------------------------------------------------

#[test]
fn test_parallel_x25519_and_p256_simultaneous_inflight_and_cancel() {
    let p = pki();

    // Part A: Two real OpenSSL 3.6.5 TLS 1.3 full handshakes:
    //   1) X25519 finishes BEFORE P-256 (delay_x=1, delay_p=3 -> 1 PendingX25519 + 2 PendingP256Sign)
    //   2) P-256 finishes BEFORE X25519 (delay_x=3, delay_p=1 -> 3 PendingX25519 + 0 PendingP256Sign)
    // Both MUST observe `x25519.queue_depth() == 1 && p256.queue_depth() == 1` simultaneously!
    for (delay_x, delay_p, exp_x_yields, exp_p_yields) in [(1, 3, 1, 2), (3, 1, 3, 0)] {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();

        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let chain = [cert_der.as_slice()];
            let cfg = ServerConfig::new(&chain);
            serve_one_tcp_conn_delays(stream, &cfg, &key_pem, 256, delay_x, delay_p, 32)
        });

        let mut child = Command::new("/usr/bin/openssl")
            .args([
                "s_client",
                "-tls1_3",
                "-connect",
                &format!("127.0.0.1:{port}"),
                "-CAfile",
                p.server_cert_pem_path.to_str().unwrap(),
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "X25519",
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();

        {
            let mut stdin = child.stdin.take().unwrap();
            stdin
                .write_all(b"GET /parallel HTTP/1.1\r\nHost: localhost\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(60));
            stdin.write_all(b"QUIT\n").unwrap();
        }
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stats = server.join().unwrap();

        assert!(
            stdout.contains("TLSv1.3") && stdout.contains("HTTP/1.1 200 OK"),
            "parallel OpenSSL handshake failed (delay_x={delay_x}, delay_p={delay_p}):\n{stdout}"
        );
        assert!(
            stats.simultaneous_x25519_and_p256,
            "MUST observe x25519_inflight == 1 && p256_inflight == 1 simultaneously!"
        );
        assert_eq!(stats.pending_x25519_yields, exp_x_yields);
        assert_eq!(stats.pending_p256_yields, exp_p_yields);
        assert_eq!(stats.x25519_ops, 1);
        assert_eq!(stats.p256_ops, 1);
        assert_eq!(stats.requests_handled, 1);
    }

    // Part B: cancel() while BOTH x25519 and p256 are simultaneously in flight (0 leaked slots!).
    let chain = [p.server_cert_der.as_slice()];
    let cfg = ServerConfig::new(&chain);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 8192];
    {
        let mut x25519 = DelayedBioX25519::new(3, 4);
        let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 3);
        let (_c_sk, c_pk) = x25519_keygen();
        let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);

        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wire).unwrap();
        let poll = slot
            .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap();
        assert!(matches!(poll, HandshakePoll::PendingX25519(_)));
        assert_eq!(x25519.queue_depth(), 1);
        assert_eq!(p256.queue_depth(), 1);

        slot.cancel(&mut x25519, &mut p256);
        assert_eq!(x25519.queue_depth(), 0, "X25519 job leaked on cancel!");
        assert_eq!(p256.queue_depth(), 0, "P-256 job leaked on cancel!");
        assert_eq!(x25519.cancelled, 1);
        assert_eq!(p256.cancelled, 1);
    }

    // Part C (`DIFF-5-08`): QueueFull on X25519 or P-256 propagates `CryptoBusy` immediately
    // and cancels any sibling in-flight job so callers can shed cleanly without pinning slots.
    for (x_init_cap, p_init_cap) in [(0usize, 4usize), (4usize, 0usize)] {
        let mut x25519 = DelayedBioX25519::new(1, x_init_cap);
        let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 1);
        p256.capacity = p_init_cap;
        let (_c_sk, c_pk) = x25519_keygen();
        let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);

        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wire).unwrap();

        let err = slot
            .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap_err();
        assert_eq!(err, TlsError::CryptoBusy);
        assert_eq!(x25519.queue_depth(), 0, "sibling X25519 job must be cancelled on QueueFull");
        assert_eq!(p256.queue_depth(), 0, "sibling P-256 job must be cancelled on QueueFull");
    }
}

// ---------------------------------------------------------------------------
// Test 7: Malformed / truncated / oversized record fuzzing (0 panics!)
// ---------------------------------------------------------------------------

#[test]
fn test_fuzz_malformed_truncated_oversized_zero_panics() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let tk = TicketKey::from_raw_key([0x77u8; 16]);
    let mut cfg = ServerConfig::new(&chain);
    cfg.ticket_key = Some(&tk);
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 4096];

    // Structured adversarial inputs.
    let adversarial: &[&[u8]] = &[
        b"",
        b"GET / HTTP/1.1\r\nHost: x\r\n\r\n",
        &[22, 0x03, 0x01, 0x00, 0x00],                   // zero-length record
        &[22, 0x03, 0x01, 0x40, 0x01, 0x01],             // > 16384 record overflow
        &[22, 0x03, 0x01, 0xff, 0xff, 0x01],             // 65535 record overflow
        &[22, 0x03, 0x01, 0x10, 0x01, 0x01],             // > MAX_HANDSHAKE_BUF
        &[20, 0x03, 0x03, 0x00, 0x01, 0x01],             // CCS before CH
        &[21, 0x03, 0x03, 0x00, 0x02, 0x02, 0x28],       // Alert before CH
        &[23, 0x03, 0x03, 0x00, 0x11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        &[22, 0x03, 0x01, 0x00, 0x04, 0x02, 0x00, 0x00, 0x00], // ServerHello from client
    ];
    for &inp in adversarial {
        let mut slot = HandshakeSlot::new();
        if slot.feed_wire(inp).is_ok() {
            let _ = slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out);
        }
    }

    // All-zero X25519 client public key (RFC 7748 low-order point -> must be rejected!).
    {
        let ch = build_pq_client_hello(&[0u8; 32], Some(b"http/1.1"), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wire).unwrap();
        let res = slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out);
        assert!(res.is_err(), "all-zero X25519 share MUST be rejected!");
    }

    // Truncate a valid ClientHello at EVERY single byte length and mutate record header to match.
    let (_sk, pk) = x25519_keygen();
    let valid_ch = build_pq_client_hello(&pk, Some(b"http/1.1"), None);
    for trunc in 1..valid_ch.len() {
        let mut bad = valid_ch[..trunc].to_vec();
        if bad.len() >= 4 {
            let body = bad.len() - 4;
            bad[1] = ((body >> 16) & 0xff) as u8;
            bad[2] = ((body >> 8) & 0xff) as u8;
            bad[3] = (body & 0xff) as u8;
        }
        let mut wire = vec![22, 0x03, 0x01, (bad.len() >> 8) as u8, (bad.len() & 0xff) as u8];
        wire.extend_from_slice(&bad);
        let mut slot = HandshakeSlot::new();
        if slot.feed_wire(&wire).is_ok() {
            let _ = slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out);
        }
    }

    // Build one valid EstablishedConn and fuzz `decrypt_record` with 2,000 adversarial inputs!
    let mut conn = make_established_conn_pair(&p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch).0;
    let mut rng_state = 0xdead_beef_cafe_babe_u64;
    let mut next_u8 = || -> u8 {
        rng_state ^= rng_state << 13;
        rng_state ^= rng_state >> 7;
        rng_state ^= rng_state << 17;
        (rng_state & 0xff) as u8
    };
    let mut fuzz_buf = [0u8; 256];
    for iter in 0..2000usize {
        let len = (iter % 250) + 1;
        for b in &mut fuzz_buf[..len] {
            *b = next_u8();
        }
        // Fuzz HandshakeSlot
        let mut slot = HandshakeSlot::new();
        if slot.feed_wire(&fuzz_buf[..len]).is_ok() {
            let _ = slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out);
        }
        // Fuzz EstablishedConn (verify fatal poison prevents retry after first error!)
        let _ = conn.decrypt_record(&fuzz_buf[..len], &mut scratch, &sym);
        if len >= 22 && iter < 32 {
            // Fresh EstablishedConn MUST return BadRecordMac on tampered type=23 record and poison itself!
            let mut fresh =
                make_established_conn_pair(&p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch)
                    .0;
            fuzz_buf[0] = 23;
            fuzz_buf[1] = 0x03;
            fuzz_buf[2] = 0x03;
            let pay = (len - 5) as u16;
            fuzz_buf[3] = (pay >> 8) as u8;
            fuzz_buf[4] = (pay & 0xff) as u8;
            assert_eq!(
                fresh.decrypt_record(&fuzz_buf[..len], &mut scratch, &sym),
                Err(TlsError::BadRecordMac)
            );
            assert!(fresh.is_fatal());
            assert_eq!(
                fresh.decrypt_record(&fuzz_buf[..len], &mut scratch, &sym),
                Err(TlsError::UnexpectedMessage)
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Test 8: 256 concurrent EstablishedConns static RAM footprint + perf check
// ---------------------------------------------------------------------------

#[test]
fn test_256_concurrent_established_conns_footprint() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let cfg = ServerConfig::new(&chain);
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();

    // Zero heap allocations: fixed array of 256 EstablishedConns!
    let mut pool: [Option<EstablishedConn>; 256] = [const { None }; 256];
    let mut clients: Vec<MiniTlsClient> = Vec::with_capacity(256);

    let t0 = Instant::now();
    for slot in &mut pool {
        let (server_conn, client_conn) =
            make_established_conn_pair(&p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
        *slot = Some(server_conn);
        clients.push(client_conn);
    }
    let hs_elapsed = t0.elapsed();

    // Encrypt & decrypt one real record on ALL 256 connections using ONE shared RecordScratch!
    let mut wire = [0u8; 256];
    for i in 0..256 {
        let msg = format!("hello-conn-{i}");
        let n = clients[i].encrypt_app(msg.as_bytes(), &mut wire, &sym);
        let conn = pool[i].as_mut().unwrap();
        match conn.decrypt_record(&wire[..n], &mut scratch, &sym).unwrap() {
            DecryptEvent::AppData { len, .. } => {
                assert_eq!(&scratch.buf[..len], msg.as_bytes());
            }
            other => panic!("unexpected event: {other:?}"),
        }
    }

    let per_conn = core::mem::size_of::<EstablishedConn>();
    let pool_bytes = core::mem::size_of_val(&pool);
    let hs_slot = core::mem::size_of::<HandshakeSlot>();
    let scratch_bytes = core::mem::size_of::<RecordScratch>();
    let budget_1_2_mib = 1_258_291usize;
    let tls_overhead_8_hs = scratch_bytes + 8 * hs_slot;
    let max_tls_only_in_1_2_mib = (budget_1_2_mib - tls_overhead_8_hs) / core::mem::size_of::<Option<EstablishedConn>>();
    eprintln!(
        "[256-CONN REPORT] per_conn={} B | 256 pool={} B ({:.2} KiB) | HandshakeSlot={} B | RecordScratch={} B | max TLS-only conns in 1.2 MiB (with 8 HS slots + 1 scratch)={} | 256 handshakes in {:?}",
        per_conn,
        pool_bytes,
        pool_bytes as f64 / 1024.0,
        hs_slot,
        scratch_bytes,
        max_tls_only_in_1_2_mib,
        hs_elapsed
    );
    assert!(pool_bytes <= 65_536, "256 EstablishedConns should fit easily in < 64 KiB!");
}

// ---------------------------------------------------------------------------
// Helpers: Synthetic PQ ClientHello builder & minimal TLS 1.3 client verifier
// ---------------------------------------------------------------------------

fn build_pq_client_hello(
    x25519_pk: &[u8; 32],
    alpn: Option<&[u8]>,
    psk: Option<(&[u8], &[u8; 32], bool)>, // (ticket, psk_secret, include_dhe)
) -> Vec<u8> {
    let mut exts = Vec::new();
    // supported_versions = [0x0304]
    exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
    // supported_groups = [X25519MLKEM768 (0x11ec), X25519 (0x001d)]
    exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x06, 0x00, 0x04, 0x11, 0xec, 0x00, 0x1d]);
    // signature_algorithms = [0x0403]
    exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
    // ALPN
    if let Some(proto) = alpn {
        let list_len = (1 + proto.len()) as u16;
        let ext_len = 2 + list_len;
        exts.extend_from_slice(&0x0010u16.to_be_bytes());
        exts.extend_from_slice(&ext_len.to_be_bytes());
        exts.extend_from_slice(&list_len.to_be_bytes());
        exts.push(proto.len() as u8);
        exts.extend_from_slice(proto);
    }

    // key_share: 1216-byte dummy X25519MLKEM768 (0x11ec) FIRST + 32-byte X25519 (0x001d) SECOND!
    {
        let mut ks = Vec::new();
        ks.extend_from_slice(&0x11ecu16.to_be_bytes());
        ks.extend_from_slice(&1216u16.to_be_bytes());
        ks.extend_from_slice(&[0xab; 1216]);
        ks.extend_from_slice(&0x001du16.to_be_bytes());
        ks.extend_from_slice(&32u16.to_be_bytes());
        ks.extend_from_slice(x25519_pk);

        exts.extend_from_slice(&0x0033u16.to_be_bytes());
        exts.extend_from_slice(&((2 + ks.len()) as u16).to_be_bytes());
        exts.extend_from_slice(&(ks.len() as u16).to_be_bytes());
        exts.extend_from_slice(&ks);

        // Add padding extension (0x0015) so total ClientHello is ~2,050 bytes (typical Chrome PQ size).
        exts.extend_from_slice(&0x0015u16.to_be_bytes());
        exts.extend_from_slice(&600u16.to_be_bytes());
        exts.extend_from_slice(&[0u8; 600]);
    }

    if let Some((ticket, _secret, dhe)) = psk {
        // psk_key_exchange_modes
        let mode = if dhe { 0x01u8 } else { 0x00u8 };
        exts.extend_from_slice(&[0x00, 0x2d, 0x00, 0x02, 0x01, mode]);
        // pre_shared_key MUST be last! Reserve 35 bytes for binders (2 len + 1 blen + 32 binder).
        let ids_len = 2 + ticket.len() + 4;
        let binders_len = 1 + 32;
        let psk_ext_len = 2 + ids_len + 2 + binders_len;
        exts.extend_from_slice(&0x0029u16.to_be_bytes());
        exts.extend_from_slice(&(psk_ext_len as u16).to_be_bytes());
        exts.extend_from_slice(&(ids_len as u16).to_be_bytes());
        exts.extend_from_slice(&(ticket.len() as u16).to_be_bytes());
        exts.extend_from_slice(ticket);
        exts.extend_from_slice(&0u32.to_be_bytes());
        exts.extend_from_slice(&(binders_len as u16).to_be_bytes());
        exts.push(32);
        exts.extend_from_slice(&[0u8; 32]); // placeholder filled below
    } else {
        // Full handshake advertises `psk_dhe_ke` so server may issue NewSessionTicket (RFC 8446 §4.2.9).
        exts.extend_from_slice(&[0x00, 0x2d, 0x00, 0x02, 0x01, 0x01]);
    }

    let mut body = Vec::new();
    body.extend_from_slice(&[0x03, 0x03]); // legacy_version
    body.extend_from_slice(&[0x33u8; 32]); // random
    body.push(32);
    body.extend_from_slice(&[0x55u8; 32]); // legacy_session_id (middlebox compat)
    body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]); // TLS_AES_128_GCM_SHA256
    body.extend_from_slice(&[0x01, 0x00]); // null compression
    body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
    body.extend_from_slice(&exts);

    let mut msg = vec![
        0x01,
        ((body.len() >> 16) & 0xff) as u8,
        ((body.len() >> 8) & 0xff) as u8,
        (body.len() & 0xff) as u8,
    ];
    msg.extend_from_slice(&body);

    if let Some((_ticket, secret, _dhe)) = psk {
        let sym = OpenSslSym;
        let binders_offset = msg.len() - 35;
        let mut h = Sha256::new();
        h.update(&msg[..binders_offset]);
        let trunc = h.finalize_clone();
        let early = hkdf_extract(&sym, &[0u8; 32], secret);
        let bkey = derive_secret(&sym, &early, b"res binder", &EMPTY_SHA256);
        let fkey = hkdf_expand_label::<32>(&sym, &bkey, b"finished", b"");
        let binder = hmac_sha256(&sym, &fkey, &trunc);
        let end = msg.len();
        msg[end - 32..end].copy_from_slice(&binder);
    }
    msg
}

struct MiniTlsClient {
    c_app_secret: [u8; 32],
    c_key: [u8; 16],
    c_iv: [u8; 12],
    c_seq: u64,
    s_key: [u8; 16],
    s_iv: [u8; 12],
    s_seq: u64,
}

impl MiniTlsClient {
    fn encrypt_inner(&mut self, inner_type: u8, pt: &[u8], out: &mut [u8], sym: &dyn SymCrypto) -> usize {
        let inner_len = pt.len() + 1;
        let rec_len = inner_len + 16;
        let aad = [23, 0x03, 0x03, (rec_len >> 8) as u8, (rec_len & 0xff) as u8];
        out[..5].copy_from_slice(&aad);
        out[5..5 + pt.len()].copy_from_slice(pt);
        out[5 + pt.len()] = inner_type;
        let nonce = make_nonce(&self.c_iv, self.c_seq);
        let tag = sym
            .aes128_gcm_encrypt_in_place(&self.c_key, &nonce, &aad, &mut out[5..5 + inner_len])
            .unwrap();
        out[5 + inner_len..5 + rec_len].copy_from_slice(&tag);
        self.c_seq += 1;
        5 + rec_len
    }

    fn encrypt_app(&mut self, pt: &[u8], out: &mut [u8], sym: &dyn SymCrypto) -> usize {
        self.encrypt_inner(23, pt, out, sym)
    }

    fn encrypt_key_update(&mut self, req: u8, out: &mut [u8], sym: &dyn SymCrypto) -> usize {
        let n = self.encrypt_inner(22, &[0x18, 0x00, 0x00, 0x01, req], out, sym);
        self.c_app_secret = hkdf_expand_label::<32>(sym, &self.c_app_secret, b"traffic upd", b"");
        let (k, iv) = traffic_keys(sym, &self.c_app_secret);
        self.c_key = k;
        self.c_iv = iv;
        self.c_seq = 0;
        n
    }

    fn decrypt_server_record(&mut self, rec: &[u8], sym: &dyn SymCrypto) -> (u8, Vec<u8>) {
        assert_eq!(rec[0], 23);
        let rec_len = u16::from_be_bytes([rec[3], rec[4]]) as usize;
        let ct_len = rec_len - 16;
        let mut pt = rec[5..5 + ct_len].to_vec();
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&rec[5 + ct_len..5 + rec_len]);
        sym.aes128_gcm_decrypt_in_place(&self.s_key, &make_nonce(&self.s_iv, self.s_seq), &rec[..5], &mut pt, &tag)
            .expect("client decrypt server record");
        self.s_seq += 1;
        let inner_type = pt.pop().unwrap();
        (inner_type, pt)
    }
}

fn client_process_server_flight(
    sym: &dyn SymCrypto,
    ch_msg: &[u8],
    client_sk: &[u8; 32],
    flight: &[u8],
    psk: Option<&[u8; 32]>,
) -> (MiniTlsClient, Vec<u8>) {
    // 1. Parse ServerHello record.
    assert_eq!(flight[0], 22);
    let sh_len = u16::from_be_bytes([flight[3], flight[4]]) as usize;
    let sh = &flight[5..5 + sh_len];
    assert_eq!(sh[0], 0x02);
    // Verify NOT HelloRetryRequest magic random!
    const HRR_RANDOM: [u8; 32] = [
        0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C, 0x02, 0x1E, 0x65, 0xB8,
        0x91, 0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E, 0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8,
        0x33, 0x9C,
    ];
    assert_ne!(&sh[6..38], &HRR_RANDOM, "must NOT emit HelloRetryRequest!");

    // Extract server X25519 key share (if present).
    let sid_len = sh[38] as usize;
    let mut pos = 39 + sid_len + 2 + 1;
    let ext_len = u16::from_be_bytes([sh[pos], sh[pos + 1]]) as usize;
    pos += 2;
    let ext_end = pos + ext_len;
    let mut server_pk: Option<[u8; 32]> = None;
    while pos < ext_end {
        let et = u16::from_be_bytes([sh[pos], sh[pos + 1]]);
        let el = u16::from_be_bytes([sh[pos + 2], sh[pos + 3]]) as usize;
        pos += 4;
        if et == 0x0033 {
            let mut pk = [0u8; 32];
            pk.copy_from_slice(&sh[pos + 4..pos + 36]);
            server_pk = Some(pk);
        }
        pos += el;
    }

    let mut transcript = Sha256::new();
    transcript.update(ch_msg);
    transcript.update(sh);
    let th_sh = transcript.finalize_clone();

    let early = hkdf_extract(sym, &[0u8; 32], psk.map(|p| &p[..]).unwrap_or(&[0u8; 32]));
    let derived_early = derive_secret(sym, &early, b"derived", &EMPTY_SHA256);
    let shared = match server_pk {
        Some(pk) => x25519_dh(client_sk, &pk).unwrap(),
        None => [0u8; 32],
    };
    let hs = hkdf_extract(sym, &derived_early, &shared);
    let c_hs = derive_secret(sym, &hs, b"c hs traffic", &th_sh);
    let s_hs = derive_secret(sym, &hs, b"s hs traffic", &th_sh);
    let derived_hs = derive_secret(sym, &hs, b"derived", &EMPTY_SHA256);
    let master = hkdf_extract(sym, &derived_hs, &[0u8; 32]);

    // Skip optional CCS and decrypt encrypted handshake record.
    let mut off = 5 + sh_len;
    if flight[off] == 20 {
        off += 6;
    }
    assert_eq!(flight[off], 23);
    let enc_len = u16::from_be_bytes([flight[off + 3], flight[off + 4]]) as usize;
    let aad = &flight[off..off + 5];
    let mut pt = flight[off + 5..off + 5 + enc_len - 16].to_vec();
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&flight[off + 5 + enc_len - 16..off + 5 + enc_len]);
    let (sk, siv) = traffic_keys(sym, &s_hs);
    sym.aes128_gcm_decrypt_in_place(&sk, &make_nonce(&siv, 0), aad, &mut pt, &tag)
        .expect("client decrypt of server flight failed");
    assert_eq!(*pt.last().unwrap(), 22);
    pt.pop();

    transcript.update(&pt);
    let th_sf = transcript.finalize_clone();
    let c_ap = derive_secret(sym, &master, b"c ap traffic", &th_sf);
    let s_ap = derive_secret(sym, &master, b"s ap traffic", &th_sf);
    let (c_key, c_iv) = traffic_keys(sym, &c_ap);
    let (s_key, s_iv) = traffic_keys(sym, &s_ap);

    // Build ClientFinished encrypted under client_hs_traffic_secret.
    let cf_key = hkdf_expand_label::<32>(sym, &c_hs, b"finished", b"");
    let vd = hmac_sha256(sym, &cf_key, &th_sf);
    let mut cf_inner = Vec::with_capacity(37);
    cf_inner.extend_from_slice(&[0x14, 0x00, 0x00, 0x20]);
    cf_inner.extend_from_slice(&vd);
    cf_inner.push(22);

    let rec_len = cf_inner.len() + 16;
    let cf_aad = [23, 0x03, 0x03, (rec_len >> 8) as u8, (rec_len & 0xff) as u8];
    let (chk, chiv) = traffic_keys(sym, &c_hs);
    let cf_tag = sym
        .aes128_gcm_encrypt_in_place(&chk, &make_nonce(&chiv, 0), &cf_aad, &mut cf_inner)
        .unwrap();
    let mut wire = Vec::new();
    wire.extend_from_slice(&[20, 0x03, 0x03, 0x00, 0x01, 0x01]); // middlebox CCS
    wire.extend_from_slice(&cf_aad);
    wire.extend_from_slice(&cf_inner);
    wire.extend_from_slice(&cf_tag);

    (
        MiniTlsClient {
            c_app_secret: c_ap,
            c_key,
            c_iv,
            c_seq: 0,
            s_key,
            s_iv,
            s_seq: 0,
        },
        wire,
    )
}

fn mint_test_ticket(
    sym: &mut dyn SymCrypto,
    tk: &TicketKey,
    psk: &[u8; 32],
    issued_at_secs: u64,
    issued_lifetime_secs: u32,
) -> Vec<u8> {
    let mut salt = [0u8; 12];
    sym.fill_random(&mut salt).unwrap();
    let mut pt = [0u8; 48];
    pt[0] = 2;
    pt[1] = 1; // Http11
    pt[2..4].copy_from_slice(&0x1301u16.to_be_bytes());
    pt[4..8].copy_from_slice(&issued_lifetime_secs.to_be_bytes());
    pt[8..16].copy_from_slice(&issued_at_secs.to_be_bytes());
    pt[16..48].copy_from_slice(psk);
    let mac = hmac_sha256(sym, &tk.key, &salt);
    let mut subkey = [0u8; 16];
    subkey.copy_from_slice(&mac[..16]);
    let mut aad = [0u8; 20];
    aad[..16].copy_from_slice(b"bao-tls13-tkt-v2");
    aad[16..20].copy_from_slice(&tk.id);
    let tag = sym
        .aes128_gcm_encrypt_in_place(&subkey, &salt, &aad, &mut pt)
        .unwrap();
    let mut out = Vec::with_capacity(80);
    out.extend_from_slice(&tk.id);
    out.extend_from_slice(&salt);
    out.extend_from_slice(&pt);
    out.extend_from_slice(&tag);
    out
}

fn make_established_conn_pair_alpn(
    _p: &TestPki,
    cfg: &ServerConfig<'_>,
    alpn: Option<&[u8]>,
    x25519: &mut DelayedBioX25519,
    p256: &mut DelayedP256Signer,
    sym: &mut OpenSslSym,
    scratch: &mut RecordScratch,
) -> (EstablishedConn, MiniTlsClient, Vec<u8>) {
    let (c_sk, c_pk) = x25519_keygen();
    let ch = build_pq_client_hello(&c_pk, alpn, None);
    let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
    wire.extend_from_slice(&ch);
    let mut tx_out = [0u8; 4096];
    let mut slot = HandshakeSlot::new();
    slot.feed_wire(&wire).unwrap();
    let flight_len = match slot
        .poll(cfg, x25519, p256, sym, scratch, &mut tx_out)
        .unwrap()
    {
        HandshakePoll::WriteOutput(n) => n,
        other => panic!("unexpected: {other:?}"),
    };
    let (cli, cf) = client_process_server_flight(sym, &ch, &c_sk, &tx_out[..flight_len], None);
    slot.feed_wire(&cf).unwrap();
    match slot
        .poll(cfg, x25519, p256, sym, scratch, &mut tx_out)
        .unwrap()
    {
        HandshakePoll::Complete { conn, written } => (conn, cli, tx_out[..written].to_vec()),
        other => panic!("unexpected: {other:?}"),
    }
}

fn make_established_conn_pair(
    p: &TestPki,
    cfg: &ServerConfig<'_>,
    x25519: &mut DelayedBioX25519,
    p256: &mut DelayedP256Signer,
    sym: &mut OpenSslSym,
    scratch: &mut RecordScratch,
) -> (EstablishedConn, MiniTlsClient) {
    let (conn, cli, _) =
        make_established_conn_pair_alpn(p, cfg, Some(b"http/1.1"), x25519, p256, sym, scratch);
    (conn, cli)
}

// ---------------------------------------------------------------------------
// Security Audit Regression Tests (TLS-01 .. TLS-04)
// ---------------------------------------------------------------------------

#[test]
fn test_tls01_reject_unauthenticated_plaintext_alert() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let cfg = ServerConfig::new(&chain);
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let (mut conn, mut cli) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);

    // Forged plaintext close_notify and fatal alert MUST fail AEAD-first with BadRecordMac
    // (`BSSL-DIFF-3` DIFF-R05/R06) and poison `EstablishedConn` (`REMOVE-02` / `DIFF-R04`).
    let forged_close_notify = [21u8, 0x03, 0x03, 0x00, 0x02, 1, 0];
    let forged_fatal_alert = [21u8, 0x03, 0x03, 0x00, 0x02, 2, 40];
    assert_eq!(
        conn.decrypt_record(&forged_close_notify, &mut scratch, &sym),
        Err(TlsError::BadRecordMac)
    );
    assert!(!conn.is_peer_closed());
    assert!(conn.is_fatal(), "fatal record error MUST poison EstablishedConn");
    // Once poisoned, further reads fail closed with UnexpectedMessage and keys are wiped.
    assert_eq!(
        conn.decrypt_record(&forged_fatal_alert, &mut scratch, &sym),
        Err(TlsError::UnexpectedMessage)
    );
    // One-shot encrypted fatal alert MUST still work, then permanently poison TX too!
    let mut alert_tx = [0u8; 64];
    assert_eq!(
        conn.encrypt_fatal_alert(TlsError::BadRecordMac.alert_description(), &mut alert_tx, &sym)
            .unwrap(),
        24
    );
    assert_eq!(
        conn.encrypt_fatal_alert(20, &mut alert_tx, &sym),
        Err(TlsError::UnexpectedMessage)
    );

    // Fresh connection: real AEAD-authenticated close_notify MUST succeed.
    let (mut conn_ok, mut cli_ok) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
    let _ = &mut cli;
    let mut wire = [0u8; 64];
    let n = cli_ok.encrypt_inner(21, &[1, 0], &mut wire, &sym);
    assert!(matches!(
        conn_ok.decrypt_record(&wire[..n], &mut scratch, &sym),
        Ok(DecryptEvent::CloseNotify { .. })
    ));
    assert!(conn_ok.is_peer_closed());
}

#[test]
fn test_tls02_key_update_cap_invalid_request_and_acme_reject() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let mut cfg = ServerConfig::new(&chain);
    cfg.acme_alpn_cert_der = Some(&p.acme_cert_der);
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();

    // 1. Consecutive cap at 32 peer KeyUpdates (`MAX_PEER_KEY_UPDATES`); non-empty AppData resets!
    let (mut conn, mut cli) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
    let mut wire = [0u8; 64];
    let mut tx_buf = [0u8; 64];
    // Send 10 KeyUpdates, then AppData (resets counter), then 32 consecutive KeyUpdates -> 33rd fails!
    for _ in 0..10 {
        let n = cli.encrypt_key_update(1, &mut wire, &sym);
        assert_eq!(
            conn.decrypt_record(&wire[..n], &mut scratch, &sym),
            Ok(DecryptEvent::KeyUpdated {
                consumed: n,
                reply_requested: true,
            })
        );
        // Reply clears `FLAG_KEY_UPDATE_PENDING` so next reply_requested is true.
        assert!(conn.encrypt_key_update(false, &mut tx_buf, &sym).is_ok());
    }
    let n_app = cli.encrypt_app(b"ping", &mut wire, &sym);
    assert_eq!(
        conn.decrypt_record(&wire[..n_app], &mut scratch, &sym),
        Ok(DecryptEvent::AppData {
            consumed: n_app,
            len: 4
        })
    );
    for _ in 0..tls_slim::MAX_PEER_KEY_UPDATES {
        let n = cli.encrypt_key_update(0, &mut wire, &sym);
        assert_eq!(
            conn.decrypt_record(&wire[..n], &mut scratch, &sym),
            Ok(DecryptEvent::KeyUpdated {
                consumed: n,
                reply_requested: false,
            })
        );
    }
    let n_over = cli.encrypt_key_update(0, &mut wire, &sym);
    assert_eq!(
        conn.decrypt_record(&wire[..n_over], &mut scratch, &sym),
        Err(TlsError::UnexpectedMessage)
    );

    // 2. request_update > 1 MUST return IllegalParameter.
    let (mut conn2, mut cli2) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
    let n_bad = cli2.encrypt_key_update(2, &mut wire, &sym);
    assert_eq!(
        conn2.decrypt_record(&wire[..n_bad], &mut scratch, &sym),
        Err(TlsError::IllegalParameter)
    );

    // 3. KeyUpdate on AcmeTls1 connection MUST be rejected on both RX and TX.
    let (mut acme_conn, mut acme_cli, _) = make_established_conn_pair_alpn(
        p,
        &cfg,
        Some(b"acme-tls/1"),
        &mut x25519,
        &mut p256,
        &mut sym,
        &mut scratch,
    );
    assert_eq!(acme_conn.alpn(), SelectedAlpn::AcmeTls1);
    let n_ku = acme_cli.encrypt_key_update(0, &mut wire, &sym);
    assert_eq!(
        acme_conn.decrypt_record(&wire[..n_ku], &mut scratch, &sym),
        Err(TlsError::UnexpectedMessage)
    );
    let mut tx_out = [0u8; 64];
    assert_eq!(
        acme_conn.encrypt_key_update(false, &mut tx_out, &sym),
        Err(TlsError::UnexpectedMessage)
    );
}

#[test]
fn test_tls03_ticket_expiry_unsynced_clock_and_lifetime_clamp() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let tk = TicketKey::from_raw_key([0x5au8; 16]);
    let psk = [0x88u8; 32];
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();

    // 1. now_unix_secs == 0 -> refuses issuing NewSessionTicket!
    let mut cfg_unsynced = ServerConfig::new(&chain);
    cfg_unsynced.ticket_key = Some(&tk);
    cfg_unsynced.now_unix_secs = 0;
    let (_conn, _cli, nst_wire) = make_established_conn_pair_alpn(
        p,
        &cfg_unsynced,
        Some(b"http/1.1"),
        &mut x25519,
        &mut p256,
        &mut sym,
        &mut scratch,
    );
    assert!(
        nst_wire.is_empty(),
        "must NOT emit NewSessionTicket when now_unix_secs == 0"
    );

    // Helper: try PFS `psk_dhe_ke` resumption with a minted ticket; returns true iff resumed (0 P-256 signs).
    let mut try_resume = |cfg: &ServerConfig<'_>, issued_at: u64, issued_lifetime: u32| -> bool {
        let before_p256 = p256.total_signed;
        let tkt = mint_test_ticket(&mut sym, &tk, &psk, issued_at, issued_lifetime);
        let (c_sk, c_pk) = x25519_keygen();
        let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), Some((&tkt, &psk, true)));
        let mut wire = vec![22, 0x03, 0x03, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);
        let mut slot = HandshakeSlot::new();
        let mut tx_out = [0u8; 4096];
        slot.feed_wire(&wire).unwrap();
        let flen = match slot
            .poll(cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("unexpected poll: {other:?}"),
        };
        let resumed = p256.total_signed == before_p256;
        let (_cli, cf) = client_process_server_flight(
            &sym,
            &ch,
            &c_sk,
            &tx_out[..flen],
            if resumed { Some(&psk) } else { None },
        );
        slot.feed_wire(&cf).unwrap();
        match slot
            .poll(cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap()
        {
            HandshakePoll::Complete { conn, .. } => {
                assert_eq!(conn.is_resumed(), resumed);
                resumed
            }
            other => panic!("unexpected complete: {other:?}"),
        }
    };

    // 2. Unsynced clock (now_unix_secs == 0) refuses accepting valid ticket.
    assert!(!try_resume(&cfg_unsynced, 1_700_000_000, 3600));

    // 3. Synced clock: rejects issued_at == 0, future issued_at, and elapsed >= lifetime (`DIFF-06`)!
    let mut cfg = ServerConfig::new(&chain);
    cfg.ticket_key = Some(&tk);
    cfg.now_unix_secs = 1_700_000_000;
    cfg.ticket_lifetime_secs = 3600;
    assert!(!try_resume(&cfg, 0, 3600), "issued_at == 0 MUST be rejected");
    assert!(
        !try_resume(&cfg, 1_700_000_001, 3600),
        "future issued_at MUST be rejected"
    );
    assert!(
        !try_resume(&cfg, 1_700_000_000 - 3600, 3600),
        "elapsed == lifetime MUST be rejected (strict >=)"
    );
    assert!(
        try_resume(&cfg, 1_700_000_000 - 3599, 3600),
        "valid ticket within lifetime MUST resume"
    );
    // Bound issued_lifetime prevents retroactive resurrection (`DIFF-05`):
    assert!(
        !try_resume(&cfg, 1_700_000_000 - 60, 60),
        "ticket minted with 60s lifetime MUST stay expired even when config lifetime is 3600s"
    );

    // 4. Lifetime clamping to <= 604_800 seconds (7 days) on both issue and verify!
    cfg.ticket_lifetime_secs = 999_999;
    assert!(
        !try_resume(&cfg, 1_700_000_000 - 604_800, 604_800),
        "ticket at 7-day RFC 8446 clamp boundary MUST be rejected (strict >=)"
    );
    assert!(
        try_resume(&cfg, 1_700_000_000 - 604_799, 604_800),
        "ticket within 7-day boundary MUST resume"
    );
    let (_c, mut cli, nst_wire) = make_established_conn_pair_alpn(
        p,
        &cfg,
        Some(b"http/1.1"),
        &mut x25519,
        &mut p256,
        &mut sym,
        &mut scratch,
    );
    let (inner_ty, nst_pt) = cli.decrypt_server_record(&nst_wire, &sym);
    assert_eq!(inner_ty, 22);
    assert_eq!(nst_pt[0], 0x04); // NewSessionTicket
    let wire_lifetime = u32::from_be_bytes([nst_pt[4], nst_pt[5], nst_pt[6], nst_pt[7]]);
    assert_eq!(wire_lifetime, 604_800);
}

#[test]
fn test_tls04_acme_tls1_appdata_isolation_and_no_cert_fallback() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let mut cfg = ServerConfig::new(&chain);
    cfg.acme_alpn_cert_der = Some(&p.acme_cert_der);
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();

    // 1. Established AcmeTls1 connection MUST reject CT_APPLICATION_DATA on RX & TX,
    //    while still permitting clean close_notify!
    let (mut acme_conn, mut acme_cli, nst_wire) = make_established_conn_pair_alpn(
        p,
        &cfg,
        Some(b"acme-tls/1"),
        &mut x25519,
        &mut p256,
        &mut sym,
        &mut scratch,
    );
    assert_eq!(acme_conn.alpn(), SelectedAlpn::AcmeTls1);
    assert!(nst_wire.is_empty());

    let mut wire = [0u8; 128];
    let n_app = acme_cli.encrypt_app(b"GET / HTTP/1.1\r\n\r\n", &mut wire, &sym);
    assert_eq!(
        acme_conn.decrypt_record(&wire[..n_app], &mut scratch, &sym),
        Err(TlsError::UnexpectedMessage)
    );
    let mut tx_out = [0u8; 128];
    assert_eq!(
        acme_conn.encrypt_app_data(b"HTTP/1.1 200 OK", &mut tx_out, &sym),
        Err(TlsError::UnexpectedMessage)
    );
    assert_eq!(
        acme_conn.encrypt_app_data_in_scratch(b"HTTP/1.1 200 OK", &mut scratch, &sym),
        Err(TlsError::UnexpectedMessage)
    );
    // Clean AcmeTls1 connection permits close_notify before any fatal error!
    let (mut acme_conn2, _acme_cli2, _) = make_established_conn_pair_alpn(
        p,
        &cfg,
        Some(b"acme-tls/1"),
        &mut x25519,
        &mut p256,
        &mut sym,
        &mut scratch,
    );
    assert!(acme_conn2.encrypt_close_notify(&mut tx_out, &sym).is_ok());

    // 2. If acme_alpn_cert_der is cleared mid-handshake (after CH parsed, before flight emitted),
    //    server MUST fail with HandshakeFailure and NEVER fall back to config.cert_chain!
    let mut x_slow = DelayedBioX25519::new(1, 4);
    let mut p_slow = DelayedP256Signer::from_pem(&p.key_pem, 1);
    let (_c_sk, c_pk) = x25519_keygen();
    let ch = build_pq_client_hello(&c_pk, Some(b"acme-tls/1"), None);
    let mut ch_wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
    ch_wire.extend_from_slice(&ch);

    let mut slot = HandshakeSlot::new();
    slot.feed_wire(&ch_wire).unwrap();
    let mut big_tx = [0u8; 4096];
    let poll1 = slot
        .poll(&cfg, &mut x_slow, &mut p_slow, &mut sym, &mut scratch, &mut big_tx)
        .unwrap();
    assert!(matches!(poll1, HandshakePoll::PendingX25519(_)));

    // Clear ACME cert before crypto completes -> must fail cleanly instead of serving primary cert!
    cfg.acme_alpn_cert_der = None;
    let poll2 = slot.poll(&cfg, &mut x_slow, &mut p_slow, &mut sym, &mut scratch, &mut big_tx);
    assert!(matches!(poll2, Err(TlsError::HandshakeFailure)));
}

#[test]
fn test_pro01_to_pro04_hardening_regressions() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let tk = TicketKey::from_raw_key([0x22u8; 16]);
    let mut cfg = ServerConfig::new(&chain);
    cfg.ticket_key = Some(&tk);
    cfg.now_unix_secs = 1_700_000_000;
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();

    // 1. PRO-03-02: > 32 consecutive empty AppData records rejected with UnexpectedMessage.
    let (mut conn, mut cli) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
    let mut wire = [0u8; 256];
    for _ in 0..tls_slim::MAX_EMPTY_RECORDS {
        let n = cli.encrypt_app(&[], &mut wire, &sym);
        assert_eq!(
            conn.decrypt_record(&wire[..n], &mut scratch, &sym),
            Ok(DecryptEvent::AppData {
                consumed: n,
                len: 0
            })
        );
    }
    let n_over = cli.encrypt_app(&[], &mut wire, &sym);
    assert_eq!(
        conn.decrypt_record(&wire[..n_over], &mut scratch, &sym),
        Err(TlsError::UnexpectedMessage)
    );

    // 2. PRO-03-01: TLSInnerPlaintext > 16385 (16384 pt + 1 ct + 10 zero padding = 16395) -> RecordOverflow.
    let (mut conn2, cli2) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
    let inner_len = tls_slim::MAX_TLS_PLAINTEXT + 1 + 10;
    let rec_len = inner_len + 16;
    let mut big_rec = vec![0u8; 5 + rec_len];
    let aad = [23u8, 0x03, 0x03, (rec_len >> 8) as u8, (rec_len & 0xff) as u8];
    big_rec[..5].copy_from_slice(&aad);
    big_rec[5 + tls_slim::MAX_TLS_PLAINTEXT] = 23; // CT_APPLICATION_DATA followed by 10 zero pad bytes
    let nonce = make_nonce(&cli2.c_iv, cli2.c_seq);
    let tag = sym
        .aes128_gcm_encrypt_in_place(&cli2.c_key, &nonce, &aad, &mut big_rec[5..5 + inner_len])
        .unwrap();
    big_rec[5 + inner_len..5 + rec_len].copy_from_slice(&tag);
    assert_eq!(
        conn2.decrypt_record(&big_rec, &mut scratch, &sym),
        Err(TlsError::RecordOverflow)
    );

    // 3. PRO-03-05: Bad outer legacy_record_version (!= 0x0303) -> ProtocolVersion (use fresh conn3 since conn2 is poisoned!).
    let (mut conn3, _cli3) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
    let bad_ver = [23u8, 0x03, 0x01, 0x00, 0x11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert_eq!(
        conn3.decrypt_record(&bad_ver, &mut scratch, &sym),
        Err(TlsError::ProtocolVersion)
    );
    assert!(conn3.is_fatal());

    // 4. PRO-03-03 & PRO-03-06: Post-close_notify enforcement & alert_to_send() / MissingExtension alert 109.
    assert_eq!(TlsError::MissingExtension.alert_description(), 109);
    assert_eq!(TlsError::UnsupportedExtension.alert_description(), 110);
    assert_eq!(TlsError::UnrecognizedName.alert_description(), 112);
    assert_eq!(TlsError::NoApplicationProtocol.alert_description(), 120);
    assert_eq!(TlsError::PeerAlert(2, 40).alert_to_send(), None);
    assert_eq!(TlsError::CryptoBusy.alert_to_send(), None);
    assert_eq!(TlsError::BufferTooSmall.alert_to_send(), None);
    assert_eq!(TlsError::BadRecordMac.alert_to_send(), Some(20));
    let (mut conn4, _cli4) =
        make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
    let mut tx_out = [0u8; 128];
    assert_eq!(
        conn4.encrypt_close_notify(&mut tx_out[..4], &sym),
        Err(TlsError::BufferTooSmall)
    );
    assert!(
        !conn4.is_local_closed(),
        "failed encrypt_close_notify must NOT latch FLAG_LOCAL_CLOSED"
    );
    assert!(conn4.encrypt_close_notify(&mut tx_out, &sym).is_ok());
    assert!(conn4.is_local_closed());
    assert_eq!(
        conn4.encrypt_app_data(b"after-close", &mut tx_out, &sym),
        Err(TlsError::UnexpectedMessage)
    );

    // 5. PRO-02-02: Resumed handshake must NOT emit a chained NewSessionTicket.
    let psk = [0x44u8; 32];
    let tkt = mint_test_ticket(&mut sym, &tk, &psk, 1_700_000_000, 3600);
    let (c_sk, c_pk) = x25519_keygen();
    let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), Some((&tkt, &psk, true)));
    let mut ch_wire = vec![22, 0x03, 0x03, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
    ch_wire.extend_from_slice(&ch);
    let mut slot = HandshakeSlot::new();
    let mut big_tx = [0u8; 4096];
    slot.feed_wire(&ch_wire).unwrap();
    let flen = match slot
        .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut big_tx)
        .unwrap()
    {
        HandshakePoll::WriteOutput(n) => n,
        other => panic!("unexpected: {other:?}"),
    };
    let (_cli, cf) = client_process_server_flight(&sym, &ch, &c_sk, &big_tx[..flen], Some(&psk));
    slot.feed_wire(&cf).unwrap();
    match slot
        .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut big_tx)
        .unwrap()
    {
        HandshakePoll::Complete { conn, written } => {
            assert!(conn.is_resumed());
            assert_eq!(written, 0, "resumed handshake must not chain NewSessionTicket");
        }
        other => panic!("unexpected: {other:?}"),
    }

    // 6. PRO-01 MEDIUM-01 / PRO-04-01: pre_shared_key without psk_key_exchange_modes -> MissingExtension.
    let mut bad_exts = Vec::new();
    bad_exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]); // supported_versions
    bad_exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]); // sig_algs
    // pre_shared_key WITHOUT psk_key_exchange_modes!
    let psk_ext = [
        0x00, 0x29, 0x00, 44, // ext type + len
        0x00, 7, 0x00, 1, 0xAA, 0, 0, 0, 0, // 1-byte identity + age
        0x00, 33, 32, // 32-byte binder follows
    ];
    bad_exts.extend_from_slice(&psk_ext);
    bad_exts.extend_from_slice(&[0u8; 32]);
    let mut body = Vec::new();
    body.extend_from_slice(&[0x03, 0x03]);
    body.extend_from_slice(&[0x11u8; 32]);
    body.push(0);
    body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
    body.extend_from_slice(&[0x01, 0x00]);
    body.extend_from_slice(&(bad_exts.len() as u16).to_be_bytes());
    body.extend_from_slice(&bad_exts);
    let mut bad_ch = vec![0x01, 0, (body.len() >> 8) as u8, (body.len() & 0xff) as u8];
    bad_ch.extend_from_slice(&body);
    let mut bad_wire = vec![22, 0x03, 0x01, (bad_ch.len() >> 8) as u8, (bad_ch.len() & 0xff) as u8];
    bad_wire.extend_from_slice(&bad_ch);
    let mut bad_slot = HandshakeSlot::new();
    bad_slot.feed_wire(&bad_wire).unwrap();
    assert_eq!(
        bad_slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut big_tx).unwrap_err(),
        TlsError::MissingExtension
    );
}

#[test]
fn test_bssl_diff_1_to_5_and_xaud03_hardening() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let mut cfg = ServerConfig::new(&chain);
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 8192];

    // 1. Real OpenSSL 3.6 HelloRetryRequest (`-groups P-256:X25519` sends P-256 share in CH1 -> HRR -> X25519)!
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();
        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let c = [cert_der.as_slice()];
            let scfg = ServerConfig::new(&c);
            serve_one_tcp_conn(stream, &scfg, &key_pem, 128, 0, 64)
        });
        let mut child = Command::new("/usr/bin/openssl")
            .args([
                "s_client",
                "-tls1_3",
                "-connect",
                &format!("127.0.0.1:{port}"),
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "P-256:X25519",
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let mut stdin = child.stdin.take().unwrap();
            stdin
                .write_all(b"GET /hrr HTTP/1.1\r\nHost: localhost\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(80));
            stdin.write_all(b"QUIT\n").unwrap();
        }
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stats = server.join().unwrap();
        assert!(
            stdout.contains("Peer Temp Key: X25519") && stdout.contains("HTTP/1.1 200 OK"),
            "OpenSSL P-256:X25519 HRR handshake failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
        assert_eq!(stats.requests_handled, 1);
    }

    // Helper: wrap raw extension bytes into a minimal TLS 1.3 ClientHello record.
    let make_ch_wire = |exts: &[u8]| -> Vec<u8> {
        let mut body = Vec::new();
        body.extend_from_slice(&[0x03, 0x03]);
        body.extend_from_slice(&[0x22u8; 32]);
        body.push(0);
        body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        body.extend_from_slice(&[0x01, 0x00]);
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        body.extend_from_slice(exts);
        let mut ch = vec![0x01, 0, (body.len() >> 8) as u8, (body.len() & 0xff) as u8];
        ch.extend_from_slice(&body);
        let mut w = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        w.extend_from_slice(&ch);
        w
    };

    // 2. Strict ALPN & RFC 8737 isolation (`BSSL-DIFF-1-03/05`):
    //    - Unarmed `acme-tls/1` -> NoApplicationProtocol (120)
    //    - Unmatched `h2` -> NoApplicationProtocol (120)
    //    - Mixed `["http/1.1", "acme-tls/1"]` (even when armed!) -> NoApplicationProtocol (120)
    let (_c_sk, c_pk) = x25519_keygen();
    for alpn_proto in [&b"acme-tls/1"[..], &b"h2"[..]] {
        let ch = build_pq_client_hello(&c_pk, Some(alpn_proto), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wire).unwrap();
        assert_eq!(
            slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap_err(),
            TlsError::NoApplicationProtocol
        );
    }
    {
        let mut armed = ServerConfig::new(&chain);
        armed.acme_alpn_cert_der = Some(&p.acme_cert_der);
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x04, 0x00, 0x02, 0x00, 0x1d]);
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        // Mixed ALPN: ["http/1.1", "acme-tls/1"]
        let list = b"\x08http/1.1\x0aacme-tls/1";
        exts.extend_from_slice(&0x0010u16.to_be_bytes());
        exts.extend_from_slice(&((2 + list.len()) as u16).to_be_bytes());
        exts.extend_from_slice(&(list.len() as u16).to_be_bytes());
        exts.extend_from_slice(list);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&make_ch_wire(&exts)).unwrap();
        assert_eq!(
            slot.poll(&armed, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap_err(),
            TlsError::NoApplicationProtocol
        );
    }

    // 3. `quic_transport_parameters` (0x0039) -> UnsupportedExtension (110).
    {
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        exts.extend_from_slice(&[0x00, 0x39, 0x00, 0x00]);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&make_ch_wire(&exts)).unwrap();
        assert_eq!(
            slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap_err(),
            TlsError::UnsupportedExtension
        );
    }

    // 4. Strict SNI (`BSSL-DIFF-1-06`): NUL byte -> UnrecognizedName (112), 2 entries -> DecodeError (50).
    {
        let mut exts = Vec::new();
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        // SNI with embedded NUL: "a\0b"
        exts.extend_from_slice(&[0x00, 0x00, 0x00, 0x08, 0x00, 0x06, 0x00, 0x00, 0x03, b'a', 0, b'b']);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&make_ch_wire(&exts)).unwrap();
        assert_eq!(
            slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap_err(),
            TlsError::UnrecognizedName
        );
    }

    // 5. ClientHello fragment bomb cap (`DIFF-5-15`): > 32 fragments -> UnexpectedMessage.
    {
        let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), None);
        let mut slot = HandshakeSlot::new();
        let mut err = None;
        for byte in ch.iter().take(40) {
            let rec = [22u8, 0x03, 0x01, 0x00, 0x01, *byte];
            if let Err(e) = slot.feed_wire(&rec) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err, Some(TlsError::UnexpectedMessage));
    }

    // 6. Low-order X25519 rejected BEFORE P-256 signing (`DIFF-5-08`) -> IllegalParameter + 0 P-256 signs!
    {
        let before_p256 = p256.total_signed;
        let ch = build_pq_client_hello(&[0u8; 32], Some(b"http/1.1"), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wire).unwrap();
        assert_eq!(
            slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap_err(),
            TlsError::IllegalParameter
        );
        assert_eq!(
            p256.total_signed, before_p256,
            "low-order X25519 MUST NOT trigger P-256 signing!"
        );
    }

    // 7. Mid-handshake cert hot-reload pin (`DIFF-5-05` / `REMOVE-03`): rotating `cert_chain`
    //    between `process_client_hello` and `emit_server_flight` MUST abort with HandshakeFailure!
    {
        let mut x_slow = DelayedBioX25519::new(1, 4);
        let mut p_slow = DelayedP256Signer::from_pem(&p.key_pem, 1);
        let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wire).unwrap();
        assert!(matches!(
            slot.poll(&cfg, &mut x_slow, &mut p_slow, &mut sym, &mut scratch, &mut tx_out).unwrap(),
            HandshakePoll::PendingX25519(_)
        ));
        // Swap cert_chain to a different cert mid-handshake!
        let alt_chain = [p.acme_cert_der.as_slice()];
        let alt_cfg = ServerConfig::new(&alt_chain);
        assert_eq!(
            slot.poll(&alt_cfg, &mut x_slow, &mut p_slow, &mut sym, &mut scratch, &mut tx_out)
                .unwrap_err(),
            TlsError::HandshakeFailure
        );
    }

    // 8. `user_canceled` (1, 90) warning alerts discarded up to 4 times; 5th -> UnexpectedMessage!
    {
        let (mut conn, mut cli) =
            make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
        let mut wire = [0u8; 64];
        for _ in 0..tls_slim::MAX_WARNING_ALERTS {
            let n = cli.encrypt_inner(21, &[1, 90], &mut wire, &sym);
            assert_eq!(
                conn.decrypt_record(&wire[..n], &mut scratch, &sym),
                Ok(DecryptEvent::Ignored { consumed: n })
            );
        }
        let n5 = cli.encrypt_inner(21, &[1, 90], &mut wire, &sym);
        assert_eq!(
            conn.decrypt_record(&wire[..n5], &mut scratch, &sym),
            Err(TlsError::UnexpectedMessage)
        );
        assert!(conn.is_fatal());
    }

    // 9. Padded (>4 KiB) `ClientFinished` via `process_client_finished_wire` + `HandshakeSlot::reset()`.
    {
        let (c_sk, c_pk2) = x25519_keygen();
        let ch = build_pq_client_hello(&c_pk2, Some(b"http/1.1"), None);
        let mut wire = vec![22, 0x03, 0x01, (ch.len() >> 8) as u8, (ch.len() & 0xff) as u8];
        wire.extend_from_slice(&ch);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wire).unwrap();
        let flen = match slot
            .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("unexpected: {other:?}"),
        };
        // Complete client side normally, then verify `reset()` allows clean reuse!
        let (_cli, cf) = client_process_server_flight(&sym, &ch, &c_sk, &tx_out[..flen], None);
        // Feed CCS + CF via `process_client_finished_wire`:
        let mut off = 0usize;
        let conn = loop {
            let (consumed, ev) = slot
                .process_client_finished_wire(&cf[off..], &cfg, &mut sym, &mut scratch, &mut tx_out)
                .unwrap();
            off += consumed;
            match ev {
                HandshakePoll::NeedInput => continue,
                HandshakePoll::Complete { conn, .. } => break conn,
                other => panic!("unexpected: {other:?}"),
            }
        };
        assert_eq!(conn.client_seq(), 0);
        assert_eq!(conn.server_seq(), 0);
        assert!(!conn.needs_server_key_update());
        // Reuse slot via in-place `reset()`!
        slot.reset();
        assert!(slot.feed_wire(&wire).is_ok());
    }
    let _ = &mut cfg;
}

#[test]
fn test_bssl_wave2_regressions() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let tk1 = TicketKey::new([0xA1, 0xA2, 0xA3, 0xA4], [0x11u8; 16]);
    let tk2 = TicketKey::new([0xB1, 0xB2, 0xB3, 0xB4], [0x22u8; 16]);
    let mut x25519 = DelayedBioX25519::new(0, 4);
    let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 8192];

    // Helper: build TLS 1.3 ClientHello with optional X25519 key_share, optional early_data,
    // optional PSK `(ticket, psk, transcript_prefix_for_binder)` (for CH1 prefix=&[], for CH2 prefix=message_hash||HRR).
    let build_hrr_ch = |sym: &dyn SymCrypto,
                        x25519_pk: Option<&[u8; 32]>,
                        early_data: bool,
                        psk_opt: Option<(&[u8], &[u8; 32], &[u8])>|
     -> Vec<u8> {
        let mut exts = Vec::new();
        // supported_versions = TLS 1.3
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        // supported_groups = [secp256r1, X25519]
        exts.extend_from_slice(&[0x00, 0x0a, 0x00, 0x06, 0x00, 0x04, 0x00, 0x17, 0x00, 0x1d]);
        // signature_algorithms = [ecdsa_secp256r1_sha256]
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        // ALPN = http/1.1
        exts.extend_from_slice(&[0x00, 0x10, 0x00, 0x0b, 0x00, 0x09, 0x08]);
        exts.extend_from_slice(b"http/1.1");
        // key_share: either X25519 share or empty share list (triggers HRR)
        if let Some(pk) = x25519_pk {
            exts.extend_from_slice(&[0x00, 0x33, 0x00, 38, 0x00, 36, 0x00, 0x1d, 0x00, 32]);
            exts.extend_from_slice(pk);
        } else {
            exts.extend_from_slice(&[0x00, 0x33, 0x00, 0x02, 0x00, 0x00]);
        }
        if early_data {
            exts.extend_from_slice(&[0x00, 0x2a, 0x00, 0x00]);
        }
        let mut binder_offset_in_body = None;
        if let Some((tkt, _psk, _prefix)) = psk_opt {
            // psk_key_exchange_modes = [psk_dhe_ke]
            exts.extend_from_slice(&[0x00, 0x2d, 0x00, 0x02, 0x01, 0x01]);
            // pre_shared_key MUST be last extension.
            let ids_len = 2 + tkt.len() + 4;
            let binders_len = 1 + 32;
            let psk_ext_len = 2 + ids_len + 2 + binders_len;
            exts.extend_from_slice(&0x0029u16.to_be_bytes());
            exts.extend_from_slice(&(psk_ext_len as u16).to_be_bytes());
            exts.extend_from_slice(&(ids_len as u16).to_be_bytes());
            exts.extend_from_slice(&(tkt.len() as u16).to_be_bytes());
            exts.extend_from_slice(tkt);
            exts.extend_from_slice(&0u32.to_be_bytes()); // obfuscated_ticket_age
            binder_offset_in_body = Some(exts.len());
            exts.extend_from_slice(&(binders_len as u16).to_be_bytes());
            exts.push(32);
            exts.extend_from_slice(&[0u8; 32]);
        }

        let mut body = Vec::new();
        body.extend_from_slice(&[0x03, 0x03]);
        body.extend_from_slice(&[0x55u8; 32]); // client_random
        body.push(0); // empty legacy_session_id
        body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        body.extend_from_slice(&[0x01, 0x00]);
        let exts_start = body.len() + 2;
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        body.extend_from_slice(&exts);

        let mut ch = vec![0x01, 0, (body.len() >> 8) as u8, (body.len() & 0xff) as u8];
        ch.extend_from_slice(&body);

        if let Some((_tkt, psk, prefix)) = psk_opt {
            let binders_off = 4 + exts_start + binder_offset_in_body.unwrap();
            let early = hkdf_extract(sym, &[0u8; 32], psk);
            let binder_key = derive_secret(sym, &early, b"res binder", &EMPTY_SHA256);
            let fin_key = hkdf_expand_label::<32>(sym, &binder_key, b"finished", b"");
            let mut h = Sha256::new();
            h.update(prefix);
            h.update(&ch[..binders_off]);
            let th = h.finalize_clone();
            let binder = hmac_sha256(sym, &fin_key, &th);
            ch[binders_off + 3..binders_off + 35].copy_from_slice(&binder);
        }
        ch
    };
    let wrap_hs = |msg: &[u8]| -> Vec<u8> {
        let mut w = vec![22, 0x03, 0x01, (msg.len() >> 8) as u8, (msg.len() & 0xff) as u8];
        w.extend_from_slice(msg);
        w
    };

    // -----------------------------------------------------------------------
    // 1. W2A-01 / W2B-04: Cross-ticket PSK substitution across HRR -> IllegalParameter (47)
    //    AND RTT expiry + ticket-key eviction across HRR -> MUST still complete resumption!
    // -----------------------------------------------------------------------
    {
        let psk1 = [0x31u8; 32];
        let psk2 = [0x32u8; 32];
        let tkt1 = mint_test_ticket(&mut sym, &tk1, &psk1, 1_700_000_000, 60);
        let tkt2 = mint_test_ticket(&mut sym, &tk1, &psk2, 1_700_000_000, 60);

        let mut cfg = ServerConfig::new(&chain);
        cfg.ticket_key = Some(&tk1);
        cfg.now_unix_secs = 1_700_000_059; // 1 second before expiry!

        let ch1 = build_hrr_ch(&sym, None, false, Some((&tkt1, &psk1, &[])));
        let ch1_hash = sym.sha256(&ch1);

        // (a) Cross-ticket swap: CH1 offers tkt1, CH2 swaps in valid tkt2 -> IllegalParameter!
        {
            let mut slot = HandshakeSlot::new();
            slot.feed_wire(&wrap_hs(&ch1)).unwrap();
            let hrr_wire_len = match slot
                .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected HRR WriteOutput, got {other:?}"),
            };
            let hrr_msg = &tx_out[5..hrr_wire_len];
            let mut prefix = vec![0xfe, 0x00, 0x00, 0x20];
            prefix.extend_from_slice(&ch1_hash);
            prefix.extend_from_slice(hrr_msg);

            let (_c_sk, c_pk) = x25519_keygen();
            let ch2_swapped = build_hrr_ch(&sym, Some(&c_pk), false, Some((&tkt2, &psk2, &prefix)));
            slot.feed_wire(&wrap_hs(&ch2_swapped)).unwrap();
            assert_eq!(
                slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                    .unwrap_err(),
                TlsError::IllegalParameter,
                "W2A-01/W2B-04: swapping PSK ticket across HRR MUST abort with IllegalParameter"
            );
        }

        // (b) Ticket expiry + key eviction during HRR RTT: CH1 accepted tkt1; before CH2 arrives,
        //     clock ticks past expiry AND tk1 is evicted -> CH2 with same tkt1 MUST STILL RESUME!
        {
            let mut slot = HandshakeSlot::new();
            slot.feed_wire(&wrap_hs(&ch1)).unwrap();
            let hrr_wire_len = match slot
                .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected HRR WriteOutput, got {other:?}"),
            };
            let hrr_msg = tx_out[5..hrr_wire_len].to_vec();
            let mut prefix = vec![0xfe, 0x00, 0x00, 0x20];
            prefix.extend_from_slice(&ch1_hash);
            prefix.extend_from_slice(&hrr_msg);

            let (c_sk, c_pk) = x25519_keygen();
            let ch2 = build_hrr_ch(&sym, Some(&c_pk), false, Some((&tkt1, &psk1, &prefix)));

            // Simulate RTT expiry AND key rotation evicting tk1 completely!
            let mut cfg_after_rtt = ServerConfig::new(&chain);
            cfg_after_rtt.ticket_key = Some(&tk2);
            cfg_after_rtt.prev_ticket_key = None;
            cfg_after_rtt.now_unix_secs = 1_700_000_120; // expired!

            slot.feed_wire(&wrap_hs(&ch2)).unwrap();
            let flen = match slot
                .poll(
                    &cfg_after_rtt,
                    &mut x25519,
                    &mut p256,
                    &mut sym,
                    &mut scratch,
                    &mut tx_out,
                )
                .unwrap()
            {
                HandshakePoll::WriteOutput(n) => n,
                other => panic!("expected resumed ServerHello flight after HRR RTT, got {other:?}"),
            };
            // Verify full transcript & ClientFinished completion under resumed PSK1!
            let mut full_prefix = prefix.clone();
            full_prefix.extend_from_slice(&ch2);
            let sh_len = u16::from_be_bytes([tx_out[3], tx_out[4]]) as usize;
            let sh_msg = &tx_out[5..5 + sh_len];
            // Extract server X25519 pk from ServerHello (last 32 bytes before optional 6-byte PSK ext).
            let spk_off = sh_msg.len() - 6 - 32;
            let mut server_pk = [0u8; 32];
            server_pk.copy_from_slice(&sh_msg[spk_off..spk_off + 32]);
            let shared = x25519_dh(&c_sk, &server_pk).unwrap();

            let mut th = Sha256::new();
            th.update(&full_prefix);
            th.update(sh_msg);
            let th_sh = th.finalize_clone();

            let early = hkdf_extract(&sym, &[0u8; 32], &psk1);
            let d_early = derive_secret(&sym, &early, b"derived", &EMPTY_SHA256);
            let hs = hkdf_extract(&sym, &d_early, &shared);
            let c_hs = derive_secret(&sym, &hs, b"c hs traffic", &th_sh);
            let s_hs = derive_secret(&sym, &hs, b"s hs traffic", &th_sh);
            let (s_hs_k, s_hs_iv) = traffic_keys(&sym, &s_hs);
            let (c_hs_k, c_hs_iv) = traffic_keys(&sym, &c_hs);

            // Decrypt server encrypted flight (EE || SF) to advance transcript.
            let enc_rec = &tx_out[5 + sh_len..flen];
            let rec_len = u16::from_be_bytes([enc_rec[3], enc_rec[4]]) as usize;
            let ct_len = rec_len - 16;
            let mut pt = enc_rec[5..5 + ct_len].to_vec();
            let mut tag = [0u8; 16];
            tag.copy_from_slice(&enc_rec[5 + ct_len..5 + rec_len]);
            sym.aes128_gcm_decrypt_in_place(
                &s_hs_k,
                &make_nonce(&s_hs_iv, 0),
                &enc_rec[..5],
                &mut pt,
                &tag,
            )
            .unwrap();
            assert_eq!(pt.pop().unwrap(), 22);
            th.update(&pt);
            let th_sf = th.finalize_clone();

            let cf_key = hkdf_expand_label::<32>(&sym, &c_hs, b"finished", b"");
            let cf_mac = hmac_sha256(&sym, &cf_key, &th_sf);
            let mut cf_inner = Vec::with_capacity(37);
            cf_inner.extend_from_slice(&[0x14, 0x00, 0x00, 0x20]);
            cf_inner.extend_from_slice(&cf_mac);
            cf_inner.push(22);
            let cf_rlen = cf_inner.len() + 16;
            let cf_aad = [23, 0x03, 0x03, (cf_rlen >> 8) as u8, (cf_rlen & 0xff) as u8];
            let cf_tag = sym
                .aes128_gcm_encrypt_in_place(&c_hs_k, &make_nonce(&c_hs_iv, 0), &cf_aad, &mut cf_inner)
                .unwrap();
            let mut cf_wire = Vec::new();
            cf_wire.extend_from_slice(&cf_aad);
            cf_wire.extend_from_slice(&cf_inner);
            cf_wire.extend_from_slice(&cf_tag);

            slot.feed_wire(&cf_wire).unwrap();
            match slot
                .poll(
                    &cfg_after_rtt,
                    &mut x25519,
                    &mut p256,
                    &mut sym,
                    &mut scratch,
                    &mut tx_out,
                )
                .unwrap()
            {
                HandshakePoll::Complete { conn, .. } => {
                    assert!(conn.is_resumed(), "HRR PSK resumption must succeed across RTT expiry/rotation");
                }
                other => panic!("expected Complete, got {other:?}"),
            }
            // W2A-03 / W2B-01: verify shared RecordScratch was scrubbed to all zeros after buffered CF!
            assert!(
                scratch.buf[..64].iter().all(|&b| b == 0),
                "RecordScratch must be scrubbed after process_client_finished_buffered"
            );
        }
    }

    // -----------------------------------------------------------------------
    // 2. W2A-02 / W2B-02: 0-length skipped 0-RTT record before CH2 MUST reset rec_hdr_len
    //    AND W2A-04: malformed 1-byte plaintext CCS (!= 0x01) before CH2 -> UnexpectedMessage (10)
    // -----------------------------------------------------------------------
    {
        let cfg = ServerConfig::new(&chain);
        let ch1 = build_hrr_ch(&sym, None, true, None);
        let (_c_sk, c_pk) = x25519_keygen();
        let ch2 = build_hrr_ch(&sym, Some(&c_pk), false, None);

        // (a) Single TCP chunk: 0-len early-data record immediately followed by CH2.
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs(&ch1)).unwrap();
        assert!(matches!(
            slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap(),
            HandshakePoll::WriteOutput(_)
        ));
        let mut combined = vec![23u8, 0x03, 0x03, 0x00, 0x00]; // 0-length skipped 0-RTT record!
        combined.extend_from_slice(&wrap_hs(&ch2));
        let consumed = slot.feed_wire(&combined).unwrap();
        assert_eq!(consumed, combined.len(), "0-len early-data + CH2 must consume cleanly");
        assert!(matches!(
            slot.poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap(),
            HandshakePoll::WriteOutput(_)
        ));

        // (b) Split feed: 0-len early-data record in its own feed_wire() call, then CH2 next.
        let mut slot2 = HandshakeSlot::new();
        slot2.feed_wire(&wrap_hs(&ch1)).unwrap();
        assert!(matches!(
            slot2
                .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap(),
            HandshakePoll::WriteOutput(_)
        ));
        assert_eq!(slot2.feed_wire(&[23, 0x03, 0x03, 0x00, 0x00]).unwrap(), 5);
        assert_eq!(slot2.feed_wire(&wrap_hs(&ch2)).unwrap(), wrap_hs(&ch2).len());
        assert!(matches!(
            slot2
                .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap(),
            HandshakePoll::WriteOutput(_)
        ));

        // (c) W2A-04: Malformed 1-byte plaintext CCS (`!= 0x01`) before CH2 -> UnexpectedMessage (10).
        let mut slot3 = HandshakeSlot::new();
        slot3.feed_wire(&wrap_hs(&ch1)).unwrap();
        assert!(matches!(
            slot3
                .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
                .unwrap(),
            HandshakePoll::WriteOutput(_)
        ));
        assert_eq!(
            slot3.feed_wire(&[20, 0x03, 0x03, 0x00, 0x01, 0x02]),
            Err(TlsError::UnexpectedMessage),
            "W2A-04: malformed 1-byte CCS before CH2 must return UnexpectedMessage (10)"
        );
    }

    // -----------------------------------------------------------------------
    // 3. W2B-03: CryptoFault during NewSessionTicket encryption MUST poison TX so
    //    `encrypt_fatal_alert` refuses to reuse `(server_app_secret, seq = 0)`!
    // -----------------------------------------------------------------------
    {
        struct FaultOnNthEncryptSym {
            fail_on_call: usize,
            encrypt_calls: std::cell::Cell<usize>,
        }
        impl SymCrypto for FaultOnNthEncryptSym {
            fn sha256(&self, data: &[u8]) -> [u8; 32] {
                OpenSslSym.sha256(data)
            }
            fn aes128_gcm_encrypt_in_place(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                buf: &mut [u8],
            ) -> Result<[u8; 16], CryptoError> {
                let n = self.encrypt_calls.get() + 1;
                self.encrypt_calls.set(n);
                if n == self.fail_on_call {
                    return Err(CryptoError::HardwareFault);
                }
                OpenSslSym.aes128_gcm_encrypt_in_place(key, nonce, aad, buf)
            }
            fn aes128_gcm_decrypt_in_place(
                &self,
                key: &[u8; 16],
                nonce: &[u8; 12],
                aad: &[u8],
                buf: &mut [u8],
                tag: &[u8; 16],
            ) -> Result<(), CryptoError> {
                OpenSslSym.aes128_gcm_decrypt_in_place(key, nonce, aad, buf, tag)
            }
            fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
                OpenSslSym.fill_random(out)
            }
        }

        let mut cfg = ServerConfig::new(&chain);
        cfg.ticket_key = Some(&tk1);
        cfg.now_unix_secs = 1_700_000_000;
        let (c_sk, c_pk) = x25519_keygen();
        let ch = build_pq_client_hello(&c_pk, Some(b"http/1.1"), None);
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs(&ch)).unwrap();
        let flen = match slot
            .poll(&cfg, &mut x25519, &mut p256, &mut sym, &mut scratch, &mut tx_out)
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected WriteOutput, got {other:?}"),
        };
        let (_cli, cf) = client_process_server_flight(&sym, &ch, &c_sk, &tx_out[..flen], None);
        slot.feed_wire(&cf).unwrap();

        // Call #1 during ClientFinished is `build_new_session_ticket` AES-GCM;
        // Call #2 is `conn.encrypt_inner(CT_HANDSHAKE, &nst_msg, ...)` at `server_app_secret, seq = 0`!
        let mut fault_sym = FaultOnNthEncryptSym {
            fail_on_call: 2,
            encrypt_calls: std::cell::Cell::new(0),
        };
        let err = slot
            .poll(&cfg, &mut x25519, &mut p256, &mut fault_sym, &mut scratch, &mut tx_out)
            .unwrap_err();
        assert_eq!(err, TlsError::CryptoFault);
        assert_eq!(
            slot.encrypt_fatal_alert(80, &mut tx_out, &sym),
            Err(TlsError::UnexpectedMessage),
            "W2B-03: encrypt_fatal_alert MUST be suppressed after NST TX CryptoFault to prevent seq=0 nonce reuse!"
        );
    }

    // -----------------------------------------------------------------------
    // 4. W2B-05: 4-byte malformed KeyUpdate (`body_len != 1`) MUST fail immediately
    //    with `DecodeError` (50) rather than stalling as `DecryptEvent::Ignored`!
    // -----------------------------------------------------------------------
    {
        let cfg = ServerConfig::new(&chain);
        // (a) Single 4-byte record `[0x18, 0x00, 0x00, 0x00]` -> DecodeError immediately!
        let (mut conn, mut cli) =
            make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
        let mut wire = [0u8; 64];
        let n = cli.encrypt_inner(22, &[0x18, 0x00, 0x00, 0x00], &mut wire, &sym);
        assert_eq!(
            conn.decrypt_record(&wire[..n], &mut scratch, &sym),
            Err(TlsError::DecodeError),
            "W2B-05: 4-byte KeyUpdate with body_len=0 MUST fail immediately with DecodeError"
        );
        assert!(conn.is_fatal());

        // (b) Fragmented 2+2 bytes `[0x18, 0x00]` then `[0x00, 0x02]` -> DecodeError on 2nd fragment!
        let (mut conn2, mut cli2) =
            make_established_conn_pair(p, &cfg, &mut x25519, &mut p256, &mut sym, &mut scratch);
        let n1 = cli2.encrypt_inner(22, &[0x18, 0x00], &mut wire, &sym);
        assert_eq!(
            conn2.decrypt_record(&wire[..n1], &mut scratch, &sym),
            Ok(DecryptEvent::Ignored { consumed: n1 })
        );
        let n2 = cli2.encrypt_inner(22, &[0x00, 0x02], &mut wire, &sym);
        assert_eq!(
            conn2.decrypt_record(&wire[..n2], &mut scratch, &sym),
            Err(TlsError::DecodeError),
            "W2B-05: fragmented 4-byte KeyUpdate with body_len=2 MUST fail immediately with DecodeError"
        );
        assert!(conn2.is_fatal());
    }
}

// ---------------------------------------------------------------------------
// Wave PQ-2: Hybrid Post-Quantum TLS 1.3 X25519MLKEM768 (0x11EC) Interop & Edge Cases
// ---------------------------------------------------------------------------

struct PqServedStats {
    alpn: SelectedAlpn,
    resumed: bool,
    pq_hybrid: bool,
    negotiated_group: u16,
    mlkem_calls: usize,
    x25519_ops: usize,
    p256_ops: usize,
    write_outputs: usize,
    saw_hrr: bool,
    requests_handled: usize,
}

fn serve_one_tcp_conn_pq(
    mut stream: TcpStream,
    config: &ServerConfig<'_>,
    key_pem: &[u8],
    enable_mlkem: bool,
    early_cert_flight: bool,
    x25519_delay: usize,
    p256_delay: usize,
) -> PqServedStats {
    const HRR_RANDOM: [u8; 32] = [
        0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8,
        0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8,
        0x33, 0x9c,
    ];
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    let mut x25519 = DelayedBioX25519::new(x25519_delay, 8);
    let mut p256 = DelayedP256Signer::from_pem(key_pem, p256_delay);
    let mut sym = OpenSslSym;
    let mut mlkem = OpenSslMlkem768::new();
    let mut scratch = RecordScratch::new();
    let mut tx_buf = vec![0u8; 16_896];

    let mut slot = HandshakeSlot::new();
    if early_cert_flight {
        slot.enable_early_cert_flight();
    }
    let mut rx_buf = Vec::new();
    let mut tmp = [0u8; 256];
    let mut write_outputs = 0usize;
    let mut saw_hrr = false;

    let mut conn: EstablishedConn = loop {
        let mlkem_opt: Option<&mut dyn Mlkem768Encaps> = if enable_mlkem {
            Some(&mut mlkem)
        } else {
            None
        };
        let poll = slot
            .poll_with_mlkem(
                config,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tx_buf,
                mlkem_opt,
            )
            .expect("PQ handshake poll failed");
        match poll {
            HandshakePoll::NeedInput => {
                if !rx_buf.is_empty() {
                    let consumed = slot.feed_wire(&rx_buf).unwrap();
                    rx_buf.drain(..consumed);
                    if consumed > 0 {
                        continue;
                    }
                }
                let n = stream.read(&mut tmp).expect("tcp read during PQ handshake");
                assert!(n > 0, "peer closed before PQ handshake completed");
                rx_buf.extend_from_slice(&tmp[..n]);
                let consumed = slot.feed_wire(&rx_buf).unwrap();
                rx_buf.drain(..consumed);
            }
            HandshakePoll::PendingX25519(_) | HandshakePoll::PendingP256Sign(_) => {}
            HandshakePoll::WriteOutput(n) => {
                write_outputs += 1;
                if n >= 43 && tx_buf[0] == 22 && tx_buf[5] == 0x02 && tx_buf[11..43] == HRR_RANDOM {
                    saw_hrr = true;
                }
                stream.write_all(&tx_buf[..n]).unwrap();
                stream.flush().unwrap();
            }
            HandshakePoll::Complete { conn, written } => {
                if written > 0 {
                    stream.write_all(&tx_buf[..written]).unwrap();
                    stream.flush().unwrap();
                }
                break conn;
            }
        }
    };

    let mut requests_handled = 0usize;
    loop {
        match conn
            .decrypt_record(&rx_buf, &mut scratch, &sym)
            .expect("PQ app decrypt failed")
        {
            DecryptEvent::NeedMoreData(_) => match stream.read(&mut tmp) {
                Ok(0) => break,
                Ok(n) => rx_buf.extend_from_slice(&tmp[..n]),
                Err(_) => break,
            },
            DecryptEvent::AppData { consumed, len } => {
                let req = String::from_utf8_lossy(&scratch.buf[..len]).into_owned();
                rx_buf.drain(..consumed);
                if req.starts_with("GET ") {
                    requests_handled += 1;
                    let body = format!(
                        "pq={} group=0x{:04x} resumed={}",
                        conn.is_pq_hybrid(),
                        conn.negotiated_group(),
                        conn.is_resumed()
                    );
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{}",
                        body.len(),
                        body
                    );
                    let wire = conn
                        .encrypt_app_data_in_scratch(resp.as_bytes(), &mut scratch, &sym)
                        .unwrap();
                    stream.write_all(wire).unwrap();
                    stream.flush().unwrap();
                }
            }
            DecryptEvent::KeyUpdated {
                consumed,
                reply_requested,
            } => {
                rx_buf.drain(..consumed);
                if reply_requested {
                    let n = conn.encrypt_key_update(false, &mut tx_buf, &sym).unwrap();
                    stream.write_all(&tx_buf[..n]).unwrap();
                }
            }
            DecryptEvent::Ignored { consumed } => {
                rx_buf.drain(..consumed);
            }
            DecryptEvent::CloseNotify { consumed } => {
                rx_buf.drain(..consumed);
                let n = conn.encrypt_close_notify(&mut tx_buf, &sym).unwrap();
                let _ = stream.write_all(&tx_buf[..n]);
                break;
            }
        }
    }

    PqServedStats {
        alpn: conn.alpn(),
        resumed: conn.is_resumed(),
        pq_hybrid: conn.is_pq_hybrid(),
        negotiated_group: conn.negotiated_group(),
        mlkem_calls: mlkem.calls,
        x25519_ops: x25519.total_submitted,
        p256_ops: p256.total_signed,
        write_outputs,
        saw_hrr,
        requests_handled,
    }
}

#[test]
fn test_openssl_x25519mlkem768_single_and_early_cert_flight_and_resumption() {
    let p = pki();
    let sess_file = p.tmp_dir.join("pq_x25519mlkem768.sess");
    let _ = std::fs::remove_file(&sess_file);

    // 1. Single-flight + Early Cert Flight split-flight against real OpenSSL 3.6.5 X25519MLKEM768!
    for early_flight in [false, true] {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();

        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let chain = [cert_der.as_slice()];
            let tk = TicketKey::from_raw_key([0x77u8; 16]);
            let mut cfg = ServerConfig::new(&chain);
            cfg.ticket_key = Some(&tk);
            cfg.now_unix_secs = 1_700_000_000;
            // Make P-256 finish after X25519 so early_cert_flight genuinely splits Part 1 & Part 2.
            let p256_delay = if early_flight { 4 } else { 1 };
            serve_one_tcp_conn_pq(stream, &cfg, &key_pem, true, early_flight, 1, p256_delay)
        });

        let mut args = vec![
            "s_client".to_string(),
            "-tls1_3".to_string(),
            "-connect".to_string(),
            format!("127.0.0.1:{port}"),
            "-CAfile".to_string(),
            p.server_cert_pem_path.to_str().unwrap().to_string(),
            "-alpn".to_string(),
            "http/1.1".to_string(),
            "-ciphersuites".to_string(),
            "TLS_AES_128_GCM_SHA256".to_string(),
            "-groups".to_string(),
            "X25519MLKEM768".to_string(),
            "-ign_eof".to_string(),
        ];
        if !early_flight {
            args.push("-sess_out".to_string());
            args.push(sess_file.to_str().unwrap().to_string());
        }
        let mut child = Command::new("/usr/bin/openssl")
            .args(&args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            stdin
                .write_all(b"GET /pq HTTP/1.1\r\nHost: bao\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(120));
        }
        drop(child.stdin.take());
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stats = server.join().unwrap();

        assert!(
            stdout.contains("X25519MLKEM768")
                && stdout.contains("HTTP/1.1 200 OK")
                && stdout.contains("pq=true group=0x11ec resumed=false"),
            "OpenSSL X25519MLKEM768 (early_flight={early_flight}) failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
        assert!(stats.pq_hybrid);
        assert_eq!(stats.negotiated_group, GROUP_X25519MLKEM768);
        assert_eq!(stats.alpn, SelectedAlpn::Http11);
        assert!(!stats.resumed);
        assert!(!stats.saw_hrr);
        assert_eq!(stats.mlkem_calls, 1);
        assert_eq!(stats.x25519_ops, 1);
        assert_eq!(stats.p256_ops, 1);
        assert_eq!(stats.write_outputs, if early_flight { 2 } else { 1 });
        assert_eq!(stats.requests_handled, 1);
    }

    // 2. Stateless PSK session resumption over X25519MLKEM768 (0 P-256 signs, 1 ML-KEM + 1 X25519)!
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();

        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let chain = [cert_der.as_slice()];
            let tk = TicketKey::from_raw_key([0x77u8; 16]);
            let mut cfg = ServerConfig::new(&chain);
            cfg.ticket_key = Some(&tk);
            cfg.now_unix_secs = 1_700_000_050;
            serve_one_tcp_conn_pq(stream, &cfg, &key_pem, true, false, 1, 1)
        });

        let mut child = Command::new("/usr/bin/openssl")
            .args([
                "s_client",
                "-tls1_3",
                "-connect",
                &format!("127.0.0.1:{port}"),
                "-CAfile",
                p.server_cert_pem_path.to_str().unwrap(),
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "X25519MLKEM768",
                "-sess_in",
                sess_file.to_str().unwrap(),
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            stdin
                .write_all(b"GET /pq-resumed HTTP/1.1\r\nHost: bao\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(120));
        }
        drop(child.stdin.take());
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stats = server.join().unwrap();

        assert!(
            stdout.contains("Reused, TLSv1.3")
                && stdout.contains("X25519MLKEM768")
                && stdout.contains("pq=true group=0x11ec resumed=true"),
            "OpenSSL X25519MLKEM768 resumption failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
        assert!(stats.pq_hybrid);
        assert!(stats.resumed);
        assert_eq!(stats.negotiated_group, GROUP_X25519MLKEM768);
        assert_eq!(stats.mlkem_calls, 1);
        assert_eq!(stats.x25519_ops, 1);
        assert_eq!(stats.p256_ops, 0);
        assert_eq!(stats.requests_handled, 1);
    }
}

#[test]
fn test_openssl_plain_x25519_zero_mlkem_calls_with_mlkem_enabled() {
    let p = pki();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let cert_der = p.server_cert_der.clone();
    let key_pem = p.key_pem.clone();

    let server = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        serve_one_tcp_conn_pq(stream, &cfg, &key_pem, true, false, 1, 1)
    });

    let mut child = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-CAfile",
            p.server_cert_pem_path.to_str().unwrap(),
            "-alpn",
            "http/1.1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "X25519",
            "-ign_eof",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let stdin = child.stdin.as_mut().unwrap();
        stdin
            .write_all(b"GET /x25519 HTTP/1.1\r\nHost: bao\r\n\r\n")
            .unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(120));
    }
    drop(child.stdin.take());
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stats = server.join().unwrap();

    assert!(
        stdout.contains("Peer Temp Key: X25519")
            && stdout.contains("HTTP/1.1 200 OK")
            && stdout.contains("pq=false group=0x001d resumed=false"),
        "Plain X25519 with ML-KEM enabled failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(!stats.pq_hybrid);
    assert_eq!(stats.negotiated_group, GROUP_X25519);
    assert_eq!(stats.mlkem_calls, 0, "Plain X25519 must NEVER call ML-KEM!");
    assert!(!stats.saw_hrr);
    assert_eq!(stats.requests_handled, 1);
}

#[test]
fn test_openssl_x25519mlkem768_hrr_e2e() {
    let p = pki();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let cert_der = p.server_cert_der.clone();
    let key_pem = p.key_pem.clone();

    let server = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let chain = [cert_der.as_slice()];
        let cfg = ServerConfig::new(&chain);
        serve_one_tcp_conn_pq(stream, &cfg, &key_pem, true, false, 1, 1)
    });

    // Offering P-256 first causes OpenSSL to predict only a P-256 key_share in CH1 while
    // advertising X25519MLKEM768 in supported_groups -> forces HRR(0x11EC) -> CH2(0x11EC)!
    let mut child = Command::new("/usr/bin/openssl")
        .args([
            "s_client",
            "-tls1_3",
            "-connect",
            &format!("127.0.0.1:{port}"),
            "-CAfile",
            p.server_cert_pem_path.to_str().unwrap(),
            "-alpn",
            "http/1.1",
            "-ciphersuites",
            "TLS_AES_128_GCM_SHA256",
            "-groups",
            "P-256:X25519MLKEM768",
            "-ign_eof",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let stdin = child.stdin.as_mut().unwrap();
        stdin
            .write_all(b"GET /pq-hrr HTTP/1.1\r\nHost: bao\r\n\r\n")
            .unwrap();
        stdin.flush().unwrap();
        std::thread::sleep(Duration::from_millis(120));
    }
    drop(child.stdin.take());
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stats = server.join().unwrap();

    assert!(
        stdout.contains("X25519MLKEM768")
            && stdout.contains("HTTP/1.1 200 OK")
            && stdout.contains("pq=true group=0x11ec resumed=false"),
        "OpenSSL HRR -> X25519MLKEM768 failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(stats.saw_hrr, "Must have emitted HelloRetryRequest(0x11EC)");
    assert!(stats.pq_hybrid);
    assert_eq!(stats.negotiated_group, GROUP_X25519MLKEM768);
    assert_eq!(stats.mlkem_calls, 1);
    assert_eq!(stats.requests_handled, 1);
}

#[test]
fn test_x25519mlkem768_invalid_ek_modulus_low_order_x25519_hrr_mismatch_and_retry() {
    let p = pki();
    let chain = [p.server_cert_der.as_slice()];
    let cfg = ServerConfig::new(&chain);
    let mut sym = OpenSslSym;
    let mut scratch = RecordScratch::new();
    let mut tx_out = vec![0u8; 16_896];

    fn wrap_hs(msg: &[u8]) -> Vec<u8> {
        let mut rec = vec![22, 0x03, 0x01, (msg.len() >> 8) as u8, (msg.len() & 0xff) as u8];
        rec.extend_from_slice(msg);
        rec
    }

    fn build_ch(groups: &[u16], shares: &[(u16, &[u8])]) -> Vec<u8> {
        let mut exts = Vec::new();
        // supported_versions: TLS 1.3
        exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        // signature_algorithms: ecdsa_secp256r1_sha256
        exts.extend_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x04, 0x03]);
        // supported_groups
        let sg_len = (groups.len() * 2) as u16;
        exts.extend_from_slice(&[0x00, 0x0a]);
        exts.extend_from_slice(&(sg_len + 2).to_be_bytes());
        exts.extend_from_slice(&sg_len.to_be_bytes());
        for &g in groups {
            exts.extend_from_slice(&g.to_be_bytes());
        }
        // key_share
        let ks_len: usize = shares.iter().map(|(_, s)| 4 + s.len()).sum();
        exts.extend_from_slice(&[0x00, 0x33]);
        exts.extend_from_slice(&((ks_len + 2) as u16).to_be_bytes());
        exts.extend_from_slice(&(ks_len as u16).to_be_bytes());
        for &(g, s) in shares {
            exts.extend_from_slice(&g.to_be_bytes());
            exts.extend_from_slice(&(s.len() as u16).to_be_bytes());
            exts.extend_from_slice(s);
        }
        let mut body = Vec::new();
        body.extend_from_slice(&[0x03, 0x03]);
        body.extend_from_slice(&[0x11u8; 32]);
        body.push(0); // session_id
        body.extend_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        body.extend_from_slice(&[0x01, 0x00]);
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        body.extend_from_slice(&exts);
        let mut msg = vec![
            0x01,
            ((body.len() >> 16) & 0xff) as u8,
            ((body.len() >> 8) & 0xff) as u8,
            (body.len() & 0xff) as u8,
        ];
        msg.extend_from_slice(&body);
        msg
    }

    // 1. Invalid `ek` (ek[0..2] = 0xFF, 0x0F -> coeff 4095 >= 3329):
    //    Neon #19 LOW-01: must reject with IllegalParameter (47) BEFORE touching X25519 PKE,
    //    CSPRNG, or ML-KEM encaps (0 X25519 submits, 0 ML-KEM calls), and emit alert 47!
    {
        let (_sk, valid_x25519_pk) = x25519_keygen();
        let mut bad_share = [0u8; 1216];
        bad_share[0] = 0xff;
        bad_share[1] = 0x0f;
        bad_share[1184..1216].copy_from_slice(&valid_x25519_pk);
        let ch = build_ch(&[GROUP_X25519MLKEM768], &[(GROUP_X25519MLKEM768, &bad_share)]);

        let mut x25519 = DelayedBioX25519::new(2, 8);
        let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 2);
        let mut mlkem = OpenSslMlkem768::new();
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs(&ch)).unwrap();

        let err = slot
            .poll_with_mlkem(
                &cfg,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tx_out,
                Some(&mut mlkem),
            )
            .unwrap_err();
        assert_eq!(err, TlsError::IllegalParameter);
        assert_eq!(
            mlkem.calls, 0,
            "LOW-01: pre-crypto CT modulus check must reject invalid ek before mlkem.encaps"
        );
        assert_eq!(
            x25519.total_submitted, 0,
            "LOW-01: pre-crypto CT modulus check must reject invalid ek before X25519 submit"
        );
        assert_eq!(x25519.cancelled, 0);
        assert_eq!(x25519.queue_depth(), 0);
        let alert_n = slot
            .encrypt_fatal_alert(err.alert_description(), &mut tx_out, &sym)
            .unwrap();
        assert_eq!(&tx_out[..alert_n], &[21, 0x03, 0x01, 0, 2, 2, 47]);
    }

    // 1b. Modulus-valid `ek` where `mlkem.encaps` returns Err(InvalidInput):
    //     X25519 was kicked ahead of mlkem.encaps to overlap SCE PKE and MUST be cancelled cleanly!
    {
        struct RejectingMlkem {
            calls: usize,
        }
        impl Mlkem768Encaps for RejectingMlkem {
            fn encaps(
                &mut self,
                _ek: &[u8; MLKEM768_EK_LEN],
                _m: &[u8; 32],
                _ct_out: &mut [u8; MLKEM768_CT_LEN],
                _ss_out: &mut [u8; MLKEM768_SS_LEN],
            ) -> Result<(), CryptoError> {
                self.calls += 1;
                Err(CryptoError::InvalidInput)
            }
        }
        let (_sk, valid_x25519_pk) = x25519_keygen();
        let mut valid_mod_share = [0u8; 1216];
        valid_mod_share[1184..1216].copy_from_slice(&valid_x25519_pk);
        let ch = build_ch(
            &[GROUP_X25519MLKEM768],
            &[(GROUP_X25519MLKEM768, &valid_mod_share)],
        );

        let mut x25519 = DelayedBioX25519::new(2, 8);
        let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 2);
        let mut mlkem = RejectingMlkem { calls: 0 };
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs(&ch)).unwrap();

        let err = slot
            .poll_with_mlkem(
                &cfg,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tx_out,
                Some(&mut mlkem),
            )
            .unwrap_err();
        assert_eq!(err, TlsError::IllegalParameter);
        assert_eq!(mlkem.calls, 1);
        assert_eq!(
            x25519.total_submitted, 1,
            "X25519 must be kicked BEFORE mlkem.encaps on valid-modulus ek to overlap SCE PKE"
        );
        assert_eq!(
            x25519.cancelled, 1,
            "Overlapped X25519 job must be cancelled when mlkem.encaps fails"
        );
        assert_eq!(x25519.queue_depth(), 0);
    }

    // 2. Low-order X25519 point inside trailing 32 bytes of 0x11EC share:
    //    must reject with IllegalParameter BEFORE calling mlkem.encaps (0 ML-KEM calls)!
    {
        let bad_share = [0u8; 1216]; // trailing 32 bytes are all-zero low-order X25519 point
        let ch = build_ch(&[GROUP_X25519MLKEM768], &[(GROUP_X25519MLKEM768, &bad_share)]);

        let mut x25519 = DelayedBioX25519::new(0, 8);
        let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
        let mut mlkem = OpenSslMlkem768::new();
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs(&ch)).unwrap();

        let err = slot
            .poll_with_mlkem(
                &cfg,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tx_out,
                Some(&mut mlkem),
            )
            .unwrap_err();
        assert_eq!(err, TlsError::IllegalParameter);
        assert_eq!(mlkem.calls, 0);
        assert_eq!(x25519.total_submitted, 0);
    }

    // 3. HRR to 0x11EC followed by CH2 sending X25519 instead of 0x11EC -> IllegalParameter!
    {
        let (_sk, valid_x25519_pk) = x25519_keygen();
        let ch1 = build_ch(&[GROUP_X25519MLKEM768, GROUP_X25519], &[]);
        let ch2_wrong = build_ch(
            &[GROUP_X25519MLKEM768, GROUP_X25519],
            &[(GROUP_X25519, &valid_x25519_pk)],
        );

        let mut x25519 = DelayedBioX25519::new(0, 8);
        let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
        let mut mlkem = OpenSslMlkem768::new();
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs(&ch1)).unwrap();

        let hrr_n = match slot
            .poll_with_mlkem(
                &cfg,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tx_out,
                Some(&mut mlkem),
            )
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected HRR WriteOutput, got {other:?}"),
        };
        assert_eq!(slot.negotiated_group(), GROUP_X25519MLKEM768);
        // Verify selected_group == 0x11EC at the tail of HRR.
        assert_eq!(&tx_out[hrr_n - 2..hrr_n], &GROUP_X25519MLKEM768.to_be_bytes());

        slot.feed_wire(&wrap_hs(&ch2_wrong)).unwrap();
        let err = slot
            .poll_with_mlkem(
                &cfg,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tx_out,
                Some(&mut mlkem),
            )
            .unwrap_err();
        assert_eq!(err, TlsError::IllegalParameter);
    }

    // 4. BufferTooSmall retry during X25519MLKEM768 ServerHello preserves `ct` in `self.buf[..1088]`!
    {
        struct DeterministicMockMlkem;
        impl Mlkem768Encaps for DeterministicMockMlkem {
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
                for (i, b) in ct_out.iter_mut().enumerate() {
                    *b = ((i * 7 + 3) & 0xff) as u8;
                }
                *ss_out = [0x5au8; 32];
                Ok(())
            }
        }

        let (_sk, valid_x25519_pk) = x25519_keygen();
        let mut share = [0u8; 1216]; // all 0 coefficients are < 3329
        share[1184..1216].copy_from_slice(&valid_x25519_pk);
        let ch = build_ch(&[GROUP_X25519MLKEM768], &[(GROUP_X25519MLKEM768, &share)]);

        let mut x25519 = DelayedBioX25519::new(0, 8);
        let mut p256 = DelayedP256Signer::from_pem(&p.key_pem, 0);
        let mut mlkem = DeterministicMockMlkem;
        let mut slot = HandshakeSlot::new();
        slot.feed_wire(&wrap_hs(&ch)).unwrap();

        let mut tiny_tx = [0u8; 512];
        let err = slot
            .poll_with_mlkem(
                &cfg,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tiny_tx,
                Some(&mut mlkem),
            )
            .unwrap_err();
        assert_eq!(err, TlsError::BufferTooSmall);

        // Retry with full tx_out must succeed and emit exact ct bytes inside ServerHello!
        let written = match slot
            .poll_with_mlkem(
                &cfg,
                &mut x25519,
                &mut p256,
                &mut sym,
                &mut scratch,
                &mut tx_out,
                Some(&mut mlkem),
            )
            .unwrap()
        {
            HandshakePoll::WriteOutput(n) => n,
            other => panic!("expected WriteOutput on retry, got {other:?}"),
        };
        assert!(written > 1200);
        let sh_len = u16::from_be_bytes([tx_out[3], tx_out[4]]) as usize;
        assert!(sh_len >= 1120);
        // Verify deterministic ct pattern is intact inside ServerHello!
        let mut expected_ct = [0u8; MLKEM768_CT_LEN];
        for (i, b) in expected_ct.iter_mut().enumerate() {
            *b = ((i * 7 + 3) & 0xff) as u8;
        }
        assert!(
            tx_out[5..5 + sh_len]
                .windows(MLKEM768_CT_LEN)
                .any(|w| w == expected_ct),
            "ServerHello after BufferTooSmall retry must preserve intact 1,088-byte ML-KEM ct!"
        );

        // Also confirm zero-sized NoMlkem768 stub reports is_available() == false and returns HardwareFault.
        let mut stub = NoMlkem768;
        assert_eq!(core::mem::size_of::<NoMlkem768>(), 0);
        assert!(!stub.is_available());
        let mut ct_tmp = [0u8; MLKEM768_CT_LEN];
        let mut ss_tmp = [0u8; MLKEM768_SS_LEN];
        assert_eq!(
            stub.encaps(&[0u8; MLKEM768_EK_LEN], &[0u8; 32], &mut ct_tmp, &mut ss_tmp),
            Err(CryptoError::HardwareFault)
        );
    }
}

#[test]
fn test_openssl_pq_hrr_prefers_0x11ec_offered_x25519_avoids_hrr_and_no_mlkem768_fallback() {
    let p = pki();

    // 1. OpenSSL with `-groups P-256:X25519:X25519MLKEM768` predicts ONLY P-256 in CH1 while
    //    listing X25519 BEFORE X25519MLKEM768 -> HRR MUST prefer 0x11EC over X25519 (Neon #18 MED-2)!
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();

        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let chain = [cert_der.as_slice()];
            let cfg = ServerConfig::new(&chain);
            serve_one_tcp_conn_pq(stream, &cfg, &key_pem, true, false, 1, 1)
        });

        let mut child = Command::new("/usr/bin/openssl")
            .args([
                "s_client",
                "-tls1_3",
                "-connect",
                &format!("127.0.0.1:{port}"),
                "-CAfile",
                p.server_cert_pem_path.to_str().unwrap(),
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "P-256:X25519:X25519MLKEM768",
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            stdin
                .write_all(b"GET /hrr-pref-pq HTTP/1.1\r\nHost: bao\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(120));
        }
        drop(child.stdin.take());
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stats = server.join().unwrap();

        assert!(
            stdout.contains("X25519MLKEM768")
                && stdout.contains("HTTP/1.1 200 OK")
                && stdout.contains("pq=true group=0x11ec resumed=false"),
            "OpenSSL HRR preference (P-256:X25519:X25519MLKEM768 -> 0x11EC) failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
        assert!(stats.saw_hrr);
        assert!(stats.pq_hybrid);
        assert_eq!(stats.negotiated_group, GROUP_X25519MLKEM768);
        assert_eq!(stats.mlkem_calls, 1);
    }

    // 2. OpenSSL with `-groups *X25519:X25519MLKEM768` offers X25519 key_share in CH1 while
    //    advertising X25519MLKEM768 in supported_groups -> 1-RTT X25519 (avoids extra HRR RTT)!
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();

        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let chain = [cert_der.as_slice()];
            let cfg = ServerConfig::new(&chain);
            serve_one_tcp_conn_pq(stream, &cfg, &key_pem, true, false, 1, 1)
        });

        let mut child = Command::new("/usr/bin/openssl")
            .args([
                "s_client",
                "-tls1_3",
                "-connect",
                &format!("127.0.0.1:{port}"),
                "-CAfile",
                p.server_cert_pem_path.to_str().unwrap(),
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "*X25519:X25519MLKEM768",
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            stdin
                .write_all(b"GET /avoid-hrr HTTP/1.1\r\nHost: bao\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(120));
        }
        drop(child.stdin.take());
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stats = server.join().unwrap();

        assert!(
            stdout.contains("Peer Temp Key: X25519")
                && stdout.contains("HTTP/1.1 200 OK")
                && stdout.contains("pq=false group=0x001d resumed=false"),
            "OpenSSL offered X25519 1-RTT failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
        assert!(!stats.saw_hrr);
        assert!(!stats.pq_hybrid);
        assert_eq!(stats.negotiated_group, GROUP_X25519);
        assert_eq!(stats.mlkem_calls, 0);
    }

    // 3. OpenSSL with `-groups *X25519MLKEM768:*X25519` against server passing
    //    `Some(&mut NoMlkem768)` -> MUST negotiate plain X25519 (Neon #19 MED-03)!
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let cert_der = p.server_cert_der.clone();
        let key_pem = p.key_pem.clone();

        let server = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            stream
                .set_read_timeout(Some(Duration::from_secs(5)))
                .unwrap();
            let chain = [cert_der.as_slice()];
            let cfg = ServerConfig::new(&chain);
            let mut x25519 = DelayedBioX25519::new(0, 8);
            let mut p256 = DelayedP256Signer::from_pem(&key_pem, 0);
            let mut sym = OpenSslSym;
            let mut no_mlkem = NoMlkem768;
            let mut scratch = RecordScratch::new();
            let mut tx_buf = vec![0u8; 16_896];
            let mut slot = HandshakeSlot::new();
            let mut rx_buf = Vec::new();
            let mut tmp = [0u8; 512];

            let mut conn = loop {
                match slot
                    .poll_with_mlkem(
                        &cfg,
                        &mut x25519,
                        &mut p256,
                        &mut sym,
                        &mut scratch,
                        &mut tx_buf,
                        Some(&mut no_mlkem),
                    )
                    .expect("NoMlkem768 fallback handshake failed")
                {
                    HandshakePoll::NeedInput => {
                        if !rx_buf.is_empty() {
                            let c = slot.feed_wire(&rx_buf).unwrap();
                            rx_buf.drain(..c);
                            if c > 0 {
                                continue;
                            }
                        }
                        let n = stream.read(&mut tmp).unwrap();
                        assert!(n > 0);
                        rx_buf.extend_from_slice(&tmp[..n]);
                    }
                    HandshakePoll::PendingX25519(_) | HandshakePoll::PendingP256Sign(_) => {}
                    HandshakePoll::WriteOutput(n) => {
                        stream.write_all(&tx_buf[..n]).unwrap();
                        stream.flush().unwrap();
                    }
                    HandshakePoll::Complete { conn, written } => {
                        if written > 0 {
                            stream.write_all(&tx_buf[..written]).unwrap();
                        }
                        break conn;
                    }
                }
            };
            assert!(!conn.is_pq_hybrid());
            assert_eq!(conn.negotiated_group(), GROUP_X25519);

            loop {
                match conn.decrypt_record(&rx_buf, &mut scratch, &sym).unwrap() {
                    DecryptEvent::NeedMoreData(_) => match stream.read(&mut tmp) {
                        Ok(0) | Err(_) => break,
                        Ok(n) => rx_buf.extend_from_slice(&tmp[..n]),
                    },
                    DecryptEvent::AppData { consumed, .. } => {
                        rx_buf.drain(..consumed);
                        let resp = b"HTTP/1.1 200 OK\r\nContent-Length: 11\r\n\r\nno-mlkem-ok";
                        let wire = conn
                            .encrypt_app_data_in_scratch(resp, &mut scratch, &sym)
                            .unwrap();
                        stream.write_all(wire).unwrap();
                        stream.flush().unwrap();
                    }
                    DecryptEvent::CloseNotify { consumed } => {
                        rx_buf.drain(..consumed);
                        let n = conn.encrypt_close_notify(&mut tx_buf, &sym).unwrap();
                        let _ = stream.write_all(&tx_buf[..n]);
                        break;
                    }
                    DecryptEvent::Ignored { consumed }
                    | DecryptEvent::KeyUpdated { consumed, .. } => {
                        rx_buf.drain(..consumed);
                    }
                }
            }
            conn.negotiated_group()
        });

        let mut child = Command::new("/usr/bin/openssl")
            .args([
                "s_client",
                "-tls1_3",
                "-connect",
                &format!("127.0.0.1:{port}"),
                "-CAfile",
                p.server_cert_pem_path.to_str().unwrap(),
                "-alpn",
                "http/1.1",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "*X25519MLKEM768:*X25519",
                "-ign_eof",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        {
            let stdin = child.stdin.as_mut().unwrap();
            stdin
                .write_all(b"GET /no-mlkem HTTP/1.1\r\nHost: bao\r\n\r\n")
                .unwrap();
            stdin.flush().unwrap();
            std::thread::sleep(Duration::from_millis(120));
        }
        drop(child.stdin.take());
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let group = server.join().unwrap();

        assert!(
            stdout.contains("Peer Temp Key: X25519") && stdout.contains("no-mlkem-ok"),
            "OpenSSL NoMlkem768 fallback failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
        assert_eq!(group, GROUP_X25519);
    }
}
