//! Minimal `#![no_std]` `rustls::crypto::CryptoProvider` for outbound ACME TLS 1.3.
//!
//! Includes ONLY what Let's Encrypt (staging + prod) and `bao-mock-ca` need:
//! - Cipher suite: `TLS13_AES_128_GCM_SHA256` routed directly through the registered
//!   `bao_traits::SymCrypto` backend (Baochip-1x hardware Zkne AES-128-GCM + SCE TRNG DRBG).
//! - RNG: `SecureRandom::fill()` routes directly through `SymCrypto::fill_random()` and
//!   **fails closed (`Err(GetRandomFailed)`)** if no `SymCrypto` is registered (zero local DRBG!).
//! - Key exchange: `X25519` (`x25519-dalek`)
//! - Certificate & TLS 1.3 `CertificateVerify` verification (`rustls-webpki`):
//!   - `ECDSA_P384_SHA384` (compact rolled 12×`u32` P-384 + SHA-384 — verifies Let's Encrypt `leaf -> YE1 -> Root YE -> ISRG Root X2`)
//!   - `ECDSA_P256_SHA256` (`p256` — verifies `bao-mock-ca` and P-256 CAs)
//! - ZERO RSA, ZERO TLS 1.2, ZERO local DRBG, ZERO `unsafe`.

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use core::time::Duration;

use bao_traits::SymCrypto;
use bao_traits::sha256::{
    HmacSha256Key as BaoHmacSha256Key, Sha256 as BaoSha256, sha256 as bao_sha256,
};
use p256::ecdsa::signature::hazmat::PrehashVerifier as _;
use rustls::crypto::cipher::{
    AeadKey, InboundOpaqueMessage, InboundPlainMessage, Iv, MessageDecrypter, MessageEncrypter,
    OutboundOpaqueMessage, OutboundPlainMessage, PrefixedPayload, Tls13AeadAlgorithm,
    UnsupportedOperationError, make_tls13_aad,
};
use rustls::crypto::hash::{Context as HashContext, Hash, HashAlgorithm, Output as HashOutput};
use rustls::crypto::hmac::{Hmac, Key as HmacKey, Tag as HmacTag};
use rustls::crypto::tls13::HkdfUsingHmac;
use rustls::crypto::{
    ActiveKeyExchange, CipherSuiteCommon, CryptoProvider, GetRandomFailed, KeyProvider,
    SecureRandom, SharedSecret, SupportedKxGroup, WebPkiSupportedAlgorithms,
};
use rustls::pki_types::{
    AlgorithmIdentifier, InvalidSignature, PrivateKeyDer, SignatureVerificationAlgorithm, UnixTime,
    alg_id,
};
use rustls::sign::SigningKey;
use rustls::time_provider::TimeProvider;
use rustls::{
    CipherSuite, ConnectionTrafficSecrets, ContentType, Error, NamedGroup, ProtocolVersion,
    SignatureScheme, SupportedCipherSuite, Tls13CipherSuite,
};
pub use spin::Mutex as SymCryptoMutex;
use spin::RwLock;
use x25519_dalek::{PublicKey as X25519PublicKey, StaticSecret as X25519StaticSecret};
use zeroize::Zeroize;

const AES_128_KEY_LEN: usize = 16;
const GCM_TAG_LEN: usize = 16;

// ---------------------------------------------------------------------------
// Active `bao_traits::SymCrypto` Hook (fails closed when unregistered!)
// ---------------------------------------------------------------------------

enum RegisteredSym {
    Static(&'static SymCryptoMutex<dyn SymCrypto + Send>),
    Shared(Arc<SymCryptoMutex<dyn SymCrypto + Send>>),
}

static ACTIVE_SYM: RwLock<Option<RegisteredSym>> = RwLock::new(None);
/// `Audit #84 HIGH-02`: Lock-free panic/trap revocation flag checked before acquiring `ACTIVE_SYM`.
static ACTIVE_SYM_REVOKED: core::sync::atomic::AtomicBool =
    core::sync::atomic::AtomicBool::new(false);

#[inline]
fn with_active_sym<R>(f: impl FnOnce(&mut (dyn SymCrypto + Send)) -> R) -> Option<R> {
    if ACTIVE_SYM_REVOKED.load(core::sync::atomic::Ordering::Acquire) {
        return None;
    }
    let guard = ACTIVE_SYM.try_read()?;
    let mutex: &SymCryptoMutex<dyn SymCrypto + Send> = match guard.as_ref()? {
        RegisteredSym::Static(m) => m,
        RegisteredSym::Shared(m) => m,
    };
    let mut sym = mutex.try_lock()?;
    Some(f(&mut *sym))
}

/// Register a static hardware [`bao_traits::SymCrypto`] backend (e.g. Baochip-1x `ZkneSymCrypto`
/// backed by 512-bit SCE TRNG `Aes128CtrDrbg`).
pub fn register_sym_crypto(backend: &'static SymCryptoMutex<dyn SymCrypto + Send>) {
    *ACTIVE_SYM.write() = Some(RegisteredSym::Static(backend));
    ACTIVE_SYM_REVOKED.store(false, core::sync::atomic::Ordering::Release);
}

/// Register a heap-owned `Arc<SymCryptoMutex<dyn SymCrypto + Send>>` backend (useful in host tests).
pub fn register_shared_sym_crypto(backend: Arc<SymCryptoMutex<dyn SymCrypto + Send>>) {
    *ACTIVE_SYM.write() = Some(RegisteredSym::Shared(backend));
    ACTIVE_SYM_REVOKED.store(false, core::sync::atomic::Ordering::Release);
}

/// Clear the registered [`bao_traits::SymCrypto`] backend (forces fail-closed RNG & AEAD).
pub fn clear_sym_crypto() {
    ACTIVE_SYM_REVOKED.store(true, core::sync::atomic::Ordering::Release);
    *ACTIVE_SYM.write() = None;
}

/// Lock-free, zero-`Drop` revocation of the registered [`bao_traits::SymCrypto`] backend for
/// panic/trap scrub hooks (`Audit #84 HIGH-02`). Safe even if `ACTIVE_SYM` is currently locked.
#[inline]
pub fn clear_sym_crypto_lock_free() {
    ACTIVE_SYM_REVOKED.store(true, core::sync::atomic::Ordering::Release);
}

/// Returns `true` iff a [`bao_traits::SymCrypto`] backend is currently registered.
pub fn is_sym_crypto_registered() -> bool {
    if ACTIVE_SYM_REVOKED.load(core::sync::atomic::Ordering::Acquire) {
        return false;
    }
    ACTIVE_SYM.try_read().is_some_and(|g| g.is_some())
}

#[derive(Debug)]
struct BaoSecureRandom;

static BAO_RANDOM: BaoSecureRandom = BaoSecureRandom;

impl SecureRandom for BaoSecureRandom {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        with_active_sym(|s| s.fill_random(buf).map_err(|_| GetRandomFailed))
            .ok_or(GetRandomFailed)?
    }
}

// ---------------------------------------------------------------------------
// TLS 1.3 Cipher Suite: TLS_AES_128_GCM_SHA256
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct Sha256Hash;
static SHA256_HASH: Sha256Hash = Sha256Hash;

impl Hash for Sha256Hash {
    fn start(&self) -> Box<dyn HashContext> {
        Box::new(Sha256Context(BaoSha256::new()))
    }

    fn hash(&self, data: &[u8]) -> HashOutput {
        let mut digest = with_active_sym(|s| s.sha256(data)).unwrap_or_else(|| bao_sha256(data));
        let out = HashOutput::new(&digest);
        digest.zeroize();
        out
    }

    fn algorithm(&self) -> HashAlgorithm {
        HashAlgorithm::SHA256
    }

    fn output_len(&self) -> usize {
        32
    }
}

/// Streaming SHA-256 context backed directly by [`bao_traits::sha256::Sha256`]
/// (`Helium #93 R4`: eliminates duplicate `sha2::Sha256` from RV32 `.text`; `BaoSha256`
/// volatile-zeroizes all internal state on finalize and `Drop`).
struct Sha256Context(BaoSha256);

impl HashContext for Sha256Context {
    fn fork_finish(&self) -> HashOutput {
        let mut digest = self.0.finalize_clone();
        let out = HashOutput::new(&digest);
        digest.zeroize();
        out
    }

    fn fork(&self) -> Box<dyn HashContext> {
        Box::new(Sha256Context(self.0.clone()))
    }

    fn finish(mut self: Box<Self>) -> HashOutput {
        let mut digest = [0u8; 32];
        self.0.finalize_into_in_place(&mut digest);
        let out = HashOutput::new(&digest);
        digest.zeroize();
        out
    }

    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }
}

struct HmacSha256;
static HMAC_SHA256: HmacSha256 = HmacSha256;

impl Hmac for HmacSha256 {
    fn with_key(&self, key: &[u8]) -> Box<dyn HmacKey> {
        // Helium #104 LOW-3: initialize directly in heap-allocated `Box` via `init_into`
        // to avoid leaving a 64 B keyed `BaoHmacSha256Key` stack copy.
        let mut boxed = Box::new(HmacSha256Key(BaoHmacSha256Key::from_zero32()));
        boxed.0.init_into(key);
        boxed
    }

    fn hash_output_len(&self) -> usize {
        32
    }
}

/// Pre-keyed RFC 2104 HMAC-SHA256 context backed by [`bao_traits::sha256::HmacSha256Key`]
/// (volatile-zeroized automatically on `Drop`, `Helium #93 R4`).
struct HmacSha256Key(BaoHmacSha256Key);

impl HmacKey for HmacSha256Key {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> HmacTag {
        let mut out = if middle.len() <= 6 {
            let mut parts = [b"".as_slice(); 8];
            parts[0] = first;
            for (i, &chunk) in middle.iter().enumerate() {
                parts[1 + i] = chunk;
            }
            parts[1 + middle.len()] = last;
            self.0.mac_slices(&parts[..2 + middle.len()])
        } else {
            let mut parts = Vec::with_capacity(2 + middle.len());
            parts.push(first);
            parts.extend_from_slice(middle);
            parts.push(last);
            self.0.mac_slices(&parts)
        };
        let tag = HmacTag::new(&out);
        out.zeroize();
        tag
    }

    fn tag_len(&self) -> usize {
        32
    }
}

struct Aes128GcmAlg;
static AES_128_GCM_ALG: Aes128GcmAlg = Aes128GcmAlg;

impl Tls13AeadAlgorithm for Aes128GcmAlg {
    fn encrypter(&self, key: AeadKey, iv: Iv) -> Box<dyn MessageEncrypter> {
        Box::new(Aes128GcmCrypter::new(key, iv))
    }

    fn decrypter(&self, key: AeadKey, iv: Iv) -> Box<dyn MessageDecrypter> {
        Box::new(Aes128GcmCrypter::new(key, iv))
    }

    fn key_len(&self) -> usize {
        AES_128_KEY_LEN
    }

    fn extract_keys(
        &self,
        key: AeadKey,
        iv: Iv,
    ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        Ok(ConnectionTrafficSecrets::Aes128Gcm { key, iv })
    }
}

struct Aes128GcmCrypter {
    key: [u8; AES_128_KEY_LEN],
    iv: [u8; 12],
}

impl Aes128GcmCrypter {
    fn new(key: AeadKey, iv: Iv) -> Self {
        let mut k = [0u8; AES_128_KEY_LEN];
        k.copy_from_slice(&key.as_ref()[..AES_128_KEY_LEN]);
        let mut iv_bytes = [0u8; 12];
        iv_bytes.copy_from_slice(&iv.as_ref()[..12]);
        Self {
            key: k,
            iv: iv_bytes,
        }
    }
}

impl Drop for Aes128GcmCrypter {
    fn drop(&mut self) {
        self.key.zeroize();
        self.iv.zeroize();
    }
}

impl MessageEncrypter for Aes128GcmCrypter {
    fn encrypt(
        &mut self,
        m: OutboundPlainMessage<'_>,
        seq: u64,
    ) -> Result<OutboundOpaqueMessage, Error> {
        let total_len = self.encrypted_payload_len(m.payload.len());
        let mut payload = PrefixedPayload::with_capacity(total_len);
        payload.extend_from_chunks(&m.payload);
        payload.extend_from_slice(&[u8::from(m.typ)]);

        let mut nonce = self.iv;
        for (b, s) in nonce[4..12].iter_mut().zip(seq.to_be_bytes()) {
            *b ^= s;
        }
        let aad = make_tls13_aad(total_len);
        let res = with_active_sym(|s| {
            s.aes128_gcm_encrypt_in_place(&self.key, &nonce, &aad, payload.as_mut())
        });
        nonce.zeroize();
        let tag = match res {
            Some(Ok(tag)) => tag,
            _ => {
                payload.as_mut().zeroize();
                return Err(Error::EncryptError);
            }
        };
        payload.extend_from_slice(&tag);

        Ok(OutboundOpaqueMessage::new(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            payload,
        ))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        payload_len + 1 + GCM_TAG_LEN
    }
}

impl MessageDecrypter for Aes128GcmCrypter {
    fn decrypt<'a>(
        &mut self,
        mut m: InboundOpaqueMessage<'a>,
        seq: u64,
    ) -> Result<InboundPlainMessage<'a>, Error> {
        let payload = &mut m.payload;
        if payload.len() < GCM_TAG_LEN {
            return Err(Error::DecryptError);
        }
        let aad = make_tls13_aad(payload.len());
        let ct_len = payload.len() - GCM_TAG_LEN;
        let mut tag = [0u8; GCM_TAG_LEN];
        tag.copy_from_slice(&payload[ct_len..]);

        let mut nonce = self.iv;
        for (b, s) in nonce[4..12].iter_mut().zip(seq.to_be_bytes()) {
            *b ^= s;
        }
        let res = with_active_sym(|s| {
            s.aes128_gcm_decrypt_in_place(&self.key, &nonce, &aad, &mut payload[..ct_len], &tag)
        });
        nonce.zeroize();
        tag.zeroize();
        if !matches!(res, Some(Ok(()))) {
            (&mut payload[..]).zeroize();
            return Err(Error::DecryptError);
        }

        payload.truncate(ct_len);
        m.into_tls13_unpadded_message()
    }
}

/// Minimal `TLS13_AES_128_GCM_SHA256` suite (RFC 8446 mandatory-to-implement).
pub(crate) static TLS13_AES_128_GCM_SHA256: SupportedCipherSuite =
    SupportedCipherSuite::Tls13(&Tls13CipherSuite {
        common: CipherSuiteCommon {
            suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
            hash_provider: &SHA256_HASH,
            confidentiality_limit: 1 << 23,
        },
        hkdf_provider: &HkdfUsingHmac(&HMAC_SHA256),
        aead_alg: &AES_128_GCM_ALG,
        quic: None,
    });

// ---------------------------------------------------------------------------
// X25519 Key Exchange (`x25519-dalek`)
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct X25519KxGroup;
static X25519_KX_GROUP: X25519KxGroup = X25519KxGroup;

struct X25519ActiveKx {
    secret: X25519StaticSecret,
    pub_key: [u8; 32],
}

impl SupportedKxGroup for X25519KxGroup {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut sk = [0u8; 32];
        BAO_RANDOM
            .fill(&mut sk)
            .map_err(|_| Error::General("rng failed".into()))?;
        let secret = X25519StaticSecret::from(sk);
        sk.zeroize();
        let pub_key = X25519PublicKey::from(&secret).to_bytes();
        Ok(Box::new(X25519ActiveKx { secret, pub_key }))
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::X25519
    }
}

impl ActiveKeyExchange for X25519ActiveKx {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<SharedSecret, Error> {
        let peer: [u8; 32] = peer_pub_key
            .try_into()
            .map_err(|_| Error::PeerMisbehaved(rustls::PeerMisbehaved::InvalidKeyShare))?;
        let shared = self.secret.diffie_hellman(&X25519PublicKey::from(peer));
        if !shared.was_contributory() {
            return Err(Error::PeerMisbehaved(
                rustls::PeerMisbehaved::InvalidKeyShare,
            ));
        }
        Ok(SharedSecret::from(shared.as_bytes().as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        &self.pub_key
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::X25519
    }
}

// ---------------------------------------------------------------------------
// Compact Rolled FIPS 180-4 SHA-384 (`Helium #111 #1`: avoids 15.7 KiB unrolled `sha2::compress512`)
// ---------------------------------------------------------------------------

const SHA384_IV: [u64; 8] = [
    0xcbbb_9d5d_c105_9ed8,
    0x629a_292a_367c_d507,
    0x9159_015a_3070_dd17,
    0x152f_ecd8_f70e_5939,
    0x6733_2667_ffc0_0b31,
    0x8eb4_4a87_6858_1511,
    0xdb0c_2e0d_64f9_8fa7,
    0x47b5_481d_befa_4fa4,
];

const SHA512_K: [u64; 80] = [
    0x428a_2f98_d728_ae22, 0x7137_4491_23ef_65cd, 0xb5c0_fbcf_ec4d_3b2f, 0xe9b5_dba5_8189_dbbc,
    0x3956_c25b_f348_b538, 0x59f1_11f1_b605_d019, 0x923f_82a4_af19_4f9b, 0xab1c_5ed5_da6d_8118,
    0xd807_aa98_a303_0242, 0x1283_5b01_4570_6fbe, 0x2431_85be_4ee4_b28c, 0x550c_7dc3_d5ff_b4e2,
    0x72be_5d74_f27b_896f, 0x80de_b1fe_3b16_96b1, 0x9bdc_06a7_25c7_1235, 0xc19b_f174_cf69_2694,
    0xe49b_69c1_9ef1_4ad2, 0xefbe_4786_384f_25e3, 0x0fc1_9dc6_8b8c_d5b5, 0x240c_a1cc_77ac_9c65,
    0x2de9_2c6f_592b_0275, 0x4a74_84aa_6ea6_e483, 0x5cb0_a9dc_bd41_fbd4, 0x76f9_88da_8311_53b5,
    0x983e_5152_ee66_dfab, 0xa831_c66d_2db4_3210, 0xb003_27c8_98fb_213f, 0xbf59_7fc7_beef_0ee4,
    0xc6e0_0bf3_3da8_8fc2, 0xd5a7_9147_930a_a725, 0x06ca_6351_e003_826f, 0x1429_2967_0a0e_6e70,
    0x27b7_0a85_46d2_2ffc, 0x2e1b_2138_5c26_c926, 0x4d2c_6dfc_5ac4_2aed, 0x5338_0d13_9d95_b3df,
    0x650a_7354_8baf_63de, 0x766a_0abb_3c77_b2a8, 0x81c2_c92e_47ed_aee6, 0x9272_2c85_1482_353b,
    0xa2bf_e8a1_4cf1_0364, 0xa81a_664b_bc42_3001, 0xc24b_8b70_d0f8_9791, 0xc76c_51a3_0654_be30,
    0xd192_e819_d6ef_5218, 0xd699_0624_5565_a910, 0xf40e_3585_5771_202a, 0x106a_a070_32bb_d1b8,
    0x19a4_c116_b8d2_d0c8, 0x1e37_6c08_5141_ab53, 0x2748_774c_df8e_eb99, 0x34b0_bcb5_e19b_48a8,
    0x391c_0cb3_c5c9_5a63, 0x4ed8_aa4a_e341_8acb, 0x5b9c_ca4f_7763_e373, 0x682e_6ff3_d6b2_b8a3,
    0x748f_82ee_5def_b2fc, 0x78a5_636f_4317_2f60, 0x84c8_7814_a1f0_ab72, 0x8cc7_0208_1a64_39ec,
    0x90be_fffa_2363_1e28, 0xa450_6ceb_de82_bde9, 0xbef9_a3f7_b2c6_7915, 0xc671_78f2_e372_532b,
    0xca27_3ece_ea26_619c, 0xd186_b8c7_21c0_c207, 0xeada_7dd6_cde0_eb1e, 0xf57d_4f7f_ee6e_d178,
    0x06f0_67aa_7217_6fba, 0x0a63_7dc5_a2c8_98a6, 0x113f_9804_bef9_0dae, 0x1b71_0b35_131c_471b,
    0x28db_77f5_2304_7d84, 0x32ca_ab7b_40c7_2493, 0x3c9e_be0a_15c9_bebc, 0x431d_67c4_9c10_0d4c,
    0x4cc5_d4be_cb3e_42b6, 0x597f_299c_fc65_7e2a, 0x5fcb_6fab_3ad6_faec, 0x6c44_198c_4a47_5817,
];

#[inline(never)]
fn compress_sha512_block(state: &mut [u64; 8], block: &[u8; 128]) {
    let mut w = [0u64; 16];
    for i in 0..16 {
        let o = i * 8;
        w[i] = u64::from_be_bytes([
            block[o],
            block[o + 1],
            block[o + 2],
            block[o + 3],
            block[o + 4],
            block[o + 5],
            block[o + 6],
            block[o + 7],
        ]);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for (i, &k) in SHA512_K.iter().enumerate() {
        let wi = if i < 16 {
            w[i]
        } else {
            let x0 = w[(i + 1) & 15];
            let s0 = x0.rotate_right(1) ^ x0.rotate_right(8) ^ (x0 >> 7);
            let x1 = w[(i + 14) & 15];
            let s1 = x1.rotate_right(19) ^ x1.rotate_right(61) ^ (x1 >> 6);
            let next = w[i & 15]
                .wrapping_add(s0)
                .wrapping_add(w[(i + 9) & 15])
                .wrapping_add(s1);
            w[i & 15] = next;
            next
        };
        let big_s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(big_s1)
            .wrapping_add(ch)
            .wrapping_add(k)
            .wrapping_add(wi);
        let big_s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = big_s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

#[inline(never)]
fn sha384(msg: &[u8]) -> [u8; 48] {
    let mut state = SHA384_IV;
    let mut chunks = msg.chunks_exact(128);
    for chunk in &mut chunks {
        let blk: &[u8; 128] = chunk.try_into().expect("chunks_exact(128)");
        compress_sha512_block(&mut state, blk);
    }
    let rem = chunks.remainder();
    let mut block = [0u8; 128];
    block[..rem.len()].copy_from_slice(rem);
    block[rem.len()] = 0x80;
    if rem.len() >= 112 {
        compress_sha512_block(&mut state, &block);
        block = [0u8; 128];
    }
    let bit_len = (msg.len() as u128) * 8;
    block[112..128].copy_from_slice(&bit_len.to_be_bytes());
    compress_sha512_block(&mut state, &block);

    let mut out = [0u8; 48];
    for i in 0..6 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&state[i].to_be_bytes());
    }
    out
}

// ---------------------------------------------------------------------------
// WebPKI ECDSA Verifiers: P-384/SHA-384 (Let's Encrypt) + P-256/SHA-256
// ---------------------------------------------------------------------------

#[derive(Debug)]
pub(crate) struct EcdsaP384Sha384Verify;
pub(crate) static ECDSA_P384_SHA384: EcdsaP384Sha384Verify = EcdsaP384Sha384Verify;

impl SignatureVerificationAlgorithm for EcdsaP384Sha384Verify {
    fn verify_signature(
        &self,
        public_key: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), InvalidSignature> {
        // Pre-hash via compact rolled `sha384` (`Helium #111 #1`) and verify via compact rolled
        // 12×`u32` P-384 verifier (`Helium #111 #2`), eliminating ~70 KiB of unrolled `p384`.
        let digest = sha384(message);
        crate::p384_verify::verify_p384_prehash_der(public_key, &digest, signature)
            .map_err(|_| InvalidSignature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_P384
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_SHA384
    }
}

#[derive(Debug)]
pub(crate) struct EcdsaP256Sha256Verify;
pub(crate) static ECDSA_P256_SHA256: EcdsaP256Sha256Verify = EcdsaP256Sha256Verify;

impl SignatureVerificationAlgorithm for EcdsaP256Sha256Verify {
    fn verify_signature(
        &self,
        public_key: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), InvalidSignature> {
        let vk = p256::ecdsa::VerifyingKey::from_sec1_bytes(public_key)
            .map_err(|_| InvalidSignature)?;
        let der_sig = p256::ecdsa::DerSignature::from_bytes(signature)
            .map_err(|_| InvalidSignature)?;
        let sig = p256::ecdsa::Signature::try_from(der_sig).map_err(|_| InvalidSignature)?;
        // Pre-hash via `bao_traits::sha256` so `p256` never instantiates a duplicate
        // `sha2::Sha256` compression loop (`Helium #93 R4`).
        let digest = bao_sha256(message);
        vk.verify_prehash(&digest, &sig).map_err(|_| InvalidSignature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_P256
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_SHA256
    }
}

/// Supported WebPKI verification algorithms (P-384/SHA-384 + P-256/SHA-256, zero RSA).
pub(crate) static SUPPORTED_SIG_ALGS: WebPkiSupportedAlgorithms = WebPkiSupportedAlgorithms {
    all: &[&ECDSA_P384_SHA384, &ECDSA_P256_SHA256],
    mapping: &[
        (SignatureScheme::ECDSA_NISTP384_SHA384, &[&ECDSA_P384_SHA384]),
        (SignatureScheme::ECDSA_NISTP256_SHA256, &[&ECDSA_P256_SHA256]),
    ],
};

// ---------------------------------------------------------------------------
// Dummy KeyProvider (ACME client never uses TLS client auth)
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct NoClientKeyProvider;
static NO_CLIENT_KEY_PROVIDER: NoClientKeyProvider = NoClientKeyProvider;

impl KeyProvider for NoClientKeyProvider {
    fn load_private_key(
        &self,
        _key_der: PrivateKeyDer<'static>,
    ) -> Result<Arc<dyn SigningKey>, Error> {
        Err(Error::General("TLS client auth not supported".into()))
    }
}

// ---------------------------------------------------------------------------
// Live Unix Timestamp `TimeProvider` (RV32IMAC-safe, no AtomicU64, supports cached ClientConfig)
// ---------------------------------------------------------------------------

/// `rustls::time_provider::TimeProvider` backed by a lightweight `spin::Mutex<u64>` so a
/// single cached `Arc<ClientConfig>` can verify every outbound TLS 1.3 handshake against the
/// latest validated wall-clock Unix timestamp (`Helium #93 R1` / `Audit #77`).
#[derive(Debug)]
pub(crate) struct SnapshotTimeProvider {
    unix_secs: spin::Mutex<u64>,
}

impl SnapshotTimeProvider {
    pub(crate) const fn new(unix_secs: u64) -> Self {
        Self {
            unix_secs: spin::Mutex::new(unix_secs),
        }
    }

    pub(crate) fn set(&self, unix_secs: u64) {
        *self.unix_secs.lock() = unix_secs;
    }
}

impl TimeProvider for SnapshotTimeProvider {
    fn current_time(&self) -> Option<UnixTime> {
        Some(UnixTime::since_unix_epoch(Duration::from_secs(
            *self.unix_secs.lock(),
        )))
    }
}

/// Construct the minimal `#![no_std]` `rustls::crypto::CryptoProvider` for ACME TLS 1.3.
pub fn acme_crypto_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: vec![TLS13_AES_128_GCM_SHA256],
        kx_groups: vec![&X25519_KX_GROUP],
        signature_verification_algorithms: SUPPORTED_SIG_ALGS,
        secure_random: &BAO_RANDOM,
        key_provider: &NO_CLIENT_KEY_PROVIDER,
    }
}

// ---------------------------------------------------------------------------
// On-Chip RV32 Silicon P-384/SHA-384 Boot KAT (Zero Network, Zero Heap, Zero Extra .rodata)
// ---------------------------------------------------------------------------

/// Parse a single definite-length ASN.1 DER TLV returning `(tag, full_tlv, value, rest)`.
fn der_next_tlv(input: &[u8]) -> Option<(u8, &[u8], &[u8], &[u8])> {
    let &tag = input.first()?;
    let &len0 = input.get(1)?;
    let (hdr_len, val_len) = if len0 < 0x80 {
        (2usize, usize::from(len0))
    } else if len0 == 0x81 {
        let &l = input.get(2)?;
        if l < 0x80 {
            return None;
        }
        (3usize, usize::from(l))
    } else if len0 == 0x82 {
        let l = u16::from_be_bytes([*input.get(2)?, *input.get(3)?]);
        if l < 0x0100 {
            return None;
        }
        (4usize, usize::from(l))
    } else {
        return None;
    };
    let end = hdr_len.checked_add(val_len)?;
    let full = input.get(..end)?;
    let val = input.get(hdr_len..end)?;
    let rest = input.get(end..)?;
    Some((tag, full, val, rest))
}

/// Extract `(tbs_bytes, spki_p384_sec1_pubkey, signature_der)` from an X.509 v3 self-signed
/// P-384 DER certificate using strict TLV navigation (zero heap, zero hardcoded offsets).
fn parse_x509_v3_p384_self_sig(der: &[u8]) -> Option<(&[u8], &[u8], &[u8])> {
    let (tag, _, cert_body, cert_tail) = der_next_tlv(der)?;
    if tag != 0x30 || !cert_tail.is_empty() {
        return None;
    }
    // 1. tbsCertificate (SEQUENCE)
    let (tbs_tag, tbs_full, tbs_body, rest) = der_next_tlv(cert_body)?;
    if tbs_tag != 0x30 {
        return None;
    }
    // 2. signatureAlgorithm (SEQUENCE)
    let (alg_tag, _, _, rest) = der_next_tlv(rest)?;
    if alg_tag != 0x30 {
        return None;
    }
    // 3. signatureValue (BIT STRING, 0 unused bits)
    let (sig_tag, _, sig_bits, sig_tail) = der_next_tlv(rest)?;
    if sig_tag != 0x03 || !sig_tail.is_empty() || sig_bits.first() != Some(&0x00) {
        return None;
    }
    let sig_der = &sig_bits[1..];

    // Walk tbsCertificate fields: [0] version, serial, sigAlg, issuer, validity, subject, SPKI
    let (ver_tag, _, _, mut cur) = der_next_tlv(tbs_body)?;
    if ver_tag != 0xa0 {
        return None;
    }
    for _ in 0..5 {
        let (_, _, _, next) = der_next_tlv(cur)?;
        cur = next;
    }
    let (spki_tag, _, spki_body, _) = der_next_tlv(cur)?;
    if spki_tag != 0x30 {
        return None;
    }
    let (spki_alg_tag, _, _, spki_rest) = der_next_tlv(spki_body)?;
    if spki_alg_tag != 0x30 {
        return None;
    }
    let (pk_tag, _, pk_bits, pk_tail) = der_next_tlv(spki_rest)?;
    if pk_tag != 0x03 || !pk_tail.is_empty() || pk_bits.first() != Some(&0x00) {
        return None;
    }
    let pk_sec1 = &pk_bits[1..];
    if pk_sec1.len() != 97 || pk_sec1[0] != 0x04 {
        return None;
    }
    Some((tbs_full, pk_sec1, sig_der))
}

/// On-chip RV32 silicon P-384/SHA-384 boot Known-Answer Test (KAT).
///
/// Zero network, zero heap allocations, zero extra `.rodata` (reuses the embedded
/// [`crate::tls_client::ISRG_ROOT_X2_DER`] trust anchor directly):
/// 1. **Positive KAT**: verifies `ISRG_ROOT_X2_DER`'s real P-384/SHA-384 self-signature through
///    our exact production [`ECDSA_P384_SHA384`] (`sha384` + `p384_verify`) path.
/// 2. **Negative KAT (fail-closed fault-injection self-check)**: flips 1 bit in the DER
///    signature (keeping canonical DER structure) and flips 1 bit in the TBS bytes, asserting
///    both return `Err(InvalidSignature)`.
#[cold]
#[inline(never)]
pub fn run_p384_sha384_boot_kat() -> bool {
    let Some((tbs, pk_sec1, sig_der)) =
        parse_x509_v3_p384_self_sig(crate::tls_client::ISRG_ROOT_X2_DER)
    else {
        return false;
    };

    // 1. Positive KAT: authentic ISRG Root X2 P-384/SHA-384 self-signature MUST verify.
    if ECDSA_P384_SHA384.verify_signature(pk_sec1, tbs, sig_der).is_err() {
        return false;
    }

    // 2. Negative KAT (signature tamper): 1-bit flip in signature MUST fail closed.
    let mut bad_sig = [0u8; 104];
    if sig_der.is_empty() || sig_der.len() > bad_sig.len() {
        return false;
    }
    bad_sig[..sig_der.len()].copy_from_slice(sig_der);
    bad_sig[sig_der.len() - 1] ^= 0x01;
    if ECDSA_P384_SHA384
        .verify_signature(pk_sec1, tbs, &bad_sig[..sig_der.len()])
        .is_ok()
    {
        return false;
    }

    // 3. Negative KAT (TBS tamper): 1-bit flip in TBS certificate MUST fail closed.
    let mut bad_tbs = [0u8; 448];
    if tbs.is_empty() || tbs.len() > bad_tbs.len() {
        return false;
    }
    bad_tbs[..tbs.len()].copy_from_slice(tbs);
    bad_tbs[tbs.len() / 2] ^= 0x01;
    if ECDSA_P384_SHA384
        .verify_signature(pk_sec1, &bad_tbs[..tbs.len()], sig_der)
        .is_ok()
    {
        return false;
    }

    true
}

#[cfg(test)]
pub(crate) static TEST_ACTIVE_SYM_LOCK: spin::Mutex<()> = spin::Mutex::new(());

#[cfg(test)]
mod tests {
    use super::*;
    use bao_traits::CryptoError;

    struct DummySym(u8);
    impl SymCrypto for DummySym {
        fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
            self.0 = self.0.wrapping_add(1);
            out.fill(self.0);
            Ok(())
        }
        fn sha256(&self, data: &[u8]) -> [u8; 32] {
            bao_sha256(data)
        }
        fn aes128_gcm_encrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
        ) -> Result<[u8; 16], CryptoError> {
            Ok([0u8; 16])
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

    #[test]
    fn secure_random_fails_closed_without_registered_sym_crypto() {
        let _guard = TEST_ACTIVE_SYM_LOCK.lock();
        clear_sym_crypto();
        assert!(!is_sym_crypto_registered());
        let mut out = [0u8; 32];
        assert!(
            BAO_RANDOM.fill(&mut out).is_err(),
            "SecureRandom::fill MUST fail closed with GetRandomFailed when unregistered"
        );

        register_shared_sym_crypto(Arc::new(SymCryptoMutex::new(DummySym(0x41))));
        assert!(is_sym_crypto_registered());
        BAO_RANDOM
            .fill(&mut out)
            .expect("registered SymCrypto supplies RNG");
        assert_eq!(out, [0x42; 32]);

        clear_sym_crypto();
        assert!(BAO_RANDOM.fill(&mut out).is_err());
    }

    #[test]
    fn x25519_secrets_implement_zeroize_on_drop() {
        fn assert_zeroize<T: zeroize::Zeroize>() {}
        assert_zeroize::<X25519StaticSecret>();
        assert_zeroize::<x25519_dalek::SharedSecret>();
    }

    #[test]
    fn high3_with_active_sym_try_lock_fails_closed_on_reentrancy() {
        let _guard = TEST_ACTIVE_SYM_LOCK.lock();
        let shared: Arc<SymCryptoMutex<dyn SymCrypto + Send>> =
            Arc::new(SymCryptoMutex::new(DummySym(0x10)));
        register_shared_sym_crypto(Arc::clone(&shared));
        // Hold the inner mutex guard on the current thread to simulate re-entrant invocation.
        let _held = shared.lock();
        let mut out = [0u8; 32];
        assert!(
            BAO_RANDOM.fill(&mut out).is_err(),
            "re-entrant with_active_sym MUST fail closed instead of deadlocking"
        );
        drop(_held);
        BAO_RANDOM
            .fill(&mut out)
            .expect("unlocked SymCrypto succeeds again");
        clear_sym_crypto();
    }

    #[test]
    fn high3_hmac_sha256_matches_rustcrypto_hmac_across_key_sizes() {
        use hmac::{Hmac as RefHmac, Mac as _};
        use sha2::Sha256;

        for key_len in [0usize, 1, 20, 32, 64, 65, 131] {
            let key: alloc::vec::Vec<u8> = (0..key_len).map(|i| (i as u8).wrapping_mul(13)).collect();
            let first = b"tls13 ";
            let mid1 = b"derived";
            let mid2 = b"\x00\x20";
            let last = b"\x01";

            let mut ref_mac = <RefHmac<Sha256> as hmac::Mac>::new_from_slice(&key).unwrap();
            ref_mac.update(first);
            ref_mac.update(mid1);
            ref_mac.update(mid2);
            ref_mac.update(last);
            let want: [u8; 32] = ref_mac.finalize().into_bytes().into();

            let k = HMAC_SHA256.with_key(&key);
            let got = k.sign_concat(first, &[mid1, mid2], last);
            assert_eq!(got.as_ref(), &want, "HMAC mismatch for key_len={key_len}");
        }
    }

    #[test]
    fn info1_active_sym_try_read_and_zeroize_on_aead_error() {
        let _guard = TEST_ACTIVE_SYM_LOCK.lock();
        // Holding ACTIVE_SYM write lock must make with_active_sym / is_sym_crypto_registered
        // fail closed without spinning/deadlocking.
        let shared: Arc<SymCryptoMutex<dyn SymCrypto + Send>> =
            Arc::new(SymCryptoMutex::new(DummySym(0x20)));
        register_shared_sym_crypto(shared);
        {
            let _w = ACTIVE_SYM.write();
            assert!(!is_sym_crypto_registered());
            let mut out = [0u8; 16];
            assert!(BAO_RANDOM.fill(&mut out).is_err());
        }
        assert!(is_sym_crypto_registered());

        // When unregistered, decrypt fails closed and zeroizes the inbound payload buffer.
        clear_sym_crypto();
        let mut dec = Aes128GcmCrypter {
            key: [0x11; 16],
            iv: [0x22; 12],
        };
        let mut raw = [0xAAu8; 32];
        let msg = InboundOpaqueMessage::new(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            &mut raw[..],
        );
        assert!(dec.decrypt(msg, 0).is_err());
        assert_eq!(raw, [0u8; 32], "decrypt error MUST zeroize payload");
    }

    #[test]
    fn sha384_fips_180_4_kats_and_boundary_crosscheck() {
        use sha2::Digest as _;

        // NIST FIPS 180-4 SHA-384 test vector 1: ""
        assert_eq!(
            sha384(b""),
            [
                0x38, 0xb0, 0x60, 0xa7, 0x51, 0xac, 0x96, 0x38, 0x4c, 0xd9, 0x32, 0x7e, 0xb1,
                0xb1, 0xe3, 0x6a, 0x21, 0xfd, 0xb7, 0x11, 0x14, 0xbe, 0x07, 0x43, 0x4c, 0x0c,
                0xc7, 0xbf, 0x63, 0xf6, 0xe1, 0xda, 0x27, 0x4e, 0xde, 0xbf, 0xe7, 0x6f, 0x65,
                0xfb, 0xd5, 0x1a, 0xd2, 0xf1, 0x48, 0x98, 0xb9, 0x5b,
            ]
        );

        // NIST FIPS 180-4 SHA-384 test vector 2: "abc"
        assert_eq!(
            sha384(b"abc"),
            [
                0xcb, 0x00, 0x75, 0x3f, 0x45, 0xa3, 0x5e, 0x8b, 0xb5, 0xa0, 0x3d, 0x69, 0x9a,
                0xc6, 0x50, 0x07, 0x27, 0x2c, 0x32, 0xab, 0x0e, 0xde, 0xd1, 0x63, 0x1a, 0x8b,
                0x60, 0x5a, 0x43, 0xff, 0x5b, 0xed, 0x80, 0x86, 0x07, 0x2b, 0xa1, 0xe7, 0xcc,
                0x23, 0x58, 0xba, 0xec, 0xa1, 0x34, 0xc8, 0x25, 0xa7,
            ]
        );

        // NIST FIPS 180-4 SHA-384 test vector 3: 112-byte 2-block message
        let msg_112 = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        assert_eq!(msg_112.len(), 112);
        assert_eq!(
            sha384(msg_112),
            [
                0x09, 0x33, 0x0c, 0x33, 0xf7, 0x11, 0x47, 0xe8, 0x3d, 0x19, 0x2f, 0xc7, 0x82,
                0xcd, 0x1b, 0x47, 0x53, 0x11, 0x1b, 0x17, 0x3b, 0x3b, 0x05, 0xd2, 0x2f, 0xa0,
                0x80, 0x86, 0xe3, 0xb0, 0xf7, 0x12, 0xfc, 0xc7, 0xc7, 0x1a, 0x55, 0x7e, 0x2d,
                0xb9, 0x66, 0xc3, 0xe9, 0xfa, 0x91, 0x74, 0x60, 0x39,
            ]
        );

        // Cross-check all padding & multi-block boundaries against `sha2::Sha384`
        for len in [0usize, 1, 55, 56, 111, 112, 113, 127, 128, 129, 239, 240, 255, 256, 300] {
            let input: Vec<u8> = (0..len).map(|i| (i as u8).wrapping_mul(31).wrapping_add(7)).collect();
            let want: [u8; 48] = sha2::Sha384::digest(&input).into();
            assert_eq!(sha384(&input), want, "sha384 mismatch at len={len}");
        }
    }

    #[test]
    fn ecdsa_p384_sha384_verify_prehash_roundtrip() {
        use p384::ecdsa::signature::Signer as _;
        let sk_bytes = [0x42u8; 48];
        let sk = p384::ecdsa::SigningKey::from_slice(&sk_bytes).expect("valid P-384 scalar");
        let pk_sec1 = sk.verifying_key().to_encoded_point(false);
        let msg = b"bao1x-acme-net P-384 SHA-384 PrehashVerifier KAT";
        let sig: p384::ecdsa::DerSignature = sk.sign(msg);

        ECDSA_P384_SHA384
            .verify_signature(pk_sec1.as_bytes(), msg, sig.as_bytes())
            .expect("valid P-384/SHA-384 signature MUST verify");

        // Flip 1 bit in message -> MUST reject
        let mut bad_msg = msg.to_vec();
        bad_msg[0] ^= 0x01;
        assert!(
            ECDSA_P384_SHA384
                .verify_signature(pk_sec1.as_bytes(), &bad_msg, sig.as_bytes())
                .is_err()
        );
    }

    #[test]
    fn p384_sha384_boot_kat_passes() {
        assert!(
            run_p384_sha384_boot_kat(),
            "on-chip P-384/SHA-384 ISRG Root X2 boot KAT MUST pass"
        );
    }
}
