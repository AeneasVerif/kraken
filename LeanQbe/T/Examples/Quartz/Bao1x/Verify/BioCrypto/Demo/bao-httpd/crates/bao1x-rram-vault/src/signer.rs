//! Day-1 Constant-Time Software ECDSA P-256 Signer (`SwP256Signer`) & Pluggable Engine Boundary.
//!
//! # Why Constant-Time Software (and BIO P-256) Instead of SCE PKE (`BLEP-006`)
//! Baochip-1x's SCE PKE EC block suffers from non-constant-time modular add/sub/inv (`BLEP-006`)
//! and a Montgomery multiplier bug (`BLEP-005`), plus SCERAM full wipes on prepare. Official
//! Baochip guidance states: *"Do not use the PKE block. Use constant-time Rust crypto libraries."*
//!
//! Therefore:
//! - **Day 1**: [`SwP256Signer`] uses `#![no_std]` `p256` (constant-time projective arithmetic,
//!   RFC 6979 deterministic SHA-256 nonces, strict low-S normalization `s <= n/2`, zero heap).
//! - **Pluggable Drop-In**: [`P256SignEngine`] decouples callers (`tls-slim`,
//!   `acme-min`, `KeyVaultMMode`) from the signing execution backend so our parallel 3-core/4-core
//!   open-RTL **BIO P-256** engine (or an Sv32 M-mode `ecall` client) drops straight in via
//!   [`PluggableP256Signer<E>`] with zero caller changes!

use bao_traits::sha256::{HmacSha256Key, sha256_slices};
use bao_traits::{AsyncP256Sign, CryptoError, CryptoPoll, JobId};
use p256::ecdsa::signature::hazmat::PrehashVerifier;
use p256::ecdsa::{Signature, SigningKey, VerifyingKey};
use p256::elliptic_curve::ff::{Field, PrimeField};
use p256::elliptic_curve::ops::{MulByGenerator, Reduce};
use p256::elliptic_curve::point::AffineCoordinates;
use p256::elliptic_curve::scalar::IsHigh;
use p256::{AffinePoint, FieldBytes, ProjectivePoint, Scalar, U256};
use subtle::{Choice, ConditionallySelectable, CtOption};
use zeroize::{Zeroize, Zeroizing};

/// P-256 curve order half `floor(n / 2)` in big-endian bytes for strict low-S verification.
///
/// `n = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551`
pub const P256_HALF_ORDER_BE: [u8; 32] = [
    0x7F, 0xFF, 0xFF, 0xFF, 0x80, 0x00, 0x00, 0x00,
    0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xDE, 0x73, 0x7D, 0x56, 0xD3, 0x8B, 0xCF, 0x42,
    0x79, 0xDC, 0xE5, 0x61, 0x7E, 0x31, 0x92, 0xA8,
];

/// Return `true` iff the `s` half (`sig[32..64]`) is non-zero and strictly low-S (`s <= n/2`).
pub fn is_low_s(sig_rs: &[u8; 64]) -> bool {
    let s = &sig_rs[32..64];
    if s.iter().all(|&b| b == 0) {
        return false;
    }
    for i in 0..32 {
        if s[i] < P256_HALF_ORDER_BE[i] {
            return true;
        }
        if s[i] > P256_HALF_ORDER_BE[i] {
            return false;
        }
    }
    true
}

/// Compute the RFC 8446 §4.4.3 TLS 1.3 server `CertificateVerify` SHA-256 digest:
/// `SHA-256([0x20; 64] || b"TLS 1.3, server CertificateVerify\0" || transcript_sha256)`.
pub fn tls13_server_cert_verify_digest(transcript_sha256: &[u8; 32]) -> [u8; 32] {
    sha256_slices(&[
        &[0x20u8; 64],
        b"TLS 1.3, server CertificateVerify\0",
        transcript_sha256,
    ])
}

/// Pluggable backend trait for ECDSA P-256 signing engines.
///
/// Implement this trait for:
/// - [`SwP256Signer`] (Day-1 constant-time `p256` software engine)
/// - Open-RTL 3-core/4-core **BIO P-256** asynchronous hardware offload
///
/// Any `P256SignEngine` automatically adapts to [`bao_traits::AsyncP256Sign`] via
/// [`PluggableP256Signer`].
pub trait P256SignEngine {
    /// Human-readable backend identifier (e.g. `"sw-p256-ct-rfc6979"`, `"bio-p256-4core"`, `"sv32-kv"`).
    fn backend_name(&self) -> &'static str;

    /// Uncompressed SEC1 public key (`0x04 || X(32) || Y(32)`).
    fn public_key_sec1(&self) -> [u8; 65];

    /// Submit a 32-byte prehash digest for signing (non-blocking for async hardware engines).
    fn submit_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError>;

    /// Poll a previously submitted signing job; returns fixed 64-byte big-endian low-S `r || s`.
    fn poll_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]>;

    /// Cancel an abandoned signing job and free its slot.
    fn cancel_sign(&mut self, id: JobId);

    /// Number of currently active jobs in the engine queue.
    fn queue_depth(&self) -> usize;

    /// Maximum concurrent signing jobs supported by this engine.
    fn queue_capacity(&self) -> usize;
}

/// Thin adapter exposing any [`P256SignEngine`] (such as a drop-in BIO P-256 engine) as a
/// [`bao_traits::AsyncP256Sign`] without touching callers.
pub struct PluggableP256Signer<E: P256SignEngine> {
    engine: E,
}

impl<E: P256SignEngine> PluggableP256Signer<E> {
    pub const fn new(engine: E) -> Self {
        Self { engine }
    }

    pub fn engine(&self) -> &E {
        &self.engine
    }

    pub fn engine_mut(&mut self) -> &mut E {
        &mut self.engine
    }

    pub fn into_inner(self) -> E {
        self.engine
    }

    /// Sign a TLS 1.3 server `CertificateVerify` handshake transcript (RFC 8446 §4.4.3).
    pub fn submit_tls13_cert_verify(
        &mut self,
        transcript_sha256: &[u8; 32],
    ) -> Result<JobId, CryptoError> {
        let digest = tls13_server_cert_verify_digest(transcript_sha256);
        self.engine.submit_sign(&digest)
    }
}

impl<E: P256SignEngine> AsyncP256Sign for PluggableP256Signer<E> {
    fn public_key_sec1(&self) -> [u8; 65] {
        self.engine.public_key_sec1()
    }

    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.engine.submit_sign(digest)
    }

    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        self.engine.poll_sign(id)
    }

    fn cancel_p256_sign(&mut self, id: JobId) {
        self.engine.cancel_sign(id);
    }
}

/// Overwrite a `Copy` secret stack slot with a non-secret `zero` sentinel via `write_volatile`
/// followed by a `SeqCst` compiler fence so the optimizer cannot elide the scrub.
#[inline(always)]
fn volatile_zero<T: Copy>(slot: &mut T, zero: T) {
    // SAFETY: `slot` is a valid, aligned `&mut T` to a `Copy` local value.
    unsafe {
        core::ptr::write_volatile(slot, zero);
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Derive the 65-byte uncompressed SEC1 public key (`0x04 || X(32) || Y(32)`) from a P-256 `SigningKey`.
pub(crate) fn derive_pub_sec1(signing_key: &SigningKey) -> Result<[u8; 65], CryptoError> {
    let verifying_key = VerifyingKey::from(signing_key);
    let encoded = verifying_key.to_encoded_point(false);
    let bytes = encoded.as_bytes();
    if bytes.len() != 65 || bytes[0] != 0x04 {
        return Err(CryptoError::HardwareFault);
    }
    let mut pub_sec1 = [0u8; 65];
    pub_sec1.copy_from_slice(bytes);
    Ok(pub_sec1)
}

#[derive(Clone, Copy)]
struct PendingJob {
    in_use: bool,
    id: u32,
    sig: [u8; 64],
}

impl PendingJob {
    const EMPTY: Self = Self {
        in_use: false,
        id: 0,
        sig: [0u8; 64],
    };

    #[inline]
    fn clear(&mut self) {
        self.sig.zeroize();
        self.in_use = false;
        self.id = 0;
    }
}

/// Compact ratcheting SHA-256 hedging DRBG for RFC 6979 §3.6 (`Helium #64 MED-2`).
///
/// Mirrors `bao1x-p256-bio`'s `HedgeDrbg`: mixes fresh ratcheted 32-byte entropy into RFC 6979
/// §3.6 nonce derivation so fault-injection attacks cannot correlate deterministic signatures,
/// while zeroizing all state on `Drop`.
struct SwHedgeDrbg {
    key: [u8; 32],
    counter: u64,
}

impl Drop for SwHedgeDrbg {
    fn drop(&mut self) {
        self.key.zeroize();
        self.counter.zeroize();
    }
}

impl SwHedgeDrbg {
    fn new(seed: &[u8; 32]) -> Self {
        let key = sha256_slices(&[b"BAO-SWP256-HEDGE-INIT-v1", seed]);
        Self { key, counter: 1 }
    }

    fn reseed(&mut self, entropy: &[u8; 32]) {
        let ctr = self.counter.to_le_bytes();
        let next = Zeroizing::new(sha256_slices(&[
            b"BAO-SWP256-HEDGE-RESEED-v1",
            &self.key,
            entropy,
            &ctr,
        ]));
        self.key.copy_from_slice(&*next);
        self.counter = self.counter.wrapping_add(1);
    }

    fn next_entropy(&mut self, digest: &[u8; 32]) -> [u8; 32] {
        let ctr = self.counter.to_le_bytes();
        self.counter = self.counter.wrapping_add(1);
        let out = sha256_slices(&[b"BAO-SWP256-HEDGE-OUT-v1", &self.key, digest, &ctr]);
        let next_key = Zeroizing::new(sha256_slices(&[
            b"BAO-SWP256-HEDGE-KEY-v1",
            &self.key,
            &ctr,
        ]));
        self.key.copy_from_slice(&*next_key);
        out
    }
}

/// Day-1 constant-time `#![no_std]` software ECDSA P-256 signer (RFC 6979 §3.2 / §3.6 + strict low-S).
///
/// Allocates **0 bytes on the heap** and stores up to `MAX_JOBS` (default 8) pending signature
/// results inline. Implements both [`P256SignEngine`] and [`bao_traits::AsyncP256Sign`].
pub struct SwP256Signer<const MAX_JOBS: usize = 8> {
    signing_key: SigningKey,
    pub_sec1: [u8; 65],
    hedge: Option<SwHedgeDrbg>,
    next_id: u32,
    jobs: [PendingJob; MAX_JOBS],
}

impl<const MAX_JOBS: usize> Drop for SwP256Signer<MAX_JOBS> {
    fn drop(&mut self) {
        self.hedge = None;
        for job in &mut self.jobs {
            job.clear();
        }
        // `p256::ecdsa::SigningKey` implements `ZeroizeOnDrop` internally.
    }
}

impl<const MAX_JOBS: usize> SwP256Signer<MAX_JOBS> {
    /// Construct from a raw 32-byte big-endian P-256 secret scalar `d` (`1 <= d < n`) with
    /// **RFC 6979 §3.6 BoringSSL-style nonce hedging** armed (`Helium #64 MED-2`).
    pub fn from_secret_bytes_hedged(
        secret_be: &[u8; 32],
        hedge_seed: &[u8; 32],
    ) -> Result<Self, CryptoError> {
        let mut signer = Self::from_secret_bytes(secret_be)?;
        signer.hedge = Some(SwHedgeDrbg::new(hedge_seed));
        Ok(signer)
    }

    /// Construct from a raw 32-byte big-endian P-256 secret scalar `d` (`1 <= d < n`).
    ///
    /// Starts in deterministic RFC 6979 §3.2 mode (useful for KAT self-tests). For production
    /// signing, prefer [`Self::from_secret_bytes_hedged`] or arm hedging via [`Self::reseed_hedge`].
    pub fn from_secret_bytes(secret_be: &[u8; 32]) -> Result<Self, CryptoError> {
        let signing_key =
            SigningKey::from_bytes(secret_be.into()).map_err(|_| CryptoError::InvalidInput)?;
        let pub_sec1 = derive_pub_sec1(&signing_key)?;
        Ok(Self {
            signing_key,
            pub_sec1,
            hedge: None,
            next_id: 1,
            jobs: [PendingJob::EMPTY; MAX_JOBS],
        })
    }

    /// Arm (if unhedged) or mix fresh 32-byte CSPRNG entropy into the RFC 6979 §3.6 hedging DRBG
    /// (`Helium #64 MED-2`).
    pub fn reseed_hedge(&mut self, entropy: &[u8; 32]) {
        match self.hedge {
            Some(ref mut h) => h.reseed(entropy),
            None => self.hedge = Some(SwHedgeDrbg::new(entropy)),
        }
    }

    /// Returns `true` if RFC 6979 §3.6 nonce hedging is armed for trait `submit_sign` calls.
    #[inline]
    pub const fn is_hedged(&self) -> bool {
        self.hedge.is_some()
    }

    /// Uncompressed SEC1 public key (`0x04 || X(32) || Y(32)`).
    pub const fn public_key_sec1(&self) -> [u8; 65] {
        self.pub_sec1
    }

    /// 64-byte big-endian public key (`X || Y`) matching `dabao-sdk/bao_keyvault.h`.
    pub fn public_key_xy(&self) -> [u8; 64] {
        let mut xy = [0u8; 64];
        xy.copy_from_slice(&self.pub_sec1[1..65]);
        xy
    }

    /// Synchronously sign a 32-byte prehash digest using constant-time RFC 6979 §3.2 deterministic
    /// P-256 ECDSA with strict low-S normalization (`s <= n/2`).
    pub fn sign_prehash_sync(&self, digest: &[u8; 32]) -> Result<[u8; 64], CryptoError> {
        self.sign_prehash_hedged_sync(digest, None)
    }

    /// Synchronously sign a 32-byte prehash digest using constant-time RFC 6979 §3.2 / §3.6
    /// (optional 32-byte hedging entropy) P-256 ECDSA with strict low-S normalization (`s <= n/2`)
    /// and comprehensive volatile zeroization of all stack temporaries (`MED-04`, `Helium #64 MED-2`).
    pub fn sign_prehash_hedged_sync(
        &self,
        digest: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
    ) -> Result<[u8; 64], CryptoError> {
        let d: &Scalar = self.signing_key.as_nonzero_scalar().as_ref();
        let mut sk_fb = self.signing_key.to_bytes();
        let x_be = Zeroizing::new(<[u8; 32]>::from(sk_fb));
        sk_fb.zeroize();

        // z = bits2int(digest) mod n; bx = bits2octets(digest) = int2octets(z)
        let z = Zeroizing::new(<Scalar as Reduce<U256>>::reduce_bytes(digest.into()));
        let mut z_fb = z.to_bytes();
        let bx = Zeroizing::new(<[u8; 32]>::from(z_fb));
        z_fb.zeroize();

        // RFC 6979 §3.2 / §3.6 steps b..g using zeroizing `HmacSha256Key`
        let mut v = Zeroizing::new([0x01u8; 32]);
        let mut k_hmac = HmacSha256Key::from_zero32();
        let mut k_bytes = Zeroizing::new(match extra_entropy {
            Some(ex) => k_hmac.mac_slices(&[&v[..], &[0x00], &x_be[..], &bx[..], &ex[..]]),
            None => k_hmac.mac_slices(&[&v[..], &[0x00], &x_be[..], &bx[..]]),
        });
        k_hmac.init_into(&k_bytes[..]);
        *v = k_hmac.mac(&v[..]);

        *k_bytes = match extra_entropy {
            Some(ex) => k_hmac.mac_slices(&[&v[..], &[0x01], &x_be[..], &bx[..], &ex[..]]),
            None => k_hmac.mac_slices(&[&v[..], &[0x01], &x_be[..], &bx[..]]),
        };
        k_hmac.init_into(&k_bytes[..]);
        *v = k_hmac.mac(&v[..]);

        // RFC 6979 §3.2 step h (bounded loop; >1 iteration has probability < 2^-32)
        for _ in 0..1024 {
            *v = k_hmac.mac(&v[..]);
            let v_fb = Zeroizing::new(FieldBytes::from(*v));

            // Volatile-scrub `CtOption<Scalar>` stack slot immediately after extracting `k` (`Helium #64 MED-2`).
            let mut k_ct = Scalar::from_repr(*v_fb);
            let k_is_some = bool::from(k_ct.is_some());
            let k = Zeroizing::new(k_ct.unwrap_or(Scalar::ZERO));
            volatile_zero(&mut k_ct, CtOption::new(Scalar::ZERO, Choice::from(0u8)));

            if k_is_some && !bool::from(k.is_zero()) {
                let mut r_proj = ProjectivePoint::mul_by_generator(&*k);
                let mut r_aff = r_proj.to_affine();
                let mut r_x = r_aff.x();
                let r = Zeroizing::new(<Scalar as Reduce<U256>>::reduce_bytes(&r_x));
                r_x.zeroize();
                volatile_zero(&mut r_proj, ProjectivePoint::IDENTITY);
                volatile_zero(&mut r_aff, AffinePoint::IDENTITY);

                if !bool::from(r.is_zero()) {
                    let mut k_inv_ct = k.invert();
                    let k_inv_is_some = bool::from(k_inv_ct.is_some());
                    let k_inv = Zeroizing::new(k_inv_ct.unwrap_or(Scalar::ZERO));
                    volatile_zero(&mut k_inv_ct, CtOption::new(Scalar::ZERO, Choice::from(0u8)));

                    if k_inv_is_some {
                        let rd = Zeroizing::new(*r * *d);
                        let z_plus_rd = Zeroizing::new(*z + *rd);
                        let s_raw = Zeroizing::new(*k_inv * *z_plus_rd);
                        if !bool::from(s_raw.is_zero()) {
                            let neg_s = Zeroizing::new(-*s_raw);
                            let s = Zeroizing::new(Scalar::conditional_select(
                                &s_raw,
                                &neg_s,
                                s_raw.is_high(),
                            ));
                            let mut r_bytes = r.to_bytes();
                            let mut s_bytes = s.to_bytes();
                            let mut out = [0u8; 64];
                            out[..32].copy_from_slice(&r_bytes);
                            out[32..64].copy_from_slice(&s_bytes);
                            r_bytes.zeroize();
                            s_bytes.zeroize();
                            // RA22-S2-01: Post-signature fault check before emitting `(r, s)`.
                            if !is_low_s(&out) || !self.verify_prehash(digest, &out) {
                                out.zeroize();
                                return Err(CryptoError::HardwareFault);
                            }
                            return Ok(out);
                        }
                    }
                }
            }
            // Retry per RFC 6979 §3.2 step h.3: K = HMAC_K(V || 0x00), V = HMAC_K(V)
            *k_bytes = k_hmac.mac_slices(&[&v[..], &[0x00]]);
            k_hmac.init_into(&k_bytes[..]);
            *v = k_hmac.mac(&v[..]);
        }

        Err(CryptoError::HardwareFault)
    }

    /// Sign `digest` using internal ratcheting RFC 6979 §3.6 hedging DRBG if armed, else §3.2.
    fn sign_prehash_with_internal_hedge(
        &mut self,
        digest: &[u8; 32],
    ) -> Result<[u8; 64], CryptoError> {
        if let Some(ref mut h) = self.hedge {
            let extra = Zeroizing::new(h.next_entropy(digest));
            self.sign_prehash_hedged_sync(digest, Some(&*extra))
        } else {
            self.sign_prehash_sync(digest)
        }
    }

    /// Synchronously sign a TLS 1.3 server `CertificateVerify` transcript hash (RFC 8446 §4.4.3)
    /// using deterministic RFC 6979 §3.2 + post-signature fault verification (`RA22-S2-01`).
    ///
    /// For production hedged signing using the armed `SwHedgeDrbg`, prefer
    /// [`Self::sign_tls13_cert_verify_hedged`].
    pub fn sign_tls13_cert_verify(
        &self,
        transcript_sha256: &[u8; 32],
    ) -> Result<[u8; 64], CryptoError> {
        let digest = tls13_server_cert_verify_digest(transcript_sha256);
        self.sign_prehash_sync(&digest)
    }

    /// Synchronously sign a TLS 1.3 server `CertificateVerify` transcript hash (RFC 8446 §4.4.3)
    /// using this signer's ratcheting RFC 6979 §3.6 hedging DRBG (if armed) + post-signature
    /// `verify_prehash` fault check (`RA22-S2-01`).
    pub fn sign_tls13_cert_verify_hedged(
        &mut self,
        transcript_sha256: &[u8; 32],
    ) -> Result<[u8; 64], CryptoError> {
        let digest = tls13_server_cert_verify_digest(transcript_sha256);
        self.sign_prehash_with_internal_hedge(&digest)
    }

    /// Verify a 64-byte big-endian `r || s` ECDSA P-256 signature over a 32-byte prehash digest.
    pub fn verify_prehash(&self, digest: &[u8; 32], sig_rs: &[u8; 64]) -> bool {
        let Ok(sig) = Signature::from_slice(sig_rs) else {
            return false;
        };
        let vk = VerifyingKey::from(&self.signing_key);
        vk.verify_prehash(digest, &sig).is_ok()
    }

    /// Verify a 64-byte big-endian `r || s` signature against an arbitrary uncompressed SEC1
    /// public key (`0x04 || X || Y`).
    pub fn verify_with_sec1(
        pub_sec1: &[u8; 65],
        digest: &[u8; 32],
        sig_rs: &[u8; 64],
    ) -> bool {
        let Ok(vk) = VerifyingKey::from_sec1_bytes(pub_sec1) else {
            return false;
        };
        let Ok(sig) = Signature::from_slice(sig_rs) else {
            return false;
        };
        vk.verify_prehash(digest, &sig).is_ok()
    }

    fn alloc_job_id(&mut self) -> u32 {
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1);
        if self.next_id == 0 {
            self.next_id = 1;
        }
        id
    }
}

impl<const MAX_JOBS: usize> P256SignEngine for SwP256Signer<MAX_JOBS> {
    fn backend_name(&self) -> &'static str {
        "sw-p256-ct-rfc6979"
    }

    fn public_key_sec1(&self) -> [u8; 65] {
        self.pub_sec1
    }

    fn submit_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        let slot_idx = self
            .jobs
            .iter()
            .position(|j| !j.in_use)
            .ok_or(CryptoError::QueueFull)?;
        let sig = self.sign_prehash_with_internal_hedge(digest)?;
        let id = self.alloc_job_id();
        self.jobs[slot_idx] = PendingJob {
            in_use: true,
            id,
            sig,
        };
        Ok(JobId(id))
    }

    fn poll_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        for job in &mut self.jobs {
            if job.in_use && job.id == id.0 {
                let sig = job.sig;
                job.clear();
                return CryptoPoll::Ready(Ok(sig));
            }
        }
        CryptoPoll::Ready(Err(CryptoError::UnknownJob))
    }

    fn cancel_sign(&mut self, id: JobId) {
        for job in &mut self.jobs {
            if job.in_use && job.id == id.0 {
                job.clear();
                return;
            }
        }
    }

    fn queue_depth(&self) -> usize {
        self.jobs.iter().filter(|j| j.in_use).count()
    }

    fn queue_capacity(&self) -> usize {
        MAX_JOBS
    }
}

impl<const MAX_JOBS: usize> AsyncP256Sign for SwP256Signer<MAX_JOBS> {
    fn public_key_sec1(&self) -> [u8; 65] {
        P256SignEngine::public_key_sec1(self)
    }

    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.submit_sign(digest)
    }

    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        self.poll_sign(id)
    }

    fn cancel_p256_sign(&mut self, id: JobId) {
        self.cancel_sign(id);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sw_p256_hedged_signing_produces_valid_low_s_distinct_from_deterministic_med2() {
        let secret = [
            0xc9, 0xaf, 0xa9, 0xd8, 0x45, 0xba, 0x75, 0x16, 0x6b, 0x5c, 0x21, 0x57, 0x67, 0xb1,
            0xd6, 0x93, 0x4e, 0x50, 0xc3, 0xdb, 0x36, 0xe8, 0x9b, 0x12, 0x7b, 0x8a, 0x62, 0x2b,
            0x12, 0x0f, 0x67, 0x21,
        ];
        let digest = bao_traits::sha256::sha256(b"sample");

        let mut det = SwP256Signer::<4>::from_secret_bytes(&secret).unwrap();
        assert!(!det.is_hedged());
        let sig_det = det.sign_prehash_sync(&digest).unwrap();
        assert!(is_low_s(&sig_det));
        assert!(det.verify_prehash(&digest, &sig_det));

        let mut hedged =
            SwP256Signer::<4>::from_secret_bytes_hedged(&secret, &[0x5Au8; 32]).unwrap();
        assert!(hedged.is_hedged());
        let j1 = hedged.submit_sign(&digest).unwrap();
        let CryptoPoll::Ready(Ok(sig_h1)) = hedged.poll_sign(j1) else {
            panic!("expected ready sig_h1");
        };
        let j2 = hedged.submit_sign(&digest).unwrap();
        let CryptoPoll::Ready(Ok(sig_h2)) = hedged.poll_sign(j2) else {
            panic!("expected ready sig_h2");
        };
        assert!(is_low_s(&sig_h1));
        assert!(is_low_s(&sig_h2));
        assert!(hedged.verify_prehash(&digest, &sig_h1));
        assert!(hedged.verify_prehash(&digest, &sig_h2));
        assert_ne!(sig_h1, sig_det);
        assert_ne!(sig_h2, sig_det);
        assert_ne!(sig_h1, sig_h2, "ratcheting hedge must produce distinct nonces");

        // Arming hedging via `reseed_hedge` on an initially deterministic signer works cleanly.
        det.reseed_hedge(&[0xA5u8; 32]);
        assert!(det.is_hedged());
        let j3 = det.submit_sign(&digest).unwrap();
        let CryptoPoll::Ready(Ok(sig_h3)) = det.poll_sign(j3) else {
            panic!("expected ready sig_h3");
        };
        assert!(is_low_s(&sig_h3));
        assert!(det.verify_prehash(&digest, &sig_h3));
        assert_ne!(sig_h3, sig_det);

        // RA22-S2-01: `sign_tls13_cert_verify_hedged` uses `self.hedge` and verifies cleanly.
        let tls_det = hedged.sign_tls13_cert_verify(&digest).unwrap();
        let tls_h1 = hedged.sign_tls13_cert_verify_hedged(&digest).unwrap();
        let tls_h2 = hedged.sign_tls13_cert_verify_hedged(&digest).unwrap();
        let expected_tls_digest = tls13_server_cert_verify_digest(&digest);
        assert!(hedged.verify_prehash(&expected_tls_digest, &tls_det));
        assert!(hedged.verify_prehash(&expected_tls_digest, &tls_h1));
        assert!(hedged.verify_prehash(&expected_tls_digest, &tls_h2));
        assert_ne!(tls_h1, tls_det);
        assert_ne!(tls_h2, tls_det);
        assert_ne!(tls_h1, tls_h2);
    }
}
