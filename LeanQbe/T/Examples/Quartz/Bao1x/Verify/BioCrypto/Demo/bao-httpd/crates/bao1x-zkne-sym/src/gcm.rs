//! AES-128-GCM AEAD (NIST SP 800-38D) combining VexRiscv `Zkne` AES-128-CTR
//! with a pluggable [`GhashBackend`].
//!
//! Security properties:
//! - Constant-time tag verification ([`ct_eq_16`]).
//! - Decrypt verifies the authentication tag **before** decrypting ciphertext,
//!   ensuring unauthenticated plaintext is never released on tag mismatch.
//! - Supports both in-place AEAD (`bao_traits::SymCrypto`) and direct
//!   `src -> dst` streaming encryption (e.g., XIP RRAM → uncached IFRAM USB TX ring
//!   with zero extra `memcpy`).

use bao_traits::CryptoError;

use crate::aes128::Aes128Key;
use crate::ghash::{DefaultGhash, GhashBackend};

/// NIST SP 800-38D maximum plaintext/ciphertext length: `(2^32 - 2) * 16` bytes = `2^36 - 32`.
pub const MAX_GCM_PAYLOAD_BYTES: u64 = ((1u64 << 32) - 2) * 16;

/// NIST SP 800-38D maximum AAD length: `2^61 - 1` bytes (`2^64 - 1` bits).
pub const MAX_GCM_AAD_BYTES: u64 = (1u64 << 61) - 1;

/// Pre-keyed AES-128-GCM context holding expanded AES-128 round keys and
/// precomputed GHASH subkey state (`H = AES_K(0^128)`).
///
/// Ideal for TLS 1.3 traffic keys where the same key encrypts/decrypts many
/// records with distinct 96-bit nonces.
pub struct Aes128GcmKey<G: GhashBackend = DefaultGhash> {
    aes: Aes128Key,
    ghash_key: G::KeyState,
    ghash: G,
}

impl Aes128GcmKey<DefaultGhash> {
    /// Expand an AES-128-GCM key using the target's default constant-time GHASH backend
    /// ([`crate::CtBmulGhash`]).
    #[inline]
    pub fn new(key: &[u8; 16]) -> Self {
        Self::with_ghash(key, DefaultGhash::DEFAULT)
    }
}

impl<G: GhashBackend> Aes128GcmKey<G> {
    /// Expand an AES-128-GCM key with a custom [`GhashBackend`] (e.g., [`crate::BioGhashBackend`]).
    #[inline]
    pub fn with_ghash(key: &[u8; 16], ghash: G) -> Self {
        let aes = Aes128Key::new(key);
        let mut h = [0u8; 16];
        aes.encrypt_block(&mut h);
        let ghash_key = ghash.init_key(&h);
        crate::zeroize_bytes(&mut h);
        Self {
            aes,
            ghash_key,
            ghash,
        }
    }

    /// Encrypt `buf` in place and return the 16-byte GCM authentication tag.
    #[inline]
    pub fn encrypt_in_place(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        encrypt_in_place_prekeyed(&self.ghash, &self.aes, &self.ghash_key, nonce, aad, buf)
    }

    /// Authenticate and decrypt `buf` in place.
    ///
    /// Verifies `tag` in constant time **before** running AES-CTR decryption so
    /// unauthenticated plaintext is never written into `buf` on forgery.
    #[inline]
    pub fn decrypt_in_place(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        decrypt_in_place_prekeyed(&self.ghash, &self.aes, &self.ghash_key, nonce, aad, buf, tag)
    }
}

/// Pre-keyed AES-128-GCM in-place encryption (shared by [`Aes128GcmKey`] and [`crate::ZkneSymCrypto`]'s
/// 4-entry CT key cache, eliminating per-record key expansion and `Aes128Key::drop`).
pub(crate) fn encrypt_in_place_prekeyed<G: GhashBackend>(
    ghash: &G,
    aes: &Aes128Key,
    ghash_key: &G::KeyState,
    nonce: &[u8; 12],
    aad: &[u8],
    buf: &mut [u8],
) -> Result<[u8; 16], CryptoError> {
    check_gcm_lengths(aad.len(), buf.len())?;

    // Fast pipelined path (`OPT-4C`): overlap VexRiscv `Zkne` AES-CTR with async BIO Core 3 GHASH!
    if let Some(mut tag) = ghash.encrypt_gcm_pipelined(aes, ghash_key, nonce, aad, buf) {
        aes.xor_j0(nonce, &mut tag);
        return Ok(tag);
    }

    // 1. Encrypt payload with GCTR starting at J0 + 1 (counter = 2).
    aes.ctr_xor_in_place(nonce, 2, buf);

    // 2. Compute Tag = GCTR_K(J0, GHASH_H(A || pad || C || pad || len(A) || len(C))).
    Ok(compute_tag_prekeyed(ghash, aes, ghash_key, nonce, aad, buf))
}

/// Pre-keyed fused 1-pass TLS 1.3 record AES-128-GCM encryption (`OPT-5I`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn encrypt_tls_record_prekeyed<G: GhashBackend>(
    ghash: &G,
    aes: &Aes128Key,
    ghash_key: &G::KeyState,
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
    inner_type: u8,
    dst_ct: &mut [u8],
) -> Result<[u8; 16], CryptoError> {
    if plaintext.len().checked_add(1) != Some(dst_ct.len()) {
        return Err(CryptoError::InvalidInput);
    }
    check_gcm_lengths(aad.len(), dst_ct.len())?;

    // Fast fused 1-pass pipelined path (`OPT-5I`): XIP RRAM -> dst_ct + IFRAM0 in 1 pass!
    if let Some(mut tag) = ghash.encrypt_gcm_pipelined_tls_record(
        aes,
        ghash_key,
        nonce,
        aad,
        plaintext,
        inner_type,
        dst_ct,
    ) {
        aes.xor_j0(nonce, &mut tag);
        return Ok(tag);
    }

    // Non-pipelined zero-copy streaming path (ZERO plaintext memcpy!).
    let full_pt = plaintext.len() & !15;
    if full_pt > 0
        && !aes.ctr_xor_stream(nonce, 2, &plaintext[..full_pt], &mut dst_ct[..full_pt])
    {
        return Err(CryptoError::InvalidInput);
    }
    let tail_ctr = 2u32.wrapping_add((full_pt >> 4) as u32);
    if aes
        .ctr_xor_tls_tail_bio_words(
            nonce,
            tail_ctr,
            &plaintext[full_pt..],
            inner_type,
            &mut dst_ct[full_pt..],
        )
        .is_none()
    {
        return Err(CryptoError::InvalidInput);
    }
    Ok(compute_tag_prekeyed(
        ghash, aes, ghash_key, nonce, aad, dst_ct,
    ))
}

/// Pre-keyed AES-128-GCM in-place decryption (verifies tag in constant time before decrypting).
pub(crate) fn decrypt_in_place_prekeyed<G: GhashBackend>(
    ghash: &G,
    aes: &Aes128Key,
    ghash_key: &G::KeyState,
    nonce: &[u8; 12],
    aad: &[u8],
    buf: &mut [u8],
    tag: &[u8; 16],
) -> Result<(), CryptoError> {
    check_gcm_lengths(aad.len(), buf.len())?;
    verify_tag_prekeyed(ghash, aes, ghash_key, nonce, aad, buf, tag)?;
    aes.ctr_xor_in_place(nonce, 2, buf);
    Ok(())
}

#[inline]
fn compute_tag_prekeyed<G: GhashBackend>(
    ghash: &G,
    aes: &Aes128Key,
    ghash_key: &G::KeyState,
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
) -> [u8; 16] {
    // NIST SP 800-38D: Tag = GCTR_K(J0, S) where J0 = nonce || be32(1).
    let mut tag = ghash.ghash_aad_and_ct(ghash_key, aad, ct);
    aes.xor_j0(nonce, &mut tag);
    tag
}

#[inline]
fn verify_tag_prekeyed<G: GhashBackend>(
    ghash: &G,
    aes: &Aes128Key,
    ghash_key: &G::KeyState,
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
) -> Result<(), CryptoError> {
    let mut expected_tag = compute_tag_prekeyed(ghash, aes, ghash_key, nonce, aad, ct);
    let tag_ok = ct_eq_16(&expected_tag, tag);
    crate::zeroize_bytes(&mut expected_tag);
    if !tag_ok {
        return Err(CryptoError::AuthFailed);
    }
    Ok(())
}

#[inline(always)]
fn check_gcm_lengths(aad_len: usize, payload_len: usize) -> Result<(), CryptoError> {
    if (payload_len as u64) > MAX_GCM_PAYLOAD_BYTES || (aad_len as u64) > MAX_GCM_AAD_BYTES {
        return Err(CryptoError::InvalidInput);
    }
    Ok(())
}

/// Strict constant-time 16-byte equality comparison via [`crate::eq16_ct`].
#[inline]
pub fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
    crate::eq16_ct(a, b) == 1
}
