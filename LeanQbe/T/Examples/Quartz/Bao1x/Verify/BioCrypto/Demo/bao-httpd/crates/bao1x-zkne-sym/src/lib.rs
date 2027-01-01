#![no_std]
//! `#![no_std]` Baochip-1x VexRiscv `Zkne` AES-128-CTR/GCM, pluggable GHASH
//! (constant-time BearSSL `bmul32` + BIO Shoup hook), and fast RV32IMAC SHA-256.
//!
//! Designed for `bao-httpd` on Baochip-1x:
//! - Completely avoids Baochip-1x SCE AES (erratum `BLEP-007`) by emitting native
//!   VexRiscv `aes32esmi`/`aes32esi` instructions under `#[cfg(target_arch = "riscv32")]`.
//! - Zero heap allocation, zero panics on untrusted network inputs.
//! - Implements [`bao_traits::SymCrypto`] via [`ZkneSymCrypto`].

pub mod aes128;
pub mod bio_core3_ghash;
pub mod gcm;
pub mod ghash;
pub mod sce_sha256;
pub mod sha256;

pub use aes128::Aes128Key;
pub use bio_core3_ghash::{
    BIO_CORE3_MASK, BioCore3Error, BioCore3GhashTransport, BioCore3Hal, BioCore3InitReport,
    BioCore3Stats, DEFAULT_CORE3_MAX_POLLS, GHASH_SHOUP_DMA_C3_BIN, GHASH_SHOUP_DMA_C3_SHA256,
    MAX_BIO_CORE3_BLOCKS, MIN_BIO_CORE3_BLOCKS, SiliconBioCore3Hal,
    scrub_ifram0_core3_mailbox_and_buf,
};
pub use gcm::{Aes128GcmKey, MAX_GCM_AAD_BYTES, MAX_GCM_PAYLOAD_BYTES, ct_eq_16};
pub use ghash::{
    BioGhashBackend, BioGhashJob, BioGhashKey, BioGhashTransport, CtBmulGhash, CtBmulKey,
    DefaultGhash, GhashBackend, bio_words_to_block, block_to_bio_words, ghash_length_block,
};
pub use sha256::{Sha256, hmac_sha256, sha256};

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};

use bao_traits::{CryptoError, SymCrypto};
use zeroize::Zeroize;

/// Best-effort volatile zeroization of a byte slice via `zeroize::Zeroize`.
#[inline]
pub fn zeroize_bytes(buf: &mut [u8]) {
    buf.zeroize();
}

/// Entropy / CSPRNG source plugged into [`ZkneSymCrypto`].
pub trait RngSource {
    /// Fill `out` with cryptographically strong pseudorandom bytes.
    fn fill_bytes(&mut self, out: &mut [u8]) -> Result<(), CryptoError>;
}

/// Compact backtracking-resistant AES-128-CTR CSPRNG seeded via SHA-256.
///
/// Recommended for conditioning raw Baochip-1x SCE TRNG samples (per erratum P0-7:
/// never use raw RO TRNG output directly as nonces or ephemeral keys).
///
/// Once seeded at boot via [`Aes128CtrDrbg::from_seed_512`] (or [`Aes128CtrDrbg::from_entropy`]),
/// [`Aes128CtrDrbg::fill_random`] is **infallible** (matching BoringSSL's `RAND_bytes`),
/// internally chunking outputs into `<= 65_536`-byte NIST SP 800-90A generate+ratchet steps
/// so the 32-bit AES-CTR counter can never wrap and every step provides forward secrecy.
pub struct Aes128CtrDrbg {
    key: Aes128Key,
    nonce: [u8; 12],
    counter: u32,
    reseed_counter: u64,
}

impl Aes128CtrDrbg {
    /// Hard minimum seed/reseed entropy floor (256 bits, matching BoringSSL `CTR_DRBG_MIN_ENTROPY_LEN`).
    pub const MIN_ENTROPY_BYTES: usize = 32;

    /// Recommended minimum seed entropy when conditioning raw SCE RO TRNG samples (512 bits).
    pub const MIN_RECOMMENDED_ENTROPY_BYTES: usize = 64;

    /// Maximum bytes generated per generate+ratchet step (NIST SP 800-90Ar1 / BoringSSL `CTR_DRBG_MAX_GENERATE_LENGTH`).
    pub const MAX_GENERATE_BYTES: usize = 65_536;

    /// Maximum generate steps before periodic TRNG reseeding is mandatory (NIST SP 800-90Ar1 / BoringSSL `2^48`).
    /// Enforced strictly in [`Self::try_fill_random`], [`Self::fill_random`], and [`RngSource::fill_bytes`]
    /// (`Helium #64 MED-3`).
    pub const MAX_RESEED_COUNT: u64 = 1u64 << 48;

    /// Alias for [`Self::MAX_RESEED_COUNT`] (NIST SP 800-90Ar1 CTR_DRBG `reseed_interval`).
    pub const RESEED_INTERVAL: u64 = Self::MAX_RESEED_COUNT;

    const INIT_DOMAIN_TAG: &'static [u8] = b"BAO-DRBG-INIT-v1";
    const RESEED_DOMAIN_TAG: &'static [u8] = b"BAO-DRBG-RESEED-v1";

    /// Infallibly create a CSPRNG seeded from a 512-bit (64-byte) hardware TRNG boot seed.
    ///
    /// Preferred constructor for Baochip-1x production boot: once the SCE TRNG produces
    /// 64 conditioned bytes at startup, all subsequent [`Self::fill_random`] calls are infallible.
    pub fn from_seed_512(seed: &[u8; 64]) -> Self {
        Self::init_from_slice(seed)
    }

    /// Create a new CSPRNG seeded from `seed_entropy` (requires `>= 32` bytes; recommend 64 bytes
    /// from SCE TRNG).
    ///
    /// Rejects seeds shorter than [`Self::MIN_ENTROPY_BYTES`] (32 B) with [`CryptoError::InvalidInput`].
    pub fn from_entropy(seed_entropy: &[u8]) -> Result<Self, CryptoError> {
        if seed_entropy.len() < Self::MIN_ENTROPY_BYTES {
            return Err(CryptoError::InvalidInput);
        }
        Ok(Self::init_from_slice(seed_entropy))
    }

    fn apply_material(&mut self, material: &mut [u8; 32]) {
        let key_slice: &[u8; 16] = material[0..16].try_into().unwrap();
        self.key.rekey(key_slice);
        self.nonce.copy_from_slice(&material[16..28]);
        self.counter = u32::from_be_bytes([material[28], material[29], material[30], material[31]]);
        material.zeroize();
    }

    fn init_from_slice(seed_entropy: &[u8]) -> Self {
        let mut h = Sha256::new();
        h.update(Self::INIT_DOMAIN_TAG);
        h.update(seed_entropy);
        let mut digest = h.finalize();
        let mut drbg = Self {
            key: Aes128Key::zeroed(),
            nonce: [0u8; 12],
            counter: 0,
            reseed_counter: 1,
        };
        drbg.apply_material(&mut digest);
        drbg
    }

    /// Infallibly mix 512 bits (64 bytes) of fresh hardware TRNG entropy into the CSPRNG state,
    /// ratchet the key forward, and reset `reseed_counter` to `1`.
    pub fn reseed_512(&mut self, additional_entropy: &[u8; 64]) {
        self.reseed_inner(additional_entropy);
    }

    /// Mix fresh entropy (`>= 32` bytes) into the CSPRNG state and ratchet the key forward.
    ///
    /// Rejects inputs shorter than [`Self::MIN_ENTROPY_BYTES`] (32 B) with [`CryptoError::InvalidInput`].
    pub fn reseed(&mut self, additional_entropy: &[u8]) -> Result<(), CryptoError> {
        if additional_entropy.len() < Self::MIN_ENTROPY_BYTES {
            return Err(CryptoError::InvalidInput);
        }
        self.reseed_inner(additional_entropy);
        Ok(())
    }

    fn reseed_inner(&mut self, additional_entropy: &[u8]) {
        let mut block = [0u8; 32];
        self.generate_raw(&mut block);
        let mut h = Sha256::new();
        h.update(Self::RESEED_DOMAIN_TAG);
        h.update(&block);
        block.zeroize();
        h.update(additional_entropy);
        let mut digest = h.finalize();
        self.apply_material(&mut digest);
        self.reseed_counter = 1;
    }

    /// Fallibly fill `out` with backtracking-resistant pseudorandom bytes, strictly enforcing the
    /// NIST SP 800-90Ar1 reseed ceiling [`Self::RESEED_INTERVAL`] (`Helium #64 MED-3`).
    ///
    /// Fails closed with [`CryptoError::HardwareFault`] (zeroizing any partial prefix of `out`)
    /// if `reseed_counter > MAX_RESEED_COUNT` until [`Self::reseed`] or [`Self::reseed_512`] is
    /// called, making counter/key wearout structurally impossible.
    pub fn try_fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        if out.is_empty() {
            if self.needs_reseed() {
                return Err(CryptoError::HardwareFault);
            }
            self.ratchet();
            self.reseed_counter = self.reseed_counter.saturating_add(1);
            return Ok(());
        }
        let mut written = 0usize;
        while written < out.len() {
            if self.needs_reseed() {
                out[..written].zeroize();
                return Err(CryptoError::HardwareFault);
            }
            let take = (out.len() - written).min(Self::MAX_GENERATE_BYTES);
            self.generate_raw(&mut out[written..written + take]);
            self.ratchet();
            self.reseed_counter = self.reseed_counter.saturating_add(1);
            written += take;
        }
        Ok(())
    }

    /// Fill `out` with backtracking-resistant pseudorandom bytes.
    ///
    /// Internally chunks requests into `<= 65_536`-byte steps, ratcheting the AES-128 key,
    /// 96-bit nonce, and 32-bit counter after every chunk (NIST SP 800-90A / BoringSSL parity).
    ///
    /// # Panics
    /// Panics if [`Self::RESEED_INTERVAL`] (`2^48` generate steps) is exceeded without reseeding
    /// (`Helium #64 MED-3`); prefer [`Self::try_fill_random`] or [`RngSource::fill_bytes`] for
    /// non-panicking fail-closed error handling.
    pub fn fill_random(&mut self, out: &mut [u8]) {
        assert!(
            self.try_fill_random(out).is_ok(),
            "Aes128CtrDrbg reseed interval exceeded; reseed required"
        );
    }

    /// Number of generate+ratchet steps elapsed since initial seed or last [`Self::reseed`].
    #[inline]
    pub const fn reseed_counter(&self) -> u64 {
        self.reseed_counter
    }

    /// Returns `true` if `reseed_counter` has reached [`Self::MAX_RESEED_COUNT`].
    #[inline]
    pub const fn needs_reseed(&self) -> bool {
        self.reseed_counter > Self::MAX_RESEED_COUNT
    }

    /// Generate `<= MAX_GENERATE_BYTES` raw CTR keystream bytes into `out`.
    fn generate_raw(&mut self, out: &mut [u8]) {
        debug_assert!(out.len() <= Self::MAX_GENERATE_BYTES);
        out.fill(0);
        self.key.ctr_xor_in_place(&self.nonce, self.counter, out);
        let blocks = out.len().div_ceil(16) as u32;
        self.counter = self.counter.wrapping_add(blocks);
    }

    /// Ratchet key + nonce after every chunk for forward secrecy / backtracking resistance.
    fn ratchet(&mut self) {
        let mut next = [0u8; 32];
        self.generate_raw(&mut next);
        self.apply_material(&mut next);
    }
}

impl Drop for Aes128CtrDrbg {
    fn drop(&mut self) {
        self.key.zeroize();
        self.nonce.zeroize();
        self.counter.zeroize();
        self.reseed_counter.zeroize();
    }
}

impl RngSource for Aes128CtrDrbg {
    /// Fail-closed [`RngSource`] adapter enforcing [`Aes128CtrDrbg::RESEED_INTERVAL`] (`Helium #64 MED-3`).
    #[inline]
    fn fill_bytes(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        self.try_fill_random(out)
    }
}

const SYM_KEY_CACHE_SLOTS: usize = 4;

struct SymKeyCacheSlot<G: GhashBackend> {
    valid: bool,
    raw_key: [u8; 16],
    aes: Aes128Key,
    ghash_key: G::KeyState,
}

impl<G: GhashBackend> SymKeyCacheSlot<G> {
    const fn empty() -> Self {
        Self {
            valid: false,
            raw_key: [0u8; 16],
            aes: Aes128Key::zeroed(),
            ghash_key: G::ZEROED_KEY,
        }
    }

    fn zeroize_slot(&mut self) {
        self.valid = false;
        self.raw_key.zeroize();
        self.aes.zeroize();
        G::zeroize_key(&mut self.ghash_key);
    }
}

impl<G: GhashBackend> Drop for SymKeyCacheSlot<G> {
    fn drop(&mut self) {
        self.zeroize_slot();
    }
}

struct SymKeyCacheInner<G: GhashBackend> {
    slots: [SymKeyCacheSlot<G>; SYM_KEY_CACHE_SLOTS],
    next_evict: u8,
    #[cfg(test)]
    hits: u64,
    #[cfg(test)]
    misses: u64,
}

/// Branchless inline constant-time 16-byte key equality comparator (`Wave 23C`).
///
/// Replaces out-of-line `subtle::ct_eq` byte loops (~80 insns × 4 slots per TLS record)
/// with 4 word XORs + `black_box` zero-check, recovering full Keep-Alive throughput while
/// preserving 100% branchless constant-time comparison across all cache slots.
#[inline(always)]
fn eq16_ct(a: &[u8; 16], b: &[u8; 16]) -> u8 {
    let d0 = u32::from_ne_bytes([a[0], a[1], a[2], a[3]])
        ^ u32::from_ne_bytes([b[0], b[1], b[2], b[3]]);
    let d1 = u32::from_ne_bytes([a[4], a[5], a[6], a[7]])
        ^ u32::from_ne_bytes([b[4], b[5], b[6], b[7]]);
    let d2 = u32::from_ne_bytes([a[8], a[9], a[10], a[11]])
        ^ u32::from_ne_bytes([b[8], b[9], b[10], b[11]]);
    let d3 = u32::from_ne_bytes([a[12], a[13], a[14], a[15]])
        ^ u32::from_ne_bytes([b[12], b[13], b[14], b[15]]);
    let diff = core::hint::black_box(d0 | d1 | d2 | d3);
    // 1 iff diff == 0, else 0 (branchless!)
    (((diff | diff.wrapping_neg()) >> 31) ^ 1) as u8
}

/// 4-entry constant-time-checked (`eq16_ct`) cache of expanded AES-128 round keys +
/// inline in-place-rekeyed `G::KeyState` (`h_words` + `CtBmulKey` for [`BioGhashBackend`]),
/// guarded by a non-blocking `AtomicBool` try-lock with zero-`sret` in-place stack fallback
/// on reentrancy (`Neon #40 Rank 5` / `Helium #119 MED-1` / `Neon #41 Q2 Rank 4`).
/// Unconditionally zeroized on `Drop`.
struct SymKeyCache<G: GhashBackend> {
    lock: AtomicBool,
    inner: UnsafeCell<SymKeyCacheInner<G>>,
}

// SAFETY: All interior accesses to `inner` are strictly serialized by `self.lock`.
unsafe impl<G: GhashBackend + Send> Send for SymKeyCache<G> where G::KeyState: Send {}
unsafe impl<G: GhashBackend + Send> Sync for SymKeyCache<G> where G::KeyState: Send {}

struct CacheLockGuard<'a>(&'a AtomicBool);
impl Drop for CacheLockGuard<'_> {
    #[inline]
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

impl<G: GhashBackend> SymKeyCache<G> {
    const fn new() -> Self {
        Self {
            lock: AtomicBool::new(false),
            inner: UnsafeCell::new(SymKeyCacheInner {
                slots: [
                    SymKeyCacheSlot::empty(),
                    SymKeyCacheSlot::empty(),
                    SymKeyCacheSlot::empty(),
                    SymKeyCacheSlot::empty(),
                ],
                next_evict: 0,
                #[cfg(test)]
                hits: 0,
                #[cfg(test)]
                misses: 0,
            }),
        }
    }

    #[inline]
    fn try_lock(&self) -> Option<CacheLockGuard<'_>> {
        self.lock
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .ok()
            .map(|_| CacheLockGuard(&self.lock))
    }

    fn with_key<R>(
        &self,
        ghash: &G,
        key: &[u8; 16],
        f: impl FnOnce(&Aes128Key, &G::KeyState) -> R,
    ) -> R {
        let Some(_guard) = self.try_lock() else {
            // Reentrant call: expand strictly in place (zero unzeroized `sret` temps, `Helium #119 MED-1`)!
            let mut aes = Aes128Key::zeroed();
            aes.rekey(key);
            let mut h = [0u8; 16];
            aes.encrypt_block(&mut h);
            let mut gk = G::ZEROED_KEY;
            ghash.rekey_in_place(&h, &mut gk);
            zeroize_bytes(&mut h);
            let res = f(&aes, &gk);
            G::zeroize_key(&mut gk);
            return res;
        };
        // SAFETY: Exclusive access held via `_guard`.
        let inner = unsafe { &mut *self.inner.get() };
        // Evaluate ALL 4 slots unconditionally in constant time with branchless selection
        // (`Helium #120 LOW-2` + `Wave 23C` inline `eq16_ct`: zero per-slot `beqz` branches).
        let mut hit_idx: usize = SYM_KEY_CACHE_SLOTS;
        for (i, slot) in inner.slots.iter().enumerate() {
            let m = u8::from(slot.valid) & eq16_ct(&slot.raw_key, key);
            let mask = core::hint::black_box(usize::from(m).wrapping_neg());
            hit_idx = (hit_idx & !mask) | (i & mask);
        }

        let slot_idx = if hit_idx < SYM_KEY_CACHE_SLOTS {
            if usize::from(inner.next_evict) == hit_idx {
                inner.next_evict = ((hit_idx + 1) & (SYM_KEY_CACHE_SLOTS - 1)) as u8;
            }
            #[cfg(test)]
            {
                inner.hits = inner.hits.saturating_add(1);
            }
            hit_idx
        } else {
            let idx = (inner.next_evict as usize) & (SYM_KEY_CACHE_SLOTS - 1);
            inner.next_evict = ((idx + 1) & (SYM_KEY_CACHE_SLOTS - 1)) as u8;
            #[cfg(test)]
            {
                inner.misses = inner.misses.saturating_add(1);
            }
            let slot = &mut inner.slots[idx];
            slot.valid = false;
            slot.raw_key = *key;
            slot.aes.rekey(key);
            let mut h = [0u8; 16];
            slot.aes.encrypt_block(&mut h);
            // Strictly in-place rekey: zero unzeroized 52 B / 36 B `sret` stack copy (`Helium #119 MED-1`)!
            ghash.rekey_in_place(&h, &mut slot.ghash_key);
            zeroize_bytes(&mut h);
            slot.valid = true;
            idx
        };

        let slot = &inner.slots[slot_idx];
        f(&slot.aes, &slot.ghash_key)
    }

    fn clear(&self) {
        if let Some(_guard) = self.try_lock() {
            // SAFETY: Exclusive access held via `_guard`.
            let inner = unsafe { &mut *self.inner.get() };
            for slot in &mut inner.slots {
                slot.zeroize_slot();
            }
            inner.next_evict = 0;
        }
    }
}

impl<G: GhashBackend> Drop for SymKeyCache<G> {
    fn drop(&mut self) {
        let inner = self.inner.get_mut();
        for slot in &mut inner.slots {
            slot.zeroize_slot();
        }
    }
}

/// Complete Baochip-1x symmetric cryptography provider implementing [`bao_traits::SymCrypto`].
///
/// Combines:
/// - VexRiscv `Zkne` AES-128-CTR (`aes32esmi`/`aes32esi` on `riscv32`, CT SW on host)
/// - 4-entry constant-time-checked LRU cache for AES-128 round keys + GHASH subkey state
/// - Pluggable [`GhashBackend`] (defaults to [`DefaultGhash`] = [`CtBmulGhash`]; swap in
///   [`BioGhashBackend`] via [`Self::with_ghash`])
/// - Fast unrolled RV32IMAC [`sha256()`]
/// - Pluggable [`RngSource`] (e.g., [`Aes128CtrDrbg`] seeded from SCE TRNG)
pub struct ZkneSymCrypto<R: RngSource, G: GhashBackend = DefaultGhash> {
    rng: R,
    ghash: G,
    key_cache: SymKeyCache<G>,
}

impl<R: RngSource> ZkneSymCrypto<R, DefaultGhash> {
    /// Create a symmetric crypto engine using the default constant-time GHASH backend
    /// ([`CtBmulGhash`]).
    #[inline]
    pub const fn new(rng: R) -> Self {
        Self {
            rng,
            ghash: DefaultGhash::DEFAULT,
            key_cache: SymKeyCache::new(),
        }
    }
}

impl<R: RngSource, G: GhashBackend> ZkneSymCrypto<R, G> {
    /// Create a symmetric crypto engine with a custom [`GhashBackend`] (e.g., [`BioGhashBackend`]).
    #[inline]
    pub const fn with_ghash(rng: R, ghash: G) -> Self {
        Self {
            rng,
            ghash,
            key_cache: SymKeyCache::new(),
        }
    }

    /// Borrow the underlying GHASH backend.
    #[inline]
    pub const fn ghash(&self) -> &G {
        &self.ghash
    }

    /// Borrow the underlying RNG source.
    #[inline]
    pub const fn rng(&self) -> &R {
        &self.rng
    }

    /// Mutably borrow the underlying RNG source (e.g., for periodic TRNG reseeding).
    #[inline]
    pub fn rng_mut(&mut self) -> &mut R {
        &mut self.rng
    }

    /// Explicitly scrub all cached AES-128 / GHASH key slots.
    #[inline]
    pub fn clear_key_cache(&self) {
        self.key_cache.clear();
    }
}

impl<G: GhashBackend> GhashBackend for &G {
    type KeyState = G::KeyState;

    const ZEROED_KEY: Self::KeyState = G::ZEROED_KEY;

    #[inline(always)]
    fn init_key(&self, h: &[u8; 16]) -> Self::KeyState {
        (*self).init_key(h)
    }

    #[inline(always)]
    fn rekey_in_place(&self, h: &[u8; 16], dst: &mut Self::KeyState) {
        (*self).rekey_in_place(h, dst);
    }

    #[inline(always)]
    fn zeroize_key(dst: &mut Self::KeyState) {
        G::zeroize_key(dst);
    }

    #[inline(always)]
    fn clear_cached_key(&self) {
        (*self).clear_cached_key();
    }

    #[inline(always)]
    fn update_blocks(&self, key: &Self::KeyState, y: &mut [u8; 16], blocks: &[u8]) {
        (*self).update_blocks(key, y, blocks);
    }

    #[inline(always)]
    fn ghash_aad_and_ct(&self, key: &Self::KeyState, aad: &[u8], ciphertext: &[u8]) -> [u8; 16] {
        (*self).ghash_aad_and_ct(key, aad, ciphertext)
    }

    #[inline(always)]
    fn encrypt_gcm_pipelined(
        &self,
        aes: &crate::aes128::Aes128Key,
        key: &Self::KeyState,
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Option<[u8; 16]> {
        (*self).encrypt_gcm_pipelined(aes, key, nonce, aad, buf)
    }

    #[inline(always)]
    fn encrypt_gcm_pipelined_tls_record(
        &self,
        aes: &crate::aes128::Aes128Key,
        key: &Self::KeyState,
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
        inner_type: u8,
        dst_ct: &mut [u8],
    ) -> Option<[u8; 16]> {
        (*self).encrypt_gcm_pipelined_tls_record(
            aes, key, nonce, aad, plaintext, inner_type, dst_ct,
        )
    }

    #[inline(always)]
    fn with_idle_poll<R>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R {
        (*self).with_idle_poll(on_idle, f)
    }
}

impl<R: RngSource, G: GhashBackend> SymCrypto for ZkneSymCrypto<R, G> {
    #[inline]
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        self.rng.fill_bytes(out)
    }

    #[inline]
    fn has_hw_sha256(&self) -> bool {
        sce_sha256::is_sce_sha256_ready()
    }

    #[inline]
    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        sce_sha256::sce_sha256(data).unwrap_or_else(|| crate::sha256::sha256(data))
    }

    #[inline]
    fn sha256_slices(&self, parts: &[&[u8]]) -> [u8; 32] {
        sce_sha256::sce_sha256_slices(parts)
            .unwrap_or_else(|| bao_traits::sha256::sha256_slices(parts))
    }

    #[inline]
    fn sha256_compress_blocks(&self, state: &mut [u32; 8], blocks: &[u8]) -> bool {
        sce_sha256::sce_sha256_compress_blocks(state, blocks)
    }

    #[inline]
    fn hmac_sha256_slices(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
        sce_sha256::sce_hmac_sha256(key, parts)
            .unwrap_or_else(|| bao_traits::sha256::hmac_sha256_slices(key, parts))
    }

    #[inline]
    fn hmac_sha256_batch_same_key(
        &self,
        key: &[u8],
        inputs: &[&[&[u8]]],
        outputs: &mut [[u8; 32]],
    ) {
        if inputs.is_empty() || outputs.is_empty() {
            return;
        }
        if !sce_sha256::sce_hmac_sha256_batch_same_key(key, inputs, outputs) {
            let prk = bao_traits::sha256::HmacSha256Key::new(key);
            for (parts, out) in inputs.iter().zip(outputs.iter_mut()) {
                let mut mac = prk.mac_slices(parts);
                *out = mac;
                mac.zeroize();
            }
        }
    }

    #[inline]
    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        self.key_cache.with_key(&self.ghash, key, |aes, gk| {
            gcm::encrypt_in_place_prekeyed(&self.ghash, aes, gk, nonce, aad, buf)
        })
    }

    #[inline]
    fn aes128_gcm_decrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        self.key_cache.with_key(&self.ghash, key, |aes, gk| {
            gcm::decrypt_in_place_prekeyed(&self.ghash, aes, gk, nonce, aad, buf, tag)
        })
    }

    #[inline]
    fn aes128_gcm_encrypt_tls_record(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
        inner_type: u8,
        dst_ct: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        self.key_cache.with_key(&self.ghash, key, |aes, gk| {
            gcm::encrypt_tls_record_prekeyed(
                &self.ghash,
                aes,
                gk,
                nonce,
                aad,
                plaintext,
                inner_type,
                dst_ct,
            )
        })
    }

    #[inline]
    fn with_idle_poll<Ret>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> Ret) -> Ret {
        self.ghash.with_idle_poll(on_idle, f)
    }

    #[inline]
    fn clear_cached_keys(&self) {
        self.clear_key_cache();
        self.ghash.clear_cached_key();
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use std::vec;
    use std::vec::Vec;

    use super::*;

    fn hex_to_bytes(s: &str) -> Vec<u8> {
        let s = s.replace([' ', '_', '\n'], "");
        assert_eq!(s.len() % 2, 0);
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    }

    fn hex<const N: usize>(s: &str) -> [u8; N] {
        hex_to_bytes(s).try_into().unwrap()
    }

    const TC4_KEY: &str = "feffe9928665731c6d6a8f9467308308";
    const TC4_IV: &str = "cafebabefacedbaddecaf888";
    const TC4_PT: &str = "d9313225f88406e5a55909c5aff5269a\
                          86a7a9531534f7da2e4c303d8a318a72\
                          1c3c0c95956809532fcf0e2449a6b525\
                          b16aedf5aa0de657ba637b39";
    const TC4_AAD: &str = "feedfacedeadbeeffeedfacedeadbeefabaddad2";
    const TC4_CT: &str = "42831ec2217774244b7221b784d0d49c\
                          e3aa212f2c02a4e035c17e2329aca12e\
                          21d514b25466931c7d8f6a5aac84aa05\
                          1ba30b396a0aac973d58e091";
    const TC4_TAG: &str = "5bc94fbc3221a5db94fae95ae7121a47";

    // ---- 1. Exhaustive 256-entry FIPS 197 S-Box check for CT Boyar-Peralta ----

    #[test]
    fn test_ct_sbox_all_256_entries() {
        #[rustfmt::skip]
        const FIPS197_SBOX: [u8; 256] = [
            0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
            0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
            0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
            0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
            0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
            0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
            0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
            0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
            0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
            0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
            0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
            0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
            0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
            0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
            0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
            0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
        ];

        for chunk in 0..16u16 {
            let mut q = [0u16; 8];
            for i in 0..16u16 {
                let v = chunk * 16 + i;
                for b in 0..8 {
                    q[b] |= ((v >> b) & 1) << i;
                }
            }
            aes128::ct_sbox_16(&mut q);
            for i in 0..16u16 {
                let mut got = 0u8;
                for b in 0..8 {
                    got |= (((q[b] >> i) & 1) as u8) << b;
                }
                let idx = (chunk * 16 + i) as usize;
                assert_eq!(got, FIPS197_SBOX[idx], "S-box mismatch at 0x{idx:02x}");
            }
        }
    }

    // ---- 2. FIPS 197 AES-128 KATs (Appendix B & Appendix C.1) ----

    #[test]
    fn test_fips197_aes128_appendix_b_and_c1() {
        // Appendix B
        let key_b = hex("2b7e151628aed2a6abf7158809cf4f3c");
        let mut blk_b = hex("3243f6a8885a308d313198a2e0370734");
        let exp_b = hex("3925841d02dc09fbdc118597196a0b32");
        Aes128Key::new(&key_b).encrypt_block(&mut blk_b);
        assert_eq!(blk_b, exp_b);

        // Appendix C.1
        let key_c1 = hex("000102030405060708090a0b0c0d0e0f");
        let mut blk_c1 = hex("00112233445566778899aabbccddeeff");
        let exp_c1 = hex("69c4e0d86a7b0430d8cdb78070b4c55a");
        Aes128Key::new(&key_c1).encrypt_block(&mut blk_c1);
        assert_eq!(blk_c1, exp_c1);

        // All-zero key & plaintext (GCM TC1/TC2 H value)
        let mut h = [0u8; 16];
        Aes128Key::new(&[0u8; 16]).encrypt_block(&mut h);
        assert_eq!(h, hex("66e94bd4ef8a2c3b884cfa59ca342b2e"));
    }

    // ---- 3. BearSSL bmul32 & GF(2^128) GHASH Reference Verification ----

    fn clmul32_ref(a: u32, b: u32) -> u64 {
        let mut r = 0u64;
        for i in 0..32 {
            if ((b >> i) & 1) != 0 {
                r ^= (a as u64) << i;
            }
        }
        r
    }

    #[test]
    fn test_bmul32_exact_against_bitwise_ref() {
        let samples = [
            0u32,
            1,
            0xffff_ffff,
            0x8000_0000,
            0x5555_5555,
            0xaaaa_aaaa,
            0x1234_5678,
            0xdead_beef,
            0x9e37_79b9,
            0xf00d_cafe,
        ];
        for &a in &samples {
            for &b in &samples {
                assert_eq!(ghash::bmul32(a, b), clmul32_ref(a, b));
            }
        }
    }

    /// Reference bit-by-bit NIST SP 800-38D GHASH in `u128` (exact match to SA-10 `ghash_ref`).
    fn ghash_mul_ref(x: u128, y: u128) -> u128 {
        let mut z = 0u128;
        let mut v = y;
        for i in 0..128 {
            if ((x >> (127 - i)) & 1) != 0 {
                z ^= v;
            }
            let lsb = v & 1;
            v >>= 1;
            if lsb != 0 {
                v ^= 0xe1u128 << 120;
            }
        }
        z
    }

    // ---- 4. NIST SP 800-38D AES-128-GCM Test Cases 1, 2, 3, 4 ----

    #[test]
    fn test_nist_sp800_38d_tc1() {
        // Test Case 1: Key=0, IV=0, PT="", AAD=""
        let key = [0u8; 16];
        let iv = [0u8; 12];
        let aad = &[];
        let mut buf: [u8; 0] = [];
        let exp_tag = hex("58e2fccefa7e3061367f1d57a4e7455a");

        let gcm = Aes128GcmKey::new(&key);
        let tag = gcm.encrypt_in_place(&iv, aad, &mut buf).unwrap();
        assert_eq!(tag, exp_tag);
        gcm.decrypt_in_place(&iv, aad, &mut buf, &tag).unwrap();
    }

    #[test]
    fn test_nist_sp800_38d_tc2() {
        // Test Case 2: Key=0, IV=0, PT=0^128, AAD=""
        let key = [0u8; 16];
        let iv = [0u8; 12];
        let aad = &[];
        let pt = [0u8; 16];
        let exp_ct = hex("0388dace60b6a392f328c2b971b2fe78");
        let exp_tag = hex("ab6e47d42cec13bdf53a67b21257bddf");

        let gcm = Aes128GcmKey::new(&key);
        let mut buf = pt;
        let tag = gcm.encrypt_in_place(&iv, aad, &mut buf).unwrap();
        assert_eq!(buf, exp_ct);
        assert_eq!(tag, exp_tag);

        gcm.decrypt_in_place(&iv, aad, &mut buf, &tag).unwrap();
        assert_eq!(buf, pt);
    }

    #[test]
    fn test_nist_sp800_38d_tc3() {
        // Test Case 3: 64-byte plaintext, empty AAD
        let key = hex(TC4_KEY);
        let iv = hex(TC4_IV);
        let pt = hex_to_bytes(
            "d9313225f88406e5a55909c5aff5269a\
             86a7a9531534f7da2e4c303d8a318a72\
             1c3c0c95956809532fcf0e2449a6b525\
             b16aedf5aa0de657ba637b391aafd255",
        );
        let exp_ct = hex_to_bytes(
            "42831ec2217774244b7221b784d0d49c\
             e3aa212f2c02a4e035c17e2329aca12e\
             21d514b25466931c7d8f6a5aac84aa05\
             1ba30b396a0aac973d58e091473f5985",
        );
        let exp_tag = hex("4d5c2af327cd64a62cf35abd2ba6fab4");

        let gcm = Aes128GcmKey::new(&key);
        let mut buf = pt.clone();
        let tag = gcm.encrypt_in_place(&iv, &[], &mut buf).unwrap();
        assert_eq!(buf, exp_ct);
        assert_eq!(tag, exp_tag);

        gcm.decrypt_in_place(&iv, &[], &mut buf, &tag).unwrap();
        assert_eq!(buf, pt);
    }

    #[test]
    fn test_nist_sp800_38d_tc4() {
        // Test Case 4: 60-byte plaintext (non-block-aligned!) + 20-byte AAD (non-block-aligned!)
        let key = hex(TC4_KEY);
        let iv = hex(TC4_IV);
        let pt = hex_to_bytes(TC4_PT);
        let aad = hex_to_bytes(TC4_AAD);
        let exp_ct = hex_to_bytes(TC4_CT);
        let exp_tag = hex(TC4_TAG);

        let gcm = Aes128GcmKey::new(&key);
        let mut buf = pt.clone();
        let tag = gcm.encrypt_in_place(&iv, &aad, &mut buf).unwrap();
        assert_eq!(buf, exp_ct);
        assert_eq!(tag, exp_tag);

        gcm.decrypt_in_place(&iv, &aad, &mut buf, &tag).unwrap();
        assert_eq!(buf, pt);

        // Verify tamper detection leaves ciphertext untouched
        let mut bad_tag = tag;
        bad_tag[15] ^= 0x01;
        let mut ct_tampered = exp_ct.clone();
        assert_eq!(
            gcm.decrypt_in_place(&iv, &aad, &mut ct_tampered, &bad_tag),
            Err(CryptoError::AuthFailed)
        );
        assert_eq!(ct_tampered, exp_ct);

        ct_tampered[0] ^= 0x80;
        let before = ct_tampered.clone();
        assert_eq!(
            gcm.decrypt_in_place(&iv, &aad, &mut ct_tampered, &exp_tag),
            Err(CryptoError::AuthFailed)
        );
        assert_eq!(ct_tampered, before);
    }

    // ---- 5. Multi-KB Records, Unaligned Slices, & Reference GHASH Cross-Check ----

    #[test]
    fn test_random_multi_kb_records_and_unaligned_streaming() {
        let mut state = 0x2026_1226_u64;
        let mut next_byte = || -> u8 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as u8
        };

        let lengths = [0, 1, 7, 15, 16, 17, 31, 32, 63, 64, 255, 1024, 4096, 16384];
        let aad_lengths = [0, 5, 13, 16, 37];

        for &len in &lengths {
            for &aad_len in &aad_lengths {
                let mut key = [0u8; 16];
                let mut nonce = [0u8; 12];
                for b in key.iter_mut() {
                    *b = next_byte();
                }
                for b in nonce.iter_mut() {
                    *b = next_byte();
                }
                let aad: Vec<u8> = (0..aad_len).map(|_| next_byte()).collect();
                let pt: Vec<u8> = (0..len).map(|_| next_byte()).collect();

                let gcm = Aes128GcmKey::new(&key);
                let aes = Aes128Key::new(&key);

                // In-place (aligned)
                let mut ct = pt.clone();
                let tag = gcm.encrypt_in_place(&nonce, &aad, &mut ct).unwrap();

                // Verify GHASH matches reference bit-by-bit u128 implementation
                let mut h_bytes = [0u8; 16];
                aes.encrypt_block(&mut h_bytes);
                let h_u128 = u128::from_be_bytes(h_bytes);
                let mut y_ref = 0u128;
                for slice in [&aad[..], &ct[..]] {
                    for chunk in slice.chunks(16) {
                        let mut b = [0u8; 16];
                        b[..chunk.len()].copy_from_slice(chunk);
                        y_ref = ghash_mul_ref(y_ref ^ u128::from_be_bytes(b), h_u128);
                    }
                }
                let len_blk = ghash_length_block(aad.len(), ct.len());
                y_ref = ghash_mul_ref(y_ref ^ u128::from_be_bytes(len_blk), h_u128);
                let mut j0 = [0u8; 16];
                j0[0..12].copy_from_slice(&nonce);
                j0[15] = 1;
                aes.encrypt_block(&mut j0);
                let ref_tag = (y_ref ^ u128::from_be_bytes(j0)).to_be_bytes();
                assert_eq!(tag, ref_tag, "GHASH mismatch at len={len}, aad={aad_len}");

                // Unaligned streaming CTR src[3..] -> dst[5..] + unaligned in-place decrypt
                let mut src_pad = vec![0x55u8; len + 7];
                src_pad[3..3 + len].copy_from_slice(&pt);
                let mut dst_pad = vec![0xAAu8; len + 9];
                assert!(aes.ctr_xor_stream(&nonce, 2, &src_pad[3..3 + len], &mut dst_pad[5..5 + len]));
                assert_eq!(&dst_pad[5..5 + len], &ct[..]);

                gcm.decrypt_in_place(&nonce, &aad, &mut dst_pad[5..5 + len], &tag)
                    .unwrap();
                assert_eq!(&dst_pad[5..5 + len], &pt[..]);
            }
        }
    }

    // ---- 6. BIO Shoup GHASH Hook (`BioGhashBackend`) Protocol Verification ----

    struct MockBioShoupTransport {
        ready: bool,
        calls: core::cell::Cell<usize>,
    }

    impl BioGhashTransport for MockBioShoupTransport {
        fn is_ready(&self) -> bool {
            self.ready
        }

        fn execute_ghash(&self, job: &BioGhashJob<'_>) -> Option<[u32; 4]> {
            self.calls.set(self.calls.get() + 1);
            // Emulate SA-10 `ghash_shoup22_1core.S` exact FIFO word protocol:
            // Header: [num_blocks, H_w0, H_w1, H_w2, H_w3]
            let hdr = job.header_words().expect("block count fits in u32");
            let h_u128 = (hdr[1] as u128)
                | ((hdr[2] as u128) << 32)
                | ((hdr[3] as u128) << 64)
                | ((hdr[4] as u128) << 96);

            let mut y = 0u128;
            let mut seen_blocks = 0u32;
            job.for_each_block_words(|w| {
                seen_blocks += 1;
                let x_u128 = (w[0] as u128)
                    | ((w[1] as u128) << 32)
                    | ((w[2] as u128) << 64)
                    | ((w[3] as u128) << 96);
                y = ghash_mul_ref(y ^ x_u128, h_u128);
            });
            assert_eq!(seen_blocks, hdr[0], "header num_blocks mismatch");

            Some([
                (y & 0xffff_ffff) as u32,
                ((y >> 32) & 0xffff_ffff) as u32,
                ((y >> 64) & 0xffff_ffff) as u32,
                ((y >> 96) & 0xffff_ffff) as u32,
            ])
        }
    }

    #[test]
    fn test_bio_ghash_backend_protocol_and_fallback() {
        let key = hex(TC4_KEY);
        let iv = hex(TC4_IV);
        let pt = hex_to_bytes(TC4_PT);
        let aad = hex_to_bytes(TC4_AAD);
        let exp_tag = hex(TC4_TAG);

        // Ready transport: TC4 has 2 AAD + 4 CT + 1 len = 7 blocks >= 4 -> dispatches to BIO!
        let bio = BioGhashBackend::new(MockBioShoupTransport {
            ready: true,
            calls: core::cell::Cell::new(0),
        });
        let gcm = Aes128GcmKey::with_ghash(&key, &bio);
        let mut buf = pt.clone();
        let tag = gcm.encrypt_in_place(&iv, &aad, &mut buf).unwrap();
        assert_eq!(tag, exp_tag);
        assert_eq!(bio.transport().calls.get(), 1);
        gcm.decrypt_in_place(&iv, &aad, &mut buf, &tag).unwrap();
        assert_eq!(buf, pt);
        assert_eq!(bio.transport().calls.get(), 2);

        // Small payload (16B CT + 0 AAD -> 2 blocks < 4): skips BIO, falls back to CtBmulGhash!
        let mut tiny = [0u8; 16];
        let tiny_tag = gcm.encrypt_in_place(&iv, &[], &mut tiny).unwrap();
        assert_eq!(bio.transport().calls.get(), 2);
        gcm.decrypt_in_place(&iv, &[], &mut tiny, &tiny_tag).unwrap();
        assert_eq!(tiny, [0u8; 16]);

        // Unready BIO transport: transparently falls back to CtBmulGhash!
        let bio_busy = BioGhashBackend::new(MockBioShoupTransport {
            ready: false,
            calls: core::cell::Cell::new(0),
        });
        let gcm_busy = Aes128GcmKey::with_ghash(&key, &bio_busy);
        let mut buf2 = pt.clone();
        let tag2 = gcm_busy.encrypt_in_place(&iv, &aad, &mut buf2).unwrap();
        assert_eq!(tag2, exp_tag);
        assert_eq!(bio_busy.transport().calls.get(), 0);
    }

    // ---- 7. FIPS 180-4 SHA-256 & RFC 4231 HMAC-SHA256 KATs ----

    #[test]
    fn test_fips180_4_sha256_kats() {
        // Empty string
        assert_eq!(
            sha256(b""),
            hex("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        );

        // "abc"
        assert_eq!(
            sha256(b"abc"),
            hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        );

        // 448-bit (56 bytes -> 2 blocks boundary!)
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            hex("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
        );

        // 896-bit (112 bytes)
        assert_eq!(
            sha256(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                  ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            ),
            hex("cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1")
        );

        // 1,000,000 repetitions of 'a' (streaming)
        let chunk = [b'a'; 1000];
        let mut h = Sha256::new();
        for _ in 0..1000 {
            h.update(&chunk);
        }
        assert_eq!(
            h.finalize(),
            hex("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")
        );

        // Streaming chunk invariance across all chunk sizes 1..131
        let msg: Vec<u8> = (0..260u32).map(|i| (i * 37 + 11) as u8).collect();
        let expected = sha256(&msg);
        for step in 1..=131 {
            let mut sh = Sha256::new();
            for part in msg.chunks(step) {
                sh.update(part);
            }
            assert_eq!(sh.finalize(), expected, "chunk step={step}");
        }
    }

    #[test]
    fn test_rfc4231_hmac_sha256_kats() {
        // Test Case 1
        let key1 = [0x0bu8; 20];
        assert_eq!(
            hmac_sha256(&key1, b"Hi There"),
            hex("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
        );
        // Test Case 2
        assert_eq!(
            hmac_sha256(b"Jefe", b"what do ya want for nothing?"),
            hex("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
        );
        // Test Case 6 (key > 64 bytes -> hashed first)
        let key6 = [0xaau8; 131];
        assert_eq!(
            hmac_sha256(&key6, b"Test Using Larger Than Block-Size Key - Hash Key First"),
            hex("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")
        );
    }

    // ---- 8. `bao_traits::SymCrypto` Integration + DRBG Sanity ----

    #[test]
    fn test_symcrypto_trait_end_to_end() {
        let seed = [0x42u8; 64];
        let mut sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_entropy(&seed).unwrap());

        let mut r1 = [0u8; 32];
        let mut r2 = [0u8; 32];
        sym.fill_random(&mut r1).unwrap();
        sym.fill_random(&mut r2).unwrap();
        assert_ne!(r1, [0u8; 32]);
        assert_ne!(r1, r2);

        assert_eq!(
            sym.sha256(b"abc"),
            hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        );

        let key = hex(TC4_KEY);
        let iv = hex(TC4_IV);
        let aad = b"TLS 1.3 record header";
        let mut payload = *b"Hello from Baochip-1x Zkne AES-128-GCM!";
        let orig = payload;
        let tag = sym
            .aes128_gcm_encrypt_in_place(&key, &iv, aad, &mut payload)
            .unwrap();
        assert_ne!(payload, orig);
        sym.aes128_gcm_decrypt_in_place(&key, &iv, aad, &mut payload, &tag)
            .unwrap();
        assert_eq!(payload, orig);
    }

    #[test]
    fn test_drbg_min_entropy_infallible_seed_512_and_chunking() {
        // PRO-07-01: Reject empty and short (< 32 B) seeds in from_entropy and reseed
        assert!(matches!(
            Aes128CtrDrbg::from_entropy(&[]),
            Err(CryptoError::InvalidInput)
        ));
        assert!(matches!(
            Aes128CtrDrbg::from_entropy(&[0x42u8; 1]),
            Err(CryptoError::InvalidInput)
        ));
        assert!(matches!(
            Aes128CtrDrbg::from_entropy(&[0x42u8; 31]),
            Err(CryptoError::InvalidInput)
        ));
        assert!(Aes128CtrDrbg::from_entropy(&[0x42u8; 32]).is_ok());

        let seed = [0x13u8; 64];
        let mut drbg1 = Aes128CtrDrbg::from_seed_512(&seed);
        let mut drbg2 = Aes128CtrDrbg::from_entropy(&seed).unwrap();
        assert_eq!(drbg1.reseed_counter(), 1);
        assert!(!drbg1.needs_reseed());

        // Short reseed rejected (< 32 B)
        assert_eq!(drbg1.reseed(&[]), Err(CryptoError::InvalidInput));
        assert_eq!(drbg1.reseed(&[0x01u8; 31]), Err(CryptoError::InvalidInput));

        // Identical seeds produce identical streams before reseed
        let mut a = [0u8; 32];
        let mut b = [0u8; 32];
        drbg1.fill_random(&mut a);
        drbg2.fill_random(&mut b);
        assert_eq!(a, b);
        assert_eq!(drbg1.reseed_counter(), 2);

        // Empty slice request still ratchets and increments counter (BoringSSL parity)
        drbg1.fill_random(&mut []);
        assert_eq!(drbg1.reseed_counter(), 3);
        drbg1.fill_random(&mut a);
        drbg2.fill_random(&mut b);
        assert_ne!(a, b);

        // Reseed with >= 32 B or infallible reseed_512 resets counter to 1 and diverges stream
        let mut drbg3 = Aes128CtrDrbg::from_seed_512(&seed);
        let mut drbg4 = Aes128CtrDrbg::from_seed_512(&seed);
        drbg3.reseed_512(&[0x99u8; 64]);
        assert_eq!(drbg3.reseed_counter(), 1);
        drbg3.fill_random(&mut a);
        drbg4.fill_random(&mut b);
        assert_ne!(a, b);

        // PRO-07-02: Oversized request (> 65536 B) chunks cleanly and ratchets per 64 KiB chunk
        let mut big = vec![0u8; Aes128CtrDrbg::MAX_GENERATE_BYTES * 2 + 17];
        let before_ctr = drbg3.reseed_counter();
        drbg3.fill_random(&mut big);
        assert_eq!(drbg3.reseed_counter(), before_ctr + 3);
        assert_ne!(&big[..32], &big[Aes128CtrDrbg::MAX_GENERATE_BYTES..Aes128CtrDrbg::MAX_GENERATE_BYTES + 32]);

        // RngSource::fill_bytes delegates cleanly and infallibly
        drbg3.fill_bytes(&mut a).unwrap();

        // PRO-06-02 / PRO-06-04: BioGhashJob Debug redaction & empty ciphertext_in_ifram
        let h_words = [0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888];
        let job = BioGhashJob {
            h_words: &h_words,
            aad: &[],
            ciphertext: &[],
            len_block: [0u8; 16],
        };
        let dbg = std::format!("{job:?}");
        assert!(dbg.contains("REDACTED"));
        assert!(!dbg.contains("11112222"));
        assert!(!job.ciphertext_in_ifram());
        assert_eq!(job.total_blocks(), Some(1));

        // Constant-time tag equality via subtle
        assert!(ct_eq_16(&[0xAAu8; 16], &[0xAAu8; 16]));
        assert!(!ct_eq_16(&[0xAAu8; 16], &[0xABu8; 16]));
    }

    // ---- 9. Direct `xor_j0`, Direct DMA Pointer CTR, & Compat Stub Tests ----

    #[test]
    fn test_xor_j0_and_direct_dma_ptr_ctr_kats() {
        let key = hex(TC4_KEY);
        let iv = hex(TC4_IV);
        let tc4_pt = hex_to_bytes(TC4_PT);
        let tc4_ct = hex_to_bytes(TC4_CT);
        let aes = Aes128Key::new(&key);

        // 1. `xor_j0` must match `ctr_xor_in_place(nonce, 1, &mut tag)` bit-for-bit.
        let mut tag_j0 = hex("698e57f70e6ecc7fd9463b7260a9ae5f");
        let mut tag_ctr = tag_j0;
        aes.xor_j0(&iv, &mut tag_j0);
        aes.ctr_xor_in_place(&iv, 1, &mut tag_ctr);
        assert_eq!(tag_j0, tag_ctr);
        assert_eq!(tag_j0, hex(TC4_TAG));

        // 2. `ctr_xor_stream_to_dma_ptr` & `ctr_xor_in_place_to_dma_ptr` match BIO word order
        //    across aligned & unaligned buffers, and reject misaligned DMA pointers safely.
        let mut dma_words = [0u32; 16];
        let bad_ptr = (dma_words.as_mut_ptr() as *mut u8).wrapping_add(1) as *mut u32;
        let mut dummy_dst = vec![0u8; tc4_pt.len()];
        assert!(unsafe { !aes.ctr_xor_stream_to_dma_ptr(&iv, 2, &tc4_pt, &mut dummy_dst, bad_ptr) });
        assert!(unsafe { !aes.ctr_xor_in_place_to_dma_ptr(&iv, 2, &mut dummy_dst, bad_ptr) });

        for &src_off in &[0usize, 1, 3, 4] {
            for &dst_off in &[0usize, 1, 5, 4] {
                let mut src_buf = vec![0xAAu8; src_off + tc4_pt.len()];
                src_buf[src_off..].copy_from_slice(&tc4_pt);
                let mut dst_buf = vec![0x55u8; dst_off + tc4_pt.len()];
                dma_words.fill(0xDEAD_BEEF);
                assert!(unsafe {
                    aes.ctr_xor_stream_to_dma_ptr(
                        &iv,
                        2,
                        &src_buf[src_off..],
                        &mut dst_buf[dst_off..],
                        dma_words.as_mut_ptr(),
                    )
                });
                assert_eq!(&dst_buf[dst_off..], &tc4_ct[..]);
                for blk in 0..3 {
                    let exp_blk: [u8; 16] = tc4_ct[blk * 16..(blk + 1) * 16].try_into().unwrap();
                    let got = [
                        dma_words[blk * 4],
                        dma_words[blk * 4 + 1],
                        dma_words[blk * 4 + 2],
                        dma_words[blk * 4 + 3],
                    ];
                    assert_eq!(got, block_to_bio_words(&exp_blk));
                }
                // Trailing 12 B (< 16 B) must NOT overwrite word 12+
                assert_eq!(dma_words[12], 0xDEAD_BEEF);

                // In-place DMA emission
                let mut ip_buf = vec![0x77u8; dst_off + tc4_pt.len()];
                ip_buf[dst_off..].copy_from_slice(&tc4_pt);
                dma_words.fill(0xCAFE_BABE);
                assert!(unsafe {
                    aes.ctr_xor_in_place_to_dma_ptr(
                        &iv,
                        2,
                        &mut ip_buf[dst_off..],
                        dma_words.as_mut_ptr(),
                    )
                });
                assert_eq!(&ip_buf[dst_off..], &tc4_ct[..]);
                for blk in 0..3 {
                    let exp_blk: [u8; 16] = tc4_ct[blk * 16..(blk + 1) * 16].try_into().unwrap();
                    let got = [
                        dma_words[blk * 4],
                        dma_words[blk * 4 + 1],
                        dma_words[blk * 4 + 2],
                        dma_words[blk * 4 + 3],
                    ];
                    assert_eq!(got, block_to_bio_words(&exp_blk));
                }
                assert_eq!(dma_words[12], 0xCAFE_BABE);
            }
        }
    }

    #[test]
    fn wave20b_two_entry_ct_key_cache_lru_reentrancy_and_zeroize() {
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x55u8; 64]));
        let k1 = [0x11u8; 16];
        let k2 = [0x22u8; 16];
        let k3 = [0x33u8; 16];
        let iv = [0xAAu8; 12];
        let aad = b"aad12";

        // Miss k1 -> slot 0; miss k2 -> slot 1; hits on k1 and k2 (full-duplex TLS TX+RX!).
        let mut step = 0u64;
        for &(k, exp_enc_hits, exp_misses) in &[
            (&k1, 0u64, 1u64),
            (&k2, 0, 2),
            (&k1, 1, 2),
            (&k2, 2, 2),
            (&k1, 3, 2), // k1 is now MRU, k2 is LRU
            (&k3, 3, 3), // evicts k2 (slot 1), retains k1 (slot 0)!
            (&k1, 4, 3), // k1 STILL hits!
            (&k3, 5, 3), // k3 hits!
        ] {
            step += 1;
            let mut buf = [0x42u8; 48];
            let tag = sym.aes128_gcm_encrypt_in_place(k, &iv, aad, &mut buf).unwrap();
            sym.aes128_gcm_decrypt_in_place(k, &iv, aad, &mut buf, &tag)
                .unwrap();
            assert_eq!(buf, [0x42u8; 48]);
            unsafe {
                let inner = &*sym.key_cache.inner.get();
                // Each loop step runs encrypt (exp_enc_hits) + decrypt on same key (+1 hit per step).
                assert_eq!(inner.misses, exp_misses, "step {step} misses");
                assert_eq!(inner.hits, exp_enc_hits + step, "step {step} hits");
            }
        }
        // Reentrancy: holding `key_cache.lock` falls back transparently to stack key!
        {
            let _held = sym.key_cache.try_lock().unwrap();
            let mut buf = [0x77u8; 32];
            let tag = sym.aes128_gcm_encrypt_in_place(&k1, &iv, aad, &mut buf).unwrap();
            sym.aes128_gcm_decrypt_in_place(&k1, &iv, aad, &mut buf, &tag)
                .unwrap();
            assert_eq!(buf, [0x77u8; 32]);
        }
        // Clear scrubs all 4 slots completely!
        sym.clear_key_cache();
        unsafe {
            let inner = &*sym.key_cache.inner.get();
            for s in &inner.slots {
                assert!(!s.valid);
                assert_eq!(s.raw_key, [0u8; 16]);
            }
        }
    }

    // ---- 10. Wave 5I Fused Zero-Copy TLS Record Encryption & BIO Word Order KATs ----

    #[test]
    fn test_ctr_xor_stream_with_block_sink_bio_word_order_and_tls_record_kats() {
        // 1. Verify BIO word order bit-for-bit on NIST SP 800-38D TC3 (64 B = 4 full blocks)
        //    and TC4 (60 B = 3 full blocks + 12 B partial tail) across all alignment offsets!
        let key = hex(TC4_KEY);
        let iv = hex(TC4_IV);
        let tc4_pt = hex_to_bytes(TC4_PT);
        let tc4_aad = hex_to_bytes(TC4_AAD);
        let tc4_ct = hex_to_bytes(TC4_CT);
        let tc4_tag = hex(TC4_TAG);
        let aes = Aes128Key::new(&key);

        for &src_off in &[0usize, 1, 3, 4] {
            for &dst_off in &[0usize, 1, 5, 4] {
                let mut src_buf = vec![0xAAu8; src_off + tc4_pt.len()];
                src_buf[src_off..].copy_from_slice(&tc4_pt);
                let mut dst_buf = vec![0x55u8; dst_off + tc4_pt.len()];
                let mut emitted: Vec<[u32; 4]> = Vec::new();
                assert!(aes.ctr_xor_stream_with_block_sink(
                    &iv,
                    2,
                    &src_buf[src_off..],
                    &mut dst_buf[dst_off..],
                    |w| emitted.push(w),
                ));
                assert_eq!(&dst_buf[dst_off..], &tc4_ct[..]);
                // 60 B = 3 full 16-byte blocks emitted; trailing 12 B encrypted without emitting.
                assert_eq!(emitted.len(), 3);
                for blk in 0..3 {
                    let exp_blk: [u8; 16] = tc4_ct[blk * 16..(blk + 1) * 16].try_into().unwrap();
                    assert_eq!(
                        emitted[blk],
                        block_to_bio_words(&exp_blk),
                        "BIO word order mismatch at blk={blk} src_off={src_off} dst_off={dst_off}"
                    );
                }
            }
        }

        // 2. Verify `aes128_gcm_encrypt_tls_record` matches NIST SP 800-38D TC4 exact ciphertext & tag
        //    when splitting 60 B TC4 plaintext into `pt[..59]` + trailing `inner_type = pt[59]`!
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x77u8; 64]));
        let mut dst_tc4 = vec![0u8; tc4_pt.len()];
        let tag_tc4 = sym
            .aes128_gcm_encrypt_tls_record(
                &key,
                &iv,
                &tc4_aad,
                &tc4_pt[..59],
                tc4_pt[59],
                &mut dst_tc4,
            )
            .unwrap();
        assert_eq!(dst_tc4, tc4_ct);
        assert_eq!(tag_tc4, tc4_tag);

        // 3. Verify `ZkneSymCrypto::new` (CtBmulGhash non-pipelined) across all Wave 5I lengths!
        const LENGTHS: &[usize] = &[
            0, 1, 15, 16, 17, 63, 64, 1023, 1024, 1025, 1364, 2053, 4096, 8738,
        ];
        for (i, &len) in LENGTHS.iter().enumerate() {
            let pt: Vec<u8> = (0..len).map(|j| ((j * 31 + i * 17) & 0xff) as u8).collect();
            let inner_type = 23u8;
            let aad = [23u8, 0x03, 0x03, ((len + 17) >> 8) as u8, ((len + 17) & 0xff) as u8];
            let mut nonce = iv;
            nonce[11] ^= i as u8;

            let mut ref_buf = pt.clone();
            ref_buf.push(inner_type);
            let ref_tag = sym
                .aes128_gcm_encrypt_in_place(&key, &nonce, &aad, &mut ref_buf)
                .unwrap();

            let mut tx = vec![0xCCu8; 5 + len + 1];
            let got_tag = sym
                .aes128_gcm_encrypt_tls_record(
                    &key,
                    &nonce,
                    &aad,
                    &pt,
                    inner_type,
                    &mut tx[5..],
                )
                .unwrap();
            assert_eq!(&tx[5..], &ref_buf[..], "CtBmul TLS CT mismatch len={len}");
            assert_eq!(got_tag, ref_tag, "CtBmul TLS tag mismatch len={len}");
        }
    }

    #[test]
    fn test_aes128_rekey_and_encrypt_words_into() {
        let key_b = hex("2b7e151628aed2a6abf7158809cf4f3c");
        let key_c1 = hex("000102030405060708090a0b0c0d0e0f");
        let pt_b = hex("3243f6a8885a308d313198a2e0370734");
        let exp_b = hex("3925841d02dc09fbdc118597196a0b32");
        let pt_c1: [u8; 16] = hex("00112233445566778899aabbccddeeff");
        let exp_c1 = hex("69c4e0d86a7b0430d8cdb78070b4c55a");

        let mut aes = Aes128Key::new(&key_b);
        let mut blk = pt_b;
        aes.encrypt_block(&mut blk);
        assert_eq!(blk, exp_b);

        // Rekey in place (`MED-03`) and verify `encrypt_words_into` (`MED-02`)
        aes.rekey(&key_c1);
        let in_words = [
            u32::from_le_bytes(pt_c1[0..4].try_into().unwrap()),
            u32::from_le_bytes(pt_c1[4..8].try_into().unwrap()),
            u32::from_le_bytes(pt_c1[8..12].try_into().unwrap()),
            u32::from_le_bytes(pt_c1[12..16].try_into().unwrap()),
        ];
        let mut out_words = [0u32; 4];
        aes.encrypt_words_into(in_words, &mut out_words);
        let mut out_bytes = [0u8; 16];
        for i in 0..4 {
            out_bytes[i * 4..(i + 1) * 4].copy_from_slice(&out_words[i].to_le_bytes());
        }
        assert_eq!(out_bytes, exp_c1);
    }

    #[test]
    fn test_drbg_reseed_ceiling_enforced_fail_closed_med3() {
        let mut drbg = Aes128CtrDrbg::from_seed_512(&[0x3Cu8; 64]);
        assert_eq!(drbg.reseed_counter(), 1);
        assert!(!drbg.needs_reseed());

        // Advance to exact ceiling: one final chunk succeeds, then DRBG must fail closed.
        drbg.reseed_counter = Aes128CtrDrbg::RESEED_INTERVAL;
        let mut buf = [0xAAu8; 32];
        assert_eq!(drbg.try_fill_random(&mut buf), Ok(()));
        assert!(drbg.needs_reseed());

        // Subsequent calls fail closed via both `try_fill_random` and `RngSource::fill_bytes`.
        assert_eq!(drbg.try_fill_random(&mut buf), Err(CryptoError::HardwareFault));
        assert_eq!(drbg.fill_bytes(&mut buf), Err(CryptoError::HardwareFault));
        assert_eq!(drbg.try_fill_random(&mut []), Err(CryptoError::HardwareFault));

        // Multi-chunk request crossing ceiling mid-call wipes partial prefix and fails closed.
        drbg.reseed_counter = Aes128CtrDrbg::RESEED_INTERVAL;
        let mut big = vec![0x55u8; Aes128CtrDrbg::MAX_GENERATE_BYTES + 32];
        assert_eq!(drbg.try_fill_random(&mut big), Err(CryptoError::HardwareFault));
        assert!(
            big[..Aes128CtrDrbg::MAX_GENERATE_BYTES]
                .iter()
                .all(|&b| b == 0),
            "partial prefix must be zeroized on mid-call reseed exhaustion"
        );

        // Reseeding restores normal operation and resets reseed_counter to 1.
        drbg.reseed_512(&[0xC3u8; 64]);
        assert_eq!(drbg.reseed_counter(), 1);
        assert!(!drbg.needs_reseed());
        assert_eq!(drbg.fill_bytes(&mut buf), Ok(()));
    }

    #[test]
    fn wave23c_eq16_ct_and_sym_batch_hmac_parity() {
        let base = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xAA, 0xBB, 0xCC, 0xDD,
            0xEE, 0xFF,
        ];
        assert_eq!(eq16_ct(&base, &base), 1);
        assert_eq!(eq16_ct(&[0u8; 16], &[0u8; 16]), 1);
        assert_eq!(eq16_ct(&[0xFFu8; 16], &[0xFFu8; 16]), 1);
        // Flip every single bit in 0..128 (including MSB bit 31 of each u32 word).
        for byte in 0..16 {
            for bit in 0..8 {
                let mut mutated = base;
                mutated[byte] ^= 1u8 << bit;
                assert_eq!(eq16_ct(&base, &mutated), 0, "missed flip byte={byte} bit={bit}");
                assert_eq!(eq16_ct(&mutated, &base), 0, "missed flip rev byte={byte} bit={bit}");
            }
        }

        // Verify `SymCrypto::hmac_sha256_batch_same_key` on `ZkneSymCrypto` matches
        // `hmac_sha256_slices` for 0, 1, 2, 3, 4 labels and both 32 B & >64 B keys.
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x23u8; 64]));
        let p0: [&[u8]; 2] = [b"tls13 ", b"c hs traffic"];
        let p1: [&[u8]; 2] = [b"tls13 ", b"s hs traffic"];
        let p2: [&[u8]; 2] = [b"tls13 ", b"derived"];
        let p3: [&[u8]; 3] = [b"tls13 ", b"res master", &[0x01]];
        let all_inputs: [&[&[u8]]; 4] = [&p0, &p1, &p2, &p3];

        for key in [&[0x42u8; 32][..], &[0xA5u8; 131][..]] {
            for n in 0..=4 {
                let mut out = [[0xEEu8; 32]; 4];
                sym.hmac_sha256_batch_same_key(key, &all_inputs[..n], &mut out[..n]);
                for i in 0..n {
                    assert_eq!(
                        out[i],
                        sym.hmac_sha256_slices(key, all_inputs[i]),
                        "batch mismatch key_len={} n={n} i={i}",
                        key.len()
                    );
                }
                for slot in &out[n..] {
                    assert_eq!(*slot, [0xEEu8; 32], "untouched tail must remain unmodified");
                }
            }
        }
    }
}
