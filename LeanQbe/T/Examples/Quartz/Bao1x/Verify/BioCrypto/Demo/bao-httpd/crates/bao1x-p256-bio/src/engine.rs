//! Non-blocking Baochip-1x BIO P-256 ECDSA signing engine implementing BOTH
//! [`bao1x_rram_vault::P256SignEngine`] and [`bao_traits::AsyncP256Sign`].
//!
//! Features:
//! - Supports **4-core** (`1.396 ms`, `716.1 ops/s`), **3-core** (`1.932 ms`, `517.7 ops/s`,
//!   leaving Core 3 free), and **1-core split** (`mul_base` + `online_s`) BIO topologies.
//! - Zero heap allocations (`#![no_std]` fixed-size job ring, bounded queue shedding with
//!   `CryptoError::QueueFull`).
//! - Constant-time RFC 6979 HMAC-SHA256 deterministic nonces (plus optional §3.6 TRNG hedging).
//! - Constant-time low-S normalization (`s <= floor(n / 2)`) and automatic RFC 6979 step h.3
//!   retry if `r == 0 || s == 0`.
//! - IMEM program caching: loads firmware once and uses ~1 us same-program core restarts for
//!   subsequent signatures.
//! - Secret zeroization on completion, cancellation, and `Drop`.

use core::mem::MaybeUninit;
use core::ptr::addr_of_mut;

pub use crate::blobs::LoadedBioP256Program;
use crate::blobs::BioP256KernelMode;
use crate::hal::{BIO_IMEM_WORDS, BioP256Transport};
use crate::rfc6979::{
    HedgeDrbg, P256_R_MOD_N_LE, P256_R2_MOD_N_LE, Rfc6979Drbg, ScalarCheck, be_bytes_to_le_words,
    classify_scalar_le, hot_zeroize_u32s, is_valid_scalar_be, le_words_to_be_bytes, mont_mul_n_le,
    normalize_low_s_le, precompute_rfc6979_step_d_block0_into, sign_online_masked_le,
    write_be_bytes_as_le_words,
};
use bao_traits::{AsyncP256Sign, CryptoError, CryptoPoll, JobId};
use bao1x_rram_vault::{P256SignEngine, SwP256Signer};
use p256::ecdsa::{SigningKey, VerifyingKey};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::{Zeroize, Zeroizing};

/// Capacity of the precomputed single-use hedged ECDSA P-256 nonce pool (`16 × 64 B = 1,024 B`).
pub const NONCE_POOL_CAP: usize = 16;

/// Maximum RFC 6979 retry attempts if `r == 0` or `s == 0` (probability `~2^-256` per attempt).
const MAX_RFC6979_RETRIES: u8 = 4;

/// Default bounded poll/hang watchdog limit per BIO hardware operation (`XAUD-04-02`).
///
/// Even the slowest 1-core `mul_base` kernel completes in `6.07 ms` (`4,250,358` BIO cycles @ 700 MHz);
/// `2_000_000` polls provides >30× margin on tight bare-metal APB loops while guaranteeing a hung
/// BIO job always recovers cleanly with `CryptoError::HardwareFault` instead of wedging forever.
pub const BIO_OP_MAX_POLLS: u32 = 2_000_000;

/// Runtime telemetry counters for [`BioP256SignEngine`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct BioP256Stats {
    pub signs_completed: u64,
    pub low_s_normalized: u64,
    pub rfc6979_retries: u64,
    pub imem_loads: u64,
    pub same_prog_restarts: u64,
    pub queue_shed: u64,
    pub pool_hits: u64,
    pub pool_misses: u64,
    pub pool_refills: u64,
    pub last_total_cycles: u32,
    pub last_phase1_cycles: u32,
    pub last_phase2_cycles: u32,
    pub last_r_cycles: u32,
    pub last_online_s_cycles: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotState {
    Empty,
    Queued {
        digest: [u8; 32],
        extra_entropy: Option<[u8; 32]>,
        allow_pool: bool,
    },
    Running {
        digest: [u8; 32],
    },
    Completed(Result<[u8; 64], CryptoError>),
}

/// Compact `72 B` job slot (`Helium #100 P1`: down from flat `136 B` -> `-2,560 B` `.bss` on `MAX_JOBS=40`),
/// overlapping mutually exclusive input (`digest` + `extra_entropy`) and output (`Completed(sig)`)
/// payloads while explicitly volatile-zeroizing inputs in place before every state overwrite.
#[derive(Clone, Copy)]
struct SignSlot {
    id: JobId,
    state: SlotState,
}

impl SignSlot {
    const EMPTY: Self = Self {
        id: JobId(0),
        state: SlotState::Empty,
    };

    #[inline]
    const fn is_empty(&self) -> bool {
        matches!(self.state, SlotState::Empty)
    }

    #[inline]
    const fn is_queued(&self) -> bool {
        matches!(self.state, SlotState::Queued { .. })
    }

    #[inline]
    const fn is_running(&self) -> bool {
        matches!(self.state, SlotState::Running { .. })
    }

    #[inline]
    fn digest(&self) -> Option<&[u8; 32]> {
        match &self.state {
            SlotState::Queued { digest, .. } | SlotState::Running { digest, .. } => Some(digest),
            SlotState::Empty | SlotState::Completed(_) => None,
        }
    }

    fn wipe_inputs(&mut self) {
        match &mut self.state {
            SlotState::Queued {
                digest,
                extra_entropy,
                allow_pool,
            } => {
                digest.zeroize();
                if let Some(e) = extra_entropy.as_mut() {
                    e.zeroize();
                }
                *extra_entropy = None;
                *allow_pool = false;
            }
            SlotState::Running { digest } => {
                digest.zeroize();
            }
            SlotState::Empty | SlotState::Completed(_) => {}
        }
    }

    fn wipe(&mut self) {
        self.wipe_inputs();
        if let SlotState::Completed(Ok(ref mut sig)) = self.state {
            sig.zeroize();
        }
        self.id = JobId(0);
        self.state = SlotState::Empty;
    }
}

/// Single-use precomputed hedged ECDSA P-256 nonce entry `(r, k^-1 * R mod n)`.
///
/// Intentionally non-`Copy` and non-`Clone` to make accidental nonce duplication structurally
/// impossible. Stored inline inside [`BioP256SignEngine`] (`.bss`) so panic/reboot scrubbers
/// automatically wipe the entire pool.
struct NoncePoolEntry {
    r_le: [u32; 8],
    k_inv_m_le: [u32; 8],
}

impl NoncePoolEntry {
    const EMPTY: Self = Self {
        r_le: [0u32; 8],
        k_inv_m_le: [0u32; 8],
    };

    #[inline(always)]
    fn zeroize_volatile(&mut self) {
        hot_zeroize_u32s(&mut self.r_le);
        hot_zeroize_u32s(&mut self.k_inv_m_le);
    }
}

impl Drop for NoncePoolEntry {
    fn drop(&mut self) {
        self.zeroize_volatile();
    }
}

/// Zeroize-on-drop 8-word LE secret scalar wrapper (avoids E0509 on `ActiveJob` destructuring
/// while guaranteeing `k_le` in `HwStage::PoolRefill` and `prepared_k_le` are always
/// volatile-zeroized on drop or clear).
struct SecretWords8([u32; 8]);

impl SecretWords8 {
    const ZERO: Self = Self([0u32; 8]);

    #[inline(always)]
    fn zeroize_volatile(&mut self) {
        hot_zeroize_u32s(&mut self.0);
    }
}

impl Drop for SecretWords8 {
    fn drop(&mut self) {
        self.zeroize_volatile();
    }
}

/// Stage-specific payload for an in-flight BIO hardware operation.
enum HwStage {
    FullMultiCore,
    PoolRefill {
        k_le: SecretWords8,
    },
}

/// Active BIO hardware operation state (`MED-8B-1`: `Rfc6979Drbg` lives in-place on
/// `BioP256SignEngine::active_drbg`, never moved via `Option::take()`!).
struct ActiveJob {
    slot_idx: usize,
    retries_left: u8,
    /// `true` iff `self.active_drbg` is already seeded for this job (`false` on `Wave 22A`
    /// fast-path dispatch from `prepared_k_le`, where `active_drbg` is lazily re-seeded only
    /// on a `~2^-256` `r == 0 || s == 0` retry).
    drbg_seeded: bool,
    /// `true` iff this job was submitted with non-`None` RFC 6979 §3.6 hedging entropy.
    was_hedged: bool,
    polls: u32,
    stage: HwStage,
}

/// Non-blocking Baochip-1x BIO P-256 ECDSA signing engine.
///
/// Implements both [`bao1x_rram_vault::P256SignEngine`] and [`bao_traits::AsyncP256Sign`], so it
/// drops directly into [`bao1x_rram_vault::PluggableP256Signer`], `tls-slim`, `tls-rustls`,
/// `acme-min`, and `bao-server` with zero caller changes!
///
/// For production use, construct via [`Self::new_hedged`] (with 32 bytes from the hardware
/// CSPRNG) so every signature mixes message hash + private key + fresh 32-byte hedging entropy
/// via RFC 6979 §3.6 (BoringSSL-style fault-injection hardening, `PRO-09-3`).
pub struct BioP256SignEngine<T: BioP256Transport, const MAX_JOBS: usize = 16> {
    transport: T,
    mode: BioP256KernelMode,
    loaded: LoadedBioP256Program,
    /// Sticky fail-closed latch (`Helium #97 MED-2`): set if a BIO SRAM/stack-tail scrub fails
    /// (e.g. a core refused to halt before APB IMEM zeroing). Blocks all further signing until
    /// [`Self::recover_from_scrub_fault`] completes a full `init()` + full SRAM scrub.
    scrub_failed: bool,
    priv_be: [u8; 32],
    priv_le_words: [u32; 8],
    /// Private key in Montgomery form `d * R mod n`, precomputed once in `init_in_place`.
    d_m_le: [u32; 8],
    step_d_block0_state: [u32; 8],
    pub_sec1: [u8; 65],
    hedge: Option<HedgeDrbg>,
    /// Dedicated domain-separated HMAC key for precomputed nonce-pool derivation (`RT-05`),
    /// derived from `hedge_seed` and completely decoupled from `self.priv_be`.
    pool_hmac_key: [u8; 32],
    /// Inline FIFO ring of single-use precomputed nonces `(r, k^-1 * R mod n)`.
    nonce_pool: [NoncePoolEntry; NONCE_POOL_CAP],
    pool_valid_mask: u16,
    pool_head: u8,
    pool_len: u8,
    refill_seq: u64,
    next_id: u32,
    slots: [SignSlot; MAX_JOBS],
    pending_ring: [u8; MAX_JOBS],
    pending_head: usize,
    pending_tail: usize,
    pending_len: usize,
    active: Option<ActiveJob>,
    /// In-place RFC 6979 DRBG (`MED-8B-1`): initialized via `init_in_place` and scrubbed in place
    /// via `zeroize()` on completion, error, cancel, and `Drop` — never moved via `Option::take()`.
    active_drbg: Rfc6979Drbg,
    /// Single precomputed next-job nonce cache (`Wave 22A`, `+40 B` on RV32): overlaps 17 SW
    /// SHA-256 compressions (~150 us) for the head queued slot with an active BIO scalar multiply.
    prepared_slot: Option<usize>,
    prepared_k_le: SecretWords8,
    max_op_polls: u32,
    stats: BioP256Stats,
}

impl<T: BioP256Transport, const MAX_JOBS: usize> Drop for BioP256SignEngine<T, MAX_JOBS> {
    fn drop(&mut self) {
        // XAUD-01-M03: Stop only the cores owned by this engine (`self.mode.core_mask()`),
        // clear FIFOs/events, and scrub their 4 KiB BIO SRAM banks so zero residual `d`/`k`/`k^-1`
        // can survive drop without halting Core 3 in `StaticThreePlusOne` mode.
        self.halt_and_scrub_full(self.mode.core_mask());
        self.priv_be.zeroize();
        self.priv_le_words.zeroize();
        self.d_m_le.zeroize();
        self.step_d_block0_state.zeroize();
        self.pool_hmac_key.zeroize();
        self.wipe_nonce_pool();
        self.clear_prepared_k();
        self.hedge = None;
        if let Some(job) = self.active.as_mut() {
            if let HwStage::PoolRefill { k_le } = &mut job.stage {
                k_le.zeroize_volatile();
            }
        }
        self.active = None;
        self.active_drbg.zeroize();
        for slot in &mut self.slots {
            slot.wipe();
        }
    }
}

impl<T: BioP256Transport, const MAX_JOBS: usize> BioP256SignEngine<T, MAX_JOBS> {
    /// Construct a BIO P-256 signing engine directly in place inside `dst` (`Helium #100 P0`),
    /// eliminating multi-KiB stack temporaries when placing `BioP256SignEngine` in a static `.bss`
    /// slot via [`bao1x_boot_rt::StaticSlot::claim_uninit`].
    ///
    /// Pass `hedge_seed = Some(&seed_32b)` for production BoringSSL-style hedged ECDSA nonces
    /// (`PRO-09-3`), or `None` for deterministic RFC 6979 KAT mode.
    pub fn init_in_place<'a>(
        dst: &'a mut MaybeUninit<Self>,
        mut transport: T,
        secret_be: &[u8; 32],
        mode: BioP256KernelMode,
        hedge_seed: Option<&[u8; 32]>,
    ) -> Result<&'a mut Self, CryptoError> {
        if MAX_JOBS == 0 || MAX_JOBS > 255 || !is_valid_scalar_be(secret_be) {
            return Err(CryptoError::InvalidInput);
        }
        // Validate availability of the requested embedded firmware blobs at construction time.
        if mode.initial_program().core_mask_and_bins().is_none() {
            return Err(CryptoError::InvalidInput);
        }

        // Derive uncompressed SEC1 public key (`0x04 || X(32) || Y(32)`) once at boot.
        let signing_key =
            SigningKey::from_bytes(secret_be.into()).map_err(|_| CryptoError::InvalidInput)?;
        let verifying_key = VerifyingKey::from(&signing_key);
        let encoded = verifying_key.to_encoded_point(false);
        let bytes = encoded.as_bytes();
        if bytes.len() != 65 || bytes[0] != 0x04 {
            return Err(CryptoError::HardwareFault);
        }
        let mut pub_sec1 = [0u8; 65];
        pub_sec1.copy_from_slice(bytes);
        drop(signing_key);

        transport.init(mode.core_mask())?;

        let ptr = dst.as_mut_ptr();
        // SAFETY: `dst` provides exclusive, properly aligned uninitialized storage for `Self`.
        // Every single field of `BioP256SignEngine` is initialized via `ptr::write` before calling
        // `dst.assume_init_mut()`, with zero large stack temporaries.
        unsafe {
            addr_of_mut!((*ptr).transport).write(transport);
            addr_of_mut!((*ptr).mode).write(mode);
            addr_of_mut!((*ptr).loaded).write(LoadedBioP256Program::None);
            addr_of_mut!((*ptr).scrub_failed).write(false);
            addr_of_mut!((*ptr).priv_be).write(*secret_be);
            let mut priv_le = be_bytes_to_le_words(secret_be);
            let mut d_m_le = mont_mul_n_le(&priv_le, &P256_R2_MOD_N_LE);
            addr_of_mut!((*ptr).priv_le_words).write(priv_le);
            addr_of_mut!((*ptr).d_m_le).write(d_m_le);
            priv_le.zeroize();
            d_m_le.zeroize();
            let step_d_ptr = addr_of_mut!((*ptr).step_d_block0_state);
            step_d_ptr.write([0u32; 8]);
            precompute_rfc6979_step_d_block0_into(secret_be, &mut *step_d_ptr);
            addr_of_mut!((*ptr).pub_sec1).write(pub_sec1);
            addr_of_mut!((*ptr).hedge).write(hedge_seed.map(HedgeDrbg::new));
            let mut pool_key = match hedge_seed {
                Some(seed) => bao_traits::sha256::sha256_slices(&[b"BAO-POOL-HMAC-v2", seed]),
                None => [0u8; 32],
            };
            addr_of_mut!((*ptr).pool_hmac_key).write(pool_key);
            pool_key.zeroize();
            let pool_base = addr_of_mut!((*ptr).nonce_pool) as *mut NoncePoolEntry;
            for i in 0..NONCE_POOL_CAP {
                pool_base.add(i).write(NoncePoolEntry::EMPTY);
            }
            addr_of_mut!((*ptr).pool_valid_mask).write(0);
            addr_of_mut!((*ptr).pool_head).write(0);
            addr_of_mut!((*ptr).pool_len).write(0);
            addr_of_mut!((*ptr).refill_seq).write(0);
            addr_of_mut!((*ptr).next_id).write(1);
            let slots_base = addr_of_mut!((*ptr).slots) as *mut SignSlot;
            for i in 0..MAX_JOBS {
                slots_base.add(i).write(SignSlot::EMPTY);
            }
            let ring_base = addr_of_mut!((*ptr).pending_ring) as *mut u8;
            for i in 0..MAX_JOBS {
                ring_base.add(i).write(0u8);
            }
            addr_of_mut!((*ptr).pending_head).write(0);
            addr_of_mut!((*ptr).pending_tail).write(0);
            addr_of_mut!((*ptr).pending_len).write(0);
            addr_of_mut!((*ptr).active).write(None);
            addr_of_mut!((*ptr).active_drbg).write(Rfc6979Drbg::empty());
            addr_of_mut!((*ptr).prepared_slot).write(None);
            addr_of_mut!((*ptr).prepared_k_le).write(SecretWords8::ZERO);
            addr_of_mut!((*ptr).max_op_polls).write(BIO_OP_MAX_POLLS);
            addr_of_mut!((*ptr).stats).write(BioP256Stats::default());
            Ok(dst.assume_init_mut())
        }
    }

    /// Construct a production BIO P-256 signing engine with **BoringSSL-style hedged ECDSA nonces**
    /// (`PRO-09-3`).
    ///
    /// `hedge_seed` MUST be 32 fresh bytes from the device's boot-seeded CSPRNG (`Aes128CtrDrbg`).
    /// Every subsequent [`P256SignEngine::submit_sign`] / [`AsyncP256Sign::submit_p256_sign`] call
    /// automatically mixes fresh ratcheted 32-byte entropy into RFC 6979 §3.6 nonce derivation.
    pub fn new_hedged(
        transport: T,
        secret_be: &[u8; 32],
        mode: BioP256KernelMode,
        hedge_seed: &[u8; 32],
    ) -> Result<Self, CryptoError> {
        let mut slot = MaybeUninit::uninit();
        Self::init_in_place(&mut slot, transport, secret_be, mode, Some(hedge_seed))?;
        // SAFETY: `init_in_place` succeeded and initialized all fields of `slot`.
        Ok(unsafe { slot.assume_init() })
    }

    /// Construct a BIO P-256 signing engine from a raw 32-byte big-endian private key
    /// `d` (`1 <= d < n`) and initialize the BIO-BDMA transport for `mode`.
    ///
    /// Note: starts in deterministic RFC 6979 mode (useful for KAT self-tests). For production
    /// signing, prefer [`Self::new_hedged`] or arm hedging via [`Self::reseed_hedge`].
    pub fn new(
        transport: T,
        secret_be: &[u8; 32],
        mode: BioP256KernelMode,
    ) -> Result<Self, CryptoError> {
        let mut slot = MaybeUninit::uninit();
        Self::init_in_place(&mut slot, transport, secret_be, mode, None)?;
        // SAFETY: `init_in_place` succeeded and initialized all fields of `slot`.
        Ok(unsafe { slot.assume_init() })
    }

    /// Returns `true` if a prior BIO SRAM scrub failed and the engine is latched fail-closed
    /// (`Helium #97 MED-2`).
    #[inline]
    pub const fn is_scrub_failed(&self) -> bool {
        self.scrub_failed
    }

    /// Attempt to recover from a latched [`Self::is_scrub_failed`] fault (`Helium #97 MED-2`) by
    /// re-running full `transport.init()` and confirming a full BIO SRAM scrub succeeds.
    pub fn recover_from_scrub_fault(&mut self) -> Result<(), CryptoError> {
        let mask = self.mode.core_mask();
        self.wipe_nonce_pool();
        self.clear_prepared_k();
        self.invalidate_loaded_program();
        self.transport.init(mask)?;
        if !self.transport.scrub_bio_full_sram(mask) {
            self.scrub_failed = true;
            self.wipe_nonce_pool();
            self.clear_prepared_k();
            return Err(CryptoError::HardwareFault);
        }
        self.loaded = LoadedBioP256Program::None;
        self.scrub_failed = false;
        Ok(())
    }

    /// Configured bounded poll watchdog limit per BIO operation (`XAUD-04-02`).
    #[inline]
    pub const fn max_op_polls(&self) -> u32 {
        self.max_op_polls
    }

    /// Override the bounded poll watchdog limit per BIO operation (clamped to `>= 1`).
    #[inline]
    pub fn set_max_op_polls(&mut self, max_polls: u32) {
        self.max_op_polls = max_polls.max(1);
    }

    /// Arm (if unhedged) or mix fresh 32-byte CSPRNG entropy into the internal hedging DRBG.
    ///
    /// Unconditionally wipes any precomputed pooled nonces (and aborts any in-flight idle pool
    /// refill) so post-reseed signatures strictly depend on the newly mixed entropy.
    pub fn reseed_hedge(&mut self, entropy: &[u8; 32]) {
        self.wipe_nonce_pool();
        self.clear_prepared_k();
        let mut aborted_refill = false;
        if let Some(job) = self.active.as_mut() {
            if let HwStage::PoolRefill { k_le } = &mut job.stage {
                k_le.zeroize_volatile();
                self.active = None;
                self.halt_and_scrub_full(self.mode.core_mask());
                aborted_refill = true;
            }
        }
        let was_hedged = self.hedge.is_some();
        match self.hedge {
            Some(ref mut h) => h.reseed(entropy),
            None => self.hedge = Some(HedgeDrbg::new(entropy)),
        }
        let mut next_pool_key = if was_hedged {
            bao_traits::sha256::sha256_slices(&[
                b"BAO-POOL-HMAC-v2",
                &self.pool_hmac_key,
                entropy,
            ])
        } else {
            bao_traits::sha256::sha256_slices(&[b"BAO-POOL-HMAC-v2", entropy])
        };
        self.pool_hmac_key = next_pool_key;
        next_pool_key.zeroize();
        // Refresh queued engine-hedged slots (`allow_pool: true`) with post-reseed entropy so no
        // queued hedged job can ever derive or reuse a stale pre-reseed nonce `k_le`.
        if let Some(ref mut h) = self.hedge {
            for slot in &mut self.slots {
                if let SlotState::Queued {
                    digest,
                    extra_entropy,
                    allow_pool: true,
                } = &mut slot.state
                {
                    if let Some(old) = extra_entropy.as_mut() {
                        old.zeroize();
                    }
                    let mut fresh = h.next_entropy(digest);
                    if let Some(dst) = extra_entropy.as_mut() {
                        dst.copy_from_slice(&fresh);
                    } else {
                        *extra_entropy = Some(fresh);
                    }
                    fresh.zeroize();
                }
            }
        }
        if aborted_refill {
            // `Helium #116 LOW-03`: immediately dispatch any queued signing job behind the aborted
            // `PoolRefill` so callers never observe a stale `is_idle() == true`.
            self.try_dispatch_next();
        }
    }

    /// Number of valid single-use precomputed nonces currently available in the pool (`0..=16`).
    #[inline]
    pub const fn nonce_pool_len(&self) -> usize {
        self.pool_len as usize
    }

    /// Unconditionally clear the precomputed next-job nonce cache and volatile-zeroize
    /// `self.prepared_k_le` (`Wave 22A`).
    #[inline]
    fn clear_prepared_k(&mut self) {
        self.prepared_slot = None;
        self.prepared_k_le.zeroize_volatile();
    }

    /// Overlap RFC 6979 / hedged `k_le` derivation for the next queued multi-core job with an
    /// active BIO hardware scalar multiply (`Wave 22A`), hiding ~150 us of 17 SW SHA-256
    /// compressions inside BIO's ~1,932 us active execution window.
    fn prepare_next_pending_k(&mut self) {
        if self.scrub_failed
            || self.active.is_none()
            || self.prepared_slot.is_some()
            || self.pending_len == 0
        {
            return;
        }
        let slot_idx = self.pending_ring[self.pending_head] as usize;
        if slot_idx >= MAX_JOBS {
            return;
        }
        let SlotState::Queued {
            digest,
            extra_entropy,
            ..
        } = &self.slots[slot_idx].state
        else {
            return;
        };
        // `Helium #121 LOW-1`: skip caching `prepared_k_le` when an unhedged engine
        // (`self.hedge.is_none()`) receives per-call `submit_sign_with_entropy`
        // (`extra_entropy.is_some()`), preserving exact RFC 6979 §3.6 step h.3 on retry.
        if extra_entropy.is_some() && self.hedge.is_none() {
            return;
        }

        let mut drbg = Rfc6979Drbg::empty();
        drbg.init_in_place(
            Some(&self.step_d_block0_state),
            &self.priv_be,
            digest,
            extra_entropy.as_ref(),
        );
        let mut k_be = drbg.next_k();
        drbg.zeroize();
        write_be_bytes_as_le_words(&k_be, &mut self.prepared_k_le.0);
        k_be.zeroize();
        self.prepared_slot = Some(slot_idx);
    }

    /// Unconditionally volatile-zeroize all entries in the precomputed nonce pool and reset
    /// pool metadata to empty.
    pub fn wipe_nonce_pool(&mut self) {
        for entry in &mut self.nonce_pool {
            entry.zeroize_volatile();
        }
        self.pool_valid_mask = 0;
        self.pool_head = 0;
        self.pool_len = 0;
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }

    /// Start one asynchronous idle BIO nonce-pool refill using the unmodified 3-core/4-core
    /// ECDSA kernel with `d = 0, z = R mod n` so BIO computes `(r, k^-1 * R mod n)` without
    /// private key `d` ever entering BIO SRAM!
    ///
    /// Returns `true` iff a background refill job was launched. Never invoked spontaneously by
    /// [`Self::tick`]; callers invoke this explicitly when BIO is free to coordinate cleanly with
    /// sibling BIO users (e.g. ML-KEM-768).
    pub fn try_start_idle_refill(&mut self) -> bool {
        if self.pending_len != 0 {
            return false;
        }
        self.try_start_priority_refill()
    }

    /// Start one asynchronous BIO nonce-pool refill even while HTTPS direct-sign jobs are queued
    /// (`self.pending_len > 0`), used for fair Port-22 SSH host signing turn-taking so SSH never
    /// starves behind a sustained 300+ HS/s Port-443 TLS burst (`Wave 27b`).
    pub fn try_start_priority_refill(&mut self) -> bool {
        if self.scrub_failed
            || self.active.is_some()
            || usize::from(self.pool_len) >= NONCE_POOL_CAP
        {
            return false;
        }
        let Some(ref mut hedge) = self.hedge else {
            return false;
        };

        let seq = self.refill_seq;
        self.refill_seq = self.refill_seq.wrapping_add(1);
        let mut k_be = hedge.derive_pool_nonce_k(&self.pool_hmac_key, seq);
        let mut k_le = be_bytes_to_le_words(&k_be);
        k_be.zeroize();

        let mask = self.mode.core_mask();
        let prog = self.mode.initial_program();
        let zero_d = [0u32; 8];
        // Push FIFO1 (`d = 0`) and FIFO2 (`z = R mod n`) BEFORE FIFO0 (`k`), matching the
        // zero-stall multi-core BIO launch order while keeping private key `d` completely off BIO.
        let res = self
            .ensure_program_loaded(prog)
            .and_then(|()| self.transport.restart_cores(mask))
            .and_then(|()| self.transport.push_fifo_words(1, &zero_d))
            .and_then(|()| self.transport.push_fifo_words(2, &P256_R_MOD_N_LE))
            .and_then(|()| self.transport.push_fifo_words(0, &k_le));

        match res {
            Ok(()) => {
                let secret_k = SecretWords8(k_le);
                k_le.zeroize();
                self.active = Some(ActiveJob {
                    slot_idx: usize::MAX,
                    retries_left: 0,
                    drbg_seeded: false,
                    was_hedged: false,
                    polls: 0,
                    stage: HwStage::PoolRefill { k_le: secret_k },
                });
                true
            }
            Err(_) => {
                k_le.zeroize();
                self.halt_and_scrub_full(mask);
                false
            }
        }
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_pool_slot_is_zeroed(&self, idx: usize) -> bool {
        self.nonce_pool[idx].r_le == [0u32; 8] && self.nonce_pool[idx].k_inv_m_le == [0u32; 8]
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_pool_all_zeroed(&self) -> bool {
        self.pool_valid_mask == 0
            && self.pool_len == 0
            && (0..NONCE_POOL_CAP).all(|i| self.debug_pool_slot_is_zeroed(i))
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_pool_valid_mask(&self) -> u16 {
        self.pool_valid_mask
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_pool_head(&self) -> u8 {
        self.pool_head
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_pool_slot_words(&self, idx: usize) -> ([u32; 8], [u32; 8]) {
        (self.nonce_pool[idx].r_le, self.nonce_pool[idx].k_inv_m_le)
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_prepared_slot(&self) -> Option<usize> {
        self.prepared_slot
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_prepared_k_words(&self) -> [u32; 8] {
        self.prepared_k_le.0
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn debug_prepared_is_zeroed(&self) -> bool {
        self.prepared_slot.is_none() && self.prepared_k_le.0 == [0u32; 8]
    }

    /// Returns `true` if automatic RFC 6979 §3.6 nonce hedging is armed for trait `submit_sign` calls.
    #[inline]
    pub const fn is_hedged(&self) -> bool {
        self.hedge.is_some()
    }

    /// Configured BIO kernel topology (`FourCore`, `ThreeCore`, or `OneCoreSplit`).
    #[inline]
    pub const fn mode(&self) -> BioP256KernelMode {
        self.mode
    }

    /// Currently resident firmware image in BIO IMEM.
    #[inline]
    pub const fn loaded_program(&self) -> LoadedBioP256Program {
        self.loaded
    }

    /// Returns `true` when no BIO P-256 hardware operation is currently in flight (`NEON23-P256-01`).
    #[inline]
    pub const fn is_idle(&self) -> bool {
        self.active.is_none()
    }

    /// Invalidate the cached resident IMEM program state (`Helium #59 MED-02` / `NEON23-P256-01`).
    ///
    /// Invoke after another driver (e.g. `Bio3Mlkem768Driver::encaps()`) overwrites or scrubs
    /// `IMEM0..2` so the next P-256 sign reloads its BIO firmware before restarting cores.
    /// If a BIO signing job is currently active, fails closed: scrubs any in-flight 1-core
    /// secret scalar, halts and full-scrubs owned BIO cores, clears `self.active`, and completes
    /// the active slot with `Err(CryptoError::HardwareFault)`.
    pub fn invalidate_loaded_program(&mut self) {
        self.loaded = LoadedBioP256Program::None;
        self.clear_prepared_k();
        if let Some(job) = self.active.as_mut() {
            let slot_idx = job.slot_idx;
            match &mut job.stage {
                HwStage::FullMultiCore => {}
                HwStage::PoolRefill { k_le } => k_le.zeroize_volatile(),
            }
            self.active = None;
            self.halt_and_scrub_full(self.mode.core_mask());
            if slot_idx < MAX_JOBS {
                self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
            }
        }
    }

    /// Live telemetry snapshot (signatures completed, cycle breakdown, IMEM reload count, etc.).
    #[inline]
    pub const fn stats(&self) -> BioP256Stats {
        self.stats
    }

    /// Inspect underlying BIO transport.
    #[inline]
    pub fn transport(&self) -> &T {
        &self.transport
    }

    /// Mutably borrow underlying BIO transport (e.g. for custom host harnesses).
    ///
    /// Calls [`Self::invalidate_loaded_program`] (`PRO-08-08` / `NEON27-P256-03`) so any
    /// in-flight BIO signing job fails closed (halted & scrubbed) and subsequent launches
    /// reload IMEM cleanly if the caller modifies BIO hardware directly.
    #[inline]
    pub fn transport_mut(&mut self) -> &mut T {
        self.invalidate_loaded_program();
        &mut self.transport
    }

    /// Strongly-typed hedged submission: mixes `digest` + private key + fresh 32-byte
    /// `extra_entropy` via RFC 6979 §3.6 (BoringSSL-style nonce hedging, `PRO-09-3`).
    #[inline]
    pub fn submit_sign_with_entropy(
        &mut self,
        digest: &[u8; 32],
        extra_entropy: &[u8; 32],
    ) -> Result<JobId, CryptoError> {
        self.submit_sign_hedged(digest, Some(extra_entropy))
    }

    /// Submit a 32-byte digest with optional RFC 6979 §3.6 additional entropy (`extra_entropy`,
    /// e.g. 32 bytes from Baochip's CSPRNG) for fault-injection hedging.
    ///
    /// Pass `Some(&entropy_32b)` for production hedged signing, or `None` explicitly for
    /// deterministic RFC 6979 KAT verification.
    pub fn submit_sign_hedged(
        &mut self,
        digest: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
    ) -> Result<JobId, CryptoError> {
        self.tick();
        self.enqueue_sign_slot(digest, extra_entropy, false)
    }

    fn enqueue_sign_slot(
        &mut self,
        digest: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
        allow_pool: bool,
    ) -> Result<JobId, CryptoError> {
        if self.scrub_failed {
            return Err(CryptoError::HardwareFault);
        }
        let Some(slot_idx) = self.slots.iter().position(SignSlot::is_empty) else {
            self.stats.queue_shed = self.stats.queue_shed.saturating_add(1);
            return Err(CryptoError::QueueFull);
        };
        if self.pending_len >= MAX_JOBS {
            self.compact_pending();
        }
        if self.pending_len >= MAX_JOBS {
            self.stats.queue_shed = self.stats.queue_shed.saturating_add(1);
            return Err(CryptoError::QueueFull);
        }

        let id = self.alloc_job_id(slot_idx);
        // PRO-08-08: Write fields directly in place to avoid a transient stack copy of `extra_entropy`.
        let slot = &mut self.slots[slot_idx];
        slot.id = id;
        slot.state = SlotState::Queued {
            digest: [0u8; 32],
            extra_entropy: extra_entropy.map(|_| [0u8; 32]),
            allow_pool,
        };
        if let SlotState::Queued {
            digest: dst_digest,
            extra_entropy: dst_entropy,
            ..
        } = &mut slot.state
        {
            dst_digest.copy_from_slice(digest);
            if let (Some(dst), Some(src)) = (dst_entropy.as_mut(), extra_entropy) {
                dst.copy_from_slice(src);
            }
        }
        self.push_pending(slot_idx);
        self.try_dispatch_next();
        self.prepare_next_pending_k();
        Ok(id)
    }

    /// Atomically consume one precomputed `(r_le, k_inv_m_le)` entry from the nonce pool and
    /// volatile-zeroize its pool slot BEFORE returning it to the online signer.
    ///
    /// Consumed entries are NEVER re-inserted on any subsequent failure or `s == 0` rejection.
    #[inline(always)]
    fn pop_and_wipe_nonce(&mut self) -> Option<([u32; 8], [u32; 8])> {
        if self.pool_len == 0 {
            return None;
        }
        let idx = usize::from(self.pool_head) % NONCE_POOL_CAP;
        let bit = 1u16 << idx;
        let valid = (self.pool_valid_mask & bit) != 0;

        self.pool_valid_mask &= !bit;
        self.pool_head = ((idx + 1) % NONCE_POOL_CAP) as u8;
        self.pool_len = self.pool_len.saturating_sub(1);

        if !valid {
            self.nonce_pool[idx].zeroize_volatile();
            return None;
        }

        let r_le = self.nonce_pool[idx].r_le;
        let k_inv_m_le = self.nonce_pool[idx].k_inv_m_le;
        self.nonce_pool[idx].zeroize_volatile();
        Some((r_le, k_inv_m_le))
    }

    /// Precompute the Montgomery-domain scalar `d_m_le = d * R mod n` and uncompressed SEC1
    /// public key (`0x04 || X || Y`) for an independent P-256 private scalar (e.g. `KeyVaultSlot::SshHost`),
    /// enabling `~25 us` key-isolated pooled signing via [`BioP256SignEngine::try_sign_from_pool_with_key`].
    pub fn precompute_external_key_be(
        secret_be: &[u8; 32],
    ) -> Result<([u32; 8], [u8; 65]), CryptoError> {
        if !is_valid_scalar_be(secret_be) {
            return Err(CryptoError::InvalidInput);
        }
        let signing_key =
            SigningKey::from_bytes(secret_be.into()).map_err(|_| CryptoError::InvalidInput)?;
        let encoded = signing_key.verifying_key().to_encoded_point(false);
        let bytes = encoded.as_bytes();
        if bytes.len() != 65 || bytes[0] != 0x04 {
            return Err(CryptoError::InvalidInput);
        }
        let mut pub_sec1 = [0u8; 65];
        pub_sec1.copy_from_slice(bytes);
        drop(signing_key);

        let mut priv_le = be_bytes_to_le_words(secret_be);
        let d_m_le = mont_mul_n_le(&priv_le, &P256_R2_MOD_N_LE);
        priv_le.zeroize();
        Ok((d_m_le, pub_sec1))
    }

    /// Consume one precomputed nonce from the pool and finalize an ECDSA P-256 signature on CPU
    /// in `~25 us` using DPA-masked 3-mul Montgomery arithmetic with an external Montgomery-domain
    /// key `d_m_le` (never sharing or exposing `self.d_m_le`, running 100% from `.sram_hot`).
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    pub fn try_sign_from_pool_with_key(
        &mut self,
        d_m_le: &[u32; 8],
        digest: &[u8; 32],
    ) -> Option<[u8; 64]> {
        if self.scrub_failed {
            self.wipe_nonce_pool();
            return None;
        }
        let (mut r_le, mut k_inv_m_le) = self.pop_and_wipe_nonce()?;
        let mut z_le = be_bytes_to_le_words(digest);
        let res = sign_online_masked_le(&z_le, d_m_le, &r_le, &k_inv_m_le);
        hot_zeroize_u32s(&mut z_le);
        hot_zeroize_u32s(&mut r_le);
        hot_zeroize_u32s(&mut k_inv_m_le);

        let (sig, was_high) = res?;
        let next_low_s = self.stats.low_s_normalized.saturating_add(1);
        self.stats.low_s_normalized = u64::conditional_select(
            &self.stats.low_s_normalized,
            &next_low_s,
            Choice::from(was_high as u8),
        );
        self.stats.signs_completed = self.stats.signs_completed.saturating_add(1);
        self.stats.pool_hits = self.stats.pool_hits.saturating_add(1);
        Some(sig)
    }

    /// Consume one precomputed nonce from the pool and finalize an ECDSA P-256 signature on CPU
    /// in `~25 us` using DPA-masked 3-mul Montgomery arithmetic, running 100% from `.sram_hot`.
    #[inline]
    fn try_sign_from_pool(&mut self, digest: &[u8; 32]) -> Option<[u8; 64]> {
        let mut d_m_le = self.d_m_le;
        let out = self.try_sign_from_pool_with_key(&d_m_le, digest);
        hot_zeroize_u32s(&mut d_m_le);
        out
    }

    /// Poll only the active BIO hardware operation without dispatching queued jobs.
    ///
    /// Returns `true` iff no BIO hardware operation is currently active (`self.active.is_none()`),
    /// allowing callers to run a fair priority turn (e.g. Port-22 SSH pool refill) before calling
    /// [`Self::dispatch_next`]. Intentionally kept out of `.sram_hot`.
    pub fn reap_if_done(&mut self) -> bool {
        self.poll_active_hw();
        self.active.is_none()
    }

    /// Dispatch the next queued signing job (if BIO is idle) and precompute the following queued
    /// job's nonce while BIO runs.
    pub fn dispatch_next(&mut self) {
        self.try_dispatch_next();
        self.prepare_next_pending_k();
    }

    /// Advance the non-blocking BIO hardware state machine once (never spins or blocks).
    pub fn tick(&mut self) {
        let _ = self.reap_if_done();
        self.dispatch_next();
    }

    /// Strongly-typed blocking hedged signing helper (`digest` + private key + fresh 32 B entropy).
    #[inline]
    pub fn sign_hedged_blocking(
        &mut self,
        digest: &[u8; 32],
        extra_entropy: &[u8; 32],
        max_polls: u32,
    ) -> Result<[u8; 64], CryptoError> {
        self.sign_prehash_blocking(digest, Some(extra_entropy), max_polls)
    }

    /// Dedicated deterministic RFC 6979 KAT helper (passes `extra_entropy = None` explicitly).
    #[inline]
    pub fn sign_deterministic_kat_blocking(
        &mut self,
        digest: &[u8; 32],
        max_polls: u32,
    ) -> Result<[u8; 64], CryptoError> {
        self.sign_prehash_blocking(digest, None, max_polls)
    }

    /// Blocking convenience helper (useful for ACME bootstrapping or synchronous harnesses).
    pub fn sign_prehash_blocking(
        &mut self,
        digest: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
        max_polls: u32,
    ) -> Result<[u8; 64], CryptoError> {
        let id = self.submit_sign_hedged(digest, extra_entropy)?;
        for _ in 0..max_polls {
            match self.poll_sign(id) {
                CryptoPoll::Ready(res) => return res,
                CryptoPoll::Pending => core::hint::spin_loop(),
            }
        }
        self.cancel_sign(id);
        Err(CryptoError::HardwareFault)
    }

    fn alloc_job_id(&mut self, slot_idx: usize) -> JobId {
        let seq = self.next_id;
        self.next_id = self.next_id.wrapping_add(1) & 0x03FF_FFFF;
        if self.next_id == 0 {
            self.next_id = 1;
        }
        // `Neon #41 Q2 Rank 5`: encode `slot_idx & 0x3F` in low 6 bits with non-zero
        // 26-bit `seq` in bits `[31:6]` so `JobId.0 != 0` always and `MAX_JOBS <= 64` hits O(1).
        JobId((seq << 6) | ((slot_idx as u32) & 0x3F))
    }

    #[inline]
    fn find_slot_idx(&self, id: JobId) -> Option<usize> {
        let hint = (id.0 as usize) & 0x3F;
        if hint < MAX_JOBS && self.slots[hint].id == id && !self.slots[hint].is_empty() {
            return Some(hint);
        }
        if MAX_JOBS > 64 {
            return self
                .slots
                .iter()
                .position(|s| s.id == id && !s.is_empty());
        }
        None
    }

    fn push_pending(&mut self, slot_idx: usize) {
        self.pending_ring[self.pending_tail] = slot_idx as u8;
        self.pending_tail = (self.pending_tail + 1) % MAX_JOBS;
        self.pending_len += 1;
    }

    fn pop_pending(&mut self) -> Option<usize> {
        if self.pending_len == 0 {
            return None;
        }
        let idx = self.pending_ring[self.pending_head] as usize;
        self.pending_head = (self.pending_head + 1) % MAX_JOBS;
        self.pending_len -= 1;
        Some(idx)
    }

    /// Remove stale cancelled/non-`Queued` slot indices from `pending_ring` in place (`PRO-08-03`).
    fn compact_pending(&mut self) {
        let mut kept = 0usize;
        for i in 0..self.pending_len {
            let pos = (self.pending_head + i) % MAX_JOBS;
            let idx = self.pending_ring[pos] as usize;
            if self.slots[idx].is_queued() {
                let dst = (self.pending_head + kept) % MAX_JOBS;
                self.pending_ring[dst] = idx as u8;
                kept += 1;
            }
        }
        self.pending_tail = (self.pending_head + kept) % MAX_JOBS;
        self.pending_len = kept;
        if let Some(p) = self.prepared_slot {
            if !self.slots[p].is_queued() {
                self.clear_prepared_k();
            }
        }
    }

    /// Halt cores in `core_mask`, clear FIFOs/events, scrub full 4 KiB IMEM/SRAM on each masked
    /// core, and invalidate `self.loaded` so the next sign reloads IMEM cleanly (`XAUD-01-M03`).
    /// Unconditionally clears `prepared_k_le` (`Helium #121 INFO-1`) and latches
    /// `self.scrub_failed = true` if the hardware scrub fails (`Helium #97 MED-2`).
    fn halt_and_scrub_full(&mut self, core_mask: u8) {
        self.clear_prepared_k();
        self.transport.stop_cores(core_mask);
        if !self.transport.scrub_bio_full_sram(core_mask) {
            self.scrub_failed = true;
            self.wipe_nonce_pool();
        }
        self.loaded = LoadedBioP256Program::None;
    }

    /// Scrub the unused stack tail strictly above each loaded core's program binary after normal
    /// completion (`XAUD-01-M03` / `XAUD-04-07`), preserving loaded code for ~1 us restarts.
    /// Falls back to a full 4 KiB BIO SRAM scrub if `self.loaded` is `None` (`NEON23-P256-01`),
    /// and latches `self.scrub_failed = true` on any scrub failure (`Helium #97 MED-2`).
    fn scrub_loaded_stack_tails(&mut self) -> bool {
        let ok = if let Some((_, bins)) = self.loaded.core_mask_and_bins() {
            let mut starts = [BIO_IMEM_WORDS; 4];
            let count = bins.len().min(4);
            for i in 0..count {
                starts[i] = bins[i].len().div_ceil(4);
            }
            self.transport.scrub_cores_imem_tails(&starts[..count])
        } else {
            self.transport.scrub_bio_full_sram(self.mode.core_mask())
        };
        if !ok {
            self.scrub_failed = true;
            self.loaded = LoadedBioP256Program::None;
            self.wipe_nonce_pool();
            self.clear_prepared_k();
        }
        ok
    }

    fn ensure_program_loaded(&mut self, target: LoadedBioP256Program) -> Result<(), CryptoError> {
        if self.loaded == target {
            self.stats.same_prog_restarts = self.stats.same_prog_restarts.saturating_add(1);
            return Ok(());
        }
        // PRO-08-04: Invalidate cached IMEM state BEFORE transfer so partial failure never leaves stale cache.
        self.loaded = LoadedBioP256Program::None;
        let (mask, bins) = target
            .core_mask_and_bins()
            .ok_or(CryptoError::InvalidInput)?;
        self.transport.load_program(mask, bins)?;
        self.loaded = target;
        self.stats.imem_loads = self.stats.imem_loads.saturating_add(1);
        Ok(())
    }

    /// Launch a 3-core or 4-core BIO ECDSA attempt directly from the precomputed `prepared_k_le`
    /// cache (`Wave 22A`), skipping all 17 SW SHA-256 compressions while BIO is halted and
    /// immediately volatile-zeroizing `self.prepared_k_le` on every exit path.
    fn launch_prepared_attempt(
        &mut self,
        slot_idx: usize,
        retries_left: u8,
        was_hedged: bool,
    ) -> Result<(), CryptoError> {
        if self.scrub_failed {
            self.clear_prepared_k();
            self.active_drbg.zeroize();
            return Err(CryptoError::HardwareFault);
        }
        let mask = self.mode.core_mask();
        let prog = self.mode.initial_program();
        let mut z_le = match self.slots[slot_idx].digest() {
            Some(d) => be_bytes_to_le_words(d),
            None => {
                self.clear_prepared_k();
                self.active_drbg.zeroize();
                return Err(CryptoError::HardwareFault);
            }
        };

        // Push FIFO1 (`d`) and FIFO2 (`z`) BEFORE FIFO0 (`k`), matching `launch_attempt`,
        // then unconditionally clear and volatile-zeroize `self.prepared_k_le` and `z_le`.
        let stage_res = self
            .ensure_program_loaded(prog)
            .and_then(|()| self.transport.restart_cores(mask))
            .and_then(|()| self.transport.push_fifo_words(1, &self.priv_le_words))
            .and_then(|()| self.transport.push_fifo_words(2, &z_le))
            .and_then(|()| self.transport.push_fifo_words(0, &self.prepared_k_le.0))
            .map(|()| HwStage::FullMultiCore);

        self.clear_prepared_k();
        z_le.zeroize();

        match stage_res {
            Ok(stage) => {
                self.active = Some(ActiveJob {
                    slot_idx,
                    retries_left,
                    drbg_seeded: false,
                    was_hedged,
                    polls: 0,
                    stage,
                });
                Ok(())
            }
            Err(e) => {
                self.active_drbg.zeroize();
                self.halt_and_scrub_full(mask);
                Err(e)
            }
        }
    }

    fn launch_attempt(
        &mut self,
        slot_idx: usize,
        retries_left: u8,
        was_hedged: bool,
    ) -> Result<(), CryptoError> {
        if self.scrub_failed {
            self.active_drbg.zeroize();
            return Err(CryptoError::HardwareFault);
        }
        let mut k_be = self.active_drbg.next_k();
        let mut k_le = be_bytes_to_le_words(&k_be);
        let mask = self.mode.core_mask();
        let prog = self.mode.initial_program();

        // BIO-01: Never early-return with `?` before volatile-zeroizing `k_be` and `k_le`!
        let stage_res = match self.mode {
            BioP256KernelMode::ThreeCore => {
                let mut z_le = match self.slots[slot_idx].digest() {
                    Some(d) => be_bytes_to_le_words(d),
                    None => {
                        k_be.zeroize();
                        k_le.zeroize();
                        self.active_drbg.zeroize();
                        return Err(CryptoError::HardwareFault);
                    }
                };
                // Push FIFO1 (`d`) and FIFO2 (`z`) BEFORE FIFO0 (`k`): Cores 1/2 drain `d` & `z`
                // and assert `ev0`/`ev4` while Core 0 is still blocked on `k`, so Core 0 starts
                // its `x31` timer with zero host push-wait stall in `cyc[0]`!
                let res = self
                    .ensure_program_loaded(prog)
                    .and_then(|()| self.transport.restart_cores(mask))
                    .and_then(|()| self.transport.push_fifo_words(1, &self.priv_le_words))
                    .and_then(|()| self.transport.push_fifo_words(2, &z_le))
                    .and_then(|()| self.transport.push_fifo_words(0, &k_le))
                    .map(|()| HwStage::FullMultiCore);
                // `Helium #38 LOW-4`: Unconditionally volatile-zeroize `z_le` before return.
                z_le.zeroize();
                res
            }
        };

        k_be.zeroize();
        k_le.zeroize();

        match stage_res {
            Ok(stage) => {
                self.active = Some(ActiveJob {
                    slot_idx,
                    retries_left,
                    drbg_seeded: true,
                    was_hedged,
                    polls: 0,
                    stage,
                });
                Ok(())
            }
            Err(e) => {
                // PRO-08-06 / PRO-09-7 / XAUD-01-M03 / MED-8B-1: Halt BIO cores, clear FIFOs,
                // scrub IMEM/stack SRAM, and scrub `active_drbg` in place.
                self.active_drbg.zeroize();
                self.halt_and_scrub_full(mask);
                Err(e)
            }
        }
    }

    fn try_dispatch_next(&mut self) {
        while self.active.is_none() {
            let Some(slot_idx) = self.pop_pending() else {
                return;
            };
            if !self.slots[slot_idx].is_queued() {
                if self.prepared_slot == Some(slot_idx) {
                    self.clear_prepared_k();
                }
                continue;
            }
            if self.scrub_failed {
                if self.prepared_slot == Some(slot_idx) {
                    self.clear_prepared_k();
                }
                self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
                continue;
            }
            // Smart latency bound: if a hedged signing job was queued while an idle `PoolRefill`
            // was mid-flight, satisfy it immediately from the newly minted pool entry in ~25 us!
            let can_use_pool = matches!(
                self.slots[slot_idx].state,
                SlotState::Queued {
                    allow_pool: true,
                    ..
                }
            ) && self.hedge.is_some();
            if can_use_pool && self.pool_len > 0 {
                let mut digest_copy = [0u8; 32];
                if let Some(d) = self.slots[slot_idx].digest() {
                    digest_copy.copy_from_slice(d);
                }
                let pool_sig = self.try_sign_from_pool(&digest_copy);
                digest_copy.zeroize();
                if let Some(sig) = pool_sig {
                    if self.prepared_slot == Some(slot_idx) {
                        self.clear_prepared_k();
                    }
                    self.finish_slot(slot_idx, Ok(sig));
                    continue;
                }
            }
            if can_use_pool {
                self.stats.pool_misses = self.stats.pool_misses.saturating_add(1);
            }

            // Wave 22A fast dispatch: consume `prepared_k_le` directly when precomputed for
            // `slot_idx` during the preceding BIO scalar multiply (~50 us restart vs ~200 us).
            let use_prepared = self.prepared_slot == Some(slot_idx);
            if use_prepared {
                let mut digest_copy = [0u8; 32];
                let was_hedged;
                if let SlotState::Queued {
                    digest,
                    extra_entropy,
                    ..
                } = &mut self.slots[slot_idx].state
                {
                    was_hedged = extra_entropy.is_some();
                    if let Some(e) = extra_entropy.as_mut() {
                        e.zeroize();
                    }
                    *extra_entropy = None;
                    digest_copy.copy_from_slice(digest);
                    digest.zeroize();
                } else {
                    self.clear_prepared_k();
                    continue;
                }
                self.slots[slot_idx].state = SlotState::Running {
                    digest: digest_copy,
                };
                digest_copy.zeroize();
                if let Err(e) =
                    self.launch_prepared_attempt(slot_idx, MAX_RFC6979_RETRIES, was_hedged)
                {
                    self.finish_slot(slot_idx, Err(e));
                }
                continue;
            }

            // Seed `active_drbg` directly from `Queued`, wipe `extra_entropy` immediately in place
            // (`Helium #43 INFO-16`), and move `digest` into `Running` with zero residual secret bytes.
            let mut digest_copy = [0u8; 32];
            let was_hedged;
            if let SlotState::Queued {
                digest,
                extra_entropy,
                ..
            } = &mut self.slots[slot_idx].state
            {
                was_hedged = extra_entropy.is_some();
                self.active_drbg.init_in_place(
                    Some(&self.step_d_block0_state),
                    &self.priv_be,
                    digest,
                    extra_entropy.as_ref(),
                );
                if let Some(e) = extra_entropy.as_mut() {
                    e.zeroize();
                }
                *extra_entropy = None;
                digest_copy.copy_from_slice(digest);
                digest.zeroize();
            } else {
                continue;
            }
            self.slots[slot_idx].state = SlotState::Running {
                digest: digest_copy,
            };
            digest_copy.zeroize();
            if let Err(e) = self.launch_attempt(slot_idx, MAX_RFC6979_RETRIES, was_hedged) {
                self.finish_slot(slot_idx, Err(e));
            }
        }
    }

    fn finish_slot(&mut self, slot_idx: usize, result: Result<[u8; 64], CryptoError>) {
        // `MED-8B-1`: Unconditionally zeroize in-place `active_drbg` on every terminal job exit.
        self.active_drbg.zeroize();
        let slot = &mut self.slots[slot_idx];
        slot.wipe_inputs();
        if slot.is_empty() {
            slot.wipe();
            return;
        }
        slot.state = SlotState::Completed(result);
    }

    fn retry_or_fail(
        &mut self,
        slot_idx: usize,
        retries_left: u8,
        core_mask: u8,
        drbg_seeded: bool,
        was_hedged: bool,
    ) {
        if retries_left > 0 && self.slots[slot_idx].is_running() {
            if !drbg_seeded {
                let mut digest_copy = [0u8; 32];
                if let Some(d) = self.slots[slot_idx].digest() {
                    digest_copy.copy_from_slice(d);
                } else {
                    self.halt_and_scrub_full(core_mask);
                    self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
                    return;
                }
                if was_hedged {
                    if let Some(ref mut h) = self.hedge {
                        let mut fresh = h.next_entropy(&digest_copy);
                        self.active_drbg.init_in_place(
                            Some(&self.step_d_block0_state),
                            &self.priv_be,
                            &digest_copy,
                            Some(&fresh),
                        );
                        fresh.zeroize();
                    } else {
                        self.active_drbg.init_in_place(
                            Some(&self.step_d_block0_state),
                            &self.priv_be,
                            &digest_copy,
                            None,
                        );
                    }
                } else {
                    // Deterministic RFC 6979 step h.3: re-seed DRBG and advance past candidate #0
                    // so `launch_attempt` produces the exact RFC 6979 step h.3 second candidate!
                    self.active_drbg.init_in_place(
                        Some(&self.step_d_block0_state),
                        &self.priv_be,
                        &digest_copy,
                        None,
                    );
                    let mut discard = self.active_drbg.next_k();
                    discard.zeroize();
                }
                digest_copy.zeroize();
            }
            self.stats.rfc6979_retries = self.stats.rfc6979_retries.saturating_add(1);
            if let Err(e) = self.launch_attempt(slot_idx, retries_left - 1, was_hedged) {
                self.finish_slot(slot_idx, Err(e));
            }
        } else {
            // `LOW-8B-2`: 5 consecutive zero scalars indicates fault/corruption -> full scrub.
            self.halt_and_scrub_full(core_mask);
            self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
        }
    }

    fn finalize_sig_or_retry(
        &mut self,
        slot_idx: usize,
        retries_left: u8,
        r_be: &[u8; 32],
        s_words: &[u32; 8],
        core_mask: u8,
        drbg_seeded: bool,
        was_hedged: bool,
    ) {
        // `Helium #43 LOW-12`: Distinguish `s == 0` (retryable RFC 6979 step h.3) from
        // `s >= n` (corrupted/faulted hardware output -> immediate halt + full SRAM scrub!).
        match classify_scalar_le(s_words) {
            ScalarCheck::OutOfRange => {
                self.halt_and_scrub_full(core_mask);
                self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
                return;
            }
            ScalarCheck::Zero => {
                self.retry_or_fail(slot_idx, retries_left, core_mask, drbg_seeded, was_hedged);
                return;
            }
            ScalarCheck::Valid => {}
        }
        let (mut s_low_le, was_high) = normalize_low_s_le(s_words);
        // `Helium #56 LOW-01`: Branchless constant-time telemetry increment (no secret-dependent branch).
        let next_low_s = self.stats.low_s_normalized.saturating_add(1);
        self.stats.low_s_normalized =
            u64::conditional_select(&self.stats.low_s_normalized, &next_low_s, was_high);
        let mut s_low_be = le_words_to_be_bytes(&s_low_le);
        s_low_le.zeroize();
        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(r_be);
        sig[32..].copy_from_slice(&s_low_be);
        s_low_be.zeroize();
        self.stats.signs_completed = self.stats.signs_completed.saturating_add(1);
        self.finish_slot(slot_idx, Ok(sig));
    }

    /// Cold out-of-line fault/watchdog handler kept outside `.sram_hot` (`Helium #100 P1`).
    #[cold]
    #[inline(never)]
    fn handle_poll_fault(&mut self, active_mask: u8, active_slot: usize) {
        if let Some(job) = self.active.as_mut() {
            if let HwStage::PoolRefill { k_le } = &mut job.stage {
                k_le.zeroize_volatile();
            }
        }
        self.clear_prepared_k();
        self.halt_and_scrub_full(active_mask);
        self.active = None;
        if active_slot < MAX_JOBS {
            self.finish_slot(active_slot, Err(CryptoError::HardwareFault));
        }
    }

    /// Cold out-of-line hardware completion, scrub, cycle-check, and telemetry handler kept
    /// outside `.sram_hot` (`Helium #100 P1`: trims ~1 KiB from `.sram_hot` while keeping the
    /// steady-state intermediate poll path hot in SRAM).
    #[inline(never)]
    fn complete_active_hw(&mut self) {
        // `MED-8B-1`: Extract metadata & copy any secret scalar while zeroizing
        // `self.active` IN PLACE (via `self.active = None`) instead of `self.active.take()`,
        // so zero residual `k_le`/`k_be`/`r_be` bytes ever survive in `self.active` SRAM!
        let (slot_idx, retries_left, drbg_seeded, was_hedged, stage_kind) = {
            let Some(job) = self.active.as_mut() else {
                return;
            };
            let s = job.slot_idx;
            let r = job.retries_left;
            let seeded = job.drbg_seeded;
            let hedged = job.was_hedged;
            let kind = match &mut job.stage {
                HwStage::FullMultiCore => HwStage::FullMultiCore,
                HwStage::PoolRefill { k_le } => {
                    let copy = SecretWords8(k_le.0);
                    k_le.zeroize_volatile();
                    HwStage::PoolRefill { k_le: copy }
                }
            };
            (s, r, seeded, hedged, kind)
        };
        self.active = None;

        match stage_kind {
            HwStage::PoolRefill { k_le } => {
                let mut r_le = Zeroizing::new([0u32; 8]);
                let mut k_inv_m_le = Zeroizing::new([0u32; 8]);
                let mut cyc = [0u32; 1];
                let pop_ok = self.transport.pop_fifo_words(0, &mut *r_le).is_ok()
                    && self.transport.pop_fifo_words(2, &mut *k_inv_m_le).is_ok()
                    && self.transport.pop_fifo_words(3, &mut cyc).is_ok();
                if !pop_ok {
                    self.halt_and_scrub_full(self.mode.core_mask());
                    return;
                }
                // Cycle-count fault-injection check (`>= expected_cycles && <= 2 * expected_cycles`).
                let exp = self.mode.expected_cycles();
                if cyc[0] < exp || cyc[0] > exp.saturating_mul(2) {
                    self.halt_and_scrub_full(self.mode.core_mask());
                    return;
                }
                self.transport.stop_cores(self.mode.core_mask());
                if !self.scrub_loaded_stack_tails() {
                    return;
                }

                // Validate scalar bounds AND run 1-mul algebraic fault-injection check:
                // `mont_mul_n_le(k, k^-1 * R mod n) == 1 mod n`.
                let r_ok = classify_scalar_le(&r_le) == ScalarCheck::Valid;
                let kinv_ok = classify_scalar_le(&k_inv_m_le) == ScalarCheck::Valid;
                // `Helium #116 LOW-04`: pass validated `k_le.0 < n` as second operand `b` to
                // satisfy `mont_mul_n_le`'s documented `b < n` precondition unconditionally.
                let prod = Zeroizing::new(mont_mul_n_le(&k_inv_m_le, &k_le.0));
                let inv_ok = bool::from(prod.ct_eq(&[1, 0, 0, 0, 0, 0, 0, 0]));
                drop(prod);
                drop(k_le);

                if !(r_ok && kinv_ok && inv_ok) {
                    self.halt_and_scrub_full(self.mode.core_mask());
                    return;
                }

                if usize::from(self.pool_len) < NONCE_POOL_CAP {
                    let idx = (usize::from(self.pool_head) + usize::from(self.pool_len))
                        % NONCE_POOL_CAP;
                    self.nonce_pool[idx].r_le = *r_le;
                    self.nonce_pool[idx].k_inv_m_le = *k_inv_m_le;
                    self.pool_valid_mask |= 1u16 << idx;
                    self.pool_len = self.pool_len.wrapping_add(1);
                    self.stats.pool_refills = self.stats.pool_refills.saturating_add(1);
                }
            }
            HwStage::FullMultiCore => {
                let mut r_words = Zeroizing::new([0u32; 8]);
                let mut s_words = Zeroizing::new([0u32; 8]);
                let mut cyc = [0u32; 5];
                // Pop all 5 telemetry words on the first sign; on steady-state signs pop only
                // `cyc[0]` (`last_total_cycles`, verifying 0-cycle CT delta) and let `stop_cores()`
                // clear the remaining 4 telemetry words in a single `SFR_FIFO_CLR` write.
                let pop_all_cyc = self.stats.signs_completed == 0;
                let cyc_slice = if pop_all_cyc {
                    &mut cyc[..]
                } else {
                    &mut cyc[..1]
                };
                let pop_ok = self.transport.pop_fifo_words(0, &mut *r_words).is_ok()
                    && self.transport.pop_fifo_words(2, &mut *s_words).is_ok()
                    && self.transport.pop_fifo_words(3, cyc_slice).is_ok();

                if !pop_ok {
                    self.halt_and_scrub_full(self.mode.core_mask());
                    self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
                    return;
                }
                // `LOW-13`: Constant-time cycle-count fault-injection check.
                // Reject any round-skipping glitch (`< expected_cycles()`) or runaway stall
                // (`> 2 * expected_cycles()`).
                let exp = self.mode.expected_cycles();
                if cyc[0] < exp || cyc[0] > exp.saturating_mul(2) {
                    self.halt_and_scrub_full(self.mode.core_mask());
                    self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
                    return;
                }
                self.transport.stop_cores(self.mode.core_mask());
                if !self.scrub_loaded_stack_tails() {
                    self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
                    return;
                }

                self.stats.last_total_cycles = cyc[0];
                if pop_all_cyc {
                    self.stats.last_phase1_cycles = cyc[1];
                    self.stats.last_phase2_cycles = cyc[2];
                    self.stats.last_r_cycles = cyc[3];
                    self.stats.last_online_s_cycles = cyc[4];
                }

                // `Helium #43 LOW-12` + `Helium #38 LOW-4`: Distinguish `r == 0` (retryable RFC 6979
                // step h.3) from `r >= n` (immediate halt + full SRAM scrub + HardwareFault);
                // `Zeroizing` guarantees volatile scrubbing of `r_words`, `s_words`, `r_be` on all exits.
                match classify_scalar_le(&r_words) {
                    ScalarCheck::OutOfRange => {
                        self.halt_and_scrub_full(self.mode.core_mask());
                        self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
                        return;
                    }
                    ScalarCheck::Zero => {
                        self.retry_or_fail(
                            slot_idx,
                            retries_left,
                            self.mode.core_mask(),
                            drbg_seeded,
                            was_hedged,
                        );
                        return;
                    }
                    ScalarCheck::Valid => {}
                }
                let r_be = Zeroizing::new(le_words_to_be_bytes(&r_words));
                drop(r_words);
                self.finalize_sig_or_retry(
                    slot_idx,
                    retries_left,
                    &r_be,
                    &s_words,
                    self.mode.core_mask(),
                    drbg_seeded,
                    was_hedged,
                );
            }
        }
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    fn poll_active_hw(&mut self) {
        let (expected_levels, active_mask, active_slot, cur_polls) = {
            let Some(job) = self.active.as_ref() else {
                return;
            };
            match job.stage {
                // Full 3-core ECDSA and PoolRefill outputs:
                // FIFO0=r(8w), FIFO2=s/k_inv_m(8w), FIFO3=cycles(5w).
                HwStage::FullMultiCore | HwStage::PoolRefill { .. } => {
                    ([8, 0, 8, 5], self.mode.core_mask(), job.slot_idx, job.polls)
                }
            }
        };

        // PRO-09-1 / XAUD-04-02: Combined completion + early-trap check using 1 APB read on
        // intermediate polls (checking secondary cores on poll #0 and every 16th poll; secondary
        // trap bits remain latched until restart).
        let check_secondary = cur_polls == 0 || (cur_polls & 15) == 0;
        match self
            .transport
            .poll_op_status(active_mask, expected_levels, check_secondary)
        {
            Ok(true) => self.complete_active_hw(),
            Ok(false) => {
                let polls = if let Some(job) = self.active.as_mut() {
                    job.polls = job.polls.saturating_add(1);
                    job.polls
                } else {
                    0
                };
                if polls >= self.max_op_polls {
                    self.handle_poll_fault(active_mask, active_slot);
                }
            }
            Err(_) => {
                self.handle_poll_fault(active_mask, active_slot);
            }
        }
    }
}

impl<T: BioP256Transport, const MAX_JOBS: usize> P256SignEngine
    for BioP256SignEngine<T, MAX_JOBS>
{
    fn backend_name(&self) -> &'static str {
        self.mode.backend_name()
    }

    fn public_key_sec1(&self) -> [u8; 65] {
        self.pub_sec1
    }

    fn submit_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        // PRO-09-3: Automatically hedge RFC 6979 §3.6 nonces whenever `hedge` is armed (`new_hedged`).
        // Fast path: when hedged, healthy, and the precomputed single-use nonce pool is non-empty,
        // consume-and-wipe one nonce and finalize on CPU in ~25 us (zero `tls-slim` changes!).
        if self.hedge.is_some() {
            self.tick();
            if self.scrub_failed {
                return Err(CryptoError::HardwareFault);
            }
            if self.pool_len > 0 {
                let Some(slot_idx) = self.slots.iter().position(SignSlot::is_empty) else {
                    self.stats.queue_shed = self.stats.queue_shed.saturating_add(1);
                    return Err(CryptoError::QueueFull);
                };
                if let Some(sig) = self.try_sign_from_pool(digest) {
                    let id = self.alloc_job_id(slot_idx);
                    let slot = &mut self.slots[slot_idx];
                    slot.id = id;
                    slot.state = SlotState::Completed(Ok(sig));
                    return Ok(id);
                }
                // Rare `s == 0` fallback (~2^-256): consumed nonce is already wiped; fall back
                // transparently to direct BIO signing below.
            }
            let mut extra = self.hedge.as_mut().unwrap().next_entropy(digest);
            let res = self.enqueue_sign_slot(digest, Some(&extra), true);
            extra.zeroize();
            res
        } else {
            self.submit_sign_hedged(digest, None)
        }
    }

    fn poll_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        self.tick();
        let Some(slot_idx) = self.find_slot_idx(id) else {
            return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
        };
        let slot = &mut self.slots[slot_idx];
        match slot.state {
            SlotState::Queued { .. } | SlotState::Running { .. } => CryptoPoll::Pending,
            SlotState::Completed(res) => {
                slot.wipe();
                CryptoPoll::Ready(res)
            }
            SlotState::Empty => CryptoPoll::Ready(Err(CryptoError::UnknownJob)),
        }
    }

    fn cancel_sign(&mut self, id: JobId) {
        let Some(slot_idx) = self.find_slot_idx(id) else {
            return;
        };

        if self.prepared_slot == Some(slot_idx) {
            self.clear_prepared_k();
        }

        let was_running = self.slots[slot_idx].is_running();
        let was_queued = self.slots[slot_idx].is_queued();
        self.slots[slot_idx].wipe();

        if was_queued {
            // PRO-08-03 / PRO-09-5: Remove stale slot index from `pending_ring` immediately.
            self.compact_pending();
        }

        // BIO-02 / XAUD-01-M03: Bounded hardware halt, full BIO SRAM scrub, cache invalidation,
        // and immediate recovery when cancelling an active BIO job.
        if was_running && self.active.as_ref().is_some_and(|j| j.slot_idx == slot_idx) {
            self.halt_and_scrub_full(self.mode.core_mask());
            self.active = None;
            self.active_drbg.zeroize();
            self.try_dispatch_next();
        }
    }

    fn queue_depth(&self) -> usize {
        self.slots
            .iter()
            .filter(|s| !s.is_empty())
            .count()
    }

    fn queue_capacity(&self) -> usize {
        MAX_JOBS
    }
}

impl<T: BioP256Transport, const MAX_JOBS: usize> AsyncP256Sign
    for BioP256SignEngine<T, MAX_JOBS>
{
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
        self.cancel_sign(id)
    }
}

/// Runtime-selectable BIO hardware OR constant-time software (`SwP256Signer`) fallback engine.
///
/// Allows `bao-server` to prefer Open-RTL BIO P-256 (`716.1 ops/s`) and transparently fall back
/// to constant-time software P-256 if BIO is unavailable or reserved for another peripheral.
pub enum BioOrSwP256Engine<T: BioP256Transport, const MAX_JOBS: usize = 16> {
    Bio(BioP256SignEngine<T, MAX_JOBS>),
    Sw(SwP256Signer<MAX_JOBS>),
}

impl<T: BioP256Transport, const MAX_JOBS: usize> BioOrSwP256Engine<T, MAX_JOBS> {
    /// Attempt to initialize hedged BIO hardware signing (`PRO-09-3`); seamlessly fall back to
    /// `SwP256Signer` on BIO init fault (returns `Err` only if `secret_be` itself is invalid).
    pub fn try_bio_hedged_or_fallback(
        transport: T,
        secret_be: &[u8; 32],
        mode: BioP256KernelMode,
        hedge_seed: &[u8; 32],
    ) -> Result<Self, CryptoError> {
        let mut eng = Self::try_bio_or_fallback(transport, secret_be, mode)?;
        eng.reseed_hedge(hedge_seed);
        Ok(eng)
    }

    /// Attempt to initialize BIO hardware signing; seamlessly fall back to `SwP256Signer` on
    /// BIO init fault (returns `Err` only if `secret_be` itself is invalid).
    pub fn try_bio_or_fallback(
        transport: T,
        secret_be: &[u8; 32],
        mode: BioP256KernelMode,
    ) -> Result<Self, CryptoError> {
        match BioP256SignEngine::new(transport, secret_be, mode) {
            Ok(bio) => Ok(Self::Bio(bio)),
            Err(CryptoError::InvalidInput) => Err(CryptoError::InvalidInput),
            Err(_) => Ok(Self::Sw(SwP256Signer::from_secret_bytes(secret_be)?)),
        }
    }

    /// Arm (if unhedged) or mix fresh 32-byte CSPRNG entropy into the internal hedging DRBG
    /// on BOTH BIO hardware and software fallback signers (`NEON27-P256-01`).
    pub fn reseed_hedge(&mut self, entropy: &[u8; 32]) {
        match self {
            Self::Bio(b) => b.reseed_hedge(entropy),
            Self::Sw(s) => s.reseed_hedge(entropy),
        }
    }

    /// Invalidate cached BIO IMEM program state when backed by BIO hardware (`Helium #59 MED-02`).
    pub fn invalidate_loaded_program(&mut self) {
        if let Self::Bio(b) = self {
            b.invalidate_loaded_program();
        }
    }

    /// Returns `true` when no BIO hardware signing operation is currently in flight (`NEON23-P256-01`).
    #[inline]
    pub const fn is_idle(&self) -> bool {
        match self {
            Self::Bio(b) => b.is_idle(),
            Self::Sw(_) => true,
        }
    }

    /// Number of valid single-use precomputed nonces currently available in the BIO pool (`0` on SW).
    #[inline]
    pub const fn nonce_pool_len(&self) -> usize {
        match self {
            Self::Bio(b) => b.nonce_pool_len(),
            Self::Sw(_) => 0,
        }
    }

    /// Start one asynchronous idle BIO nonce-pool refill when backed by BIO hardware.
    pub fn try_start_idle_refill(&mut self) -> bool {
        match self {
            Self::Bio(b) => b.try_start_idle_refill(),
            Self::Sw(_) => false,
        }
    }

    /// Unconditionally volatile-zeroize any precomputed nonces when backed by BIO hardware.
    pub fn wipe_nonce_pool(&mut self) {
        if let Self::Bio(b) = self {
            b.wipe_nonce_pool();
        }
    }

    #[inline]
    pub const fn is_bio(&self) -> bool {
        matches!(self, Self::Bio(_))
    }
}

impl<T: BioP256Transport, const MAX_JOBS: usize> P256SignEngine
    for BioOrSwP256Engine<T, MAX_JOBS>
{
    fn backend_name(&self) -> &'static str {
        match self {
            Self::Bio(b) => b.backend_name(),
            Self::Sw(s) => s.backend_name(),
        }
    }

    fn public_key_sec1(&self) -> [u8; 65] {
        match self {
            Self::Bio(b) => P256SignEngine::public_key_sec1(b),
            Self::Sw(s) => P256SignEngine::public_key_sec1(s),
        }
    }

    fn submit_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        match self {
            Self::Bio(b) => b.submit_sign(digest),
            Self::Sw(s) => s.submit_sign(digest),
        }
    }

    fn poll_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        match self {
            Self::Bio(b) => b.poll_sign(id),
            Self::Sw(s) => s.poll_sign(id),
        }
    }

    fn cancel_sign(&mut self, id: JobId) {
        match self {
            Self::Bio(b) => b.cancel_sign(id),
            Self::Sw(s) => s.cancel_sign(id),
        }
    }

    fn queue_depth(&self) -> usize {
        match self {
            Self::Bio(b) => b.queue_depth(),
            Self::Sw(s) => s.queue_depth(),
        }
    }

    fn queue_capacity(&self) -> usize {
        match self {
            Self::Bio(b) => b.queue_capacity(),
            Self::Sw(s) => s.queue_capacity(),
        }
    }
}

impl<T: BioP256Transport, const MAX_JOBS: usize> AsyncP256Sign
    for BioOrSwP256Engine<T, MAX_JOBS>
{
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
        self.cancel_sign(id)
    }
}

#[cfg(all(test, feature = "embed-3core"))]
mod tests {
    use super::*;
    use crate::hal::MockBioP256Transport;

    const TEST_PRIV: [u8; 32] = [
        0xC9, 0xAF, 0xA9, 0xD8, 0x45, 0xBA, 0x75, 0x16, 0x6B, 0x5C, 0x21, 0x57, 0x67, 0xB1, 0xD6,
        0x93, 0x4E, 0x50, 0xC3, 0xDB, 0x36, 0xE8, 0x9B, 0x12, 0x7B, 0x8A, 0x62, 0x2B, 0x12, 0x0F,
        0x67, 0x21,
    ];

    #[test]
    fn helium121_low1_unhedged_per_call_entropy_skips_prepared_k_and_preserves_step_h3() {
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(4),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();

        let d1 = [0x11u8; 32];
        let d2 = [0x22u8; 32];
        let extra = [0xA5u8; 32];

        // Queue active job d1, then queued job d2 with per-call extra_entropy on unhedged engine.
        let j1 = eng.submit_p256_sign(&d1).unwrap();
        let j2 = eng.submit_sign_with_entropy(&d2, &extra).unwrap();
        assert!(
            eng.debug_prepared_is_zeroed(),
            "LOW-1: unhedged engine must NOT cache prepared_k_le for per-call extra_entropy"
        );

        // Drive j1 to completion; j2 must dispatch through `launch_attempt` with `drbg_seeded=true`
        // and produce the exact RFC 6979 §3.6 signature matching a fresh single-job run!
        let mut sig2 = None;
        for _ in 0..30 {
            let _ = eng.poll_p256_sign(j1);
            if let CryptoPoll::Ready(res) = eng.poll_p256_sign(j2) {
                sig2 = Some(res.unwrap());
                break;
            }
        }
        let mut ref_eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(1),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let expected = ref_eng.sign_hedged_blocking(&d2, &extra, 32).unwrap();
        assert_eq!(sig2.unwrap(), expected);
    }

    #[test]
    fn helium121_info1_halt_and_scrub_full_unconditionally_clears_prepared_k() {
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(5),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();

        let d1 = [0x33u8; 32];
        let d2 = [0x44u8; 32];
        let _j1 = eng.submit_p256_sign(&d1).unwrap();
        let _j2 = eng.submit_p256_sign(&d2).unwrap();
        assert_eq!(eng.debug_prepared_slot(), Some(1));
        assert_ne!(eng.debug_prepared_k_words(), [0u32; 8]);

        // Even when `scrub_bio_full_sram` succeeds (`true`), `halt_and_scrub_full` MUST scrub `prepared_k_le`!
        eng.halt_and_scrub_full(eng.mode().core_mask());
        assert!(!eng.is_scrub_failed());
        assert!(
            eng.debug_prepared_is_zeroed(),
            "INFO-1: halt_and_scrub_full must unconditionally clear and zeroize prepared_k_le"
        );
    }

    #[test]
    fn neon41_o1_job_id_encoding_lookup_wraparound_and_large_queue() {
        // 1. Standard 40-slot production queue: every JobId encodes `slot_idx` in bits `[5:0]`,
        //    is strictly non-zero (even at slot 0 and across 26-bit seq wrap), and resolves in O(1).
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 40>::new(
            MockBioP256Transport::new(100),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        eng.next_id = 0x03FF_FFFE; // Force wraparound through 0x03FF_FFFF -> 1!

        let mut ids = [JobId(0); 40];
        for (slot_idx, id_out) in ids.iter_mut().enumerate() {
            let d = [slot_idx as u8; 32];
            let id = eng.submit_p256_sign(&d).unwrap();
            assert_ne!(id.0, 0, "JobId must never be 0");
            assert_eq!(
                (id.0 as usize) & 0x3F,
                slot_idx,
                "JobId low 6 bits must encode slot_idx"
            );
            assert_eq!(eng.find_slot_idx(id), Some(slot_idx));
            *id_out = id;
        }
        assert_eq!(eng.find_slot_idx(JobId(0)), None);
        assert_eq!(
            eng.poll_p256_sign(JobId(0)),
            CryptoPoll::Ready(Err(CryptoError::UnknownJob))
        );

        // Cancel slot 39 (tail), slot 20 (mid), and slot 0 (active) via O(1) lookup.
        eng.cancel_p256_sign(ids[39]);
        assert_eq!(eng.find_slot_idx(ids[39]), None);
        assert_eq!(
            eng.poll_p256_sign(ids[39]),
            CryptoPoll::Ready(Err(CryptoError::UnknownJob))
        );
        eng.cancel_p256_sign(ids[20]);
        assert_eq!(eng.find_slot_idx(ids[20]), None);
        eng.cancel_p256_sign(ids[0]);
        assert_eq!(eng.find_slot_idx(ids[0]), None);
        // Surviving slot 1 is still active/findable.
        assert_eq!(eng.find_slot_idx(ids[1]), Some(1));

        // 2. Fallback scan when `MAX_JOBS > 64` (slot indices >= 64 still resolve accurately!).
        let mut big = BioP256SignEngine::<MockBioP256Transport, 70>::new(
            MockBioP256Transport::new(200),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let mut big_ids = [JobId(0); 70];
        for (i, id_out) in big_ids.iter_mut().enumerate() {
            *id_out = big.submit_p256_sign(&[i as u8; 32]).unwrap();
            assert_ne!(id_out.0, 0);
            assert_eq!(big.find_slot_idx(*id_out), Some(i));
        }
        big.cancel_p256_sign(big_ids[69]);
        assert_eq!(big.find_slot_idx(big_ids[69]), None);
        assert_eq!(big.find_slot_idx(big_ids[5]), Some(5));
    }

    #[test]
    fn w29a_reap_if_done_leaves_idle_with_pending_jobs_until_dispatch_next() {
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(3),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();

        let d1 = [0x11u8; 32];
        let d2 = [0x22u8; 32];
        let j1 = eng.submit_p256_sign(&d1).unwrap();
        let j2 = eng.submit_p256_sign(&d2).unwrap();
        assert!(!eng.is_idle(), "j1 should be active on BIO");
        assert_eq!(eng.pending_len, 1, "j2 should be queued");

        // Poll with `reap_if_done()` until j1 completes. Even though j2 is queued,
        // `reap_if_done()` MUST NOT greedily dispatch j2 and MUST leave `is_idle() == true`.
        let mut reaped = false;
        for _ in 0..16 {
            if eng.reap_if_done() {
                reaped = true;
                break;
            }
        }
        assert!(reaped, "j1 should complete within mock latency");
        assert!(
            eng.is_idle(),
            "reap_if_done() must leave is_idle() == true even when queued jobs are pending"
        );
        assert_eq!(eng.pending_len, 1, "j2 must remain queued until dispatch_next()");

        // Explicit `dispatch_next()` now launches j2.
        eng.dispatch_next();
        assert!(!eng.is_idle(), "dispatch_next() must launch queued j2");
        assert_eq!(eng.pending_len, 0);

        // Drain j2 to completion and verify both jobs succeed.
        assert!(matches!(eng.poll_p256_sign(j1), CryptoPoll::Ready(Ok(_))));
        let mut got_j2 = false;
        for _ in 0..16 {
            if let CryptoPoll::Ready(Ok(_)) = eng.poll_p256_sign(j2) {
                got_j2 = true;
                break;
            }
        }
        assert!(got_j2, "j2 must complete after dispatch_next()");
    }

    #[test]
    fn w29a_rt05_scrub_failed_wipes_and_rejects_try_sign_from_pool_with_key() {
        let seed = [0x5Au8; 32];
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new_hedged(
            MockBioP256Transport::new(1),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
            &seed,
        )
        .unwrap();

        // Fill one nonce into the pool.
        assert!(eng.try_start_idle_refill());
        for _ in 0..16 {
            if eng.reap_if_done() {
                break;
            }
        }
        assert_eq!(eng.nonce_pool_len(), 1);
        assert!(!eng.debug_pool_all_zeroed());

        // Simulate latched scrub failure and attempt external-key pooled sign.
        let (ext_d_m_le, _) = BioP256SignEngine::<MockBioP256Transport, 4>::precompute_external_key_be(
            &TEST_PRIV,
        )
        .unwrap();
        eng.scrub_failed = true;
        let digest = [0x77u8; 32];
        assert!(
            eng.try_sign_from_pool_with_key(&ext_d_m_le, &digest).is_none(),
            "RT-05: scrub_failed must reject try_sign_from_pool_with_key"
        );
        assert!(
            eng.debug_pool_all_zeroed(),
            "RT-05: scrub_failed must wipe entire nonce pool"
        );
    }

    #[test]
    fn w29a_rt05_pool_hmac_key_decoupled_from_priv_be() {
        let seed = [0xA3u8; 32];
        let mut priv_b = TEST_PRIV;
        priv_b[31] ^= 0x01;

        let mut eng_a = BioP256SignEngine::<MockBioP256Transport, 4>::new_hedged(
            MockBioP256Transport::new(1),
            &TEST_PRIV,
            BioP256KernelMode::ThreeCore,
            &seed,
        )
        .unwrap();
        let mut eng_b = BioP256SignEngine::<MockBioP256Transport, 4>::new_hedged(
            MockBioP256Transport::new(1),
            &priv_b,
            BioP256KernelMode::ThreeCore,
            &seed,
        )
        .unwrap();

        assert!(eng_a.try_start_idle_refill());
        assert!(eng_b.try_start_idle_refill());
        for _ in 0..16 {
            let _ = eng_a.reap_if_done();
            let _ = eng_b.reap_if_done();
        }
        assert_eq!(eng_a.nonce_pool_len(), 1);
        assert_eq!(eng_b.nonce_pool_len(), 1);
        assert_eq!(
            eng_a.debug_pool_slot_words(0),
            eng_b.debug_pool_slot_words(0),
            "RT-05: pool nonce derivation must depend on pool_hmac_key (from hedge_seed), not priv_be"
        );
    }
}
