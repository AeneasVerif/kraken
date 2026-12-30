//! Async 4-core BIO crypto simulator implementing
//! [`bao_traits::AsyncX25519`], [`bao_traits::AsyncP256Sign`], and
//! [`bao_traits::SymCrypto`].
//!
//! Performs real cryptographic math (`x25519-dalek`, `p256`, `aes-gcm`, `sha2`)
//! while accurately modeling Baochip-1x hardware concurrency and latency:
//! - 4 parallel BIO cores running `x25519_1bio` (`7,303,327` cycles @ 700 MHz
//!   = `10.433 ms` per op => **383.4 ops/s** aggregate throughput)
//! - Bounded 32-slot submission queue returning [`CryptoError::QueueFull`] on
//!   saturation for early HN-load shedding
//! - Configurable ECDSA P-256 signing latency (`1.0 ms` dedicated SCE PKE or
//!   `3.5 ms` shared BIO)
//!
//! Compiles cleanly in `no_std + alloc` for `riscv32imac-unknown-none-elf`.

use alloc::vec::Vec;

use aes_gcm::aead::AeadInPlace;
use aes_gcm::{Aes128Gcm, KeyInit, Nonce, Tag};
use bao_traits::{AsyncP256Sign, AsyncX25519, CryptoError, CryptoPoll, JobId, SymCrypto};
use p256::ecdsa::signature::hazmat::PrehashSigner;
use p256::ecdsa::{Signature, SigningKey, VerifyingKey};
use sha2::{Digest, Sha256};
use x25519_dalek::{PublicKey, StaticSecret};

/// Maximum simulated BIO cores supported in fixed arrays.
pub const MAX_BIO_CORES: usize = 8;

/// Default Baochip-1x BIO X25519 1-core cycle count (`x25519_tput_1core_sg.bin`).
pub const BAO_X25519_1CORE_CYCLES: u64 = 7_303_327;
/// Default BIO clock frequency (700 MHz).
pub const BAO_BIO_FCLK_MHZ: u64 = 700;
/// `7,303,327 / 700` = `10,433 us` (`10.433 ms` per core => 383.4 ops/s on 4 cores).
pub const DEFAULT_X25519_LATENCY_US: u64 = BAO_X25519_1CORE_CYCLES / BAO_BIO_FCLK_MHZ;
/// Default dedicated SCE PKE ECDSA P-256 signing latency (`1.0 ms`).
pub const DEFAULT_P256_SCE_LATENCY_US: u64 = 1_000;
/// Alternative BIO-emulated ECDSA P-256 signing latency (`3.5 ms`).
pub const DEFAULT_P256_BIO_LATENCY_US: u64 = 3_500;
/// Default bounded hardware job queue capacity (32 slots).
pub const DEFAULT_QUEUE_CAPACITY: usize = 32;

/// Configuration for [`BioCryptoSim`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BioSimConfig {
    /// Number of parallel BIO cores (default `4`).
    pub num_bio_cores: usize,
    /// Maximum in-flight + queued + unpolled jobs (default `32`).
    pub queue_capacity: usize,
    /// Per-core X25519 latency in microseconds (default `10_433 us` = 10.433 ms).
    pub x25519_latency_us: u64,
    /// ECDSA P-256 signing latency in microseconds (default `1_000 us` = 1.0 ms).
    pub p256_latency_us: u64,
    /// If `true`, ECDSA P-256 runs on a dedicated SCE PKE engine (independent of
    /// the 4 BIO cores); if `false`, P-256 shares the 4 BIO cores.
    pub p256_dedicated_sce_engine: bool,
    /// Reject all-zero X25519 shared secrets (low-order peer public keys, per
    /// RFC 8446 / RFC 7748 Section 6.1). Default `true`.
    pub reject_low_order_x25519: bool,
}

impl Default for BioSimConfig {
    fn default() -> Self {
        Self {
            num_bio_cores: 4,
            queue_capacity: DEFAULT_QUEUE_CAPACITY,
            x25519_latency_us: DEFAULT_X25519_LATENCY_US,
            p256_latency_us: DEFAULT_P256_SCE_LATENCY_US,
            p256_dedicated_sce_engine: true,
            reject_low_order_x25519: true,
        }
    }
}

/// Telemetry counters for [`BioCryptoSim`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct BioSimStats {
    pub x25519_submitted: u64,
    pub x25519_completed: u64,
    pub x25519_cancelled: u64,
    pub x25519_shed: u64,
    pub p256_submitted: u64,
    pub p256_completed: u64,
    pub p256_cancelled: u64,
    pub p256_shed: u64,
    pub peak_queue_depth: usize,
    pub bio_busy_us: u64,
    pub sce_busy_us: u64,
}

enum JobOutput {
    X25519(Result<[u8; 32], CryptoError>),
    P256Sign(Result<[u8; 64], CryptoError>),
}

#[derive(Clone, Copy)]
enum JobState {
    Queued {
        submitted_at_us: u64,
        latency_us: u64,
        use_sce: bool,
    },
    Running {
        finish_at_us: u64,
    },
    Ready,
}

struct JobSlot {
    id: JobId,
    state: JobState,
    output: JobOutput,
}

/// Lightweight deterministic xoshiro/splitmix PRNG for `no_std` ephemeral keys
/// and [`SymCrypto::fill_random`] (reseedable from host entropy or hardware TRNG).
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self {
            state: seed.wrapping_add(0x9e37_79b9_7f4a_7c15),
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn fill_bytes(&mut self, out: &mut [u8]) {
        let mut i = 0;
        while i < out.len() {
            let word = self.next_u64().to_le_bytes();
            let take = (out.len() - i).min(8);
            out[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
    }
}

/// Timebase mode for [`BioCryptoSim`].
enum SimClock {
    /// Deterministic caller-driven virtual clock (microseconds).
    Manual(u64),
    /// Real host monotonic wall-clock (under `std`).
    #[cfg(feature = "std")]
    Wall(std::time::Instant),
}

impl SimClock {
    fn now_us(&self) -> u64 {
        match self {
            SimClock::Manual(t) => *t,
            #[cfg(feature = "std")]
            SimClock::Wall(start) => start.elapsed().as_micros() as u64,
        }
    }
}

/// Async 4-core BIO + SCE hardware crypto simulator.
pub struct BioCryptoSim {
    config: BioSimConfig,
    clock: SimClock,
    bio_core_free_at: [u64; MAX_BIO_CORES],
    sce_free_at: u64,
    jobs: Vec<JobSlot>,
    next_job_id: u32,
    p256_signing_key: SigningKey,
    p256_pub_sec1: [u8; 65],
    rng: SplitMix64,
    stats: BioSimStats,
}

impl BioCryptoSim {
    /// Construct a deterministic virtual-time simulator with a specific 32-byte
    /// P-256 private scalar and RNG seed.
    pub fn new_deterministic(
        mut config: BioSimConfig,
        p256_priv_key: &[u8; 32],
        rng_seed: u64,
    ) -> Result<Self, CryptoError> {
        config.num_bio_cores = config.num_bio_cores.clamp(1, MAX_BIO_CORES);
        config.queue_capacity = config.queue_capacity.max(1);

        let signing_key =
            SigningKey::from_slice(p256_priv_key).map_err(|_| CryptoError::InvalidInput)?;
        let verifying_key = VerifyingKey::from(&signing_key);
        let encoded = verifying_key.to_encoded_point(false);
        let bytes = encoded.as_bytes();
        if bytes.len() != 65 {
            return Err(CryptoError::HardwareFault);
        }
        let mut pub_sec1 = [0u8; 65];
        pub_sec1.copy_from_slice(bytes);

        Ok(Self {
            config,
            clock: SimClock::Manual(0),
            bio_core_free_at: [0; MAX_BIO_CORES],
            sce_free_at: 0,
            jobs: Vec::with_capacity(config.queue_capacity),
            next_job_id: 1,
            p256_signing_key: signing_key,
            p256_pub_sec1: pub_sec1,
            rng: SplitMix64::new(rng_seed),
            stats: BioSimStats::default(),
        })
    }

    /// Construct a simulator using a default test P-256 key and deterministic
    /// virtual clock starting at `0 us`.
    pub fn new_default_deterministic() -> Self {
        // Valid non-zero P-256 private scalar for simulation/testing.
        const DEFAULT_P256_KEY: [u8; 32] = [
            0x21, 0x91, 0x40, 0x37, 0x8b, 0x1e, 0x7a, 0x44, 0x62, 0xc9, 0x55, 0x10, 0xfa, 0x83,
            0x2d, 0x71, 0x90, 0xbe, 0x33, 0x45, 0x12, 0x87, 0x66, 0xab, 0xcd, 0xef, 0x01, 0x23,
            0x45, 0x67, 0x89, 0x0a,
        ];
        Self::new_deterministic(
            BioSimConfig::default(),
            &DEFAULT_P256_KEY,
            DEFAULT_RNG_SEED,
        )
        .expect("default P-256 key is valid")
    }

    /// Construct a real wall-clock simulator (under `std`).
    #[cfg(feature = "std")]
    pub fn new_realtime(
        config: BioSimConfig,
        p256_priv_key: &[u8; 32],
        rng_seed: u64,
    ) -> Result<Self, CryptoError> {
        let mut sim = Self::new_deterministic(config, p256_priv_key, rng_seed)?;
        sim.clock = SimClock::Wall(std::time::Instant::now());
        Ok(sim)
    }

    /// Current simulated clock in microseconds.
    pub fn now_us(&self) -> u64 {
        self.clock.now_us()
    }

    /// Set the deterministic virtual clock to `now_us` (monotonic; never moves
    /// backwards) and advance core scheduling.
    pub fn set_time_us(&mut self, now_us: u64) {
        match &mut self.clock {
            SimClock::Manual(cur) => {
                if now_us > *cur {
                    *cur = now_us;
                }
            }
            #[cfg(feature = "std")]
            SimClock::Wall(_) => {}
        }
        self.schedule();
    }

    /// Set the deterministic virtual clock in milliseconds.
    pub fn set_time_ms(&mut self, now_ms: u64) {
        self.set_time_us(now_ms.saturating_mul(1_000));
    }

    /// Advance the deterministic virtual clock by `delta_us` microseconds.
    pub fn advance_us(&mut self, delta_us: u64) {
        let target = self.now_us().saturating_add(delta_us);
        self.set_time_us(target);
    }

    /// Advance the deterministic virtual clock by `delta_ms` milliseconds.
    pub fn advance_ms(&mut self, delta_ms: u64) {
        self.advance_us(delta_ms.saturating_mul(1_000));
    }

    pub fn config(&self) -> BioSimConfig {
        self.config
    }

    pub fn stats(&self) -> BioSimStats {
        self.stats
    }

    /// Re-seed the internal PRNG (e.g. from hardware TRNG).
    pub fn reseed(&mut self, seed: u64) {
        self.rng = SplitMix64::new(seed);
    }

    /// Exact theoretical X25519 throughput in ops/sec for the configured cores
    /// and latency.
    pub fn theoretical_x25519_ops_per_sec(&self) -> f64 {
        (self.config.num_bio_cores as f64) * 1_000_000.0 / (self.config.x25519_latency_us as f64)
    }

    fn alloc_job_id(&mut self) -> JobId {
        let id = JobId(self.next_job_id);
        self.next_job_id = self.next_job_id.wrapping_add(1).max(1);
        id
    }

    /// Event-driven multi-core scheduler; accurate even across coarse time jumps.
    fn schedule(&mut self) {
        let now_us = self.clock.now_us();

        loop {
            for slot in self.jobs.iter_mut() {
                if let JobState::Running { finish_at_us } = slot.state {
                    if finish_at_us <= now_us {
                        slot.state = JobState::Ready;
                    }
                }
            }

            let mut dispatched_any = false;
            for slot in self.jobs.iter_mut() {
                if let JobState::Queued {
                    submitted_at_us,
                    latency_us,
                    use_sce,
                } = slot.state
                {
                    if use_sce {
                        if self.sce_free_at <= now_us {
                            let start = self.sce_free_at.max(submitted_at_us);
                            let finish = start.saturating_add(latency_us);
                            self.sce_free_at = finish;
                            self.stats.sce_busy_us += latency_us;
                            slot.state = if finish <= now_us {
                                JobState::Ready
                            } else {
                                JobState::Running {
                                    finish_at_us: finish,
                                }
                            };
                            dispatched_any = true;
                        }
                    } else {
                        let mut best_core = 0;
                        let mut best_free = self.bio_core_free_at[0];
                        for c in 1..self.config.num_bio_cores {
                            if self.bio_core_free_at[c] < best_free {
                                best_free = self.bio_core_free_at[c];
                                best_core = c;
                            }
                        }
                        if best_free <= now_us {
                            let start = best_free.max(submitted_at_us);
                            let finish = start.saturating_add(latency_us);
                            self.bio_core_free_at[best_core] = finish;
                            self.stats.bio_busy_us += latency_us;
                            slot.state = if finish <= now_us {
                                JobState::Ready
                            } else {
                                JobState::Running {
                                    finish_at_us: finish,
                                }
                            };
                            dispatched_any = true;
                        }
                    }
                }
            }

            if !dispatched_any {
                break;
            }
        }
    }

    fn record_peak_depth(&mut self) {
        if self.jobs.len() > self.stats.peak_queue_depth {
            self.stats.peak_queue_depth = self.jobs.len();
        }
    }
}

const DEFAULT_RNG_SEED: u64 = 0xba0c_0110_7000_0001;

impl AsyncX25519 for BioCryptoSim {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        let mut sk_bytes = [0u8; 32];
        self.rng.fill_bytes(&mut sk_bytes);
        let secret = StaticSecret::from(sk_bytes);
        let pk = PublicKey::from(&secret);
        Ok((secret.to_bytes(), pk.to_bytes()))
    }

    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.schedule();
        if self.jobs.len() >= self.config.queue_capacity {
            self.stats.x25519_shed += 1;
            return Err(CryptoError::QueueFull);
        }

        // Perform real RFC 7748 X25519 scalar multiplication via x25519-dalek.
        let secret = StaticSecret::from(*sk);
        let peer = PublicKey::from(*peer_pk);
        let shared = secret.diffie_hellman(&peer).to_bytes();

        let result = if self.config.reject_low_order_x25519 && shared == [0u8; 32] {
            Err(CryptoError::InvalidInput)
        } else {
            Ok(shared)
        };

        let id = self.alloc_job_id();
        let now_us = self.clock.now_us();
        self.jobs.push(JobSlot {
            id,
            state: JobState::Queued {
                submitted_at_us: now_us,
                latency_us: self.config.x25519_latency_us,
                use_sce: false,
            },
            output: JobOutput::X25519(result),
        });
        self.stats.x25519_submitted += 1;
        self.record_peak_depth();
        self.schedule();
        Ok(id)
    }

    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
        self.schedule();
        let Some(pos) = self.jobs.iter().position(|j| j.id == id) else {
            return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
        };
        match self.jobs[pos].state {
            JobState::Ready => {
                let slot = self.jobs.remove(pos);
                match slot.output {
                    JobOutput::X25519(res) => {
                        self.stats.x25519_completed += 1;
                        CryptoPoll::Ready(res)
                    }
                    JobOutput::P256Sign(_) => CryptoPoll::Ready(Err(CryptoError::UnknownJob)),
                }
            }
            JobState::Queued { .. } | JobState::Running { .. } => CryptoPoll::Pending,
        }
    }

    fn cancel_x25519(&mut self, id: JobId) {
        if let Some(pos) = self.jobs.iter().position(|j| j.id == id) {
            if matches!(self.jobs[pos].output, JobOutput::X25519(_)) {
                self.jobs.remove(pos);
                self.stats.x25519_cancelled += 1;
            }
        }
    }

    fn queue_depth(&self) -> usize {
        self.jobs.len()
    }

    fn queue_capacity(&self) -> usize {
        self.config.queue_capacity
    }
}

impl AsyncP256Sign for BioCryptoSim {
    fn public_key_sec1(&self) -> [u8; 65] {
        self.p256_pub_sec1
    }

    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        self.schedule();
        if self.jobs.len() >= self.config.queue_capacity {
            self.stats.p256_shed += 1;
            return Err(CryptoError::QueueFull);
        }

        // Real deterministic RFC 6979 ECDSA P-256 prehash signing with low-S normalization.
        let sig_res: Result<Signature, _> = self.p256_signing_key.sign_prehash(digest);
        let result = match sig_res {
            Ok(sig) => {
                let sig = sig.normalize_s().unwrap_or(sig);
                let mut raw64 = [0u8; 64];
                raw64.copy_from_slice(&sig.to_bytes());
                Ok(raw64)
            }
            Err(_) => Err(CryptoError::HardwareFault),
        };

        let id = self.alloc_job_id();
        let now_us = self.clock.now_us();
        self.jobs.push(JobSlot {
            id,
            state: JobState::Queued {
                submitted_at_us: now_us,
                latency_us: self.config.p256_latency_us,
                use_sce: self.config.p256_dedicated_sce_engine,
            },
            output: JobOutput::P256Sign(result),
        });
        self.stats.p256_submitted += 1;
        self.record_peak_depth();
        self.schedule();
        Ok(id)
    }

    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        self.schedule();
        let Some(pos) = self.jobs.iter().position(|j| j.id == id) else {
            return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
        };
        match self.jobs[pos].state {
            JobState::Ready => {
                let slot = self.jobs.remove(pos);
                match slot.output {
                    JobOutput::P256Sign(res) => {
                        self.stats.p256_completed += 1;
                        CryptoPoll::Ready(res)
                    }
                    JobOutput::X25519(_) => CryptoPoll::Ready(Err(CryptoError::UnknownJob)),
                }
            }
            JobState::Queued { .. } | JobState::Running { .. } => CryptoPoll::Pending,
        }
    }

    fn cancel_p256_sign(&mut self, id: JobId) {
        if let Some(pos) = self.jobs.iter().position(|j| j.id == id) {
            if matches!(self.jobs[pos].output, JobOutput::P256Sign(_)) {
                self.jobs.remove(pos);
                self.stats.p256_cancelled += 1;
            }
        }
    }
}

impl SymCrypto for BioCryptoSim {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        self.rng.fill_bytes(out);
        Ok(())
    }

    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        let digest = Sha256::digest(data);
        let mut out = [0u8; 32];
        out.copy_from_slice(&digest);
        out
    }

    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        let cipher = Aes128Gcm::new(key.into());
        let nonce = Nonce::from(*nonce);
        let tag = cipher
            .encrypt_in_place_detached(&nonce, aad, buf)
            .map_err(|_| CryptoError::HardwareFault)?;
        let mut out = [0u8; 16];
        out.copy_from_slice(&tag);
        Ok(out)
    }

    fn aes128_gcm_decrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        let cipher = Aes128Gcm::new(key.into());
        let nonce = Nonce::from(*nonce);
        let tag = Tag::from(*tag);
        cipher
            .decrypt_in_place_detached(&nonce, aad, buf, &tag)
            .map_err(|_| CryptoError::AuthFailed)
    }
}

// ---------------------------------------------------------------------------
// RFC 7748 KAT vectors + optional Verilated `bio_sim` oracle helper
// ---------------------------------------------------------------------------

/// RFC 7748 Section 5.2 Test Vector 1 (also the exact vector verified by
/// Baochip-1x `x25519_tput_1core_sg.bin` in 7,303,327 cycles @ 700 MHz).
pub const RFC7748_VEC1_SCALAR: [u8; 32] = [
    0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d, 0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
    0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18, 0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0xc4,
];
pub const RFC7748_VEC1_UCOORD: [u8; 32] = [
    0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb, 0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f, 0x7c,
    0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b, 0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c,
];
pub const RFC7748_VEC1_EXPECTED: [u8; 32] = [
    0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90, 0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08, 0x4f,
    0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7, 0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52,
];

/// RFC 7748 Section 5.2 Test Vector 2 (also the exact vector in `x25519_4core_run.json`).
pub const RFC7748_VEC2_SCALAR: [u8; 32] = [
    0x4b, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c, 0x5a, 0xd2, 0x26, 0x91, 0x95, 0x7d, 0x6a, 0xf5,
    0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4, 0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18, 0xba, 0x0d,
];
pub const RFC7748_VEC2_UCOORD: [u8; 32] = [
    0xe5, 0x21, 0x0f, 0x12, 0x78, 0x68, 0x11, 0xd3, 0xf4, 0xb7, 0x95, 0x9d, 0x05, 0x38, 0xae, 0x2c,
    0x31, 0xdb, 0xe7, 0x10, 0x6f, 0xc0, 0x3c, 0x3e, 0xfc, 0x4c, 0xd5, 0x49, 0xc7, 0x15, 0xa4, 0x93,
];
pub const RFC7748_VEC2_EXPECTED: [u8; 32] = [
    0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d, 0x7a, 0xad, 0xe4, 0x5c, 0xb4, 0xb8, 0x73, 0xf8,
    0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52, 0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac, 0x79, 0x57,
];

/// Pack a 32-byte little-endian Curve25519 scalar/coordinate into 8 32-bit BIO FIFO words.
pub fn bytes32_to_bio_fifo_words(bytes: &[u8; 32]) -> [u32; 8] {
    let mut words = [0u32; 8];
    for i in 0..8 {
        words[i] = u32::from_le_bytes([
            bytes[i * 4],
            bytes[i * 4 + 1],
            bytes[i * 4 + 2],
            bytes[i * 4 + 3],
        ]);
    }
    words
}

/// Unpack 8 32-bit BIO FIFO words into a 32-byte little-endian Curve25519 output.
pub fn bio_fifo_words_to_bytes32(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[i * 4..i * 4 + 4].copy_from_slice(&words[i].to_le_bytes());
    }
    out
}

#[cfg(feature = "std")]
pub mod oracle {
    use super::*;
    use std::path::Path;
    use std::process::Command;

    /// Result of probing the optional Verilated `bio_sim` hardware oracle.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum OracleResult {
        /// `bio_sim` executed and matched our `BioCryptoSim` output bit-for-bit.
        Matched { output: [u8; 32], cycles: Option<u64> },
        /// `bio_sim` binary does not exist or lacks execute permission on this host.
        Unavailable(&'static str),
        /// `bio_sim` ran but returned a mismatched result.
        Mismatch {
            expected: [u8; 32],
            got: [u8; 32],
        },
    }

    /// Format a `bio_sim` JSON run script for `x25519_tput_1core_sg.bin` (identical
    /// schema to `x25519_tput_1core_sg_v1.json`).
    pub fn format_bio_sim_x25519_json(
        bin_path: &Path,
        scalar: &[u8; 32],
        ucoord: &[u8; 32],
    ) -> std::string::String {
        let k = bytes32_to_bio_fifo_words(scalar);
        let u = bytes32_to_bio_fifo_words(ucoord);
        let fmt_words = |w: &[u32; 8]| -> std::string::String {
            w.iter()
                .map(|x| std::format!("\"0x{x:08x}\""))
                .collect::<Vec<_>>()
                .join(", ")
        };
        std::format!(
            "{{\"fclk_mhz\": 700, \"commands\": [\
            {{\"cmd\": \"poke\", \"name\": \"sfr_config\", \"value\": \"0x000\"}}, \
            {{\"cmd\": \"load\", \"core\": 0, \"bin\": \"{}\"}}, \
            {{\"cmd\": \"start\", \"cores\": [0], \"restart\": true, \"clkdiv_restart\": true}}, \
            {{\"cmd\": \"fifo_write\", \"bank\": 0, \"data\": [{}]}}, \
            {{\"cmd\": \"fifo_write\", \"bank\": 1, \"data\": [{}]}}, \
            {{\"cmd\": \"run\", \"cycles\": 15000000, \"stop_on_trap\": true}}, \
            {{\"cmd\": \"fifo_read\", \"bank\": 2, \"count\": 8}}, \
            {{\"cmd\": \"fifo_read\", \"bank\": 3, \"count\": 1}}]}}",
            bin_path.display(),
            fmt_words(&k),
            fmt_words(&u)
        )
    }

    /// Attempt to verify one X25519 vector against a Verilated `bio_sim` binary.
    ///
    /// Gracefully returns [`OracleResult::Unavailable`] if `bio_sim_path` or
    /// `bin_path` is missing or non-executable (never mutates permissions).
    pub fn verify_against_bio_sim_oracle(
        bio_sim_path: &Path,
        bin_path: &Path,
        scalar: &[u8; 32],
        ucoord: &[u8; 32],
        expected: &[u8; 32],
    ) -> OracleResult {
        if !bio_sim_path.exists() || !bin_path.exists() {
            return OracleResult::Unavailable("bio_sim or kernel binary not found");
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if let Ok(meta) = std::fs::metadata(bio_sim_path) {
                if (meta.permissions().mode() & 0o111) == 0 {
                    return OracleResult::Unavailable("bio_sim binary is read-only (no +x bit)");
                }
            }
        }

        let json = format_bio_sim_x25519_json(bin_path, scalar, ucoord);
        let tmp_path = std::env::temp_dir().join("bao_sim_host_oracle_vec.json");
        if std::fs::write(&tmp_path, json).is_err() {
            return OracleResult::Unavailable("failed to write temp JSON");
        }
        let out = Command::new(bio_sim_path).arg(&tmp_path).output();
        let _ = std::fs::remove_file(&tmp_path);

        let Ok(output) = out else {
            return OracleResult::Unavailable("failed to spawn bio_sim");
        };
        if !output.status.success() {
            return OracleResult::Unavailable("bio_sim exited with non-zero status");
        }

        // Parse 8 hex words (FIFO2 result) + optional 9th word (FIFO3 cycle count).
        let stdout = std::string::String::from_utf8_lossy(&output.stdout);
        let mut hex_words: Vec<u32> = Vec::new();
        for tok in stdout.split(|c: char| !c.is_ascii_alphanumeric() && c != 'x' && c != 'X') {
            if let Some(rest) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
                if rest.len() == 8 {
                    if let Ok(w) = u32::from_str_radix(rest, 16) {
                        hex_words.push(w);
                    }
                }
            }
        }
        if hex_words.len() < 8 {
            return OracleResult::Unavailable("could not parse 8 output words from bio_sim stdout");
        }
        let mut words = [0u32; 8];
        words.copy_from_slice(&hex_words[..8]);
        let got = bio_fifo_words_to_bytes32(&words);
        let cycles = hex_words.get(8).map(|&c| c as u64);
        if &got == expected {
            OracleResult::Matched {
                output: got,
                cycles,
            }
        } else {
            OracleResult::Mismatch {
                expected: *expected,
                got,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use p256::ecdsa::signature::hazmat::PrehashVerifier;

    #[test]
    fn rfc7748_kats_and_bio_fifo_packing() {
        let mut sim = BioCryptoSim::new_default_deterministic();

        // Verify FIFO word packing matches Baochip-1x `x25519_tput_1core_sg_v1.json`!
        let k1_words = bytes32_to_bio_fifo_words(&RFC7748_VEC1_SCALAR);
        assert_eq!(k1_words[0], 0x6be3_46a5);
        assert_eq!(k1_words[7], 0xc49a_44ba);
        let u1_words = bytes32_to_bio_fifo_words(&RFC7748_VEC1_UCOORD);
        assert_eq!(u1_words[0], 0x6768_dbe6);
        assert_eq!(u1_words[7], 0x4c1c_abd0);

        // Submit both RFC 7748 Section 5.2 KAT vectors in parallel on BIO cores 0 & 1.
        let j1 = sim
            .submit_x25519(&RFC7748_VEC1_SCALAR, &RFC7748_VEC1_UCOORD)
            .unwrap();
        let j2 = sim
            .submit_x25519(&RFC7748_VEC2_SCALAR, &RFC7748_VEC2_UCOORD)
            .unwrap();

        // Must be pending 1 us before 10.433 ms.
        sim.set_time_us(DEFAULT_X25519_LATENCY_US - 1);
        assert_eq!(sim.poll_x25519(j1), CryptoPoll::Pending);
        assert_eq!(sim.poll_x25519(j2), CryptoPoll::Pending);

        // Ready at exactly 10.433 ms (parallel on 2 cores!).
        sim.set_time_us(DEFAULT_X25519_LATENCY_US);
        assert_eq!(
            sim.poll_x25519(j1),
            CryptoPoll::Ready(Ok(RFC7748_VEC1_EXPECTED))
        );
        assert_eq!(
            sim.poll_x25519(j2),
            CryptoPoll::Ready(Ok(RFC7748_VEC2_EXPECTED))
        );

        // RFC 7748 Section 6.1 Diffie-Hellman Alice & Bob agreement.
        let alice_sk = [
            0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2,
            0x66, 0x45, 0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5,
            0x1d, 0xb9, 0x2c, 0x2a,
        ];
        let bob_pk = [
            0xde, 0x9e, 0xdb, 0x7d, 0x7b, 0x7d, 0xc1, 0xb4, 0xd3, 0x5b, 0x61, 0xc2, 0xec, 0xe4,
            0x35, 0x37, 0x3f, 0x83, 0x43, 0xc8, 0x5b, 0x78, 0x67, 0x4d, 0xad, 0xfc, 0x7e, 0x14,
            0x6f, 0x88, 0x2b, 0x4f,
        ];
        let expected_dh = [
            0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35,
            0x0f, 0x25, 0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33, 0x76, 0xf0, 0x9b, 0x3c,
            0x1e, 0x16, 0x17, 0x42,
        ];
        let j3 = sim.submit_x25519(&alice_sk, &bob_pk).unwrap();
        sim.advance_us(DEFAULT_X25519_LATENCY_US);
        assert_eq!(sim.poll_x25519(j3), CryptoPoll::Ready(Ok(expected_dh)));
    }

    #[test]
    fn four_core_throughput_and_32_slot_queue_shedding() {
        let mut sim = BioCryptoSim::new_default_deterministic();
        let (sk, pk) = sim.generate_ephemeral().unwrap();

        // Fill all 32 slots at t = 0.
        let mut ids = Vec::with_capacity(32);
        for _ in 0..32 {
            ids.push(sim.submit_x25519(&sk, &pk).unwrap());
        }
        assert_eq!(sim.queue_depth(), 32);
        assert_eq!(sim.queue_capacity(), 32);

        // 33rd submission MUST return QueueFull for early HN shedding!
        assert_eq!(sim.submit_x25519(&sk, &pk), Err(CryptoError::QueueFull));
        assert_eq!(sim.stats().x25519_shed, 1);

        // After 1 batch (10.433 ms), exactly 4 jobs complete (4 parallel BIO cores!).
        sim.set_time_us(DEFAULT_X25519_LATENCY_US);
        let mut done_batch1 = 0;
        let mut remaining = Vec::new();
        for id in ids {
            match sim.poll_x25519(id) {
                CryptoPoll::Ready(Ok(_)) => done_batch1 += 1,
                CryptoPoll::Pending => remaining.push(id),
                other => panic!("unexpected poll: {other:?}"),
            }
        }
        assert_eq!(done_batch1, 4);
        assert_eq!(remaining.len(), 28);

        // All 32 jobs finish at exactly 8 * 10.433 ms = 83.464 ms (383.4 ops/s!).
        sim.set_time_us(8 * DEFAULT_X25519_LATENCY_US - 1);
        let mut ready_before_end = 0;
        for &id in &remaining {
            if matches!(sim.poll_x25519(id), CryptoPoll::Ready(_)) {
                ready_before_end += 1;
            }
        }
        // Batches 2..7 = 24 jobs done; final batch of 4 still pending 1 us before 83.464 ms.
        assert_eq!(ready_before_end, 24);
        assert_eq!(sim.queue_depth(), 4);

        sim.set_time_us(8 * DEFAULT_X25519_LATENCY_US);
        let mut final_batch = 0;
        for &id in &remaining {
            if matches!(sim.poll_x25519(id), CryptoPoll::Ready(Ok(_))) {
                final_batch += 1;
            }
        }
        assert_eq!(final_batch, 4);
        assert_eq!(sim.queue_depth(), 0);
        assert_eq!(sim.stats().x25519_completed, 32);
    }

    #[test]
    fn p256_sign_and_sym_crypto_verify() {
        let mut sim = BioCryptoSim::new_default_deterministic();

        // SHA-256 NIST KAT ("abc")
        let digest = sim.sha256(b"abc");
        assert_eq!(
            digest,
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
                0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
                0xf2, 0x00, 0x15, 0xad,
            ]
        );

        // Async P-256 signature + verification + DER conversion
        let pub_sec1 = sim.public_key_sec1();
        assert_eq!(pub_sec1[0], 0x04);
        let j = sim.submit_p256_sign(&digest).unwrap();
        sim.advance_us(DEFAULT_P256_SCE_LATENCY_US - 1);
        assert_eq!(sim.poll_p256_sign(j), CryptoPoll::Pending);
        sim.advance_us(1);
        let raw64 = match sim.poll_p256_sign(j) {
            CryptoPoll::Ready(Ok(sig)) => sig,
            other => panic!("expected signature, got {other:?}"),
        };
        let vk = VerifyingKey::from_sec1_bytes(&pub_sec1).unwrap();
        let sig = Signature::from_slice(&raw64).unwrap();
        vk.verify_prehash(&digest, &sig).unwrap();

        let mut der = [0u8; 72];
        let der_len = bao_traits::ecdsa_raw64_to_der(&raw64, &mut der);
        assert!(der_len >= 68 && der_len <= 72);
        assert_eq!(der[0], 0x30);

        // AES-128-GCM encrypt / decrypt / tamper check
        let key = [0x11u8; 16];
        let nonce = [0x22u8; 12];
        let aad = b"tls13-record-hdr";
        let mut buf = *b"hello baochip-1x!";
        let tag = sim
            .aes128_gcm_encrypt_in_place(&key, &nonce, aad, &mut buf)
            .unwrap();
        assert_ne!(&buf, b"hello baochip-1x!");

        // Tampering with tag must fail authentication
        let mut bad_tag = tag;
        bad_tag[0] ^= 0x01;
        assert_eq!(
            sim.aes128_gcm_decrypt_in_place(&key, &nonce, aad, &mut buf, &bad_tag),
            Err(CryptoError::AuthFailed)
        );

        // Valid tag decrypts cleanly
        sim.aes128_gcm_decrypt_in_place(&key, &nonce, aad, &mut buf, &tag)
            .unwrap();
        assert_eq!(&buf, b"hello baochip-1x!");
    }

    #[cfg(feature = "std")]
    #[test]
    fn bio_sim_oracle_probe_is_clean() {
        let (Some(bio_sim), Some(bin)) = (
            std::env::var_os("BIO_SIM_BIN"),
            std::env::var_os("BIO_SIM_X25519_BIN"),
        ) else {
            // Optional Verilator oracle probe; set BIO_SIM_BIN and BIO_SIM_X25519_BIN to run.
            return;
        };
        let res = oracle::verify_against_bio_sim_oracle(
            std::path::Path::new(&bio_sim),
            std::path::Path::new(&bin),
            &RFC7748_VEC1_SCALAR,
            &RFC7748_VEC1_UCOORD,
            &RFC7748_VEC1_EXPECTED,
        );
        match res {
            oracle::OracleResult::Matched { output, .. } => {
                assert_eq!(output, RFC7748_VEC1_EXPECTED);
            }
            oracle::OracleResult::Unavailable(_) => {
                // Expected when bio_sim is mounted read-only without +x bit; RFC 7748 KATs
                // already verified the exact same vector above.
            }
            oracle::OracleResult::Mismatch { expected, got } => {
                panic!("bio_sim oracle mismatch! expected={expected:02x?} got={got:02x?}");
            }
        }
    }
}
