#![no_std]
#![no_main]

//! Slim, hardened bare-metal Baochip-1x (`bao1x` / Dabao) HTTPS/TLS 1.3 webserver firmware.
//!
//! Features wired in this build:
//! - Instruction-#1 hardware WDT (`0x4004_1000`, 50 s hard `WDOGRES`) armed by `bao1x-boot-rt`.
//! - Fail-closed SCE TRNG + leaf keygen (`F-01`/`F-02`/`SYM-01`), torn `"BKV1"` recovery (`F-11`),
//!   50 ms PKE hang recovery (`F-13`), CT `u mod p` + SCERAM scrub (`CRYPTO-02/03/04`), volatile
//!   PLL1 spin (`PRO-10-06`), and local-USB-only EP0 vendor reboot (`USB-01`).
//! - Parallel silicon crypto: non-blocking SCE PKE X25519 || 3+1-core BIO P-256/ML-KEM-768
//!   + Core 3 GHASH (RFC 6979 Appendix A.2.5 & FIPS 203 boot KATs).
//! - Plain semantic HTML `/` (~1.4 KiB) + `/status` + `/status.json` + `/status.txt` served
//!   zero-copy from 1 Hz `CachedStatusSnapshots` (`status-page`) backed by live `bao1x-telemetry`.
//! - Optional outbound Let's Encrypt `TLS-ALPN-01` ACME v2 (`--features acme-staging` or `acme-prod`)
//!   via `bao1x-acme-net` (`SharedNetDemux` + `AcmeNetRunner` + hardware `ZkneSymCrypto`).

extern crate alloc;

use alloc::boxed::Box;
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
use alloc::string::String;
use alloc::vec;
use core::fmt::Write;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, Ordering};

use bao_server::{BaoServerConfig, BaoWebServer};
use bao1x_boot_rt::GuardedLinkerHeap;
use bao_traits::AsyncP256Sign;
#[cfg(feature = "pq-mlkem768")]
use bao_traits::{
    CryptoPoll, JobId, MLKEM768_CT_LEN, MLKEM768_EK_LEN, MLKEM768_SS_LEN, Mlkem768Encaps,
};
use bao_traits::{Clock, CryptoError, NvStore, ServerMetrics, SlotId, SymCrypto};
#[cfg(feature = "pq-mlkem768")]
use bao1x_mlkem_bio::{Bio3Mlkem768Driver, MlkemError};
use bao1x_boot_rt::{
    Duart, ResetReason, TickTimer, boot_log_cursor, boot_log_read_from, cycle_counter,
    cycles_to_us, early_init, soft_reboot_to_boot1, wdt_feed, wdt_remaining_ms,
};
#[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
use bao1x_httpd::cert::{BOOT_CERT_NOT_AFTER, BOOT_CERT_NOT_BEFORE};
use bao1x_httpd::cert::{build_self_signed_boot_cert, cert_contains_pubkey, sign_sync_bounded};
use bao1x_httpd::crypto::{
    MmioPkeBackend, PKE_POOL_CAP, PkeEphemeralX25519, RFC6979_P256_KAT_D, RFC6979_P256_KAT_SIG,
    RFC6979_P256_KAT_Z, collect_trng_seed_512, pke_clock_sweep_max_stable,
};
#[cfg(target_arch = "riscv32")]
use bao1x_httpd::crypto::pke_clock_init;
use bao1x_httpd::demo_app::DemoAppHandler;
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
use bao1x_httpd::demo_app::{DemoAppWithVfs, HttpVfs};
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
use bao1x_httpd::key_persist::load_or_provision_key_slot;
use bao1x_httpd::key_persist::{LeafKeyOrigin, load_or_provision_leaf_secret, wipe_bytes};
use bao1x_httpd::nv::{
    NV_ENV_TAG_DEMO, NV_ENV_TAG_PROD, NV_ENV_TAG_STAGING, NoOpCountersNvStore,
};
use bao1x_httpd::{DEVICE_IP, DEVICE_MAC, DEVICE_PREFIX_LEN, SITE_DOMAIN};
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
use bao1x_httpd::ssh_server::{
    BaoSshCommandHandler, BaoSshConfig, BaoSshServer, SSH_PORT, VfsDfSnapshot,
};
use bao1x_p256_bio::{BioP256KernelMode, HardwareBioP256SignEngine, MmioBioP256Transport};
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
use bao1x_rram_vault::KeyVaultSlot;
use bao1x_rram_vault::{HardwareAcmeNvStore, HardwareRram, KeyVaultMMode, mount_hardware_acme_only};
use bao1x_telemetry::{ChipTelemetrySnapshot, DeltaPerfCounters};
use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};
#[cfg(feature = "bio-3plus1-ghash")]
use bao1x_zkne_sym::{BioCore3GhashTransport, BioGhashBackend, MIN_BIO_CORE3_BLOCKS};
use http_core::BaoHttpApp;
use status_page::{BuildConfig, CachedStatusSnapshots, HwStatusInput};
use zeroize::Zeroizing;

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
use acme_min::{AcmeConfig, ChallengeKind};
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
use bao_server::AcmeDriverEvent;
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
use bao1x_acme_net::{
    AcmeNetConfig, AcmeNetRunner, DEFAULT_LOCAL_TCP_PORT_MAX, DEFAULT_LOCAL_TCP_PORT_MIN,
    OutboundUdpFilter, SharedNetDemux, SymCryptoMutex, register_sym_crypto,
};
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
use bao1x_rram_vault::SwP256Signer as AcmeAccountSigner;

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
use bao_sftp::{BaoVfs, RRAM_FS_BASE, RRAM_FS_LEN};
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
use bao1x_rram_vault::RramRegion;
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
use ssh_slim::AuthorizedKey;

/// Key-isolated, `~25 us` non-blocking SSH host P-256 signer state backed by `KeyVaultSlot::SshHost`
/// and the key-independent BIO P-256 precomputed nonce pool (`Wave 27`: eliminates the 165 ms
/// blocking `SwP256Signer` CPU freeze and cuts SSH handshake latency ~20x!).
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
struct SshHostKeyState {
    d_m_le: [u32; 8],
    pub_sec1: [u8; 65],
    ready_ids: [u32; 4],
    ready_sigs: [[u8; 64]; 4],
    next_id: u32,
    needs_refill: bool,
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
impl SshHostKeyState {
    fn from_secret_bytes(sk: &[u8; 32]) -> Result<Self, CryptoError> {
        let (d_m_le, pub_sec1) = ActiveP256Signer::precompute_external_key_be(sk)?;
        Ok(Self {
            d_m_le,
            pub_sec1,
            ready_ids: [0; 4],
            ready_sigs: [[0u8; 64]; 4],
            next_id: 1,
            needs_refill: false,
        })
    }
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
impl Drop for SshHostKeyState {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.d_m_le.zeroize();
        for s in &mut self.ready_sigs {
            s.zeroize();
        }
    }
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
struct BioPooledSshHostSigner<'a> {
    key: &'a mut SshHostKeyState,
    p256: &'a mut ActiveP256Signer,
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
impl AsyncP256Sign for BioPooledSshHostSigner<'_> {
    fn public_key_sec1(&self) -> [u8; 65] {
        self.key.pub_sec1
    }

    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        let Some(slot_idx) = self.key.ready_ids.iter().position(|&id| id == 0) else {
            return Err(CryptoError::QueueFull);
        };
        let Some(sig) = self
            .p256
            .try_sign_from_pool_with_key(&self.key.d_m_le, digest)
        else {
            // Nonce pool momentarily empty: request one 2.2 ms background BIO refill and yield
            // `PendingCrypto` without blocking the CPU!
            self.key.needs_refill = true;
            return Err(CryptoError::QueueFull);
        };
        self.key.needs_refill = false;
        let id = self.key.next_id;
        self.key.next_id = id.wrapping_add(1).max(1);
        self.key.ready_ids[slot_idx] = id;
        self.key.ready_sigs[slot_idx] = sig;
        Ok(JobId(id))
    }

    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        if id.0 == 0 {
            return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
        }
        for i in 0..self.key.ready_ids.len() {
            if self.key.ready_ids[i] == id.0 {
                let sig = self.key.ready_sigs[i];
                self.key.ready_ids[i] = 0;
                wipe_bytes(&mut self.key.ready_sigs[i]);
                return CryptoPoll::Ready(Ok(sig));
            }
        }
        CryptoPoll::Ready(Err(CryptoError::UnknownJob))
    }

    fn cancel_p256_sign(&mut self, id: JobId) {
        if id.0 == 0 {
            return;
        }
        for i in 0..self.key.ready_ids.len() {
            if self.key.ready_ids[i] == id.0 {
                self.key.ready_ids[i] = 0;
                wipe_bytes(&mut self.key.ready_sigs[i]);
                break;
            }
        }
    }
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
mod generated_ssh_keys {
    include!(concat!(env!("OUT_DIR"), "/ssh_authorized_keys.rs"));
}

use bao1x_usb_ncm::{CorigineNcm, DEFAULT_HOST_MAC, PortSpeed as UsbSpeed, TxCoalesceMode};

// ---------------------------------------------------------------------------
// Hard-Capped SRAM Global Allocator & Pool Sizing (`DEP-01` 64 KiB Stack Ready)
// ---------------------------------------------------------------------------

const HEAP_CAP_BYTES: usize = 1_900_000;
const MAX_HTTPS_CONNS: usize = 128;
const MAX_HANDSHAKES: usize = 40;
const GATEWAY_IP: [u8; 4] = [10, 77, 0, 1];
const HTTPS_RX_BUF: usize = 2048;
const HTTPS_TX_BUF: usize = 7_300; // Exact 5 × 1,460 B MSS for overflow slots 8..128
const HTTPS_TX_BUF_FAST: usize = 29_200; // Exact 20 × 1,460 B MSS (`Neon #41 Q1 Rank 1c`: keeps >= 4 MSS unsent during GHASH overlap)
const HTTPS_FAST_TX_SLOTS: usize = 8; // 8×29,200 + 120×7,300 = 1,109,600 B (+46.7 KiB; >205 KiB free heap!)
const WDT_FEED_INTERVAL_MS: u64 = 250;
const TELEMETRY_INTERVAL_MS: u64 = 1_000;
const HEARTBEAT_INTERVAL_MS: u64 = 10_000;
/// Periodic hardware SCE TRNG reseed interval (`10 min`, `XAUD-03-03` break-in recovery).
const TRNG_RESEED_INTERVAL_MS: u64 = 600_000;

#[cfg(feature = "acme-prod")]
const ACME_DIRECTORY_URL: &str = "https://acme-v02.api.letsencrypt.org/directory";
#[cfg(all(feature = "acme-staging", not(feature = "acme-prod")))]
const ACME_DIRECTORY_URL: &str = "https://acme-staging-v02.api.letsencrypt.org/directory";

#[cfg(all(feature = "acme-staging", feature = "acme-prod"))]
compile_error!("features `acme-staging` and `acme-prod` are mutually exclusive");

#[cfg(not(feature = "transport-ncm"))]
compile_error!("USB transport feature `transport-ncm` must be enabled");

#[cfg(not(feature = "pke-x25519"))]
compile_error!("feature `pke-x25519` must be enabled");

#[cfg(not(feature = "bio-3plus1-ghash"))]
compile_error!("feature `bio-3plus1-ghash` must be enabled");

#[cfg(all(feature = "acme-prod", feature = "bench-diag"))]
compile_error!("bench-diag must not be enabled with acme-prod");

type SymEngine = ZkneSymCrypto<Aes128CtrDrbg, BioGhashBackend<BioCore3GhashTransport>>;

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
type AcmeSymEngine = SymEngine;

const ACTIVE_P256_MODE: BioP256KernelMode = BioP256KernelMode::ThreeCore;
type ActiveX25519 = PkeEphemeralX25519<MmioPkeBackend>;
type ActiveP256Signer = HardwareBioP256SignEngine<40>;
type ActiveNvStore = NoOpCountersNvStore<HardwareAcmeNvStore>;

type UsbTransport = CorigineNcm;

#[global_allocator]
static ALLOC: GuardedLinkerHeap = GuardedLinkerHeap::new();

// Pin all large engines & 7.8 KiB status cache in `.bss` to keep the main stack minimal.
static mut SYM_STORAGE: MaybeUninit<SymEngine> = MaybeUninit::uninit();
#[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
static mut USB_STORAGE: MaybeUninit<UsbTransport> = MaybeUninit::uninit();
static mut X25519_STORAGE: MaybeUninit<ActiveX25519> = MaybeUninit::uninit();
static mut P256_STORAGE: MaybeUninit<ActiveP256Signer> = MaybeUninit::uninit();
static mut SERVER_STORAGE: MaybeUninit<BaoWebServer> = MaybeUninit::uninit();
static SERVER_INITIALIZED: AtomicBool = AtomicBool::new(false);
static mut STATUS_CACHE_STORAGE: MaybeUninit<CachedStatusSnapshots> = MaybeUninit::uninit();

#[cfg(feature = "pq-mlkem768")]
static MLKEM_CLOBBERED_IMEM012: AtomicBool = AtomicBool::new(false);
#[cfg(feature = "pq-mlkem768")]
static P256_CLOBBERED_IMEM012: AtomicBool = AtomicBool::new(false);
#[cfg(feature = "pq-mlkem768")]
static mut MLKEM_STORAGE: MaybeUninit<HwBio3Mlkem> = MaybeUninit::uninit();

/// Live 3-core BIO ML-KEM-768 encapsulation provider (`X25519MLKEM768` `0x11EC`).
///
/// Shares BIO Cores `0..2` cleanly with 3-core BIO P-256 (strictly preserving persistent
/// Core 3 Shoup GHASH). Sets `MLKEM_CLOBBERED_IMEM012` whenever BIO `IMEM0..2` is touched so
/// [`PqAwareP256Signer`] automatically invalidates BIO P-256's cached IMEM before its next sign.
#[cfg(feature = "pq-mlkem768")]
#[repr(transparent)]
struct HwBio3Mlkem {
    driver: Bio3Mlkem768Driver,
}

#[cfg(feature = "pq-mlkem768")]
static PQ_KAT_PASSED: AtomicBool = AtomicBool::new(false);

#[cfg(feature = "pq-mlkem768")]
impl HwBio3Mlkem {
    #[inline(never)]
    unsafe fn init_static_silicon() -> &'static mut Self {
        unsafe {
            let slot = core::ptr::addr_of_mut!(MLKEM_STORAGE) as *mut MaybeUninit<Bio3Mlkem768Driver>;
            let drv = Bio3Mlkem768Driver::init_silicon_in_place(&mut *slot);
            &mut *(drv as *mut Bio3Mlkem768Driver as *mut Self)
        }
    }
}

#[cfg(feature = "pq-mlkem768")]
impl Mlkem768Encaps for HwBio3Mlkem {
    #[inline]
    fn is_available(&self) -> bool {
        PQ_KAT_PASSED.load(Ordering::Acquire)
    }

    fn encaps(
        &mut self,
        ek: &[u8; MLKEM768_EK_LEN],
        m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), CryptoError> {
        if !PQ_KAT_PASSED.load(Ordering::Acquire) {
            wipe_bytes(ct_out);
            wipe_bytes(ss_out);
            return Err(CryptoError::HardwareFault);
        }
        // `Helium #90 Rank #8 / Neon #29 L04 / Track 17C`: `tls-slim` + `Bio3Mlkem768Driver::encaps`
        // both run CT `validate_ek(ek)` before any BIO MMIO, so avoid a redundant 3rd scan here;
        // invalidate warm `2K+1P` `IMEM0..2` whenever P-256 ran on BIO since the last PQ encaps,
        // and mark `MLKEM_CLOBBERED_IMEM012` whenever `encaps()` did not reject pre-MMIO.
        if P256_CLOBBERED_IMEM012.swap(false, Ordering::AcqRel) {
            self.driver.invalidate_imem();
        }
        let res = self.driver.encaps(ek, m, ct_out, ss_out);
        if !matches!(res, Err(MlkemError::InvalidEncapKey)) {
            MLKEM_CLOBBERED_IMEM012.store(true, Ordering::Release);
        }
        res.map_err(|e| match e {
            MlkemError::InvalidEncapKey => CryptoError::InvalidInput,
            MlkemError::HardwareFault
            | MlkemError::HardwareTimeout
            | MlkemError::InternalError => CryptoError::HardwareFault,
        })
    }
}

#[cfg(feature = "pq-mlkem768")]
#[inline(always)]
fn mark_p256_clobbered_imem012() {
    MLKEM_CLOBBERED_IMEM012.store(false, Ordering::Release);
    P256_CLOBBERED_IMEM012.store(true, Ordering::Release);
}

/// Shared BIO `IMEM0..2` coherence guard around any [`ActiveP256Signer`] entry point that may
/// touch BIO (`Track 17A + 17C + Helium #116 LOW-01 + Helium #129 HIGH-1`).
///
/// Invalidates P-256's cached IMEM flag whenever [`HwBio3Mlkem`] last wrote `IMEM0..2`, runs `f`,
/// and marks `P256_CLOBBERED_IMEM012` whenever BIO became busy or `imem_loads`/`same_prog_restarts`
/// advanced — keeping `2K+1P` warm across precomputed nonce-pool hits!
#[inline(always)]
fn with_pq_p256_imem_sync<R>(
    p256: &mut ActiveP256Signer,
    f: impl FnOnce(&mut ActiveP256Signer) -> R,
) -> R {
    #[cfg(feature = "pq-mlkem768")]
    {
        let prev_loads = p256.stats().imem_loads;
        let prev_restarts = p256.stats().same_prog_restarts;
        if MLKEM_CLOBBERED_IMEM012.load(Ordering::Acquire) {
            p256.invalidate_loaded_program();
        }
        let res = f(p256);
        let st = p256.stats();
        if !p256.is_idle()
            || st.imem_loads != prev_loads
            || st.same_prog_restarts != prev_restarts
        {
            mark_p256_clobbered_imem012();
        }
        res
    }
    #[cfg(not(feature = "pq-mlkem768"))]
    {
        f(p256)
    }
}

/// Zero-`unsafe` wrapper around [`ActiveP256Signer`] that unconditionally invalidates BIO P-256's
/// cached `IMEM0..2` program immediately before `submit_p256_sign()` whenever [`HwBio3Mlkem`]
/// has overwritten `IMEM0..2` (even inside the SAME `tls_slim::HandshakeSlot::poll_with_mlkem` call!).
#[cfg(feature = "pq-mlkem768")]
struct PqAwareP256Signer<'a>(&'a mut ActiveP256Signer);

#[cfg(feature = "pq-mlkem768")]
impl AsyncP256Sign for PqAwareP256Signer<'_> {
    #[inline]
    fn public_key_sec1(&self) -> [u8; 65] {
        self.0.public_key_sec1()
    }

    #[inline]
    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        let res = with_pq_p256_imem_sync(self.0, |p| p.submit_p256_sign(digest));
        // Also invalidate `2K+1P` on a mid-launch BIO failure (`Helium #116 LOW-01`).
        if res.is_err() {
            mark_p256_clobbered_imem012();
        }
        res
    }

    #[inline]
    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        with_pq_p256_imem_sync(self.0, |p| p.poll_p256_sign(id))
    }

    #[inline]
    fn cancel_p256_sign(&mut self, id: JobId) {
        self.0.cancel_p256_sign(id)
    }
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
static mut ACME_SYM_STORAGE: MaybeUninit<SymCryptoMutex<AcmeSymEngine>> = MaybeUninit::uninit();
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
static ACME_SYM_INITIALIZED: AtomicBool = AtomicBool::new(false);
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
static mut ACME_DEMUX_STORAGE: MaybeUninit<SharedNetDemux<UsbTransport>> = MaybeUninit::uninit();
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
static mut ACME_RUNNER_STORAGE: MaybeUninit<AcmeNetRunner> = MaybeUninit::uninit();
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
static ACME_RUNNER_INITIALIZED: AtomicBool = AtomicBool::new(false);
#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
static mut ACME_ACCT_SIGNER_STORAGE: MaybeUninit<AcmeAccountSigner<2>> = MaybeUninit::uninit();
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
const RAM_FS_CAP: usize = 48 * 1024;
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
type HardwareVfsRegion = RramRegion<RRAM_FS_BASE, RRAM_FS_LEN, HardwareRram>;
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
type HardwareVfs = BaoVfs<HardwareVfsRegion>;

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
static mut SSH_HOST_SIGNER_STORAGE: MaybeUninit<SshHostKeyState> = MaybeUninit::uninit();
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
static mut SSH_SERVER_STORAGE: MaybeUninit<BaoSshServer> = MaybeUninit::uninit();
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
static SSH_SERVER_INITIALIZED: AtomicBool = AtomicBool::new(false);
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
static mut VFS_STORAGE: MaybeUninit<HardwareVfs> = MaybeUninit::uninit();
#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
static VFS_INITIALIZED: AtomicBool = AtomicBool::new(false);

#[inline]
unsafe fn wipe_raw_volatile(ptr: *mut u8, len: usize) {
    unsafe { bao1x_boot_rt::volatile_zero_bytes(ptr, len) };
}

#[inline]
unsafe fn wipe_slot<T>(ptr: *mut MaybeUninit<T>) {
    unsafe { wipe_raw_volatile(ptr.cast::<u8>(), core::mem::size_of::<MaybeUninit<T>>()) };
}

/// Lock-free, zero-alloc, zero-`Drop` hardware crypto peripheral scrub (IFRAM0, BIO, SCERAM,
/// PKERAM, TRNG, and VexRiscv D$/I$ flush) shared by both panic/trap and graceful reboot paths.
#[inline(never)]
fn scrub_hardware_crypto_peripherals() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        const BIO_SFR_CTRL: usize = 0x5012_4000;
        const BIO_SFR_CFGINFO: usize = 0x5012_4004;
        const BIO_SFR_EVENT_CLR: usize = 0x5012_403C;
        const BIO_SFR_FIFO_CLR: usize = 0x5012_4048;
        const SCE_BUSYSR: usize = 0x4002_8010;
        const SCE_RESETRAM: usize = 0x4002_801C;
        const SCE_BUSY_RAMCLR: u32 = 1 << 8;

        // 1. Halt all 4 BIO cores (`SFR_CTRL = 0`), poll `(SFR_CTRL & 0x0FFF) == 0` (`LOW-5`),
        //    and read `SFR_CFGINFO` 4x + fence for `en_sync[3:0] == 0` CDC settle (`bio_bdma.sv:1738`).
        core::ptr::write_volatile(BIO_SFR_CTRL as *mut u32, 0);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        for _ in 0..4_096u32 {
            if (core::ptr::read_volatile(BIO_SFR_CTRL as *const u32) & 0x0FFF) == 0 {
                break;
            }
        }
        for _ in 0..4 {
            let _ = core::ptr::read_volatile(BIO_SFR_CFGINFO as *const u32);
        }
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));

        // 2. Clear BIO FIFOs & events, then zero all 4 x 4 KiB BIO SRAM banks.
        core::ptr::write_volatile(BIO_SFR_FIFO_CLR as *mut u32, 0x0F);
        core::ptr::write_volatile(BIO_SFR_EVENT_CLR as *mut u32, 0x00FF_FFFF);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        let mut addr = 0x5012_5000usize;
        while addr < 0x5012_9000usize {
            core::ptr::write_volatile(addr as *mut u32, 0);
            addr += 4;
        }
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));

        // 2b. Scrub IFRAM0 Core-3 IframMailbox (`0x5000_0000`) + 16 KiB DMA buffer (`0x5000_1000`).
        bao1x_zkne_sym::scrub_ifram0_core3_mailbox_and_buf();

        // 3. Invalidate SCE `combohash` ready flag before resetting SCE control state (`0x5A`),
        //    polling `RAMCLR`, then triggering hardware SCERAM clear (`0xA5`) and `PKERAM` wipe
        //    (`XAUD-R2-01` / `MED-2` / `HTTPD-44-M2` / `RA13-LOW-2`).
        const SCE_SCEMODE: usize = 0x4002_8000;
        const SCE_SUBCLKEN: usize = 0x4002_8004;
        bao1x_zkne_sym::sce_sha256::invalidate_sce_sha256();
        core::ptr::write_volatile(SCE_SCEMODE as *mut u32, 0);
        core::ptr::write_volatile(SCE_SUBCLKEN as *mut u32, 0x1F);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        core::ptr::write_volatile(SCE_RESETRAM as *mut u32, 0x5A);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        // `M-2` / `MED-2`: `SCE_RESETRAM = 0x5A` holds `sceresetn` low for 16 `clksce` cycles
        // before asserting `SCE_BUSY_RAMCLR`; spin up to 64 reads waiting for `!= 0` first.
        for _ in 0..64u32 {
            if (core::ptr::read_volatile(SCE_BUSYSR as *const u32) & SCE_BUSY_RAMCLR) != 0 {
                break;
            }
        }
        for _ in 0..200_000u32 {
            if (core::ptr::read_volatile(SCE_BUSYSR as *const u32) & SCE_BUSY_RAMCLR) == 0 {
                break;
            }
        }
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));

        core::ptr::write_volatile(SCE_SCEMODE as *mut u32, 0);
        core::ptr::write_volatile(SCE_SUBCLKEN as *mut u32, 0x1F);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        core::ptr::write_volatile(SCE_RESETRAM as *mut u32, 0xA5);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        // `M-2` / `MED-2`: 4 dummy `SCE_BUSYSR` reads guarantee `ar_clrram` -> `ramclren` asserts
        // `SCE_BUSY_RAMCLR` before polling for completion (`== 0`).
        for _ in 0..4 {
            let _ = core::ptr::read_volatile(SCE_BUSYSR as *const u32);
        }
        for _ in 0..200_000u32 {
            if (core::ptr::read_volatile(SCE_BUSYSR as *const u32) & SCE_BUSY_RAMCLR) == 0 {
                break;
            }
        }
        // `HTTPD-44-M2`: Explicitly wipe all 8 KiB of `PKERAM` (`m0`+`m1`) via `PKE_AR = 0xFF`
        // (`ramclrar`) with 3x dummy `PKE_FR` reads and bounded `(SCE_BUSYSR & SCE_BUSY_PKE) == 0`
        // poll before reboot.
        const SCE_BUSY_PKE: u32 = 1 << 2;
        const PKE_AR: usize = 0x4002_C004;
        const PKE_FR: usize = 0x4002_C00C;
        core::ptr::write_volatile(SCE_SCEMODE as *mut u32, 0);
        core::ptr::write_volatile(SCE_SUBCLKEN as *mut u32, 0x1F);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        core::ptr::write_volatile(PKE_AR as *mut u32, 0xFF);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        for _ in 0..3 {
            let _ = core::ptr::read_volatile(PKE_FR as *const u32);
        }
        for _ in 0..200_000u32 {
            if (core::ptr::read_volatile(SCE_BUSYSR as *const u32) & SCE_BUSY_PKE) == 0 {
                break;
            }
        }
        // `HIGH-2`: `SCE_RESETRAM = 0xA5` stops at `SEGADDR_RNGA - 1` (`cryptoram.sv:61`) and
        // never wipes `SEG_RNGA` / `SEG_RNGB` (`0x4002_1F00..0x4002_2700`); stop TRNG, power down
        // analog ROs, disable FIFOs, and explicitly volatile-zero all 512 words.
        core::ptr::write_volatile(0x4002_E014usize as *mut u32, 0xA5); // TRNG_AR stop
        core::ptr::write_volatile(0x4002_E004usize as *mut u32, 0);    // TRNG_CRANA off
        core::ptr::write_volatile(0x4002_E000usize as *mut u32, 0);    // TRNG_CRSRC off
        core::ptr::write_volatile(0x4002_8030usize as *mut u32, 0);    // SCE_FIFOEN off
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        let mut rng_addr = 0x4002_1F00usize;
        while rng_addr < 0x4002_2700usize {
            core::ptr::write_volatile(rng_addr as *mut u32, 0);
            rng_addr += 4;
        }
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
    }
    core::sync::atomic::compiler_fence(Ordering::SeqCst);
    bao1x_boot_rt::cache_flush();
}

/// Volatile-wipe all static `.bss` crypto storage slots, optionally including heap-owning
/// server/runner/VFS slots (`include_servers = true` on panic/reboot; `false` when keeping
/// USB crash-log holding alive in [`scrub_static_and_hw_crypto_state`]).
#[cold]
#[inline(never)]
unsafe fn wipe_static_crypto_slots(include_servers: bool) {
    unsafe {
        wipe_slot(core::ptr::addr_of_mut!(SYM_STORAGE));
        wipe_slot(core::ptr::addr_of_mut!(P256_STORAGE));
        wipe_slot(core::ptr::addr_of_mut!(X25519_STORAGE));
        #[cfg(feature = "pq-mlkem768")]
        wipe_slot(core::ptr::addr_of_mut!(MLKEM_STORAGE));
        if include_servers {
            wipe_slot(core::ptr::addr_of_mut!(SERVER_STORAGE));
        }
        #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
        {
            if include_servers {
                wipe_slot(core::ptr::addr_of_mut!(ACME_RUNNER_STORAGE));
            }
            wipe_slot(core::ptr::addr_of_mut!(ACME_ACCT_SIGNER_STORAGE));
            wipe_slot(core::ptr::addr_of_mut!(ACME_SYM_STORAGE));
            #[cfg(feature = "ssh")]
            {
                wipe_slot(core::ptr::addr_of_mut!(SSH_HOST_SIGNER_STORAGE));
                if include_servers {
                    wipe_slot(core::ptr::addr_of_mut!(SSH_SERVER_STORAGE));
                    wipe_slot(core::ptr::addr_of_mut!(VFS_STORAGE));
                }
            }
        }
    }
}

/// `Wave 30`: Poison `GuardedLinkerHeap` (`SeqCst` kill-switch) BEFORE wiping `_sheap.._eheap`
/// lock-free, then trap-clamped wipe of unused main stack (0 B of `_trap_stack` touched!).
#[inline(always)]
unsafe fn scrub_heap_and_stack() {
    ALLOC.mark_scrubbed();
    #[cfg(target_arch = "riscv32")]
    unsafe {
        let (heap_ptr, heap_len) = bao1x_boot_rt::heap_region();
        wipe_raw_volatile(heap_ptr, heap_len);
        bao1x_boot_rt::wipe_unused_main_stack();
    }
}

/// `NEON23-BOOTRT-01`: Strictly lock-free, zero-alloc, zero-`Drop` panic/trap secret-scrub hook
/// invoked at most once by `bao1x-boot-rt` immediately on panic or machine trap before DUART
/// logging and reset. Never calls `drop_in_place` or takes any allocator/mutex lock!
#[cold]
#[inline(never)]
fn panic_scrub_crypto_state() {
    unsafe {
        #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
        {
            ACME_SYM_INITIALIZED.store(false, Ordering::Release);
            ACME_RUNNER_INITIALIZED.store(false, Ordering::Release);
            #[cfg(feature = "ssh")]
            {
                SSH_SERVER_INITIALIZED.store(false, Ordering::Release);
                VFS_INITIALIZED.store(false, Ordering::Release);
            }
            // `Audit #84 HIGH-02`: strictly lock-free revocation (never blocks on `ACTIVE_SYM`).
            bao1x_acme_net::clear_sym_crypto_lock_free();
        }
        SERVER_INITIALIZED.store(false, Ordering::Release);

        wipe_static_crypto_slots(true);
        scrub_heap_and_stack();
    }
    scrub_hardware_crypto_peripherals();
}

/// Scrub static `.bss` crypto slots and hardware crypto peripherals (BIO, IFRAM0, SCERAM,
/// PKERAM, TRNG) while leaving `ALLOC` and the panic scrub hook intact so USB CDC-ACM
/// crash-log holding can safely run before the final reboot (`Helium #127 MED-1`).
#[inline(never)]
fn scrub_static_and_hw_crypto_state() {
    unsafe {
        #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
        {
            ACME_SYM_INITIALIZED.store(false, Ordering::Release);
            bao1x_acme_net::clear_sym_crypto();
        }
        wipe_static_crypto_slots(false);
    }
    scrub_hardware_crypto_peripherals();
}

/// Scrub all static crypto storage slots, heap-owned TLS/ACME state (`XAUD-R2-01`),
/// BIO core SRAM, and SCE RAM before warm reset into `boot1` (`XAUD-01-H02`).
#[inline(never)]
fn scrub_crypto_state_for_reboot() {
    unsafe {
        // `HIGH-1`: Unregister global `ACTIVE_SYM` BEFORE dropping `ACME_RUNNER_STORAGE` or
        // wiping `ACME_SYM_STORAGE` so `ACTIVE_SYM` can never point at zeroed memory.
        #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
        {
            ACME_SYM_INITIALIZED.store(false, Ordering::Release);
            bao1x_acme_net::clear_sym_crypto();
        }

        // `XAUD-R2-01`: Drop initialized heap-owning engines BEFORE wiping their `.bss` slots
        // so heap-allocated TLS session keys, handshake slots, and scratch buffers run `Zeroize`.
        if SERVER_INITIALIZED.swap(false, Ordering::AcqRel) {
            let slot = core::ptr::addr_of_mut!(SERVER_STORAGE);
            core::ptr::drop_in_place((*slot).as_mut_ptr());
        }
        #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
        if ACME_RUNNER_INITIALIZED.swap(false, Ordering::AcqRel) {
            let slot = core::ptr::addr_of_mut!(ACME_RUNNER_STORAGE);
            core::ptr::drop_in_place((*slot).as_mut_ptr());
        }
        #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
        if SSH_SERVER_INITIALIZED.swap(false, Ordering::AcqRel) {
            let slot = core::ptr::addr_of_mut!(SSH_SERVER_STORAGE);
            core::ptr::drop_in_place((*slot).as_mut_ptr());
        }
        #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
        if VFS_INITIALIZED.swap(false, Ordering::AcqRel) {
            let slot = core::ptr::addr_of_mut!(VFS_STORAGE);
            core::ptr::drop_in_place((*slot).as_mut_ptr());
        }

        wipe_static_crypto_slots(true);
        scrub_heap_and_stack();
    }
    scrub_hardware_crypto_peripherals();
    // `Audit #89 LOW`: Disarm panic scrub hook ONLY after graceful scrub finishes completely.
    bao1x_boot_rt::clear_panic_scrub_hook();
}

// ---------------------------------------------------------------------------
// Explicit BIO (700 MHz) & SCE/TRNG Clock Ungating
// ---------------------------------------------------------------------------

#[inline(never)]
fn ungate_bio_and_sce_clocks() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        const SYSCTRL_BASE: usize = 0x4004_0000;
        const SFR_CGUFD_FCLK: usize = SYSCTRL_BASE + 0x14;
        const SFR_CGUSET: usize = SYSCTRL_BASE + 0x2C;
        const SFR_HCLKGR: usize = SYSCTRL_BASE + 0x64;
        const SFR_ICLKGR: usize = SYSCTRL_BASE + 0x68;
        const SFR_PCLKGR: usize = SYSCTRL_BASE + 0x6C;
        const SCE_CTRL_BASE: usize = 0x4002_8000;
        const SCE_SCEMODE: usize = SCE_CTRL_BASE + 0x00;
        const SCE_SUBCLKEN: usize = SCE_CTRL_BASE + 0x04;
        const SCE_BUSYSR: usize = SCE_CTRL_BASE + 0x10;
        const SCE_BUSY_RAMCLR: u32 = 1 << 8;

        let hclk = core::ptr::read_volatile(SFR_HCLKGR as *const u32);
        core::ptr::write_volatile(SFR_HCLKGR as *mut u32, hclk | 0x03);
        let iclk = core::ptr::read_volatile(SFR_ICLKGR as *const u32);
        core::ptr::write_volatile(SFR_ICLKGR as *mut u32, iclk | 0x90);
        let pclk = core::ptr::read_volatile(SFR_PCLKGR as *const u32);
        core::ptr::write_volatile(SFR_PCLKGR as *mut u32, pclk | 0x80);
        core::ptr::write_volatile(SFR_CGUFD_FCLK as *mut u32, 0x0700_01FF);
        core::ptr::write_volatile(SFR_CGUSET as *mut u32, 0x32);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));

        // `RA13-LOW-1`: Only write `SCE_SCEMODE = 0` when non-zero (avoids spurious `modequit`
        // full-SCE reset), and wait M-2 `RAMCLR` settle if a mode transition occurred.
        if core::ptr::read_volatile(SCE_SCEMODE as *const u32) != 0 {
            core::ptr::write_volatile(SCE_SCEMODE as *mut u32, 0);
            core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
            for _ in 0..64u32 {
                if (core::ptr::read_volatile(SCE_BUSYSR as *const u32) & SCE_BUSY_RAMCLR) != 0 {
                    break;
                }
            }
            for _ in 0..200_000u32 {
                if (core::ptr::read_volatile(SCE_BUSYSR as *const u32) & SCE_BUSY_RAMCLR) == 0 {
                    break;
                }
            }
            core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        }
        core::ptr::write_volatile(SCE_SUBCLKEN as *mut u32, 0x1F);
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
}

// ---------------------------------------------------------------------------
// Isolated `#[inline(never)]` Transport Bring-Up, Telemetry & Reboot Helpers
// ---------------------------------------------------------------------------

#[derive(Default, Clone, Copy)]
struct TransportDiagSnapshot {
    rx_ntbs: u64,
    tx_ntbs: u64,
    rx_frames: u64,
    tx_frames: u64,
    rx_bytes: u64,
    tx_bytes: u64,
}

#[inline(never)]
fn build_transport_boxed(clock: &TickTimer) -> Option<Box<UsbTransport>> {
    let mut ncm = Box::new(unsafe { CorigineNcm::new_default_ifram1() });
    ncm.set_mac_addrs(DEVICE_MAC, DEFAULT_HOST_MAC);
    ncm.set_serial_str("BAO1X-HTTPD-NCM");
    ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
    if ncm
        .bringup(UsbSpeed::HighSpeed, false, &mut |ms| {
            wdt_feed();
            clock.delay_ms(ms as u64);
        })
        .is_err()
    {
        let mut duart = Duart;
        let _ = writeln!(duart, "!USB-NCM bringup err -> reboot");
        return None;
    }
    Some(ncm)
}

static mut ACM_LOG_CURSOR: usize = 0;
static mut ACM_PREV_DTR: bool = false;

#[inline]
fn poll_transport(usb: &mut UsbTransport) {
    usb.poll_pending_events();
    let dtr = usb.acm_dtr();
    unsafe {
        if dtr && !ACM_PREV_DTR {
            // Replay retained boot log whenever a new CDC-ACM viewer attaches (`DTR` 0 -> 1).
            ACM_LOG_CURSOR = 0;
        }
        ACM_PREV_DTR = dtr;
        if dtr && !usb.acm_tx_busy() && ACM_LOG_CURSOR != boot_log_cursor() {
            pump_acm_log_cold(usb);
        }
    }
}

#[cold]
#[inline(never)]
unsafe fn pump_acm_log_cold(usb: &mut UsbTransport) {
    let mut buf = [0u8; 511];
    let mut probe = unsafe { ACM_LOG_CURSOR };
    let n = boot_log_read_from(&mut probe, &mut buf);
    if n > 0 {
        let sent = usb.acm_write_log(&buf[..n]);
        if sent > 0 {
            let new_base = probe.saturating_sub(n);
            unsafe {
                ACM_LOG_CURSOR = new_base.wrapping_add(sent);
            }
        }
    }
}

#[inline]
fn flush_transport_tx(usb: &mut UsbTransport) {
    let _ = usb.flush_tx();
}

#[inline]
fn transport_reboot_requested(usb: &UsbTransport) -> bool {
    usb.ep0_reboot_requested()
}

#[inline]
fn transport_diag(usb: &UsbTransport) -> TransportDiagSnapshot {
    let d = &usb.diag;
    TransportDiagSnapshot {
        rx_ntbs: u64::from(d.rx_ntbs_ok),
        tx_ntbs: u64::from(d.tx_ntbs),
        rx_frames: d.rx_frames,
        tx_frames: d.tx_frames,
        rx_bytes: d.rx_bytes,
        tx_bytes: d.tx_bytes,
    }
}

#[cold]
#[inline(never)]
fn hold_usb_log_then_reboot(usb: &mut UsbTransport, clock: &TickTimer, hold_ms: u64) -> ! {
    // `Helium #127 MED-1`: scrub static + HW crypto secrets immediately before holding for logs,
    // keeping `ALLOC` and the panic scrub hook live until `teardown_and_reboot`.
    scrub_static_and_hw_crypto_state();
    wdt_feed();
    let start = clock.now_ms();
    while clock.now_ms().saturating_sub(start) < hold_ms {
        wdt_feed();
        poll_transport(usb);
        if transport_reboot_requested(usb) {
            break;
        }
    }
    teardown_and_reboot(usb, clock)
}

#[cold]
#[inline(never)]
fn hold_usb_log_before_usb_then_reboot(clock: &TickTimer, hold_ms: u64) -> ! {
    // `Helium #127 MED-1`: never wipe `ALLOC` before `build_transport_boxed` allocates `Box<CorigineNcm>`.
    scrub_static_and_hw_crypto_state();
    wdt_feed();
    if let Some(mut usb) = build_transport_boxed(clock) {
        hold_usb_log_then_reboot(&mut usb, clock, hold_ms);
    }
    scrub_crypto_state_for_reboot();
    soft_reboot_to_boot1()
}

#[cold]
#[inline(never)]
fn teardown_and_reboot(usb: &mut UsbTransport, clock: &TickTimer) -> ! {
    let _ = usb.flush_tx();
    let start = clock.now_ms();
    while clock.now_ms().saturating_sub(start) < 20 {
        usb.poll_pending_events();
    }
    wdt_feed();
    usb.teardown_for_reboot(&mut |ms| clock.delay_ms(ms as u64));
    scrub_crypto_state_for_reboot();
    soft_reboot_to_boot1()
}

#[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
#[inline(never)]
fn init_transport_static(clock: &TickTimer) -> Option<&'static mut UsbTransport> {
    let boxed = build_transport_boxed(clock)?;
    Some(unsafe {
        let slot = core::ptr::addr_of_mut!(USB_STORAGE);
        (*slot).write(*boxed)
    })
}

// ---------------------------------------------------------------------------
// Isolated `#[inline(never)]` Hardware Crypto Init (Fail-Closed!)
// ---------------------------------------------------------------------------

#[inline(never)]
fn init_pke_before_usb(
    clock: &TickTimer,
    aclk_hz: u32,
    seed: &[u8; 64],
) -> Result<(&'static mut ActiveX25519, u64, u32), ()> {
    // 1. Verify initial 175 MHz baseline RFC 7748 KAT and initialize directly in place inside
    //    `X25519_STORAGE` (drops boot stack from ~23.6 KiB to < 400 B!).
    let pke = match unsafe {
        let slot = core::ptr::addr_of_mut!(X25519_STORAGE);
        PkeEphemeralX25519::try_init_in_place(
            &mut *slot,
            MmioPkeBackend::new(),
            seed,
            clock.now_ms(),
        )
    } {
        Ok(v) => v,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!PKE RFC7748 KAT failed -> reboot");
            return Err(());
        }
    };
    wdt_feed();

    // 2. Wave 6A (`MED-2`): Auto-sweep `PLL1` (`175 -> 210 -> 233.3 -> 262.5 -> 300.0 MHz`) with
    //    64-iter RFC 7748 stress KAT strictly BEFORE USB-HS bring-up (so `clktop` switches never
    //    disrupt USB enumeration!), `init_sce_sha256_hw()`, `warm_pool()`, and `init_p256_signer()`.
    let (pke_mhz, q1, q2) = match unsafe { pke_clock_sweep_max_stable(pke.backend_mut()) } {
        Ok(triple) => triple,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!PKE PLL1 sweep/revert KAT failed -> reboot");
            return Err(());
        }
    };
    wdt_feed();

    // 3. Measure post-sweep single-op latency at the newly settled `clkpke` frequency.
    let c0 = cycle_counter();
    if pke.run_rfc7748_kat().is_err() {
        let mut duart = Duart;
        let _ = writeln!(duart, "!PKE post-sweep RFC7748 KAT failed -> reboot");
        return Err(());
    }
    let kat_us = cycles_to_us(cycle_counter().wrapping_sub(c0), aclk_hz);
    {
        let mut duart = Duart;
        let _ = writeln!(
            duart,
            "[pke] PLL1 sweep settled at {} MHz (q1={}, q2={}) -> {} us/op",
            pke_mhz, q1, q2, kat_us,
        );
    }
    wdt_feed();

    Ok((pke, kat_us, pke_mhz))
}

#[inline(never)]
fn warm_pke_pool(usb: &mut UsbTransport, pke: &mut ActiveX25519) {
    for target in [8usize, 16, 24, 32] {
        wdt_feed();
        poll_transport(usb);
        let _ = pke.warm_pool(target);
    }
    wdt_feed();
}

/// Initialize Baochip-1x SCE `combohash` hardware SHA-256 & 2-kick HMAC-SHA256 (`0x4002_B000`).
///
/// MUST be called strictly AFTER `init_x25519(...)` so `pke_sce_prepare()` (`SCE_RESETRAM`)
/// runs once at boot before `HF_INIT` loads private `HASHRAM`. Falls back safely to verified
/// software SHA-256 on any init/KAT failure without bricking boot.
#[inline(never)]
fn init_sce_sha256_hw() {
    let mut duart = Duart;
    match unsafe { bao1x_zkne_sym::sce_sha256::init_sce_sha256() } {
        Ok(()) => {
            let _ = writeln!(duart, "[sha256] SCE combohash HW ready (KATs PASS)");
        }
        Err(_) => {
            let _ = writeln!(duart, "[sha256] SCE init failed -> SW fallback");
        }
    }
}

#[cold]
#[inline(never)]
fn run_bio_p256_rfc6979_kat(aclk_hz: u32) -> (bool, u64) {
    // `Helium #100 P0`: Initialize directly in-place inside `P256_STORAGE` (drops boot stack
    // frame from 11,968 B to < 300 B!), then drop + word-aligned `wipe_slot`.
    let transport = unsafe { MmioBioP256Transport::new_hardware() };
    unsafe {
        let slot = core::ptr::addr_of_mut!(P256_STORAGE);
        let Ok(kat_eng) = ActiveP256Signer::init_in_place(
            &mut *slot,
            transport,
            &RFC6979_P256_KAT_D,
            ACTIVE_P256_MODE,
            None,
        ) else {
            wipe_slot(slot);
            return (false, 0);
        };
        // First sign loads + readback-verifies BIO IMEM; second sign measures steady-state warm latency.
        let res1 = sign_sync_bounded(kat_eng, &RFC6979_P256_KAT_Z);
        let out = if !res1.is_ok_and(|sig| sig == RFC6979_P256_KAT_SIG) {
            (false, 0)
        } else {
            let c0 = cycle_counter();
            let res2 = sign_sync_bounded(kat_eng, &RFC6979_P256_KAT_Z);
            let us = cycles_to_us(cycle_counter().wrapping_sub(c0), aclk_hz);
            let ok = res2.is_ok_and(|sig| sig == RFC6979_P256_KAT_SIG);
            (ok, us)
        };
        core::ptr::drop_in_place((*slot).as_mut_ptr());
        wipe_slot(slot);
        out
    }
}

#[inline(never)]
fn construct_p256_signer(
    sk: &[u8; 32],
    hedge_seed: &[u8; 32],
) -> Result<&'static mut ActiveP256Signer, CryptoError> {
    let transport = unsafe { MmioBioP256Transport::new_hardware() };
    unsafe {
        let slot = core::ptr::addr_of_mut!(P256_STORAGE);
        ActiveP256Signer::init_in_place(
            &mut *slot,
            transport,
            sk,
            ACTIVE_P256_MODE,
            Some(hedge_seed),
        )
    }
}

#[cfg(feature = "pq-mlkem768")]
#[inline(never)]
fn run_bio_mlkem768_boot_kat(
    sym: &SymEngine,
    p256: &mut ActiveP256Signer,
    aclk_hz: u32,
) -> (&'static mut HwBio3Mlkem, bool, u64) {
    use subtle::ConstantTimeEq;
    // `NEON29-M02`: Fail-closed boot-time FIPS 203 ML-KEM-768 silicon KAT (`ek=[0;1184]`,
    // `m=[0x42;32]`, 0 B `.rodata` input; digests cross-verified on Verilated RTL & FIPS 203 SW).
    // `Helium #106 MED-01`: Initialize `HwBio3Mlkem` in `.bss` (`MLKEM_STORAGE`) and stage `ek`/`ct`
    // on the heap (wiped before drop) so this frame stays < 256 B (down from 7.0 KiB peak!).
    const BOOT_KAT_CT_SHA256: [u8; 32] = [
        0xd5, 0x4e, 0xce, 0x1b, 0xdb, 0x6f, 0x3c, 0x4a, 0x18, 0x58, 0x9f, 0xe7, 0xd3, 0x52, 0xc6,
        0x4a, 0x65, 0x8e, 0x07, 0x27, 0xda, 0x90, 0xd6, 0x71, 0x74, 0x97, 0x96, 0xc9, 0x72, 0x41,
        0x37, 0x57,
    ];
    const BOOT_KAT_SS: [u8; 32] = [
        0xae, 0x7f, 0x84, 0x6c, 0xd1, 0x66, 0x9d, 0xff, 0x30, 0xdd, 0xf1, 0x32, 0xc0, 0x9e, 0x1e,
        0x05, 0x85, 0xf3, 0xbc, 0x58, 0x78, 0x78, 0x1b, 0x0f, 0x95, 0x19, 0xb6, 0x21, 0xc9, 0xde,
        0x56, 0xf8,
    ];
    let mlkem = unsafe { HwBio3Mlkem::init_static_silicon() };
    let ek_vec = alloc::vec![0u8; MLKEM768_EK_LEN];
    let mut ct_vec = alloc::vec![0u8; MLKEM768_CT_LEN];
    let m = [0x42u8; 32];
    let mut ss = [0u8; MLKEM768_SS_LEN];
    let ct_arr: &mut [u8; MLKEM768_CT_LEN] = (&mut ct_vec[..])
        .try_into()
        .expect("ct_vec len == MLKEM768_CT_LEN");
    let c0 = cycle_counter();
    let res = mlkem.driver.encaps(&ek_vec, &m, ct_arr, &mut ss);
    let kat_us = cycles_to_us(cycle_counter().wrapping_sub(c0), aclk_hz);
    // `Helium #106 HIGH-01 / Track 17C`: ML-KEM boot KAT now leaves `2K+1P` warm in BIO `IMEM0..2`
    // (or scrubbed on error) — invalidate BIO P-256's cached IMEM immediately BEFORE `install_boot_cert`
    // can sign a self-signed cert on fresh boot!
    p256.invalidate_loaded_program();
    MLKEM_CLOBBERED_IMEM012.store(res.is_ok(), Ordering::Release);
    P256_CLOBBERED_IMEM012.store(false, Ordering::Release);
    let ok = if res.is_ok() {
        let ct_sha = sym.sha256(&ct_vec);
        bool::from(ct_sha.ct_eq(&BOOT_KAT_CT_SHA256) & ss.ct_eq(&BOOT_KAT_SS))
    } else {
        false
    };
    wipe_bytes(&mut ct_vec);
    wipe_bytes(&mut ss);
    drop(ct_vec);
    drop(ek_vec);
    PQ_KAT_PASSED.store(ok, Ordering::Release);
    let mut duart = Duart;
    let _ = writeln!(duart, "[bio-pq] 2K+1P KAT ok={} {}us", ok, kat_us);
    (mlkem, ok, kat_us)
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
#[cold]
#[inline(never)]
fn run_p384_boot_kat(aclk_hz: u32) -> bool {
    wdt_feed();
    let c0 = cycle_counter();
    let ok = bao1x_acme_net::tls_provider::run_p384_sha384_boot_kat();
    let p384_us = cycles_to_us(cycle_counter().wrapping_sub(c0), aclk_hz);
    wdt_feed();
    let mut duart = Duart;
    let _ = writeln!(duart, "[p384] ISRG_ROOT_X2 KAT ok={} {}us", ok, p384_us);
    ok
}

#[cfg(feature = "bio-3plus1-ghash")]
#[inline(never)]
fn init_bio_core3_ghash(sym: &SymEngine) -> Result<(), ()> {
    let mut duart = Duart;
    match sym.ghash().transport().init_core3() {
        Ok(rep) => {
            let _ = writeln!(
                duart,
                "[bio-c3] GHASH ready words={} pre={}c tc4={}c",
                rep.imem_words_verified,
                rep.kat_precomp_cycles_x31,
                rep.kat_tc4_cached_cycles_x31,
            );
            Ok(())
        }
        Err(_) => {
            // `Neon #41 Q3 #5`: avoid `{:?}` on `BioCore3Error` (~1.36 KiB `.text` + ~1 KiB `.rodata`).
            let _ = writeln!(duart, "!BIO Core 3 GHASH init/KAT fail -> reboot");
            Err(())
        }
    }
}

#[inline(never)]
fn is_nv_cert_bundle_empty(nv: &ActiveNvStore) -> bool {
    let mut probe = [0u8; 8];
    matches!(nv.load(SlotId::CertBundle, &mut probe), Ok(None))
}

struct P256InitReport {
    signer: &'static mut ActiveP256Signer,
    key_origin: LeafKeyOrigin,
    p256_us: u64,
}

#[inline(never)]
fn init_p256_signer(
    sym: &mut SymEngine,
    nv: &ActiveNvStore,
    aclk_hz: u32,
) -> Result<P256InitReport, ()> {
    let (kat_ok, p256_us) = run_bio_p256_rfc6979_kat(aclk_hz);
    if !kat_ok {
        let mut duart = Duart;
        let _ = writeln!(duart, "!BIO P-256 RFC6979 KAT failed -> reboot");
        return Err(());
    }

    let cert_empty = is_nv_cert_bundle_empty(nv);
    let mut kv = KeyVaultMMode::new(unsafe { HardwareRram::new() });
    let key_res = load_or_provision_leaf_secret(&mut kv, sym, cert_empty);

    let (sk, key_origin) = match key_res {
        Ok(pair) => pair,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!Leaf P-256 key load/provision failed -> reboot");
            return Err(());
        }
    };

    let mut hedge_seed = Zeroizing::new([0u8; 32]);
    if sym.fill_random(&mut *hedge_seed).is_err() {
        return Err(());
    }
    let signer_res = construct_p256_signer(&sk, &hedge_seed);
    drop(hedge_seed);
    drop(sk);
    let signer = match signer_res {
        Ok(s) => s,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!P-256 signer init failed -> reboot");
            return Err(());
        }
    };

    Ok(P256InitReport {
        signer,
        key_origin,
        p256_us,
    })
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
#[inline(never)]
fn init_acme_account_signer(
    sym: &mut SymEngine,
) -> Result<(&'static mut AcmeAccountSigner<2>, LeafKeyOrigin), ()> {
    let mut kv = KeyVaultMMode::new(unsafe { HardwareRram::new() });
    let key_res = load_or_provision_key_slot(&mut kv, KeyVaultSlot::AcmeAccount, sym, true);
    let (sk, origin) = match key_res {
        Ok(pair) => pair,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!ACME account keygen failed -> reboot");
            return Err(());
        }
    };
    let signer_res = AcmeAccountSigner::<2>::from_secret_bytes(&sk);
    drop(sk);
    let signer = match signer_res {
        Ok(s) => s,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!ACME account signer init failed -> reboot");
            return Err(());
        }
    };
    let signer_ref = unsafe {
        let slot = core::ptr::addr_of_mut!(ACME_ACCT_SIGNER_STORAGE);
        (*slot).write(signer)
    };
    Ok((signer_ref, origin))
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
#[inline(never)]
fn init_ssh_host_signer(
    sym: &mut SymEngine,
) -> Result<(&'static mut SshHostKeyState, LeafKeyOrigin), ()> {
    let mut kv = KeyVaultMMode::new(unsafe { HardwareRram::new() });
    let key_res = load_or_provision_key_slot(&mut kv, KeyVaultSlot::SshHost, sym, true);
    let (sk, origin) = match key_res {
        Ok(pair) => pair,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!SSH host keygen failed -> reboot");
            return Err(());
        }
    };
    let signer_res = SshHostKeyState::from_secret_bytes(&sk);
    drop(sk);
    let signer = match signer_res {
        Ok(s) => s,
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "!SSH host signer init failed -> reboot");
            return Err(());
        }
    };
    let signer_ref = unsafe {
        let slot = core::ptr::addr_of_mut!(SSH_HOST_SIGNER_STORAGE);
        (*slot).write(signer)
    };
    Ok((signer_ref, origin))
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
#[inline(never)]
fn init_ssh_server(sym: &mut SymEngine) -> Result<(&'static mut BaoSshServer, usize), ()> {
    let mut seed_bytes = Zeroizing::new([0u8; 8]);
    if sym.fill_random(&mut *seed_bytes).is_err() {
        return Err(());
    }
    let ssh_seed = u64::from_le_bytes(*seed_bytes).max(1);
    drop(seed_bytes);

    let mut cfg = BaoSshConfig::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, ssh_seed);
    cfg.suppress_arp_reply = true;

    let mut auth_keys = alloc::vec::Vec::with_capacity(
        generated_ssh_keys::SSH_AUTHORIZED_ED25519_KEYS.len()
            + generated_ssh_keys::SSH_AUTHORIZED_MLDSA44_ED25519_KEYS.len(),
    );
    for pk in generated_ssh_keys::SSH_AUTHORIZED_ED25519_KEYS {
        auth_keys.push(AuthorizedKey::Ed25519(*pk));
    }
    for pair in generated_ssh_keys::SSH_AUTHORIZED_MLDSA44_ED25519_KEYS {
        auth_keys.push(AuthorizedKey::from_static_mldsa44_ed25519(pair));
    }
    let key_count = auth_keys.len();
    let srv = BaoSshServer::new(cfg, &auth_keys).map_err(|_| ())?;
    let srv_ref = unsafe {
        let slot = core::ptr::addr_of_mut!(SSH_SERVER_STORAGE);
        let r = (*slot).write(srv);
        SSH_SERVER_INITIALIZED.store(true, Ordering::Release);
        r
    };
    Ok((srv_ref, key_count))
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
#[inline(never)]
fn init_hardware_vfs() -> Option<&'static mut HardwareVfs> {
    let region = HardwareVfsRegion::new_user_data(unsafe { HardwareRram::new() });
    match BaoVfs::mount(region, RAM_FS_CAP) {
        Ok(vfs) => Some(unsafe {
            let slot = core::ptr::addr_of_mut!(VFS_STORAGE);
            let r = (*slot).write(vfs);
            VFS_INITIALIZED.store(true, Ordering::Release);
            r
        }),
        Err(_) => {
            let mut duart = Duart;
            let _ = writeln!(duart, "[vfs] RRAM mount failed -> continuing without VFS");
            None
        }
    }
}

#[inline(never)]
fn init_nv_store() -> Result<ActiveNvStore, ()> {
    let env_tag = {
        #[cfg(feature = "acme-prod")]
        {
            let _ = (NV_ENV_TAG_STAGING, NV_ENV_TAG_DEMO);
            NV_ENV_TAG_PROD
        }
        #[cfg(all(feature = "acme-staging", not(feature = "acme-prod")))]
        {
            let _ = (NV_ENV_TAG_PROD, NV_ENV_TAG_DEMO);
            NV_ENV_TAG_STAGING
        }
        #[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
        {
            let _ = (NV_ENV_TAG_PROD, NV_ENV_TAG_STAGING);
            NV_ENV_TAG_DEMO
        }
    };
    match unsafe { mount_hardware_acme_only() } {
        Ok(store) => Ok(NoOpCountersNvStore::new_namespaced(store, env_tag)),
        Err(_) => Err(()),
    }
}

#[inline(never)]
fn init_server<N: bao_traits::NetDevice>(
    net: &mut N,
    clock: &TickTimer,
    tcp_seed: u64,
) -> &'static mut BaoWebServer {
    let mut cfg = BaoServerConfig::default();
    cfg.local_ip = DEVICE_IP;
    cfg.prefix_len = DEVICE_PREFIX_LEN;
    cfg.gateway_ip = Some(GATEWAY_IP);
    cfg.mac_addr = DEVICE_MAC;
    cfg.random_seed = tcp_seed;
    cfg.max_https_conns = MAX_HTTPS_CONNS;
    cfg.https_rx_buf = HTTPS_RX_BUF;
    cfg.https_tx_buf = HTTPS_TX_BUF;
    cfg.https_tx_buf_fast = HTTPS_TX_BUF_FAST;
    cfg.https_fast_tx_slots = HTTPS_FAST_TX_SLOTS;
    cfg.max_handshakes = MAX_HANDSHAKES;
    cfg.heap_limit_bytes = {
        let lim = ALLOC.stats().limit_bytes;
        if lim > 0 { lim as u32 } else { HEAP_CAP_BYTES as u32 }
    };
    cfg.max_concurrent_large_streams = 8;

    unsafe {
        let slot = core::ptr::addr_of_mut!(SERVER_STORAGE);
        let server_ref = (*slot).write(BaoWebServer::new(cfg, net, clock));
        #[cfg(feature = "bench-diag")]
        server_ref.set_cycle_fn(cycle_counter);
        SERVER_INITIALIZED.store(true, Ordering::Release);
        server_ref
    }
}

/// Returns `Ok(true)` if a persisted matching cert chain was loaded from RRAM,
/// `Ok(false)` if a fresh self-signed boot cert was generated and installed, or
/// `Err(())` on CSPRNG / cert generation / ticket key rotation failure (`Helium #34 LOW-8`).
#[cold]
#[inline(never)]
fn install_boot_cert(
    server: &mut BaoWebServer,
    p256: &mut ActiveP256Signer,
    sym: &mut SymEngine,
    nv: &ActiveNvStore,
) -> Result<bool, ()> {
    let (_counters_ok, certs_ok, _acct_ok) = server.load_from_nv(nv);
    let pubkey = p256.public_key_sec1();
    let stored_matches = certs_ok
        && server
            .certs()
            .chain()
            .first()
            .is_some_and(|leaf| cert_contains_pubkey(leaf, &pubkey));

    if !stored_matches {
        let mut serial_seed = [0u8; 16];
        sym.fill_random(&mut serial_seed).map_err(|_| ())?;
        let cert_der =
            build_self_signed_boot_cert(p256, sym, SITE_DOMAIN, DEVICE_IP, &serial_seed)
                .map_err(|_| ())?;
        // Under ACME builds, install temporary self-signed boot cert with `(1, 1)` metadata
        // validity (`XAUD-02-R3-02`) — NOT `(0, 0)` which triggers `install_cert_chain`'s
        // DER auto-parse sentinel — so `RenewalScheduler` waits for synced time and retries
        // with exponential backoff until a real Let's Encrypt cert is issued!
        #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
        let (nb, na) = (1u64, 1u64);
        #[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
        let (nb, na) = (BOOT_CERT_NOT_BEFORE, BOOT_CERT_NOT_AFTER);
        server
            .install_cert_chain(vec![cert_der], nb, na, None)
            .map_err(|_| ())?;
    }

    server.rotate_ticket_key(sym).map_err(|_| ())?;
    Ok(stored_matches)
}

#[inline(never)]
fn format_boot_diag(
    x25519_us: u64,
    pke_mhz: u32,
    p256_us: u64,
    #[cfg(feature = "pq-mlkem768")] pq_kat: (bool, u64),
    #[cfg(any(feature = "acme-staging", feature = "acme-prod"))] p384_ok: bool,
) -> ([u8; 48], usize) {
    struct FixedStr {
        buf: [u8; 48],
        len: usize,
    }
    impl Write for FixedStr {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            let avail = self.buf.len().saturating_sub(self.len);
            let n = s.len().min(avail);
            self.buf[self.len..self.len + n].copy_from_slice(&s.as_bytes()[..n]);
            self.len += n;
            Ok(())
        }
    }
    let mut note = FixedStr {
        buf: [0u8; 48],
        len: 0,
    };
    let p_tag = "bp3";
    let s_tag = if bao1x_zkne_sym::sce_sha256::is_sce_sha256_ready() {
        "hw"
    } else {
        "sw"
    };
    #[cfg(feature = "pq-mlkem768")]
    {
        // e.g. "931u/298M bp3=2220u pq=3965u hw p384" (36 B <= 48 B, zero truncation).
        if pq_kat.0 {
            let _ = write!(
                note,
                "{}u/{}M {}={}u pq={}u {}",
                x25519_us, pke_mhz, p_tag, p256_us, pq_kat.1, s_tag
            );
        } else {
            let _ = write!(
                note,
                "{}u/{}M {}={}u pq=FAIL {}",
                x25519_us, pke_mhz, p_tag, p256_us, s_tag
            );
        }
    }
    #[cfg(not(feature = "pq-mlkem768"))]
    // e.g. "pke=1054u/300M bp3=2270u s=hw p384" (34 B <= 48 B, zero truncation).
    let _ = write!(
        note,
        "pke={}u/{}M {}={}u s={}",
        x25519_us, pke_mhz, p_tag, p256_us, s_tag
    );
    #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
    if p384_ok {
        let _ = note.write_str(" p384");
    }
    (note.buf, note.len)
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
#[inline(never)]
fn init_acme_stack(
    usb_boxed: Box<UsbTransport>,
    sym: &mut SymEngine,
    clock: &TickTimer,
) -> Result<
    (
        &'static mut SharedNetDemux<UsbTransport>,
        &'static mut AcmeNetRunner,
    ),
    (),
> {
    // Register independent hardware ZkneSymCrypto instance for `bao1x-acme-net` rustls client!
    let mut tls_seed = Zeroizing::new([0u8; 64]);
    if sym.fill_random(&mut *tls_seed).is_err() {
        return Err(());
    }
    let tls_drbg = Aes128CtrDrbg::from_seed_512(&tls_seed);
    drop(tls_seed);
    let acme_sym: &'static SymCryptoMutex<AcmeSymEngine> = unsafe {
        let slot = core::ptr::addr_of_mut!(ACME_SYM_STORAGE);
        // `Neon #42 Rank 1`: reuse `SymEngine` type with disabled BIO Core-3 GHASH so ACME does
        // not monomorphize a second `ZkneSymCrypto` engine (`-2.54 KiB` `.text`).
        let r = (*slot).write(SymCryptoMutex::new(ZkneSymCrypto::with_ghash(
            tls_drbg,
            BioGhashBackend::with_threshold(BioCore3GhashTransport::new_disabled(), u32::MAX),
        )));
        ACME_SYM_INITIALIZED.store(true, Ordering::Release);
        r
    };
    register_sym_crypto(acme_sym as &'static SymCryptoMutex<dyn SymCrypto + Send>);

    let mut acme_cfg = AcmeNetConfig::from_sym(sym).map_err(|_| ())?;
    let dns_servers = vec![[1, 1, 1, 1], [8, 8, 8, 8]];
    let udp_filter = OutboundUdpFilter::new(dns_servers.clone(), None);
    let demux = unsafe {
        let slot = core::ptr::addr_of_mut!(ACME_DEMUX_STORAGE);
        (*slot).write(SharedNetDemux::new_with_queue_sizes(
            *usb_boxed,
            DEFAULT_LOCAL_TCP_PORT_MIN,
            DEFAULT_LOCAL_TCP_PORT_MAX,
            udp_filter,
            2,
            8,
        ))
    };

    acme_cfg.mac_addr = DEVICE_MAC;
    acme_cfg.ipv4_addr = DEVICE_IP;
    acme_cfg.prefix_len = DEVICE_PREFIX_LEN;
    acme_cfg.gateway_ipv4 = Some(GATEWAY_IP);
    acme_cfg.dns_servers = dns_servers;
    acme_cfg.suppress_arp_reply = true;
    acme_cfg.require_sntp_before_tls = true;
    acme_cfg.sntp_initial_wait_ms = 12_000;

    let mut runner =
        AcmeNetRunner::try_new(acme_cfg, &mut demux.outbound_net(), clock.now_ms())
            .map_err(|_| ())?;
    let _ = runner.pin_https_directory_url(ACME_DIRECTORY_URL);

    let runner_ref = unsafe {
        let slot = core::ptr::addr_of_mut!(ACME_RUNNER_STORAGE);
        let r = (*slot).write(runner);
        ACME_RUNNER_INITIALIZED.store(true, Ordering::Release);
        r
    };
    Ok((demux, runner_ref))
}

struct LiveTelemetryState {
    snap: ChipTelemetrySnapshot,
    perf: DeltaPerfCounters,
    hw: HwStatusInput,
    idle_cycles: u64,
    prev_rx_bytes: u64,
    prev_tx_bytes: u64,
    prev_sample_ms: u64,
    #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
    ssh_banner_buf: [u8; 768],
    #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
    ssh_banner_len: usize,
}

static BUILD_CONFIG: BuildConfig = BuildConfig {
    version: env!("BAO_BUILD_VERSION"),
    rustc: env!("BAO_BUILD_RUSTC"),
    target: env!("BAO_BUILD_TARGET"),
    profile: env!("BAO_BUILD_PROFILE"),
    features: env!("BAO_BUILD_FEATURES"),
    target_features: env!("BAO_BUILD_TARGET_FEATURES"),
    codegen_flags: env!("BAO_BUILD_CODEGEN_FLAGS"),
    crate_opts: env!("BAO_BUILD_CRATE_OPTS"),
};

impl LiveTelemetryState {
    fn new(now_ms: u64, x25519_us: u64, p256_us: u64, cert_source: &'static str) -> Self {
        let mut hw = HwStatusInput::const_default();
        hw.build_version = Some(BUILD_CONFIG.version);
        hw.build_config = Some(&BUILD_CONFIG);
        hw.pke_x25519_us = x25519_us as u32;
        hw.bio_p256_us = p256_us as u32;
        hw.ephemeral_pool_cap = PKE_POOL_CAP as u16;
        hw.cert_source = cert_source;
        hw.has_src_browser = cfg!(feature = "embed-source");
        #[cfg(feature = "pq-mlkem768")]
        {
            hw.pq_enabled = PQ_KAT_PASSED.load(Ordering::Acquire);
        }
        #[cfg(not(feature = "pq-mlkem768"))]
        {
            hw.pq_enabled = false;
        }
        hw.tcp_stack = if cfg!(feature = "fast-tcp") {
            "bao-tcp-fast"
        } else {
            "smoltcp"
        };
        #[cfg(feature = "pq-mlkem768")]
        {
            hw.bio_label = "BIO 3+1-core";
            hw.bio_mode = "3x P-256/ML-KEM + C3 GHASH";
        }
        #[cfg(all(feature = "bio-3plus1-ghash", not(feature = "pq-mlkem768")))]
        {
            hw.bio_label = "BIO 3+1-core";
            hw.bio_mode = "3x P-256 + C3 GHASH";
        }
        hw.transport_name = "bao0 CDC-NCM";
        Self {
            snap: ChipTelemetrySnapshot::default(),
            perf: DeltaPerfCounters::new(),
            hw,
            idle_cycles: 0,
            prev_rx_bytes: 0,
            prev_tx_bytes: 0,
            prev_sample_ms: now_ms,
            #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
            ssh_banner_buf: [0u8; 768],
            #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
            ssh_banner_len: 0,
        }
    }

    #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
    #[inline]
    fn ssh_banner(&self) -> &[u8] {
        &self.ssh_banner_buf[..self.ssh_banner_len]
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn refresh_1hz(
        &mut self,
        now_ms: u64,
        diag: TransportDiagSnapshot,
        pool_avail: usize,
        handshakes_pq: u64,
        cert_expires_unix: u64,
        now_unix: Option<u64>,
        metrics: &ServerMetrics,
        demo_app: &mut DemoAppHandler<'_>,
    ) {
        self.snap.sample_hardware();
        let delta = self.perf.update(&self.snap, self.idle_cycles);
        self.hw.update_from_telemetry(&self.snap, &delta);
        self.hw.ephemeral_pool_avail = pool_avail as u16;
        self.hw.handshakes_pq = handshakes_pq;
        self.hw.ncm_rx_ntbs = diag.rx_ntbs;
        self.hw.ncm_tx_ntbs = diag.tx_ntbs;
        self.hw.rx_packets = diag.rx_frames;
        self.hw.tx_packets = diag.tx_frames;

        let total_ntbs = diag.rx_ntbs.saturating_add(diag.tx_ntbs);
        let total_frames = diag.rx_frames.saturating_add(diag.tx_frames);
        self.hw.ncm_frames_per_ntb_deci = if total_ntbs > 0 {
            ((total_frames.saturating_mul(10)) / total_ntbs).min(u64::from(u16::MAX)) as u16
        } else {
            0
        };

        let dt_ms = now_ms.saturating_sub(self.prev_sample_ms).max(1);
        let drx = diag.rx_bytes.saturating_sub(self.prev_rx_bytes);
        let dtx = diag.tx_bytes.saturating_sub(self.prev_tx_bytes);
        self.hw.rx_kbps_1s = ((drx.saturating_mul(8)) / dt_ms).min(u64::from(u32::MAX)) as u32;
        self.hw.tx_kbps_1s = ((dtx.saturating_mul(8)) / dt_ms).min(u64::from(u32::MAX)) as u32;
        self.prev_rx_bytes = diag.rx_bytes;
        self.prev_tx_bytes = diag.tx_bytes;
        self.prev_sample_ms = now_ms;

        self.hw.cert_days_remaining = match (now_unix, cert_expires_unix) {
            (Some(now_s), exp) if exp > now_s => Some(((exp - now_s) / 86_400).min(9999) as u16),
            _ => None,
        };

        demo_app.force_refresh(now_ms, metrics, &self.hw);
        #[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
        {
            self.ssh_banner_len = status_page::render_ssh_userauth_banner(
                SITE_DOMAIN,
                demo_app.status_snapshots().text_body(),
                &mut self.ssh_banner_buf,
            )
            .unwrap_or(0);
        }
    }
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
#[inline]
fn reseed_acme_sym_from(sym: &mut SymEngine) {
    if !ACME_SYM_INITIALIZED.load(Ordering::Acquire) {
        return;
    }
    let mut acme_reseed = [0u8; 64];
    if sym.fill_random(&mut acme_reseed).is_ok() {
        let acme_mutex: &SymCryptoMutex<AcmeSymEngine> = unsafe {
            let slot = core::ptr::addr_of!(ACME_SYM_STORAGE);
            (*slot).assume_init_ref()
        };
        if let Some(mut guard) = acme_mutex.try_lock() {
            guard.rng_mut().reseed_512(&acme_reseed);
        }
    }
    wipe_bytes(&mut acme_reseed);
}

/// Periodic hardware entropy refresh (`TRNG_RESEED_INTERVAL_MS`, `XAUD06-R2-H2`):
/// strictly quiesces any active SCE PKE operation via [`PkeEphemeralX25519::quiesce_for_sce`]
/// so SCE MMIO (`0x4002_8000..0x4002_F000`) is 100% idle before invoking `collect_trng_seed_512()`,
/// then reseeds `sym`, `x25519` (ephemeral X25519 DRBG), and `p256` (RFC 6979 hedge).
#[cold]
#[inline(never)]
fn periodic_trng_reseed(
    x25519: &mut ActiveX25519,
    p256: &mut ActiveP256Signer,
    sym: &mut SymEngine,
) {
    if x25519.quiesce_for_sce().is_ok() {
        if let Ok((mut fresh, _)) = unsafe { collect_trng_seed_512() } {
            sym.rng_mut().reseed_512(&fresh);
            #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
            reseed_acme_sym_from(sym);
            let mut x_reseed = [0u8; 64];
            if sym.fill_random(&mut x_reseed).is_ok() {
                x25519.reseed_rng_512(&x_reseed);
            } else {
                x25519.reseed_rng_512(&fresh);
            }
            wipe_bytes(&mut x_reseed);

            let mut h = [0u8; 32];
            if sym.fill_random(&mut h).is_err() {
                h.copy_from_slice(&fresh[..32]);
            }
            p256.reseed_hedge(&h);
            wipe_bytes(&mut h);
            wipe_bytes(&mut fresh);
        }
    }
}

struct PeriodicTimers {
    last_wdt_ms: u64,
    last_telem_ms: u64,
    last_hb_ms: u64,
    last_reseed_ms: u64,
    next_due_ms: u64,
}

impl PeriodicTimers {
    fn new(now_ms: u64) -> Self {
        Self {
            last_wdt_ms: now_ms,
            last_telem_ms: now_ms,
            last_hb_ms: now_ms,
            last_reseed_ms: now_ms,
            next_due_ms: now_ms.saturating_add(WDT_FEED_INTERVAL_MS),
        }
    }

    #[inline]
    fn recompute_next_due(&mut self) {
        self.next_due_ms = self
            .last_wdt_ms
            .saturating_add(WDT_FEED_INTERVAL_MS)
            .min(self.last_telem_ms.saturating_add(TELEMETRY_INTERVAL_MS))
            .min(self.last_reseed_ms.saturating_add(TRNG_RESEED_INTERVAL_MS))
            .min(self.last_hb_ms.saturating_add(HEARTBEAT_INTERVAL_MS));
    }
}

#[inline]
fn pq_aware_dispatch_p256(p256: &mut ActiveP256Signer) {
    with_pq_p256_imem_sync(p256, |p| p.dispatch_next());
}

#[inline]
fn pq_aware_tick_p256(p256: &mut ActiveP256Signer) {
    let _ = p256.reap_if_done();
    pq_aware_dispatch_p256(p256);
}

#[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
#[inline]
fn tick_crypto_engines(x25519: &mut ActiveX25519, p256: &mut ActiveP256Signer, now_ms: u64) {
    x25519.tick(now_ms);
    pq_aware_tick_p256(p256);
}

/// Wave 18 smart nonce-pool refill hysteresis (`Track 17A + 17C + 18D + Helium #116 LOW-01`):
/// - During saturated plain X25519 bursts (`inflight_handshakes() > 0`), skips mid-burst refills
///   so BIO runs direct P-256 at full `300+ HS/s` with zero refill-thrash overhead, while still
///   refilling eagerly between `c=1` handshakes (`inflight_handshakes() == 0`).
/// - During sustained PQ bursts, keeps `2K+1P` warm in `IMEM0..2` until `nonce_pool_len() == 0`,
///   then batch-refills `PQ_BATCH_REFILL_TARGET = 8` nonces in one ~17.6 ms pass (amortizing the
///   ~1.5 ms IMEM swap across 8 consecutive warm PQ handshakes!).
#[cfg(feature = "pq-mlkem768")]
const PQ_BATCH_REFILL_TARGET: usize = 8;

#[inline]
fn maybe_refill_p256_nonce_pool(
    server: &BaoWebServer,
    p256: &mut ActiveP256Signer,
    now_ms: u64,
    last_pq_ms: &mut u64,
    last_pq_count: &mut u64,
    pq_batch_refill: &mut bool,
) {
    #[cfg(feature = "pq-mlkem768")]
    {
        let pq_now = server.handshakes_pq();
        if pq_now != *last_pq_count {
            *last_pq_count = pq_now;
            *last_pq_ms = now_ms;
        }
        let pool_len = p256.nonce_pool_len();
        let inflight = server.inflight_handshakes();
        if pool_len >= PQ_BATCH_REFILL_TARGET
            || (*pq_batch_refill
                && !server.pq_waiting_for_bio()
                && now_ms.saturating_sub(*last_pq_ms) >= 250)
        {
            *pq_batch_refill = false;
        } else if pool_len == 0
            && inflight >= 2
            && *last_pq_count > 0
            && now_ms.saturating_sub(*last_pq_ms) < 250
        {
            // Only engage 8-nonce batch refill under concurrent PQ bursts (`inflight >= 2`) so
            // `c=8` PQ amortizes IMEM swaps (`97+ HS/s`, `0%` err) while `c=1` PQ avoids a
            // 17.6 ms serial tail pause (`p99 ~10.6 ms`, `88+ HS/s`).
            *pq_batch_refill = true;
        }

        if !p256.is_idle() {
            return;
        }
        if !*pq_batch_refill {
            // Outside PQ batch refill, never compete with active in-flight handshakes or a queued PQ job.
            if server.pq_waiting_for_bio()
                || inflight != 0
                || pool_len >= bao1x_p256_bio::NONCE_POOL_CAP
            {
                return;
            }
            if MLKEM_CLOBBERED_IMEM012.load(Ordering::Acquire)
                && now_ms.saturating_sub(*last_pq_ms) < 250
            {
                return;
            }
        }

        let started = with_pq_p256_imem_sync(p256, |p| p.try_start_idle_refill());
        if started {
            mark_p256_clobbered_imem012();
        } else {
            // Fail-safe (`Helium #117 LOW-01`): never stay stuck in batch-refill mode if BIO
            // could not launch a refill (even after `ensure_program_loaded()` touched IMEM).
            *pq_batch_refill = false;
        }
    }
    #[cfg(not(feature = "pq-mlkem768"))]
    {
        let _ = (now_ms, last_pq_ms, last_pq_count, pq_batch_refill);
        if p256.is_idle() && server.inflight_handshakes() == 0 {
            let _ = p256.try_start_idle_refill();
        }
    }
}

#[cold]
#[inline(never)]
fn handle_ep0_reboot(usb: &mut UsbTransport, clock: &TickTimer) -> ! {
    let mut duart = Duart;
    let _ = writeln!(duart, "\r\n[httpd] usb ep0 reboot -> boot1");
    teardown_and_reboot(usb, clock)
}

#[cold]
#[inline(never)]
fn print_heartbeat(server: &BaoWebServer, clock: &TickTimer, x25519: &ActiveX25519) {
    let mut duart = Duart;
    let m = server.metrics(clock, x25519);
    #[cfg(feature = "pq-mlkem768")]
    let _ = writeln!(
        duart,
        "[httpd] up={}s act={}/{} hs_f={} hs_r={} hs_pq={} req={} heap={}/{}B pool={}",
        m.uptime_ms / 1_000,
        m.active_conns,
        m.max_conns,
        m.handshakes_full,
        m.handshakes_resumed,
        server.handshakes_pq(),
        m.requests_total,
        m.heap_used_bytes,
        m.heap_limit_bytes,
        x25519.pool_len(),
    );
    #[cfg(not(feature = "pq-mlkem768"))]
    let _ = writeln!(
        duart,
        "[httpd] up={}s act={}/{} hs_f={} hs_r={} req={} heap={}/{}B pool={}",
        m.uptime_ms / 1_000,
        m.active_conns,
        m.max_conns,
        m.handshakes_full,
        m.handshakes_resumed,
        m.requests_total,
        m.heap_used_bytes,
        m.heap_limit_bytes,
        x25519.pool_len(),
    );
}

#[cfg(all(
    any(feature = "acme-staging", feature = "acme-prod"),
    feature = "bench-diag"
))]
#[cold]
#[inline(never)]
fn run_bench_diag_microbench(sym: &SymEngine) -> (u64, u64) {
    use bao1x_zkne_sym::{Aes128GcmKey, CtBmulGhash};
    let mut buf: alloc::vec::Vec<u8> = alloc::vec::Vec::new();
    if buf.try_reserve_exact(4096).is_ok() {
        buf.resize(4096, 0x5Au8);
        let k = [0x11u8; 16];
        let n1 = [0x22u8; 12];
        let n2 = [0x23u8; 12];
        let aad = [0x17, 0x03, 0x03, 0x10, 0x11];
        let g_bm = Aes128GcmKey::with_ghash(&k, CtBmulGhash);
        let _ = g_bm.encrypt_in_place(&n1, &aad, &mut buf);
        let _ = sym.sha256(&buf[..2048]);
        let t0 = cycle_counter();
        let _ = g_bm.encrypt_in_place(&n2, &aad, &mut buf);
        let c_bm = cycle_counter().wrapping_sub(t0);
        let t1 = cycle_counter();
        let _ = sym.sha256(&buf[..2048]);
        let c_sha = cycle_counter().wrapping_sub(t1);
        (c_bm / 348, c_sha / 348)
    } else {
        (0u64, 0u64)
    }
}

#[cfg(all(
    any(feature = "acme-staging", feature = "acme-prod"),
    feature = "bench-diag"
))]
#[cold]
#[inline(never)]
fn update_bench_diag_note(
    server: &mut BaoWebServer,
    demo_app: &mut DemoAppHandler<'_>,
    mb_bm_us: u64,
    mb_h2_us: u64,
) {
    struct ProfBuf {
        buf: [u8; 32],
        len: usize,
    }
    impl Write for ProfBuf {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            let n = s.len().min(self.buf.len() - self.len);
            self.buf[self.len..self.len + n].copy_from_slice(&s.as_bytes()[..n]);
            self.len += n;
            Ok(())
        }
    }
    let mut note = ProfBuf {
        buf: [0u8; 32],
        len: 0,
    };
    let sc = server.take_stage_cycles();
    if sc.hs / 348_000 >= 10 {
        let _ = write!(
            note,
            "f{} c{} w{} e{} k{}",
            sc.hs_feed / 348_000,
            sc.hs_ch / 348_000,
            sc.hs_wait / 348_000,
            sc.hs_emit / 348_000,
            sc.hs_fin / 348_000,
        );
    } else {
        let _ = write!(note, "BM={} H2={}", mb_bm_us, mb_h2_us);
    }
    if let Ok(s) = core::str::from_utf8(&note.buf[..note.len]) {
        demo_app.set_boot_diag(s);
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn run_periodic_housekeeping(
    timers: &mut PeriodicTimers,
    now_ms: u64,
    usb: &UsbTransport,
    server: &mut BaoWebServer,
    demo_app: &mut DemoAppHandler<'_>,
    telem: &mut LiveTelemetryState,
    x25519: &mut ActiveX25519,
    p256: &mut ActiveP256Signer,
    sym: &mut SymEngine,
    clock: &TickTimer,
    #[cfg(all(
        any(feature = "acme-staging", feature = "acme-prod"),
        feature = "bench-diag"
    ))]
    bench_mb: (u64, u64),
) {
    if now_ms.saturating_sub(timers.last_wdt_ms) >= WDT_FEED_INTERVAL_MS {
        wdt_feed();
        timers.last_wdt_ms = now_ms;
        server.set_heap_stats(ALLOC.stats());
    }

    if now_ms.saturating_sub(timers.last_telem_ms) >= TELEMETRY_INTERVAL_MS {
        timers.last_telem_ms = now_ms;
        let m = server.metrics(clock, x25519);
        let diag = transport_diag(usb);
        #[cfg(all(
            any(feature = "acme-staging", feature = "acme-prod"),
            feature = "bench-diag"
        ))]
        update_bench_diag_note(server, demo_app, bench_mb.0, bench_mb.1);
        telem.refresh_1hz(
            now_ms,
            diag,
            x25519.pool_len(),
            server.handshakes_pq(),
            server.certs().not_after_unix(),
            clock.unix_time_secs(),
            &m,
            demo_app,
        );
    }

    if now_ms.saturating_sub(timers.last_reseed_ms) >= TRNG_RESEED_INTERVAL_MS {
        timers.last_reseed_ms = now_ms;
        periodic_trng_reseed(x25519, p256, sym);
    }

    if now_ms.saturating_sub(timers.last_hb_ms) >= HEARTBEAT_INTERVAL_MS {
        timers.last_hb_ms = now_ms;
        print_heartbeat(server, clock, x25519);
    }

    timers.recompute_next_due();
}

#[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn poll_server_step_direct(
    usb: &mut UsbTransport,
    server: &mut BaoWebServer,
    demo_app: &mut DemoAppHandler<'_>,
    x25519: &mut ActiveX25519,
    p256: &mut ActiveP256Signer,
    #[cfg(feature = "pq-mlkem768")] mlkem: &mut HwBio3Mlkem,
    #[cfg(feature = "pq-mlkem768")] pq_batch_refill: bool,
    sym: &mut SymEngine,
    nv: &mut ActiveNvStore,
    clock: &mut TickTimer,
) -> bool {
    #[cfg(feature = "pq-mlkem768")]
    let made_progress = {
        let bio_busy = pq_batch_refill || !p256.is_idle();
        let mut pq_p256 = PqAwareP256Signer(p256);
        server
            .poll_step_with_app_mlkem(
                usb,
                x25519,
                &mut pq_p256,
                sym,
                nv,
                clock,
                demo_app,
                Some(mlkem),
                bio_busy,
            )
            .made_progress
    };
    #[cfg(not(feature = "pq-mlkem768"))]
    let made_progress = server
        .poll_step_with_app(usb, x25519, p256, sym, nv, clock, demo_app)
        .made_progress;
    #[cfg(feature = "pq-mlkem768")]
    demo_app.set_handshakes_pq(server.handshakes_pq());
    made_progress
}

#[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn run_event_loop(
    usb: &mut UsbTransport,
    server: &mut BaoWebServer,
    demo_app: &mut DemoAppHandler<'_>,
    telem: &mut LiveTelemetryState,
    x25519: &mut ActiveX25519,
    p256: &mut ActiveP256Signer,
    #[cfg(feature = "pq-mlkem768")] mlkem: &mut HwBio3Mlkem,
    sym: &mut SymEngine,
    nv: &mut ActiveNvStore,
    clock: &mut TickTimer,
) -> ! {
    let mut timers = PeriodicTimers::new(clock.now_ms());
    let mut last_pq_ms = clock.now_ms();
    let mut last_pq_count = 0u64;
    let mut pq_batch_refill = false;

    loop {
        let c0 = cycle_counter();
        poll_transport(usb);
        if transport_reboot_requested(usb) {
            handle_ep0_reboot(usb, clock);
        }

        let now_ms_pre = clock.now_ms();
        tick_crypto_engines(x25519, p256, now_ms_pre);

        let made_progress = poll_server_step_direct(
            usb,
            server,
            demo_app,
            x25519,
            p256,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            #[cfg(feature = "pq-mlkem768")]
            pq_batch_refill,
            sym,
            nv,
            clock,
        );
        flush_transport_tx(usb);

        let now_ms = clock.now_ms();
        tick_crypto_engines(x25519, p256, now_ms);
        maybe_refill_p256_nonce_pool(
            server,
            p256,
            now_ms,
            &mut last_pq_ms,
            &mut last_pq_count,
            &mut pq_batch_refill,
        );

        if !made_progress {
            telem.idle_cycles = telem
                .idle_cycles
                .wrapping_add(cycle_counter().wrapping_sub(c0));
        }

        if now_ms >= timers.next_due_ms {
            run_periodic_housekeeping(
                &mut timers,
                now_ms,
                usb,
                server,
                demo_app,
                telem,
                x25519,
                p256,
                sym,
                clock,
            );
        }
    }
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn poll_server_step_acme(
    demux: &mut SharedNetDemux<UsbTransport>,
    server: &mut BaoWebServer,
    demo_app: &mut DemoAppHandler<'_>,
    #[cfg(feature = "ssh")] vfs: Option<&dyn HttpVfs>,
    x25519: &mut ActiveX25519,
    p256: &mut ActiveP256Signer,
    #[cfg(feature = "pq-mlkem768")] mlkem: &mut HwBio3Mlkem,
    #[cfg(feature = "pq-mlkem768")] pq_batch_refill: bool,
    sym: &mut SymEngine,
    nv: &mut ActiveNvStore,
    clock: &mut TickTimer,
) -> bool {
    #[cfg(feature = "ssh")]
    let mut app_view = DemoAppWithVfs { app: demo_app, vfs };
    #[cfg(feature = "ssh")]
    let app_ref = &mut app_view;
    #[cfg(not(feature = "ssh"))]
    let app_ref = demo_app;

    #[cfg(feature = "pq-mlkem768")]
    let made_progress = {
        let bio_busy = pq_batch_refill || !p256.is_idle();
        let mut pq_p256 = PqAwareP256Signer(p256);
        server
            .poll_step_with_app_mlkem(
                &mut demux.direct_server_net(),
                x25519,
                &mut pq_p256,
                sym,
                nv,
                clock,
                app_ref,
                Some(mlkem),
                bio_busy,
            )
            .made_progress
    };
    #[cfg(not(feature = "pq-mlkem768"))]
    let made_progress = server
        .poll_step_with_app(
            &mut demux.direct_server_net(),
            x25519,
            p256,
            sym,
            nv,
            clock,
            app_ref,
        )
        .made_progress;
    #[cfg(feature = "pq-mlkem768")]
    {
        #[cfg(feature = "ssh")]
        app_view.app.set_handshakes_pq(server.handshakes_pq());
        #[cfg(not(feature = "ssh"))]
        demo_app.set_handshakes_pq(server.handshakes_pq());
    }
    made_progress
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
#[cold]
#[inline(never)]
fn handle_acme_progress(
    usb: &mut UsbTransport,
    telem: &mut LiveTelemetryState,
    acme_event: &AcmeDriverEvent,
) {
    flush_transport_tx(usb);
    if matches!(acme_event, AcmeDriverEvent::CertRenewed { .. }) {
        #[cfg(feature = "acme-prod")]
        {
            telem.hw.cert_source = "Let's Encrypt";
        }
        #[cfg(all(feature = "acme-staging", not(feature = "acme-prod")))]
        {
            telem.hw.cert_source = "LE Staging";
        }
        let mut duart = Duart;
        let _ = writeln!(duart, "[acme] cert renewed & installed!");
    }
}

#[cfg(all(feature = "ssh", any(feature = "acme-staging", feature = "acme-prod")))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn poll_ssh_step_acme(
    demux: &mut SharedNetDemux<UsbTransport>,
    ssh_server: &mut BaoSshServer,
    ssh_host_key: &mut SshHostKeyState,
    demo_app: &DemoAppHandler<'_>,
    telem: &LiveTelemetryState,
    x25519: &mut ActiveX25519,
    p256: &mut ActiveP256Signer,
    #[cfg(feature = "pq-mlkem768")] mlkem: &mut HwBio3Mlkem,
    sym: &mut SymEngine,
    vfs: Option<&mut HardwareVfs>,
    clock: &TickTimer,
    now_ms: u64,
) -> bool {
    let mut ssh_handler = BaoSshCommandHandler::from_snapshots(demo_app.status_snapshots());
    if let Some(v) = vfs.as_deref() {
        let rram_total = bao_sftp::RRAM_BLOCK_COUNT * bao_sftp::RRAM_BLOCK_SIZE;
        let rram_used = rram_total.saturating_sub(v.rram().free_bytes());
        ssh_handler = ssh_handler.with_df(VfsDfSnapshot {
            rram_used_bytes: rram_used,
            rram_total_bytes: rram_total,
            rram_inodes: v.rram().inode_count(),
            ram_used_bytes: v.ram().used_bytes(),
            ram_cap_bytes: v.ram().max_bytes(),
            ram_inodes: v.ram().inode_count(),
        });
    }
    let now_unix_s = clock
        .unix_time_secs()
        .unwrap_or(0)
        .min(u64::from(u32::MAX)) as u32;
    #[cfg(feature = "pq-mlkem768")]
    let (ssh_mlkem, ssh_mlkem_busy) = (Some(&mut *mlkem), !p256.is_idle());
    #[cfg(not(feature = "pq-mlkem768"))]
    let (ssh_mlkem, ssh_mlkem_busy) = (None::<&mut bao_traits::NoMlkem768>, false);

    let mut host_signer = BioPooledSshHostSigner {
        key: ssh_host_key,
        p256,
    };
    let ssh_step = ssh_server.poll_step_full(
        &mut demux.ssh_net(),
        x25519,
        &mut host_signer,
        sym,
        ssh_mlkem,
        ssh_mlkem_busy,
        vfs,
        now_ms,
        now_unix_s,
        telem.ssh_banner(),
        &mut ssh_handler,
    );
    if ssh_step.tx_frames > 0 {
        flush_transport_tx(demux.inner_mut());
    }
    ssh_step.rx_frames > 0 || ssh_step.tx_frames > 0 || ssh_step.pending_crypto
}

#[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn run_event_loop_acme(
    demux: &mut SharedNetDemux<UsbTransport>,
    acme_runner: &mut AcmeNetRunner,
    acct_signer: &mut AcmeAccountSigner<2>,
    #[cfg(feature = "ssh")] mut ssh_state: Option<(&mut BaoSshServer, &mut SshHostKeyState)>,
    #[cfg(feature = "ssh")] mut vfs: Option<&'static mut HardwareVfs>,
    server: &mut BaoWebServer,
    demo_app: &mut DemoAppHandler<'_>,
    telem: &mut LiveTelemetryState,
    x25519: &mut ActiveX25519,
    p256: &mut ActiveP256Signer,
    #[cfg(feature = "pq-mlkem768")] mlkem: &mut HwBio3Mlkem,
    sym: &mut SymEngine,
    nv: &mut ActiveNvStore,
    clock: &mut TickTimer,
) -> ! {
    let mut timers = PeriodicTimers::new(clock.now_ms());
    let mut last_pq_ms = clock.now_ms();
    let mut last_pq_count = 0u64;
    let mut pq_batch_refill = false;
    #[cfg(feature = "ssh")]
    let mut ssh_reserve_until_ms = 0u64;
    #[cfg(feature = "ssh")]
    let mut ssh_consec_turns = 0u8;

    // Opt-in diagnostic symmetric microbench (`--features bench-diag` only, never in `acme-prod`,
    // `XAUD-W3AB-M01`: zero live-leaf-key signing, zero unzeroized ephemeral secrets, fallible alloc).
    #[cfg(feature = "bench-diag")]
    let bench_mb = run_bench_diag_microbench(sym);

    loop {
        let c0 = cycle_counter();
        poll_transport(demux.inner_mut());
        if transport_reboot_requested(demux.inner()) {
            handle_ep0_reboot(demux.inner_mut(), clock);
        }

        demux.set_active_sntp(acme_runner.active_sntp_endpoint());

        let now_ms_pre = clock.now_ms();
        x25519.tick(now_ms_pre);
        let p256_idle = p256.reap_if_done();

        // `Helium #129 MED-1`: If SSH just completed a priority nonce refill (`pool_len > 0`
        // while `needs_refill` is still armed), let SSH consume its newly minted nonce (~25 us
        // CPU-only) BEFORE `pq_aware_dispatch_p256` or `poll_server_step_acme` can pop it!
        #[cfg(feature = "ssh")]
        let ssh_refill_consumed = if let Some((ssh_server, ssh_host_key)) = ssh_state.as_mut() {
            if ssh_host_key.needs_refill && p256.nonce_pool_len() > 0 {
                poll_ssh_step_acme(
                    demux,
                    ssh_server,
                    ssh_host_key,
                    demo_app,
                    telem,
                    x25519,
                    p256,
                    #[cfg(feature = "pq-mlkem768")]
                    mlkem,
                    sym,
                    vfs.as_deref_mut(),
                    clock,
                    now_ms_pre,
                )
            } else {
                false
            }
        } else {
            false
        };
        #[cfg(not(feature = "ssh"))]
        let ssh_refill_consumed = false;

        // `Wave 29` decoupled fair BIO turn-taking: `reap_if_done()` reaps any completed
        // Port-443 P-256 job WITHOUT greedily dispatching the next queued HTTPS job. If an
        // SSH client is waiting on BIO Cores `0..2` for `mlkem768x25519-sha256` or a 1-nonce
        // pool refill, SSH gets a bounded 1:1 fair turn (`50 ms` TTL) BEFORE `dispatch_next()`
        // hands BIO back to Port-443 HTTPS!
        #[cfg(feature = "ssh")]
        let ssh_wants_bio = if let Some((ssh_server, ssh_host_key)) = ssh_state.as_ref() {
            (ssh_host_key.needs_refill && p256.nonce_pool_len() == 0)
                || ssh_server.has_waiting_mlkem()
        } else {
            false
        };
        #[cfg(feature = "ssh")]
        {
            if ssh_wants_bio {
                if ssh_reserve_until_ms == 0 {
                    ssh_reserve_until_ms = now_ms_pre.saturating_add(50);
                }
            } else {
                ssh_reserve_until_ms = 0;
                ssh_consec_turns = 0;
            }
        }
        #[cfg(feature = "ssh")]
        let ssh_pre_progress = ssh_refill_consumed
            || if ssh_wants_bio && p256_idle && ssh_consec_turns == 0 {
                if let Some((ssh_server, ssh_host_key)) = ssh_state.as_mut() {
                    if ssh_host_key.needs_refill && p256.nonce_pool_len() == 0 {
                        let started =
                            with_pq_p256_imem_sync(p256, |p| p.try_start_priority_refill());
                        if started {
                            #[cfg(feature = "pq-mlkem768")]
                            mark_p256_clobbered_imem012();
                            ssh_consec_turns = 1;
                            ssh_reserve_until_ms = 0;
                        }
                        started
                    } else if ssh_server.has_waiting_mlkem() {
                        let prog = poll_ssh_step_acme(
                            demux,
                            ssh_server,
                            ssh_host_key,
                            demo_app,
                            telem,
                            x25519,
                            p256,
                            #[cfg(feature = "pq-mlkem768")]
                            mlkem,
                            sym,
                            vfs.as_deref_mut(),
                            clock,
                            now_ms_pre,
                        );
                        if prog {
                            ssh_consec_turns = 1;
                            ssh_reserve_until_ms = 0;
                        }
                        prog
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            };
        #[cfg(feature = "ssh")]
        if !ssh_pre_progress
            && p256_idle
            && (!ssh_wants_bio || ssh_consec_turns > 0 || now_ms_pre >= ssh_reserve_until_ms)
        {
            pq_aware_dispatch_p256(p256);
            ssh_consec_turns = 0;
        }
        #[cfg(not(feature = "ssh"))]
        let ssh_pre_progress = {
            let _ = ssh_refill_consumed;
            pq_aware_dispatch_p256(p256);
            false
        };

        let server_progress = poll_server_step_acme(
            demux,
            server,
            demo_app,
            #[cfg(feature = "ssh")]
            vfs.as_deref().map(|v| v as &dyn HttpVfs),
            x25519,
            p256,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            #[cfg(feature = "pq-mlkem768")]
            pq_batch_refill,
            sym,
            nv,
            clock,
        );
        flush_transport_tx(demux.inner_mut());

        #[cfg(feature = "pq-mlkem768")]
        let acme_step = {
            let mut pq_p256 = PqAwareP256Signer(p256);
            acme_runner.drive_server(
                server,
                &mut demux.outbound_net(),
                acct_signer,
                &mut pq_p256,
                sym,
                nv,
                clock,
            )
        };
        #[cfg(not(feature = "pq-mlkem768"))]
        let acme_step = acme_runner.drive_server(
            server,
            &mut demux.outbound_net(),
            acct_signer,
            p256,
            sym,
            nv,
            clock,
        );
        let acme_progress = acme_step.made_progress;
        if acme_progress {
            handle_acme_progress(demux.inner_mut(), telem, &acme_step.acme_event);
        }

        let now_ms = clock.now_ms();
        #[cfg(feature = "ssh")]
        let ssh_progress = ssh_pre_progress
            || if let Some((ssh_server, ssh_host_key)) = ssh_state.as_mut() {
                // 1-cycle idle fast-path skip when Port 22 has zero queued frames and zero active
                // TCP/SSH slots.
                if !demux.ssh_rx_is_empty() || ssh_server.has_pending_work() {
                    poll_ssh_step_acme(
                        demux,
                        ssh_server,
                        ssh_host_key,
                        demo_app,
                        telem,
                        x25519,
                        p256,
                        #[cfg(feature = "pq-mlkem768")]
                        mlkem,
                        sym,
                        vfs.as_deref_mut(),
                        clock,
                        now_ms,
                    )
                } else {
                    false
                }
            } else {
                false
            };
        #[cfg(not(feature = "ssh"))]
        let ssh_progress = ssh_pre_progress;

        x25519.tick(now_ms);
        #[cfg(feature = "ssh")]
        if ssh_wants_bio && ssh_consec_turns == 0 {
            let _ = p256.reap_if_done();
        } else {
            pq_aware_tick_p256(p256);
        }
        #[cfg(not(feature = "ssh"))]
        pq_aware_tick_p256(p256);
        maybe_refill_p256_nonce_pool(
            server,
            p256,
            now_ms,
            &mut last_pq_ms,
            &mut last_pq_count,
            &mut pq_batch_refill,
        );

        if !server_progress && !acme_progress && !ssh_progress {
            telem.idle_cycles = telem
                .idle_cycles
                .wrapping_add(cycle_counter().wrapping_sub(c0));
        }

        if now_ms >= timers.next_due_ms {
            run_periodic_housekeeping(
                &mut timers,
                now_ms,
                demux.inner(),
                server,
                demo_app,
                telem,
                x25519,
                p256,
                sym,
                clock,
                #[cfg(feature = "bench-diag")]
                bench_mb,
            );
        }
    }
}

/// Fail-closed NIST SP 800-38D Test Case 4 AES-128-GCM boot KAT across BOTH ACME and non-ACME
/// builds: verifies exact ciphertext, tag, 1-bit flipped bad-tag reject-before-decrypt, and
/// valid decrypt plaintext roundtrip (`XAUD-W3AB-R2-INFO-02` / `XAUD-W4A-L04`).
#[cold]
#[inline(never)]
fn run_aes128_gcm_tc4_kat(sym: &SymEngine) -> bool {
    const TC4_KEY: [u8; 16] = [
        0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c, 0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30,
        0x83, 0x08,
    ];
    const TC4_IV: [u8; 12] = [
        0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88,
    ];
    const TC4_AAD: [u8; 20] = [
        0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef, 0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad,
        0xbe, 0xef, 0xab, 0xad, 0xda, 0xd2,
    ];
    const TC4_ORIG_PT: [u8; 60] = [
        0xd9, 0x31, 0x32, 0x25, 0xf8, 0x84, 0x06, 0xe5, 0xa5, 0x59, 0x09, 0xc5, 0xaf, 0xf5,
        0x26, 0x9a, 0x86, 0xa7, 0xa9, 0x53, 0x15, 0x34, 0xf7, 0xda, 0x2e, 0x4c, 0x30, 0x3d,
        0x8a, 0x31, 0x8a, 0x72, 0x1c, 0x3c, 0x0c, 0x95, 0x95, 0x68, 0x09, 0x53, 0x2f, 0xcf,
        0x0e, 0x24, 0x49, 0xa6, 0xb5, 0x25, 0xb1, 0x6a, 0xed, 0xf5, 0xaa, 0x0d, 0xe6, 0x57,
        0xba, 0x63, 0x7b, 0x39,
    ];
    const TC4_EXP_CT: [u8; 60] = [
        0x42, 0x83, 0x1e, 0xc2, 0x21, 0x77, 0x74, 0x24, 0x4b, 0x72, 0x21, 0xb7, 0x84, 0xd0,
        0xd4, 0x9c, 0xe3, 0xaa, 0x21, 0x2f, 0x2c, 0x02, 0xa4, 0xe0, 0x35, 0xc1, 0x7e, 0x23,
        0x29, 0xac, 0xa1, 0x2e, 0x21, 0xd5, 0x14, 0xb2, 0x54, 0x66, 0x93, 0x1c, 0x7d, 0x8f,
        0x6a, 0x5a, 0xac, 0x84, 0xaa, 0x05, 0x1b, 0xa3, 0x0b, 0x39, 0x6a, 0x0a, 0xac, 0x97,
        0x3d, 0x58, 0xe0, 0x91,
    ];
    const TC4_EXP_TAG: [u8; 16] = [
        0x5b, 0xc9, 0x4f, 0xbc, 0x32, 0x21, 0xa5, 0xdb, 0x94, 0xfa, 0xe9, 0x5a, 0xe7, 0x12,
        0x1a, 0x47,
    ];
    let mut buf = TC4_ORIG_PT;
    let enc_ok = sym
        .aes128_gcm_encrypt_in_place(&TC4_KEY, &TC4_IV, &TC4_AAD, &mut buf)
        .ok()
        == Some(TC4_EXP_TAG)
        && buf == TC4_EXP_CT;
    let mut bad_tag = TC4_EXP_TAG;
    bad_tag[15] ^= 0x01;
    let reject_ok = enc_ok
        && sym
            .aes128_gcm_decrypt_in_place(&TC4_KEY, &TC4_IV, &TC4_AAD, &mut buf, &bad_tag)
            == Err(CryptoError::AuthFailed)
        && buf == TC4_EXP_CT;
    reject_ok
        && sym
            .aes128_gcm_decrypt_in_place(&TC4_KEY, &TC4_IV, &TC4_AAD, &mut buf, &TC4_EXP_TAG)
            .is_ok()
        && buf == TC4_ORIG_PT
}

// ---------------------------------------------------------------------------
// Entry Point (Tiny Stack Frame!)
// ---------------------------------------------------------------------------

struct PostUsbBootCrypto {
    nv: ActiveNvStore,
    p256: &'static mut ActiveP256Signer,
    key_origin: LeafKeyOrigin,
    p256_us: u64,
    #[cfg(feature = "pq-mlkem768")]
    mlkem: &'static mut HwBio3Mlkem,
    #[cfg(feature = "pq-mlkem768")]
    pq_kat: (bool, u64),
}

#[cold]
#[inline(never)]
fn init_post_usb_crypto_and_nv(
    usb: &mut UsbTransport,
    x25519: &mut ActiveX25519,
    sym: &mut SymEngine,
    aclk_hz: u32,
    clock: &TickTimer,
) -> PostUsbBootCrypto {
    warm_pke_pool(usb, x25519);
    let nv = init_nv_store().unwrap_or_else(|()| {
        let _ = writeln!(Duart, "!NV store init failed");
        hold_usb_log_then_reboot(usb, clock, 20_000);
    });
    let P256InitReport {
        signer: p256,
        key_origin,
        p256_us,
    } = init_p256_signer(sym, &nv, aclk_hz)
        .unwrap_or_else(|()| hold_usb_log_then_reboot(usb, clock, 20_000));
    #[cfg(feature = "bio-3plus1-ghash")]
    if init_bio_core3_ghash(sym).is_err() {
        hold_usb_log_then_reboot(usb, clock, 20_000);
    }
    #[cfg(feature = "pq-mlkem768")]
    let (mlkem, pq_ok, pq_us) = run_bio_mlkem768_boot_kat(sym, p256, aclk_hz);
    PostUsbBootCrypto {
        nv,
        p256,
        key_origin,
        p256_us,
        #[cfg(feature = "pq-mlkem768")]
        mlkem,
        #[cfg(feature = "pq-mlkem768")]
        pq_kat: (pq_ok, pq_us),
    }
}

#[cold]
#[inline(never)]
fn install_boot_cert_and_sync_pq(
    usb: &mut UsbTransport,
    server: &mut BaoWebServer,
    p256: &mut ActiveP256Signer,
    #[cfg(feature = "pq-mlkem768")] mlkem: &mut HwBio3Mlkem,
    sym: &mut SymEngine,
    nv: &ActiveNvStore,
    clock: &TickTimer,
) -> bool {
    let loaded_persisted = install_boot_cert(server, p256, sym, nv).unwrap_or_else(|()| {
        let _ = writeln!(Duart, "!Boot cert/RNG init failed -> reboot");
        teardown_and_reboot(usb, clock);
    });
    #[cfg(feature = "pq-mlkem768")]
    if !loaded_persisted {
        // Fresh self-signed cert used BIO P-256 -> invalidate ML-KEM warm IMEM flag!
        mlkem.driver.invalidate_imem();
        mark_p256_clobbered_imem012();
    }
    loaded_persisted
}

#[cold]
#[inline(never)]
fn init_demo_app_and_telemetry(
    usb: &UsbTransport,
    server: &mut BaoWebServer,
    x25519: &ActiveX25519,
    clock: &TickTimer,
    x25519_us: u64,
    p256_us: u64,
    cert_label: &'static str,
    diag_str: &str,
    #[cfg(feature = "pq-mlkem768")] pq_ok: bool,
) -> (DemoAppHandler<'static>, LiveTelemetryState, bao_traits::AllocStats) {
    let status_cache = unsafe {
        let slot = core::ptr::addr_of_mut!(STATUS_CACHE_STORAGE);
        (*slot).write(CachedStatusSnapshots::new())
    };
    let mut demo_app = DemoAppHandler::new(status_cache, BaoHttpApp::with_defaults());
    #[cfg(feature = "pq-mlkem768")]
    demo_app.set_pq_enabled(pq_ok);
    demo_app.set_boot_diag(diag_str);

    let mut telem = LiveTelemetryState::new(clock.now_ms(), x25519_us, p256_us, cert_label);
    let stats = ALLOC.stats();
    server.set_heap_stats(stats);
    let m = server.metrics(clock, x25519);
    telem.refresh_1hz(
        clock.now_ms(),
        transport_diag(usb),
        x25519.pool_len(),
        server.handshakes_pq(),
        server.certs().not_after_unix(),
        clock.unix_time_secs(),
        &m,
        &mut demo_app,
    );
    wdt_feed();
    (demo_app, telem, stats)
}

bao1x_boot_rt::entry!(httpd_main);

fn httpd_main() -> ! {
    let reset = ResetReason::read();
    let (clks, mut clock) = early_init(true);
    // `Wave 30`: Initialize `GuardedLinkerHeap` over the entire linker-bounded `_sheap.._eheap`
    // SRAM span (reclaiming the 64 KiB unclaimed gap between `_ebss` and `_stack_bottom`).
    #[cfg(target_arch = "riscv32")]
    {
        let (heap_ptr, heap_len) = bao1x_boot_rt::heap_region();
        ALLOC.init(heap_ptr, heap_len);
    }
    ungate_bio_and_sce_clocks();
    // `NEON23-BOOTRT-01`: Arm lock-free, zero-alloc, zero-`Drop` panic/trap secret scrub hook
    // immediately after BIO/SCE clock ungate, before touching any entropy or keys.
    bao1x_boot_rt::register_panic_scrub_hook(panic_scrub_crypto_state);
    wdt_feed();

    let mut duart = Duart;

    // 1. FAIL-CLOSED SCE TRNG seeding (`F-01`/`F-02`/`SYM-01`).
    let (mut sym_seed, trng_mode) = match unsafe { collect_trng_seed_512() } {
        Ok(pair) => pair,
        Err(sr) => {
            let _ = writeln!(
                duart,
                "!TRNG hardware fault sr=0x{:08x} -> fail-closed reboot",
                sr
            );
            hold_usb_log_before_usb_then_reboot(&clock, 20_000);
        }
    };
    wdt_feed();

    // 2. Configure PLL1 divider for SCE PKE BEFORE USB-HS PHY bring-up.
    #[cfg(target_arch = "riscv32")]
    if unsafe { pke_clock_init() }.is_err() {
        let _ = writeln!(duart, "!PKE PLL1 relock failed -> fail-closed reboot");
        wipe_bytes(&mut sym_seed);
        hold_usb_log_before_usb_then_reboot(&clock, 20_000);
    }
    wdt_feed();

    let drbg = Aes128CtrDrbg::from_seed_512(&sym_seed);
    wipe_bytes(&mut sym_seed);
    let sym_val = ZkneSymCrypto::with_ghash(
        drbg,
        BioGhashBackend::with_threshold(
            unsafe { BioCore3GhashTransport::new_silicon() },
            MIN_BIO_CORE3_BLOCKS,
        ),
    );
    let sym: &'static mut SymEngine = unsafe {
        let slot = core::ptr::addr_of_mut!(SYM_STORAGE);
        (*slot).write(sym_val)
    };

    if !run_aes128_gcm_tc4_kat(sym) {
        let _ = writeln!(duart, "!AES-128-GCM TC4 KAT FAIL -> reboot");
        hold_usb_log_before_usb_then_reboot(&clock, 20_000);
    }

    let mut x25519_seed = Zeroizing::new([0u8; 64]);
    let mut tcp_seed_bytes = Zeroizing::new([0u8; 8]);
    if sym.fill_random(&mut *x25519_seed).is_err() || sym.fill_random(&mut *tcp_seed_bytes).is_err()
    {
        drop(x25519_seed);
        drop(tcp_seed_bytes);
        let _ = writeln!(duart, "!DRNG fill_random failed -> reboot");
        hold_usb_log_before_usb_then_reboot(&clock, 20_000);
    }
    let tcp_seed = u64::from_le_bytes(*tcp_seed_bytes).max(1);
    drop(tcp_seed_bytes);

    let _ = writeln!(
        duart,
        "\r\n=== BAO1X-HTTPD rst=0x{:04x} fclk={}M trng={:?} wdt={}ms ===",
        reset.0,
        clks.fclk_hz / 1_000_000,
        trng_mode,
        wdt_remaining_ms(),
    );

    // 2b. Wave 6A (`MED-2`): Initialize SCE PKE + auto-sweep `PLL1` strictly BEFORE USB-HS
    //     bring-up so `clktop` switches (700 -> 48 -> 700 MHz) never disrupt USB enumeration,
    //     and strictly BEFORE `init_sce_sha256_hw()` so boot-once `pke_sce_prepare()` precedes `HF_INIT`.
    let (x25519, x25519_us, pke_mhz) = {
        let res = init_pke_before_usb(&clock, clks.aclk_hz, &x25519_seed);
        drop(x25519_seed);
        match res {
            Ok(triple) => triple,
            Err(()) => {
                let _ = writeln!(duart, "!PKE init_pke_before_usb failed -> reboot");
                hold_usb_log_before_usb_then_reboot(&clock, 20_000);
            }
        }
    };
    init_sce_sha256_hw();
    wdt_feed();

    // 3. Bring up USB-HS transport (+ SharedNetDemux & AcmeNetRunner when ACME enabled).
    #[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
    {
        let usb = match init_transport_static(&clock) {
            Some(usb) => usb,
            None => {
                scrub_crypto_state_for_reboot();
                soft_reboot_to_boot1();
            }
        };
        wdt_feed();
        let PostUsbBootCrypto {
            mut nv,
            p256,
            key_origin,
            p256_us,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            #[cfg(feature = "pq-mlkem768")]
            pq_kat,
        } = init_post_usb_crypto_and_nv(usb, x25519, sym, clks.aclk_hz, &clock);
        wdt_feed();
        poll_transport(usb);

        let server = init_server(usb, &clock, tcp_seed);
        wdt_feed();
        poll_transport(usb);

        let loaded_persisted = install_boot_cert_and_sync_pq(
            usb,
            server,
            p256,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            sym,
            &nv,
            &clock,
        );
        let (diag_buf, diag_len) = format_boot_diag(
            x25519_us,
            pke_mhz,
            p256_us,
            #[cfg(feature = "pq-mlkem768")]
            pq_kat,
        );
        let diag_str = core::str::from_utf8(&diag_buf[..diag_len]).unwrap_or("");

        let cert_label = if loaded_persisted {
            "Let's Encrypt"
        } else {
            "Self-Signed"
        };
        let (mut demo_app, mut telem, stats) = init_demo_app_and_telemetry(
            usb,
            server,
            x25519,
            &clock,
            x25519_us,
            p256_us,
            cert_label,
            diag_str,
            #[cfg(feature = "pq-mlkem768")]
            pq_kat.0,
        );

        let _ = writeln!(
            duart,
            "READY demo conns={} hs={} diag=[{}] key={:?} heap={}/{}B",
            MAX_HTTPS_CONNS, MAX_HANDSHAKES, diag_str, key_origin, stats.live_bytes, stats.limit_bytes,
        );

        run_event_loop(
            usb,
            server,
            &mut demo_app,
            &mut telem,
            x25519,
            p256,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            sym,
            &mut nv,
            &mut clock,
        )
    }

    #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
    {
        let usb_boxed = match build_transport_boxed(&clock) {
            Some(usb) => usb,
            None => {
                scrub_crypto_state_for_reboot();
                soft_reboot_to_boot1();
            }
        };
        wdt_feed();
        let (demux, acme_runner) = match init_acme_stack(usb_boxed, sym, &clock) {
            Ok(pair) => pair,
            Err(()) => {
                scrub_crypto_state_for_reboot();
                soft_reboot_to_boot1();
            }
        };
        wdt_feed();
        let PostUsbBootCrypto {
            mut nv,
            p256,
            key_origin,
            p256_us,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            #[cfg(feature = "pq-mlkem768")]
            pq_kat,
        } = init_post_usb_crypto_and_nv(demux.inner_mut(), x25519, sym, clks.aclk_hz, &clock);
        let p384_ok = run_p384_boot_kat(clks.aclk_hz);
        if !p384_ok {
            let _ = writeln!(duart, "!P-384 boot KAT failed");
            hold_usb_log_then_reboot(demux.inner_mut(), &clock, 20_000);
        }
        let (acct_signer, acct_origin) = match init_acme_account_signer(sym) {
            Ok(pair) => pair,
            Err(()) => {
                hold_usb_log_then_reboot(demux.inner_mut(), &clock, 20_000);
            }
        };
        wdt_feed();
        poll_transport(demux.inner_mut());

        let server = init_server(&mut demux.server_net(), &clock, tcp_seed);
        wdt_feed();
        poll_transport(demux.inner_mut());

        #[cfg(feature = "ssh")]
        let (ssh_state, ssh_tag, ssh_key_count, ssh_host_origin) =
            match init_ssh_host_signer(sym) {
                Ok((host_signer, host_origin)) => match init_ssh_server(sym) {
                    Ok((srv, key_count)) => {
                        demux.set_ssh_port(Some(SSH_PORT));
                        #[cfg(feature = "pq-mlkem768")]
                        let tag = if pq_kat.0 { "ssh+pq" } else { "ssh" };
                        #[cfg(not(feature = "pq-mlkem768"))]
                        let tag = "ssh";
                        (Some((srv, host_signer)), tag, key_count, Some(host_origin))
                    }
                    Err(()) => (None, "ssh!sv", 0, Some(host_origin)),
                },
                Err(()) => (None, "ssh!hk", 0, None),
            };
        #[cfg(feature = "ssh")]
        let vfs = init_hardware_vfs();
        wdt_feed();
        poll_transport(demux.inner_mut());

        let loaded_persisted = install_boot_cert_and_sync_pq(
            demux.inner_mut(),
            server,
            p256,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            sym,
            &nv,
            &clock,
        );
        if acct_origin != LeafKeyOrigin::LoadedFromRram {
            // Account key was recovered from torn RRAM, freshly provisioned, or ephemeral:
            // clear any stale persisted `SlotId::AcmeAccount` `kid` URL in BOTH RAM and RRAM
            // so `AcmeClient` registers the new account key even across reboot (`XAUD-02-R3-04` / `HIGH-3`).
            server.clear_acme_account();
            if nv.store(bao_traits::SlotId::AcmeAccount, &[]).is_err() {
                let _ = writeln!(duart, "!ACME account NV clear failed -> reboot");
                teardown_and_reboot(demux.inner_mut(), &clock);
            }
        }
        server.set_acme_config(AcmeConfig {
            directory_url: String::from(ACME_DIRECTORY_URL),
            domains: vec![String::from(SITE_DOMAIN)],
            contact_email: None,
            challenge_kind: ChallengeKind::TlsAlpn01,
            account_url: None,
        });
        if !loaded_persisted {
            let _ = server.trigger_acme_renewal();
        }

        #[cfg(feature = "ssh")]
        let (diag_buf, diag_len) = {
            let (mut b, mut l) = format_boot_diag(
                x25519_us,
                pke_mhz,
                p256_us,
                #[cfg(feature = "pq-mlkem768")]
                pq_kat,
                p384_ok,
            );
            let avail = b.len().saturating_sub(l);
            if avail >= 1 + ssh_tag.len() {
                b[l] = b' ';
                l += 1;
                b[l..l + ssh_tag.len()].copy_from_slice(ssh_tag.as_bytes());
                l += ssh_tag.len();
            }
            (b, l)
        };
        #[cfg(not(feature = "ssh"))]
        let (diag_buf, diag_len) = format_boot_diag(
            x25519_us,
            pke_mhz,
            p256_us,
            #[cfg(feature = "pq-mlkem768")]
            pq_kat,
            p384_ok,
        );
        let diag_str = core::str::from_utf8(&diag_buf[..diag_len]).unwrap_or("");

        let cert_label = if loaded_persisted {
            #[cfg(feature = "acme-prod")]
            {
                "Let's Encrypt"
            }
            #[cfg(all(feature = "acme-staging", not(feature = "acme-prod")))]
            {
                "LE Staging"
            }
        } else {
            "Self-Signed (ACME pending)"
        };
        let (mut demo_app, mut telem, stats) = init_demo_app_and_telemetry(
            demux.inner(),
            server,
            x25519,
            &clock,
            x25519_us,
            p256_us,
            cert_label,
            diag_str,
            #[cfg(feature = "pq-mlkem768")]
            pq_kat.0,
        );

        #[cfg(feature = "ssh")]
        let _ = writeln!(
            duart,
            "READY acme={} ssh=:{} keys={} host={:?} conns={} hs={} diag=[{}] key={:?} heap={}/{}B",
            SITE_DOMAIN,
            SSH_PORT,
            ssh_key_count,
            ssh_host_origin,
            MAX_HTTPS_CONNS,
            MAX_HANDSHAKES,
            diag_str,
            key_origin,
            stats.live_bytes,
            stats.limit_bytes,
        );
        #[cfg(not(feature = "ssh"))]
        let _ = writeln!(
            duart,
            "READY acme={} conns={} hs={} diag=[{}] key={:?} heap={}/{}B",
            SITE_DOMAIN,
            MAX_HTTPS_CONNS,
            MAX_HANDSHAKES,
            diag_str,
            key_origin,
            stats.live_bytes,
            stats.limit_bytes,
        );

        run_event_loop_acme(
            demux,
            acme_runner,
            acct_signer,
            #[cfg(feature = "ssh")]
            ssh_state,
            #[cfg(feature = "ssh")]
            vfs,
            server,
            &mut demo_app,
            &mut telem,
            x25519,
            p256,
            #[cfg(feature = "pq-mlkem768")]
            mlkem,
            sym,
            &mut nv,
            &mut clock,
        )
    }
}
