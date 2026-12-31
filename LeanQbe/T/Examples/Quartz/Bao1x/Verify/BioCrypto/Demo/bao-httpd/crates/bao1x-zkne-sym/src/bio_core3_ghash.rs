//! Wave 5G (`StaticThreePlusOne`): Baochip-1x BIO Core 3 Persistent `IFRAM0`-DMA Shoup GHASH Driver.
//!
//! Runs the audited 0-errata, 0-FIFO, 0-event, 0-cycle constant-time 22-bit `(4,6,6,6)`
//! Shoup GHASH kernel (`ghash_shoup22_dma_c3.bin`, `708 B` code + `3,376 B` stack = `4,084 / 4,096 B`)
//! persistently on **BIO Core 3** @ 700 MHz while **Cores 0–2** execute 3-core BIO P-256 ECDSA
//! (`p256_3core_c{0,1,2}.bin`) with **zero FIFO or event contention**.
//!
//! ## Hardware Safety Invariants Enforced
//! - **`BLEP-002`**: `SFR_CONFIG = 0x300` (isochronous, memory & peripheral DMA filters ENABLED).
//! - **`BLEP-003`**: Write-only filter & gutter SFRs are never read; [`DmaFilterShadow`] keeps
//!   an exact RAM mirror (`Window 0 = SAFE_IFRAM0` `0x5000_0000..0x5001_EFFF`, `peri_gutter = 0x5000_004C`).
//! - **`xous-core#1039`**: Clears ONLY Core 3's bit in `SFR_EXTCLOCK`, preserving Cores 0–2.
//! - **Core 0–2 isolation**: Halts, loads, and starts ONLY Core 3 (`mask = 0x08`), never touching
//!   `SFR_FIFO_CLR`, `SFR_EVENT_CLR`, or Cores 0–2 enable bits.
//! - **Fail-closed boot KATs**: Verifies `Nop` ping + NIST SP 800-38D TC2, TC3, and TC4 (cached-H
//!   fast path) + `gutter_untouched()` before reporting `is_ready() == true`.
//! - **Secret hygiene**: Constant-time `last_h_words` comparison via `subtle::ConstantTimeEq`;
//!   `h_key` in `IframMailbox` (`0x5000_0020..0x2C`) is volatile-scrubbed immediately after every
//!   key reload, fault, and `Drop`.

use core::cell::UnsafeCell;
use core::mem::ManuallyDrop;
use core::ptr::write_volatile;
use core::sync::atomic::{AtomicBool, Ordering, compiler_fence};

use bao1x_bio_loader::{
    BIO_IMEM_WORDS, BioBus, BioCore, BioError, DEFAULT_MEM_GUTTER_ADDR, DmaFilterShadow,
    DmaFilterWindow, GhashResult, IFRAM0_GHASH_BUF_ADDR, IFRAM0_GHASH_BUF_LEN,
    IFRAM0_GHASH_REGION_LEN, IFRAM0_MAILBOX_ADDR, IFRAM0_PERI_GUTTER_ADDR, IframMailboxHandle,
    MmioBioBus, imem_word_from_bytes, offset,
};
use subtle::ConstantTimeEq;
use zeroize::Zeroize;

use crate::gcm::{MAX_GCM_AAD_BYTES, MAX_GCM_PAYLOAD_BYTES};
use crate::ghash::{BioGhashJob, BioGhashTransport, block_to_bio_words, ghash_length_block};

/// Audited Wave 5G BIO Core 3 persistent `IFRAM0`-DMA 22-bit `(4,6,6,6)` Shoup GHASH firmware
/// blob (`708 B` = 177 words).
///
/// Built from `crates/bao1x-zkne-sym/blobs/ghash_shoup22_dma_c3.S`:
/// - `0` std errata, `0` ext errata, `0` C-BUG2 (`shamt==20`), `0` OOB, `0` `x16..x30` regs
/// - `708 B` code + `3,376 B` stack = `4,084 / 4,096 B` (`12 B` headroom)
/// - `6.84 MB/s` @ 700 MHz (`+6.7%` throughput, `-8.0%` precomp vs Wave 4B), `0`-cycle CT jitter.
pub const GHASH_SHOUP_DMA_C3_BIN: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/ghash_shoup22_dma_c3.bin"));

/// Exact SHA-256 digest of [`GHASH_SHOUP_DMA_C3_BIN`], verified by unit tests.
pub const GHASH_SHOUP_DMA_C3_SHA256: [u8; 32] = [
    0x81, 0xd4, 0x87, 0x0c, 0xae, 0xdc, 0x06, 0xe0, 0x1d, 0x8e, 0x35, 0x55, 0xe3, 0x87, 0x1d, 0x41,
    0x7a, 0x40, 0x5f, 0x09, 0xb2, 0x4e, 0x1f, 0x0f, 0x41, 0x43, 0x6c, 0xe7, 0x07, 0x1b, 0x78, 0xc8,
];

/// Bitmask selecting ONLY BIO Core 3 (`1 << 3 = 0x08`).
pub const BIO_CORE3_MASK: u8 = 0x08;

/// Minimum total 16-byte GHASH blocks to offload to Core 3 (`16` blocks = `256 B`).
/// Smaller records return `None` for instant inline `CtBmulGhash` fallback.
pub const MIN_BIO_CORE3_BLOCKS: u32 = 16;

/// Maximum total 16-byte GHASH blocks fitting in `IFRAM0_GHASH_BUF_LEN` (`1,024` blocks = `16 KiB`).
pub const MAX_BIO_CORE3_BLOCKS: u32 = IFRAM0_GHASH_BUF_LEN / 16;

/// Default bounded poll iterations waiting for Core 3 `ack_seq == cmd_seq`.
/// Even a full 16 KiB record + precomp completes in ~2.6 ms (~900k VexRiscv cycles);
/// `500_000` volatile poll iterations gives >20x margin while guaranteeing hang recovery.
pub const DEFAULT_CORE3_MAX_POLLS: u32 = 500_000;

/// Failure reasons returned by [`BioCore3GhashTransport::init_core3`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BioCore3Error {
    /// Transport was created via [`BioCore3GhashTransport::new_disabled`] and owns no hardware.
    Disabled,
    /// Transport lock is currently held (reentrant init).
    Busy,
    /// `SFR_CTRL` CDC settle timed out or Core 3 failed to enter enabled state.
    CtrlSettleTimeout,
    /// Core 3 IMEM readback mismatch after APB load.
    ImemVerifyMismatch {
        word_index: usize,
        expected: u32,
        observed: u32,
    },
    /// `IframMailbox` operation failed or returned a non-OK status.
    Mailbox(BioError),
    /// Core 3 did not acknowledge `ack_seq == cmd_seq` within `max_polls`.
    Timeout,
    /// `peri_gutter_sink` (`0x5000_004C`) was modified, indicating a blocked BIO DMA write!
    GutterTampered,
    /// Fail-closed boot KAT (NIST SP 800-38D TC2, TC3, or TC4) produced wrong tag or precomp flag.
    KatFailed { case_id: u8 },
}

/// Summary returned by a successful [`BioCore3GhashTransport::init_core3`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BioCore3InitReport {
    /// Firmware words loaded & verified into Core 3 IMEM (`177` words = `708 B`).
    pub imem_words_verified: usize,
    /// Core 3 `x31` cycles measured for Shoup table precomputation during TC2 KAT.
    pub kat_precomp_cycles_x31: u32,
    /// Core 3 `x31` cycles measured for TC4 cached-key KAT (`precomp_cycles_x31 == 0`).
    pub kat_tc4_cached_cycles_x31: u32,
}

/// Live telemetry counters for [`BioCore3GhashTransport`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct BioCore3Stats {
    pub initialized: bool,
    pub faulted: bool,
    pub jobs_offloaded: u64,
    pub key_cache_hits: u64,
    pub key_reloads: u64,
    pub last_cycles_x31: u32,
    pub last_precomp_cycles_x31: u32,
}

/// Hardware/test abstraction over BIO Core 3 MMIO, `IframMailbox`, and the 16 KiB DMA buffer.
///
/// # Safety
/// Implementors returning `Some(ptr)` from [`Self::dma_buf_mut_ptr`] MUST guarantee that:
/// - `ptr` is non-null and 4-byte aligned,
/// - `ptr` is valid for `MAX_BIO_CORE3_BLOCKS * 4` (`4,096`) volatile `u32` writes (`16 KiB`)
///   for the duration of the `&mut self` borrow, and
/// - the `[ptr .. ptr.add(MAX_BIO_CORE3_BLOCKS as usize * 4))` range is strictly disjoint from
///   any caller `buf`, `plaintext`, `dst_ct`, `Aes128Key`, or `nonce` passed to
///   [`BioCore3GhashTransport`] methods.
pub unsafe trait BioCore3Hal {
    type Bus: BioBus;

    fn bus(&self) -> &Self::Bus;
    fn bus_mut(&mut self) -> &mut Self::Bus;
    fn mailbox(&self) -> &IframMailboxHandle;
    fn mailbox_mut(&mut self) -> &mut IframMailboxHandle;
    /// Physical `IFRAM0` base address of the 16 KiB GHASH DMA staging buffer (`0x5000_1000`).
    fn dma_buf_phys_addr(&self) -> u32;
    /// Write 4 BIO-ordered `u32` words for 16-byte block `block_index` (`0..1024`).
    fn write_dma_block(&mut self, block_index: usize, words: [u32; 4]);
    /// Optional direct pointer to the 16 KiB uncached `IFRAM0` GHASH DMA buffer (`1,024 × 4`
    /// `u32` words) for zero-vtable-overhead inline volatile writes inside `ctr_xor_raw_core`
    /// (`Elegance #11 #1`). Returns `None` on mock HALs that intercept per-block callbacks.
    ///
    /// When `Some(ptr)` is returned, `ptr` MUST satisfy the trait-level `# Safety` invariants:
    /// 4-byte aligned, valid for `MAX_BIO_CORE3_BLOCKS * 4` `u32` volatile writes, and disjoint
    /// from caller `buf`/`plaintext`/`dst_ct`/`Aes128Key`/`nonce`.
    #[inline]
    fn dma_buf_mut_ptr(&mut self) -> Option<*mut u32> {
        None
    }
    /// Called once per poll iteration while waiting for Core 3 `ack_seq == cmd_seq`.
    #[inline]
    fn on_poll_tick(&mut self) {
        core::hint::spin_loop();
    }
}

/// Bare-metal Baochip-1x silicon HAL using uncached `MMIO` (`0x5012_4000`) and `IFRAM0`
/// (`0x5000_0000` mailbox + `0x5000_1000` 16 KiB GHASH DMA buffer).
pub struct SiliconBioCore3Hal {
    bus: MmioBioBus,
    mailbox: ManuallyDrop<IframMailboxHandle>,
    disabled: bool,
}

// SAFETY: Fixed silicon MMIO/IFRAM0 addresses; serialized by `BioCore3GhashTransport`'s atomic lock.
unsafe impl Send for SiliconBioCore3Hal {}

impl Drop for SiliconBioCore3Hal {
    fn drop(&mut self) {
        if !self.disabled {
            // SAFETY: `self.mailbox` is owned exclusively by `self` and dropped at most once when
            // constructed via `new_silicon()`. When `disabled == true` (`new_disabled()`), skipping
            // `IframMailboxHandle::drop` guarantees ZERO writes to live `IFRAM0` (`0x5000_0020..0x3F`).
            unsafe {
                ManuallyDrop::drop(&mut self.mailbox);
            }
        }
    }
}

impl SiliconBioCore3Hal {
    /// Attach to Baochip-1x hardware BIO-BDMA (`0x5012_4000`) and `IFRAM0` (`0x5000_0000`).
    ///
    /// # Safety
    /// Caller must ensure exclusive ownership of BIO Core 3 (`0x5012_8000`), `IframMailbox`
    /// (`0x5000_0000..0x5000_007F`), and `IFRAM0_GHASH_BUF` (`0x5000_1000..0x5000_4FFF`), and
    /// that `IFRAM0` is mapped uncached (true on Baochip-1x VexRiscv).
    #[inline]
    pub const unsafe fn new_silicon() -> Self {
        Self {
            // SAFETY: Caller guarantees exclusive BIO Core 3 & uncached MMIO/IFRAM0 mapping.
            bus: unsafe { MmioBioBus::new_silicon() },
            mailbox: ManuallyDrop::new(unsafe { IframMailboxHandle::new_silicon() }),
            disabled: false,
        }
    }

    /// Construct an inert silicon HAL placeholder for [`BioCore3GhashTransport::new_disabled`].
    /// Never dereferenced and never runs `IframMailboxHandle::drop`.
    #[inline]
    const fn new_disabled() -> Self {
        Self {
            // SAFETY: Only constructed for `BioCore3GhashTransport::new_disabled()`, which sets
            // `disabled = true`, `initialized = false`, `ready = false` so neither `bus` nor
            // `mailbox` is ever dereferenced or dropped.
            bus: unsafe { MmioBioBus::new_silicon() },
            mailbox: ManuallyDrop::new(unsafe { IframMailboxHandle::new_silicon() }),
            disabled: true,
        }
    }
}

// SAFETY: `SiliconBioCore3Hal::new_silicon()` requires exclusive ownership of dedicated uncached
// `IFRAM0_GHASH_BUF` (`0x5000_1000..0x5000_4FFF`), which is 4-byte aligned, valid for
// `MAX_BIO_CORE3_BLOCKS * 4` volatile `u32` writes, and disjoint from SRAM/RRAM/stack buffers.
unsafe impl BioCore3Hal for SiliconBioCore3Hal {
    type Bus = MmioBioBus;

    #[inline]
    fn bus(&self) -> &Self::Bus {
        &self.bus
    }

    #[inline]
    fn bus_mut(&mut self) -> &mut Self::Bus {
        &mut self.bus
    }

    #[inline]
    fn mailbox(&self) -> &IframMailboxHandle {
        &self.mailbox
    }

    #[inline]
    fn mailbox_mut(&mut self) -> &mut IframMailboxHandle {
        &mut self.mailbox
    }

    #[inline]
    fn dma_buf_phys_addr(&self) -> u32 {
        IFRAM0_GHASH_BUF_ADDR
    }

    #[inline]
    fn dma_buf_mut_ptr(&mut self) -> Option<*mut u32> {
        Some(IFRAM0_GHASH_BUF_ADDR as *mut u32)
    }

    #[inline]
    fn write_dma_block(&mut self, block_index: usize, words: [u32; 4]) {
        debug_assert!(block_index < MAX_BIO_CORE3_BLOCKS as usize);
        if block_index >= MAX_BIO_CORE3_BLOCKS as usize {
            return;
        }
        let base = (IFRAM0_GHASH_BUF_ADDR as usize + (block_index << 4)) as *mut u32;
        // SAFETY: `IFRAM0_GHASH_BUF_ADDR..+16KiB` is uncached 4-byte-aligned IFRAM0 owned by this HAL.
        unsafe {
            write_volatile(base, words[0]);
            write_volatile(base.add(1), words[1]);
            write_volatile(base.add(2), words[2]);
            write_volatile(base.add(3), words[3]);
        }
    }
}

struct Core3State<H: BioCore3Hal> {
    hal: H,
    filter_shadow: DmaFilterShadow,
    initialized: bool,
    faulted: bool,
    has_cached_key: bool,
    disabled: bool,
    last_h_words: [u32; 4],
    max_polls: u32,
    jobs_offloaded: u64,
    key_cache_hits: u64,
    key_reloads: u64,
    last_cycles_x31: u32,
    last_precomp_cycles_x31: u32,
    /// Stack-scoped thin idle callback installed by [`BioCore3GhashTransport::with_idle_poll`],
    /// unconditionally cleared on `IdlePollGuard::drop` (both normal return and panic unwind).
    idle_cb: Option<(fn(*mut ()), *mut ())>,
}

impl<H: BioCore3Hal> Core3State<H> {
    /// Deterministic `pclk -> fclk` CDC pacing after writing `SFR_CTRL` (`MED-03`).
    ///
    /// Per `bio_bdma.sv:2357`, `SFR_CTRL[11:4]` (`a_restart` / `a_reset`) always reads `0` on
    /// silicon, so polling `SFR_CTRL & 0x0FF0` is a dead poll. Four back-to-back APB reads of
    /// `SFR_CFGINFO` bracketed by `fence iorw, iorw` guarantee deterministic CDC settling.
    fn ctrl_settle(&self) {
        let bus = self.hal.bus();
        bus.fence();
        let _ = bus.read_sfr(offset::SFR_CFGINFO);
        let _ = bus.read_sfr(offset::SFR_CFGINFO);
        let _ = bus.read_sfr(offset::SFR_CFGINFO);
        let _ = bus.read_sfr(offset::SFR_CFGINFO);
        bus.fence();
    }

    /// Halt ONLY Core 3 (`mask = 0x08`), preserving Cores 0–2 run state.
    /// Verifies `(SFR_CTRL & BIO_CORE3_MASK) == 0` after deterministic CDC pacing (`HIGH-3`,
    /// `MED-03`) AND confirms Core 3's program counter (`SFR_DBG3 & 0x0FFF`) is stable across
    /// back-to-back CDC-paced reads before permitting `IMEM3` writes, retrying once.
    fn halt_core3_only(&mut self) -> bool {
        for _attempt in 0..2 {
            let cur = self.hal.bus().read_sfr(offset::SFR_CTRL) & 0x0F;
            self.hal
                .bus_mut()
                .write_sfr(offset::SFR_CTRL, cur & !(BIO_CORE3_MASK as u32));
            self.ctrl_settle();
            if (self.hal.bus().read_sfr(offset::SFR_CTRL) & (BIO_CORE3_MASK as u32)) != 0 {
                continue;
            }
            // MED-03: Confirm Core 3 PC (`SFR_DBG3[11:0]`) is stationary before IMEM3 writes.
            let pc0 = self.hal.bus().read_sfr(offset::SFR_DBG3) & 0x0FFF;
            self.ctrl_settle();
            let pc1 = self.hal.bus().read_sfr(offset::SFR_DBG3) & 0x0FFF;
            if pc0 == pc1
                && (self.hal.bus().read_sfr(offset::SFR_CTRL) & (BIO_CORE3_MASK as u32)) == 0
            {
                return true;
            }
        }
        false
    }

    /// Halt ONLY Core 3 and volatile-zero all 1,024 words (4 KiB) of Core 3 IMEM/SRAM + `h_key`/`tag_y`.
    /// Gates IMEM zeroing on `halt_core3_only() == true` (`HIGH-3`) so IMEM is never written while
    /// Core 3 is running, while always scrubbing mailbox secrets and cached key state.
    fn halt_and_scrub_core3(&mut self) {
        if self.halt_core3_only() {
            for w in 0..BIO_IMEM_WORDS {
                self.hal.bus_mut().write_imem_word(BioCore::Core3, w, 0);
            }
            self.hal.bus().fence();
        }
        self.hal.mailbox_mut().scrub_h_key();
        self.hal.mailbox_mut().scrub_tag_y();
        self.last_h_words.zeroize();
        self.has_cached_key = false;
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    fn poll_mailbox_complete(&mut self, allow_idle_cb: bool) -> Result<GhashResult, BioCore3Error> {
        for iter in 0..self.max_polls {
            // Poll Core 3 completion FIRST: zero idle-callback or spin overhead when Core 3
            // already finished while VexRiscv ran AES-CTR (`Neon #40 Rank 1`).
            match self.hal.mailbox().poll_complete() {
                Ok(Some(res)) => {
                    if !self.hal.mailbox().gutter_untouched() {
                        return Err(BioCore3Error::GutterTampered);
                    }
                    return Ok(res);
                }
                Ok(None) => {
                    // `Neon #41 Q1 Rank 2`: only fire `idle_cb` on large/final stripes so short
                    // ramp stripes (12-19 us runway) never starve Core 3 waiting on USB TX!
                    if allow_idle_cb
                        && (iter & 0x1F) == 0
                        && let Some((cb, ctx)) = self.idle_cb
                    {
                        cb(ctx);
                    }
                    // `XAUD-W4B-I02`: fast-detect unexpected Core 3 trap (`SFR_DBG3[12] == 1`)
                    // without spinning for all `max_polls` iterations.
                    if (iter & 0x3F) == 0x3F
                        && (self.hal.bus().read_sfr(offset::SFR_DBG3) & (1u32 << 12)) != 0
                    {
                        return Err(BioCore3Error::Timeout);
                    }
                    self.hal.on_poll_tick();
                }
                Err(e) => return Err(BioCore3Error::Mailbox(e)),
            }
        }
        Err(BioCore3Error::Timeout)
    }

    fn run_kat_oneshot(
        &mut self,
        case_id: u8,
        h_bytes: &[u8; 16],
        reload_key: bool,
        aad: &[u8],
        ct: &[u8],
        expected_y: &[u8; 16],
    ) -> Result<GhashResult, BioCore3Error> {
        let h_words = block_to_bio_words(h_bytes);
        let len_blk = ghash_length_block(aad.len(), ct.len());
        let job = BioGhashJob {
            h_words: &h_words,
            aad,
            ciphertext: ct,
            len_block: len_blk,
        };
        let total_blocks = job
            .total_blocks()
            .ok_or(BioCore3Error::KatFailed { case_id })?;
        if total_blocks == 0 || total_blocks > MAX_BIO_CORE3_BLOCKS {
            return Err(BioCore3Error::KatFailed { case_id });
        }

        let mut idx = 0usize;
        job.for_each_block_words(|w| {
            self.hal.write_dma_block(idx, w);
            idx += 1;
        });
        if idx as u32 != total_blocks {
            return Err(BioCore3Error::KatFailed { case_id });
        }

        let dma_ptr = self.hal.dma_buf_phys_addr();
        let h_opt = if reload_key { Some(&h_words) } else { None };
        let shadow = self.filter_shadow;
        self.hal
            .mailbox_mut()
            .submit_oneshot(dma_ptr, total_blocks, h_opt, true, &shadow)
            .map_err(BioCore3Error::Mailbox)?;
        let res = self.poll_mailbox_complete(false);
        if reload_key {
            self.hal.mailbox_mut().scrub_h_key();
        }
        self.hal.mailbox_mut().scrub_tag_y();
        let res = res?;
        let expected_words = block_to_bio_words(expected_y);
        if res.tag_y != expected_words {
            return Err(BioCore3Error::KatFailed { case_id });
        }
        if !reload_key && res.precomp_cycles_x31 != 0 {
            return Err(BioCore3Error::KatFailed { case_id });
        }
        Ok(res)
    }
}

/// Persistent BIO Core 3 `IFRAM0`-DMA Shoup GHASH transport implementing [`BioGhashTransport`].
pub struct BioCore3GhashTransport<H: BioCore3Hal = SiliconBioCore3Hal> {
    ready: AtomicBool,
    lock: AtomicBool,
    state: UnsafeCell<Core3State<H>>,
}

// SAFETY: `BioCore3GhashTransport` is intentionally `!Sync` (`Helium #119 HIGH-1`) because
// `with_idle_poll` installs a stack-scoped `&mut dyn FnMut()` callback; moving ownership between
// threads (`Send`) is sound when `H: Send` because no `idle_cb` can be active across a move.
unsafe impl<H: BioCore3Hal + Send> Send for BioCore3GhashTransport<H> {}

struct LockGuard<'a>(&'a AtomicBool);
impl Drop for LockGuard<'_> {
    #[inline]
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

/// Thin trampoline invoking a stack-scoped `&mut dyn FnMut()` installed by
/// [`BioCore3GhashTransport::with_idle_poll`]. Sound because `BioCore3GhashTransport` is `!Sync`
/// (`Helium #119 HIGH-1`), so `with_idle_poll` and `poll_mailbox_complete` always run on the same thread.
fn invoke_idle_cb(ctx: *mut ()) {
    // SAFETY: `ctx` points to a live `&mut dyn FnMut()` on `with_idle_poll`'s stack,
    // exclusively accessed on the same thread under `BioCore3GhashTransport::lock`, and
    // unconditionally cleared by `IdlePollGuard::drop` before the stack frame exits or unwinds.
    unsafe {
        let cb = &mut *ctx.cast::<&mut dyn FnMut()>();
        (**cb)();
    }
}

/// Unwind-safe guard ensuring any mid-flight panic (e.g. inside `on_idle` on `std`/unwind targets)
/// halts/scrubs Core 3 and wipes `h_key`/`tag_y` (`Helium #119 LOW-1` / `Helium #120 LOW-1`).
/// Derives `&mut Core3State` fresh from `self.transport.state.get()` on drop so no raw alias
/// overlaps live `&mut Core3State` borrows during normal execution (Stacked Borrows clean).
struct ActiveJobGuard<'a, H: BioCore3Hal> {
    transport: &'a BioCore3GhashTransport<H>,
    armed: bool,
}

impl<H: BioCore3Hal> Drop for ActiveJobGuard<'_, H> {
    #[inline]
    fn drop(&mut self) {
        if self.armed {
            // SAFETY: Constructed under `BioCore3GhashTransport::lock` (`_guard` outlives `self`),
            // and any prior local `&mut Core3State` borrow has already ended before `self` drops.
            unsafe {
                self.transport.latch_fault(&mut *self.transport.state.get());
            }
        }
    }
}

struct IdlePollGuard<'a, H: BioCore3Hal> {
    transport: &'a BioCore3GhashTransport<H>,
}

impl<H: BioCore3Hal> Drop for IdlePollGuard<'_, H> {
    #[inline]
    fn drop(&mut self) {
        while self
            .transport
            .lock
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        // SAFETY: Exclusive access held via `self.transport.lock`.
        unsafe {
            (*self.transport.state.get()).idle_cb = None;
        }
        self.transport.lock.store(false, Ordering::Release);
    }
}

impl BioCore3GhashTransport<SiliconBioCore3Hal> {
    /// Construct an uninitialized silicon Core 3 GHASH transport (`is_ready() == false` until
    /// [`Self::init_core3`] succeeds).
    ///
    /// # Safety
    /// Same exclusivity/uncached-mapping requirements as [`SiliconBioCore3Hal::new_silicon`].
    #[inline]
    pub const unsafe fn new_silicon() -> Self {
        Self::with_hal(unsafe { SiliconBioCore3Hal::new_silicon() })
    }

    /// Construct a permanently disabled silicon Core 3 GHASH transport (`ready = false`,
    /// `initialized = false`) that guarantees ZERO Core 3 MMIO or `IFRAM0` accesses across
    /// `ghash_aad_and_ct`, pipelined encrypt, `clear_cached_key`, `init_core3`, and `Drop`,
    /// transparently delegating all GHASH operations to inline [`crate::CtBmulGhash`]
    /// (`Neon #42 Rank 1`).
    #[inline]
    pub const fn new_disabled() -> Self {
        // SAFETY: `disabled = true`, `initialized = false`, and `ready = false` ensure
        // `init_core3()` fails closed with `Err(BioCore3Error::Disabled)` before touching `hal`,
        // `SiliconBioCore3Hal::drop` skips `IframMailboxHandle::drop`, and neither `MmioBioBus`
        // nor `IframMailboxHandle` is ever dereferenced by any method or `Drop`.
        Self::with_hal_inner(SiliconBioCore3Hal::new_disabled(), true)
    }
}

impl<H: BioCore3Hal> BioCore3GhashTransport<H> {
    const DEFAULT_FILTER_SHADOW: DmaFilterShadow =
        match DmaFilterShadow::ifram0_safe_default(IFRAM0_PERI_GUTTER_ADDR) {
            Ok(s) => s,
            Err(_) => unreachable!(),
        };

    #[inline]
    const fn with_hal_inner(hal: H, disabled: bool) -> Self {
        Self {
            ready: AtomicBool::new(false),
            lock: AtomicBool::new(false),
            state: UnsafeCell::new(Core3State {
                hal,
                filter_shadow: Self::DEFAULT_FILTER_SHADOW,
                initialized: false,
                faulted: false,
                has_cached_key: false,
                disabled,
                last_h_words: [0u32; 4],
                max_polls: DEFAULT_CORE3_MAX_POLLS,
                jobs_offloaded: 0,
                key_cache_hits: 0,
                key_reloads: 0,
                last_cycles_x31: 0,
                last_precomp_cycles_x31: 0,
                idle_cb: None,
            }),
        }
    }

    /// Construct an uninitialized Core 3 GHASH transport around a custom [`BioCore3Hal`]
    /// (useful for silicon bring-up or host unit-test mocks).
    #[inline]
    pub const fn with_hal(hal: H) -> Self {
        Self::with_hal_inner(hal, false)
    }

    /// Execute `f` with a stack-scoped idle callback invoked during Core 3 mailbox waits
    /// (`iter == 0` and every 32nd `Ok(None)` poll, `Neon #40 Rank 1`).
    ///
    /// Reentrant or nested calls skip installing a second callback and execute `f()` directly.
    /// `IdlePollGuard` unconditionally clears the callback slot on both normal return and unwind.
    pub fn with_idle_poll<R>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R {
        let Some(lock_guard) = self.try_lock() else {
            return f();
        };
        // SAFETY: Exclusive access held via `lock_guard`.
        let st = unsafe { &mut *self.state.get() };
        if st.idle_cb.is_some() {
            drop(lock_guard);
            return f();
        }
        let mut cb_ref: &mut dyn FnMut() = on_idle;
        let cb_ptr = core::ptr::addr_of_mut!(cb_ref).cast::<()>();
        st.idle_cb = Some((invoke_idle_cb, cb_ptr));
        drop(lock_guard);
        let _idle_guard = IdlePollGuard { transport: self };
        f()
    }

    /// Override bounded poll timeout (useful for fast timeout unit tests).
    pub fn set_max_polls(&self, max_polls: u32) {
        if let Some(_g) = self.try_lock() {
            // SAFETY: Exclusive access held via `self.lock`.
            let state = unsafe { &mut *self.state.get() };
            state.max_polls = max_polls.max(1);
        }
    }

    /// Explicitly zeroize the cached GHASH subkey `H` (`last_h_words`), overwrite Core 3's
    /// private SRAM Shoup tables via `GhashSetKey(&[0u32; 4])` when initialized and healthy, and
    /// volatile-scrub both `h_key` and `tag_y` in the `IFRAM0` mailbox (`LOW-06` / `ZKNE-44-L1`).
    ///
    /// Returns `true` if the transport lock was acquired and all key material was scrubbed;
    /// returns `false` if the lock was contended or if Core 3 failed to acknowledge the zero-key
    /// scrub (in which case Core 3 is halted, IMEM/SRAM-scrubbed, and marked faulted).
    pub fn clear_cached_key(&self) -> bool {
        let Some(_g) = self.try_lock() else {
            return false;
        };
        // SAFETY: Exclusive access held via `_g`.
        let st = unsafe { &mut *self.state.get() };
        st.last_h_words.zeroize();
        st.has_cached_key = false;
        if !st.initialized {
            return true;
        }
        if st.faulted {
            st.hal.mailbox_mut().scrub_h_key();
            st.hal.mailbox_mut().scrub_tag_y();
            return true;
        }
        let zero_key = [0u32; 4];
        let submit_ok = st.hal.mailbox_mut().submit_set_key(&zero_key).is_ok();
        let poll_ok = if submit_ok {
            st.poll_mailbox_complete(false).is_ok()
        } else {
            false
        };
        st.hal.mailbox_mut().scrub_h_key();
        st.hal.mailbox_mut().scrub_tag_y();
        if !poll_ok {
            self.latch_fault(st);
            return false;
        }
        true
    }

    /// Cold fault-isolation helper kept out of `.sram_hot` (`Elegance #11 #5`): halts & scrubs
    /// ONLY Core 3 (preserving Cores 0–2), latches `faulted = true`, and disables BIO offload.
    #[cold]
    #[inline(never)]
    fn latch_fault(&self, st: &mut Core3State<H>) {
        st.halt_and_scrub_core3();
        st.faulted = true;
        self.ready.store(false, Ordering::Release);
    }

    /// Read a snapshot of live Core 3 GHASH telemetry counters.
    pub fn stats(&self) -> BioCore3Stats {
        let Some(_g) = self.try_lock() else {
            return BioCore3Stats {
                initialized: self.ready.load(Ordering::Acquire),
                faulted: false,
                ..BioCore3Stats::default()
            };
        };
        // SAFETY: Exclusive access held via `self.lock`.
        let st = unsafe { &*self.state.get() };
        BioCore3Stats {
            initialized: st.initialized,
            faulted: st.faulted,
            jobs_offloaded: st.jobs_offloaded,
            key_cache_hits: st.key_cache_hits,
            key_reloads: st.key_reloads,
            last_cycles_x31: st.last_cycles_x31,
            last_precomp_cycles_x31: st.last_precomp_cycles_x31,
        }
    }

    #[inline]
    fn try_lock(&self) -> Option<LockGuard<'_>> {
        self.lock
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .ok()
            .map(|_| LockGuard(&self.lock))
    }

    /// Bring up persistent BIO Core 3 Shoup GHASH (`mask = 0x08`) with fail-closed boot KATs:
    /// 1. Halts ONLY Core 3 (`0x08`), leaving Cores 0–2 untouched.
    /// 2. Initializes `IframMailbox` (`0x5000_0000`) with `MAILBOX_MAGIC` and `GUTTER_SENTINEL`.
    /// 3. Programs `BLEP-002`-safe `SFR_CONFIG = 0x300`, `SAFE_IFRAM0` Window 0
    ///    (`0x5000_0000..0x5001_EFFF`), `mem_gutter`, `peri_gutter = 0x5000_004C`, and clears
    ///    ONLY Core 3's `SFR_EXTCLOCK`/`SFR_QDIV3`.
    /// 4. Loads [`GHASH_SHOUP_DMA_C3_BIN`] into Core 3 IMEM with full word-by-word readback
    ///    verification + trailing word-0 read (`bio.c:652`).
    /// 5. Starts ONLY Core 3 (`start_cores_preserve` semantics, preserving Cores 0–2 enable bits).
    /// 6. Executes `MailboxOpcode::Nop` ping + fail-closed **NIST SP 800-38D TC2, TC3, and TC4
    ///    (cached-key fast path)** GHASH KATs, verifying bit-exact tags and `gutter_untouched()`.
    ///
    /// On any failure, halts & scrubs ONLY Core 3 and marks the transport faulted (`is_ready() == false`).
    pub fn init_core3(&self) -> Result<BioCore3InitReport, BioCore3Error> {
        let _guard = self.try_lock().ok_or(BioCore3Error::Busy)?;

        // SAFETY: Exclusive access held via `_guard`.
        let st = unsafe { &mut *self.state.get() };

        if st.disabled {
            return Err(BioCore3Error::Disabled);
        }

        // HIGH-3 / `XAUD-W4B-M02` / `MED-03`: Fail closed BEFORE mutating `self.ready` or `st` if
        // Cores 0..2 are actively running (`SFR_CTRL[2:0] != 0`), because starting Core 3
        // asserts `a_restart[3]` which hardware-resets `FIFO3` (`bio_bdma.sv:1969`).
        // Pace once across the `pclk -> fclk` CDC boundary and re-check `(SFR_CTRL & 0x0007) != 0`
        // (since `SFR_CTRL[11:4]` always reads `0` on silicon, `bio_bdma.sv:2357`).
        // Never halt/scrub Core 3 or set `faulted = true` on a transient `Busy` rejection!
        if (st.hal.bus().read_sfr(offset::SFR_CTRL) & 0x0007) != 0 {
            return Err(BioCore3Error::Busy);
        }
        st.ctrl_settle();
        if (st.hal.bus().read_sfr(offset::SFR_CTRL) & 0x0007) != 0 {
            return Err(BioCore3Error::Busy);
        }

        self.ready.store(false, Ordering::Release);
        st.initialized = false;
        st.faulted = false;
        st.has_cached_key = false;
        st.last_h_words.zeroize();

        let init_res = Self::init_core3_locked(st);
        match init_res {
            Ok(report) => {
                st.initialized = true;
                st.faulted = false;
                self.ready.store(true, Ordering::Release);
                Ok(report)
            }
            Err(e) => {
                st.halt_and_scrub_core3();
                st.initialized = false;
                st.faulted = true;
                self.ready.store(false, Ordering::Release);
                Err(e)
            }
        }
    }

    fn init_core3_locked(st: &mut Core3State<H>) -> Result<BioCore3InitReport, BioCore3Error> {
        // 1. Halt ONLY Core 3 (`mask = 0x08`) so Core 3 IMEM writes are safe (`bio_bdma.sv:1738`).
        if !st.halt_core3_only() {
            return Err(BioCore3Error::CtrlSettleTimeout);
        }

        // 2. Initialize IFRAM0 mailbox (`0x5000_0000`) BEFORE starting Core 3.
        st.hal.mailbox_mut().init();
        st.hal
            .mailbox()
            .check_magic()
            .map_err(BioCore3Error::Mailbox)?;
        if !st.hal.mailbox().gutter_untouched() {
            return Err(BioCore3Error::GutterTampered);
        }

        // 3. Enforce hardware least-privilege DMA filter Window 0 (`XAUD-W4B-I02`):
        //    ONLY `IFRAM0` Pages 0..=4 (`0x5000_0000..0x5000_4FFF`: mailbox + 16 KiB GHASH buf),
        //    `BLEP-002`-safe `SFR_CONFIG = 0x300`, and gutters locked.
        let win0 = DmaFilterWindow::new_ifram0_range(IFRAM0_MAILBOX_ADDR, IFRAM0_GHASH_REGION_LEN)
            .map_err(BioCore3Error::Mailbox)?;
        let filters = DmaFilterShadow::ifram0_subrange(
            IFRAM0_MAILBOX_ADDR,
            IFRAM0_GHASH_REGION_LEN,
            IFRAM0_PERI_GUTTER_ADDR,
        )
        .map_err(BioCore3Error::Mailbox)?;
        st.filter_shadow = filters;
        {
            let bus = st.hal.bus_mut();
            bus.write_sfr(offset::SFR_CONFIG, filters.config.raw());
            bus.write_sfr(offset::SFR_MEM_GUTTER_WO, DEFAULT_MEM_GUTTER_ADDR);
            bus.write_sfr(offset::SFR_PERI_GUTTER_WO, IFRAM0_PERI_GUTTER_ADDR);
            // `MED-2`: Glitch-free window update order (`BOUNDS=0 -> fence -> BASE -> fence -> BOUNDS -> fence`).
            bus.write_sfr(offset::SFR_FILTER_BOUNDS_0_WO, 0);
            bus.fence();
            bus.write_sfr(offset::SFR_FILTER_BASE_0_WO, win0.base_page());
            bus.fence();
            bus.write_sfr(offset::SFR_FILTER_BOUNDS_0_WO, win0.page_count());
            bus.fence();
            for i in 1..4 {
                bus.write_sfr(offset::filter_bounds_offset(i), 0);
                bus.fence();
                bus.write_sfr(offset::filter_base_offset(i), 0);
                bus.fence();
            }
            // Clear ONLY Core 3's extclock bit (`xous-core#1039` safe) and QDIV3 = 0 (700 MHz).
            let ext = bus.read_sfr(offset::SFR_EXTCLOCK);
            bus.write_sfr(offset::SFR_EXTCLOCK, ext & !(BIO_CORE3_MASK as u32));
            bus.write_sfr(offset::qdiv_offset(BioCore::Core3.index()), 0);
            bus.fence();
        }

        // 4. Load GHASH_SHOUP_DMA_C3_BIN into Core 3 IMEM, zero unused stack tail (`XAUD-W4B-I02`),
        //    and run full word-by-word readback + trailing word-0 latch.
        let word_count = GHASH_SHOUP_DMA_C3_BIN.len().div_ceil(4);
        {
            let bus = st.hal.bus_mut();
            for (idx, chunk) in GHASH_SHOUP_DMA_C3_BIN.chunks(4).enumerate() {
                bus.write_imem_word(BioCore::Core3, idx, imem_word_from_bytes(chunk));
            }
            for idx in word_count..BIO_IMEM_WORDS {
                bus.write_imem_word(BioCore::Core3, idx, 0);
            }
            bus.fence();
            for (idx, chunk) in GHASH_SHOUP_DMA_C3_BIN.chunks(4).enumerate() {
                let expected = imem_word_from_bytes(chunk);
                let observed = bus.read_imem_word(BioCore::Core3, idx);
                if observed != expected {
                    return Err(BioCore3Error::ImemVerifyMismatch {
                        word_index: idx,
                        expected,
                        observed,
                    });
                }
            }
            // Dummy word-0 read (`dabao-sdk/bio.c:652`) so single-port REGISTER_RAM latches word 0.
            let word0 = imem_word_from_bytes(&GHASH_SHOUP_DMA_C3_BIN[..4]);
            let obs0 = bus.read_imem_word(BioCore::Core3, 0);
            if obs0 != word0 {
                return Err(BioCore3Error::ImemVerifyMismatch {
                    word_index: 0,
                    expected: word0,
                    observed: obs0,
                });
            }
            bus.fence();
        }

        // 5. Start ONLY Core 3, preserving Cores 0..2 enable bits (`SFR_CTRL[2:0]`).
        {
            let cur_en = st.hal.bus().read_sfr(offset::SFR_CTRL) & 0x0F;
            let m = BIO_CORE3_MASK as u32;
            let next_en = cur_en | m;
            st.hal
                .bus_mut()
                .write_sfr(offset::SFR_CTRL, next_en | (m << 4) | (m << 8));
        }
        st.ctrl_settle();
        if (st.hal.bus().read_sfr(offset::SFR_CTRL) & (BIO_CORE3_MASK as u32)) == 0 {
            return Err(BioCore3Error::CtrlSettleTimeout);
        }

        // 6. Health-check `Nop` ping.
        st.hal
            .mailbox_mut()
            .submit_nop()
            .map_err(BioCore3Error::Mailbox)?;
        let _ = st.poll_mailbox_complete(false)?;

        // 7. Fail-closed NIST SP 800-38D GHASH KATs: TC2, TC3, and TC4 (cached-key fast path!).
        // TC2: H = E(0^128, 0^128), CT = 0388dace..., AAD = "" -> Y = f38cbb1ad69223dcc3457ae5b6b0f885
        const TC2_H: [u8; 16] = [
            0x66, 0xe9, 0x4b, 0xd4, 0xef, 0x8a, 0x2c, 0x3b, 0x88, 0x4c, 0xfa, 0x59, 0xca, 0x34,
            0x2b, 0x2e,
        ];
        const TC2_CT: [u8; 16] = [
            0x03, 0x88, 0xda, 0xce, 0x60, 0xb6, 0xa3, 0x92, 0xf3, 0x28, 0xc2, 0xb9, 0x71, 0xb2,
            0xfe, 0x78,
        ];
        const TC2_Y: [u8; 16] = [
            0xf3, 0x8c, 0xbb, 0x1a, 0xd6, 0x92, 0x23, 0xdc, 0xc3, 0x45, 0x7a, 0xe5, 0xb6, 0xb0,
            0xf8, 0x85,
        ];
        let tc2_res = st.run_kat_oneshot(2, &TC2_H, true, &[], &TC2_CT, &TC2_Y)?;

        // TC3: H = b83b5337..., 64 B CT, empty AAD
        const TC34_H: [u8; 16] = [
            0xb8, 0x3b, 0x53, 0x37, 0x08, 0xbf, 0x53, 0x5d, 0x0a, 0xa6, 0xe5, 0x29, 0x80, 0xd5,
            0x3b, 0x78,
        ];
        const TC3_CT: [u8; 64] = [
            0x42, 0x83, 0x1e, 0xc2, 0x21, 0x77, 0x74, 0x24, 0x4b, 0x72, 0x21, 0xb7, 0x84, 0xd0,
            0xd4, 0x9c, 0xe3, 0xaa, 0x21, 0x2f, 0x2c, 0x02, 0xa4, 0xe0, 0x35, 0xc1, 0x7e, 0x23,
            0x29, 0xac, 0xa1, 0x2e, 0x21, 0xd5, 0x14, 0xb2, 0x54, 0x66, 0x93, 0x1c, 0x7d, 0x8f,
            0x6a, 0x5a, 0xac, 0x84, 0xaa, 0x05, 0x1b, 0xa3, 0x0b, 0x39, 0x6a, 0x0a, 0xac, 0x97,
            0x3d, 0x58, 0xe0, 0x91, 0x47, 0x3f, 0x59, 0x85,
        ];
        // NIST SP 800-38D TC3 GHASH(H, {}, CT) = 7f1b32b81b820d02614f8895ac1d4eac
        const TC3_Y: [u8; 16] = [
            0x7f, 0x1b, 0x32, 0xb8, 0x1b, 0x82, 0x0d, 0x02, 0x61, 0x4f, 0x88, 0x95, 0xac, 0x1d,
            0x4e, 0xac,
        ];
        let _tc3_res = st.run_kat_oneshot(3, &TC34_H, true, &[], &TC3_CT, &TC3_Y)?;

        // TC4: Same H as TC3! Exercises cached-key fast path (`reload_key = false`, `precomp == 0`)!
        // 20 B AAD + 60 B CT -> GHASH(H, AAD, CT) = 698e57f70e6ecc7fd9463b7260a9ae5f
        const TC4_AAD: [u8; 20] = [
            0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef, 0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad,
            0xbe, 0xef, 0xab, 0xad, 0xda, 0xd2,
        ];
        const TC4_Y: [u8; 16] = [
            0x69, 0x8e, 0x57, 0xf7, 0x0e, 0x6e, 0xcc, 0x7f, 0xd9, 0x46, 0x3b, 0x72, 0x60, 0xa9,
            0xae, 0x5f,
        ];
        let tc4_res = st.run_kat_oneshot(4, &TC34_H, false, &TC4_AAD, &TC3_CT[..60], &TC4_Y)?;

        // 8. Clear KAT accumulator state and leave cached-key unset so first live session loads cleanly.
        st.hal
            .mailbox_mut()
            .submit_reset_state()
            .map_err(BioCore3Error::Mailbox)?;
        let _ = st.poll_mailbox_complete(false)?;
        st.hal.mailbox_mut().scrub_h_key();
        st.has_cached_key = false;
        st.last_h_words.zeroize();

        Ok(BioCore3InitReport {
            imem_words_verified: word_count,
            kat_precomp_cycles_x31: tc2_res.precomp_cycles_x31,
            kat_tc4_cached_cycles_x31: tc4_res.cycles_x31,
        })
    }
}

#[inline]
fn stage_slice_bio<H: BioCore3Hal>(hal: &mut H, mut blk_idx: usize, slice: &[u8]) -> usize {
    let full = slice.len() & !15;
    let mut off = 0;
    while off < full {
        let b = &slice[off..off + 16];
        hal.write_dma_block(
            blk_idx,
            [
                u32::from_be_bytes([b[12], b[13], b[14], b[15]]),
                u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
                u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
                u32::from_be_bytes([b[0], b[1], b[2], b[3]]),
            ],
        );
        blk_idx += 1;
        off += 16;
    }
    let rem = slice.len() - full;
    if rem > 0 {
        let mut tail = [0u8; 16];
        tail[..rem].copy_from_slice(&slice[full..]);
        hal.write_dma_block(blk_idx, block_to_bio_words(&tail));
        blk_idx += 1;
    }
    blk_idx
}

/// Adaptive ping-pong stripe ramp (`Elegance #11 #5` / `Neon #40 Rank 5`):
/// - Stripe 0 = `256 B` (16 blocks, `~14 us` CTR startup — halves unhidden startup latency)
/// - Stripe 1 = `512 B` (32 blocks)
/// - Stripe 2 = `1,024 B` (64 blocks)
/// - Stripe 3 = `2,048 B` (128 blocks)
/// - Stripes 4+ = `4,096 B` (256 blocks <= 512-block / 8 KiB slot)
///
/// Doubles each step while keeping `T_CTR(stripe k+1) < T_GHASH(stripe k)` (zero Core 3 bubbles)
/// and slashing startup wait on every record!
#[inline(always)]
const fn ramp_stripe_bytes(stripe_idx: usize) -> usize {
    match stripe_idx {
        0 => 256,
        1 => 512,
        2 => 1024,
        3 => 2048,
        _ => 4096,
    }
}

/// Minimum payload length (bytes) for pipelined ping-pong BIO Core 3 dispatch (`>= 2` stripes).
/// Shorter records (`256..1024 B`) run 1-kick `execute_ghash`; `< 256 B` run inline `CtBmulGhash`.
const MIN_PIPELINED_BYTES: usize = 1024;

/// Two disjoint 512-block (`8 KiB`) ping-pong halves inside `IFRAM0_GHASH_BUF` (`1,024` blocks):
/// Slot 0 = `[0..512)`, Slot 1 = `[512..1024)`.
const PINGPONG_SLOT_BLOCKS: usize = (MAX_BIO_CORE3_BLOCKS as usize) / 2;

/// Maximum AAD blocks in Stripe 0 (leaving room for `256 B` = 16 CT blocks + 1 tail + 1 len block).
const MAX_STRIPE0_AAD_BLOCKS: usize = PINGPONG_SLOT_BLOCKS - (256 / 16) - 2;

enum PingPongSource<'a> {
    InPlace {
        buf: &'a mut [u8],
    },
    TlsRecord {
        plaintext: &'a [u8],
        inner_type: u8,
        dst_ct: &'a mut [u8],
    },
}

impl<H: BioCore3Hal> BioCore3GhashTransport<H> {
    /// Cold error tail for [`Self::run_pingpong_job`] kept in `.text` (saves ~350 B `.sram_hot`,
    /// `Neon #40 Rank 6`): isolates faulted Core 3 and rolls back any in-place CTR prefix.
    #[cold]
    #[inline(never)]
    fn abort_pingpong(
        &self,
        job_guard: &mut ActiveJobGuard<'_, H>,
        st: &mut Core3State<H>,
        aes: &crate::aes128::Aes128Key,
        nonce: &[u8; 12],
        src: &mut PingPongSource<'_>,
        rollback_len: usize,
    ) {
        job_guard.armed = false;
        self.latch_fault(st);
        if rollback_len > 0
            && let PingPongSource::InPlace { buf } = src
        {
            let len = rollback_len.min(buf.len());
            aes.ctr_xor_in_place(nonce, 2, &mut buf[..len]);
        }
    }

    /// Unified `.sram_hot` ping-pong `Zkne` AES-128-CTR || BIO Core 3 Shoup GHASH driver
    /// (`Elegance #11 #1 & #5` / `Neon #40 Rank 5`), shared by both
    /// [`BioGhashTransport::execute_pipelined_encrypt`] and
    /// [`BioGhashTransport::execute_pipelined_encrypt_tls_record`].
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    fn run_pingpong_job(
        &self,
        aes: &crate::aes128::Aes128Key,
        h_words: &[u32; 4],
        nonce: &[u8; 12],
        aad: &[u8],
        mut src: PingPongSource<'_>,
    ) -> Option<[u32; 4]> {
        let payload_len = match &src {
            PingPongSource::InPlace { buf } => buf.len(),
            PingPongSource::TlsRecord { dst_ct, .. } => dst_ct.len(),
        };
        if !self.is_ready()
            || payload_len < MIN_PIPELINED_BYTES
            || (payload_len as u64) > MAX_GCM_PAYLOAD_BYTES
            || (aad.len() as u64) > MAX_GCM_AAD_BYTES
        {
            return None;
        }
        let aad_blks = aad.len().div_ceil(16);
        if aad_blks > MAX_STRIPE0_AAD_BLOCKS {
            return None;
        }
        let _guard = self.try_lock()?;
        // SAFETY: Exclusive access held via `_guard`.
        let st = unsafe { &mut *self.state.get() };

        if !st.initialized || st.faulted || st.disabled {
            self.ready.store(false, Ordering::Release);
            return None;
        }

        let dma_base = st.hal.dma_buf_phys_addr();
        let shadow = st.filter_shadow;
        let key_hit = st.has_cached_key && bool::from(st.last_h_words.ct_eq(h_words));
        let len_blk = ghash_length_block(aad.len(), payload_len);

        // `Neon #40 Rank 5`: On Core 3 key miss, kick `GhashSetKey` BEFORE encrypting Stripe 0
        // so Core 3's ~28.5 us Shoup table precomp overlaps Stripe 0's `Zkne` AES-CTR!
        let mut job_guard = ActiveJobGuard {
            transport: self,
            armed: false,
        };
        let mut pending_set_key = false;
        if !key_hit {
            if st.hal.mailbox_mut().submit_set_key(h_words).is_err() {
                self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, 0);
                return None;
            }
            job_guard.armed = true;
            pending_set_key = true;
        }

        let mut offset = 0usize;
        let mut ctr = 2u32;
        let mut stripe_idx = 0usize;
        let mut prev_stripe_blks: u32 = 0;
        let mut total_cycles_x31: u32 = 0;
        let mut first_precomp_x31: u32 = 0;

        loop {
            let slot = stripe_idx & 1;
            let stripe_start_blk = slot * PINGPONG_SLOT_BLOCKS;
            let slot_end_blk = stripe_start_blk + PINGPONG_SLOT_BLOCKS;
            let mut slot_cursor = stripe_start_blk;
            if stripe_idx == 0 {
                slot_cursor = stage_slice_bio(&mut st.hal, slot_cursor, aad);
            }
            let max_stripe = ramp_stripe_bytes(stripe_idx);

            let done = match &mut src {
                PingPongSource::InPlace { buf } => {
                    let next_len = (buf.len() - offset).min(max_stripe);
                    let full = next_len & !15;
                    if full > 0 {
                        let n_blks = full >> 4;
                        // Helium #105 LOW-2: Enforce slot bounds for BOTH direct `dma_ptr` and
                        // `dma_buf_mut_ptr() == None` fallback paths, rolling back CTR on fault.
                        if slot_cursor.checked_add(n_blks).is_none_or(|e| e > slot_end_blk) {
                            self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset);
                            return None;
                        }
                        if let Some(dma_ptr) = st.hal.dma_buf_mut_ptr() {
                            // SAFETY: Validated `slot_cursor + n_blks <= slot_end_blk <= MAX_BIO_CORE3_BLOCKS`
                            // once per stripe; `BioCore3Hal` safety contract guarantees `dma_ptr` is
                            // 4-byte aligned, valid for `MAX_BIO_CORE3_BLOCKS * 4` volatile `u32` writes,
                            // and disjoint from `buf`, `aes`, and `nonce`.
                            let ok = unsafe {
                                aes.ctr_xor_in_place_to_dma_ptr(
                                    nonce,
                                    ctr,
                                    &mut buf[offset..offset + full],
                                    dma_ptr.add(slot_cursor << 2),
                                )
                            };
                            if !ok {
                                self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset);
                                return None;
                            }
                            slot_cursor += n_blks;
                        } else {
                            aes.ctr_xor_in_place(nonce, ctr, &mut buf[offset..offset + full]);
                            slot_cursor = stage_slice_bio(
                                &mut st.hal,
                                slot_cursor,
                                &buf[offset..offset + full],
                            );
                        }
                    }
                    let rem = next_len - full;
                    if rem > 0 {
                        if slot_cursor >= slot_end_blk {
                            self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset + full);
                            return None;
                        }
                        let tail_ctr = ctr.wrapping_add((full >> 4) as u32);
                        aes.ctr_xor_in_place(
                            nonce,
                            tail_ctr,
                            &mut buf[offset + full..offset + next_len],
                        );
                        slot_cursor = stage_slice_bio(
                            &mut st.hal,
                            slot_cursor,
                            &buf[offset + full..offset + next_len],
                        );
                    }
                    offset += next_len;
                    ctr = ctr.wrapping_add((full >> 4) as u32);
                    offset >= buf.len()
                }
                PingPongSource::TlsRecord {
                    plaintext,
                    inner_type,
                    dst_ct,
                } => {
                    let full_pt_bytes = plaintext.len() & !15;
                    let next_full = (full_pt_bytes - offset).min(max_stripe);
                    if next_full > 0 {
                        let n_blks = next_full >> 4;
                        // Helium #105 LOW-2: Enforce slot bounds for BOTH direct `dma_ptr` and
                        // `dma_buf_mut_ptr() == None` fallback paths before writing DMA blocks.
                        if slot_cursor.checked_add(n_blks).is_none_or(|e| e > slot_end_blk) {
                            self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, 0);
                            return None;
                        }
                        let ok = if let Some(dma_ptr) = st.hal.dma_buf_mut_ptr() {
                            // SAFETY: Validated `slot_cursor + n_blks <= slot_end_blk <= MAX_BIO_CORE3_BLOCKS`
                            // once per stripe; `BioCore3Hal` safety contract guarantees `dma_ptr` is
                            // 4-byte aligned, valid for `MAX_BIO_CORE3_BLOCKS * 4` volatile `u32` writes,
                            // and disjoint from `plaintext`, `dst_ct`, `aes`, and `nonce`.
                            let res = unsafe {
                                aes.ctr_xor_stream_to_dma_ptr(
                                    nonce,
                                    ctr,
                                    &plaintext[offset..offset + next_full],
                                    &mut dst_ct[offset..offset + next_full],
                                    dma_ptr.add(slot_cursor << 2),
                                )
                            };
                            if res {
                                slot_cursor += n_blks;
                            }
                            res
                        } else {
                            aes.ctr_xor_stream_with_block_sink(
                                nonce,
                                ctr,
                                &plaintext[offset..offset + next_full],
                                &mut dst_ct[offset..offset + next_full],
                                |w| {
                                    st.hal.write_dma_block(slot_cursor, w);
                                    slot_cursor += 1;
                                },
                            )
                        };
                        if !ok {
                            self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, 0);
                            return None;
                        }
                    }
                    offset += next_full;
                    ctr = ctr.wrapping_add((next_full >> 4) as u32);
                    if offset == full_pt_bytes {
                        let Some(tail_words) = aes.ctr_xor_tls_tail_bio_words(
                            nonce,
                            ctr,
                            &plaintext[full_pt_bytes..],
                            *inner_type,
                            &mut dst_ct[full_pt_bytes..],
                        ) else {
                            self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, 0);
                            return None;
                        };
                        if slot_cursor >= slot_end_blk {
                            self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, 0);
                            return None;
                        }
                        st.hal.write_dma_block(slot_cursor, tail_words);
                        slot_cursor += 1;
                        true
                    } else {
                        false
                    }
                }
            };

            if done {
                if slot_cursor >= slot_end_blk {
                    self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset);
                    return None;
                }
                st.hal
                    .write_dma_block(slot_cursor, block_to_bio_words(&len_blk));
                slot_cursor += 1;
            }
            let stripe_blks = (slot_cursor - stripe_start_blk) as u32;
            debug_assert!((stripe_blks as usize) <= PINGPONG_SLOT_BLOCKS);

            if pending_set_key {
                let sk_res = st.poll_mailbox_complete(false);
                st.hal.mailbox_mut().scrub_h_key();
                pending_set_key = false;
                match sk_res {
                    Ok(pr) => {
                        total_cycles_x31 = total_cycles_x31.saturating_add(pr.cycles_x31);
                        first_precomp_x31 = pr.precomp_cycles_x31;
                    }
                    Err(_) => {
                        job_guard.armed = false;
                        self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset);
                        return None;
                    }
                }
            } else if stripe_idx > 0 {
                // `Neon #41 Q1 Rank 2`: only fire `idle_cb` on stripes with >= 64 blocks (~150+ us
                // runway) so short ramp stripes (12-19 us) never starve Core 3!
                match st.poll_mailbox_complete(prev_stripe_blks >= 64) {
                    Ok(pr) => {
                        total_cycles_x31 = total_cycles_x31.saturating_add(pr.cycles_x31);
                    }
                    Err(_) => {
                        job_guard.armed = false;
                        self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset);
                        return None;
                    }
                }
            }

            let is_first = stripe_idx == 0;
            let stripe_ptr = dma_base + ((stripe_start_blk as u32) << 4);
            if st
                .hal
                .mailbox_mut()
                .submit_oneshot(stripe_ptr, stripe_blks, None, is_first, &shadow)
                .is_err()
            {
                job_guard.armed = false;
                self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset);
                return None;
            }
            job_guard.armed = true;
            prev_stripe_blks = stripe_blks;
            stripe_idx += 1;
            if done {
                break;
            }
        }

        let final_res = st.poll_mailbox_complete(prev_stripe_blks >= 64 || payload_len >= 1_024);
        job_guard.armed = false;
        st.hal.mailbox_mut().scrub_tag_y();

        match final_res {
            Ok(res) => {
                if !key_hit {
                    st.last_h_words = *h_words;
                    st.has_cached_key = true;
                    st.key_reloads = st.key_reloads.saturating_add(1);
                } else {
                    st.key_cache_hits = st.key_cache_hits.saturating_add(1);
                }
                st.jobs_offloaded = st.jobs_offloaded.saturating_add(1);
                st.last_cycles_x31 = total_cycles_x31.saturating_add(res.cycles_x31);
                st.last_precomp_cycles_x31 = if first_precomp_x31 != 0 {
                    first_precomp_x31
                } else {
                    res.precomp_cycles_x31
                };
                Some(res.tag_y)
            }
            Err(_) => {
                self.abort_pingpong(&mut job_guard, st, aes, nonce, &mut src, offset);
                None
            }
        }
    }
}

impl<H: BioCore3Hal> BioGhashTransport for BioCore3GhashTransport<H> {
    #[inline]
    fn is_ready(&self) -> bool {
        self.ready.load(Ordering::Acquire)
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    #[inline(never)]
    fn execute_ghash(&self, job: &BioGhashJob<'_>) -> Option<[u32; 4]> {
        if !self.is_ready() {
            return None;
        }
        let total_blocks = job.total_blocks()?;
        if total_blocks < MIN_BIO_CORE3_BLOCKS || total_blocks > MAX_BIO_CORE3_BLOCKS {
            return None;
        }
        let _guard = self.try_lock()?;

        // SAFETY: Exclusive access held via `_guard`.
        let st = unsafe { &mut *self.state.get() };

        if !st.initialized || st.faulted || st.disabled {
            self.ready.store(false, Ordering::Release);
            return None;
        }

        // 1. Stream all padded AAD, padded ciphertext, and length block words into IFRAM0_GHASH_BUF.
        let mut idx = 0usize;
        job.for_each_block_words(|w| {
            if idx < MAX_BIO_CORE3_BLOCKS as usize {
                st.hal.write_dma_block(idx, w);
            }
            idx += 1;
        });
        if idx as u32 != total_blocks {
            return None;
        }

        // 2. Constant-time comparison against cached H key (`XAUD-W4B-L01`: borrow, 0 stack copy!).
        let key_hit = st.has_cached_key && bool::from(st.last_h_words.ct_eq(job.h_words));
        let reload_h = if key_hit { None } else { Some(job.h_words) };

        let dma_ptr = st.hal.dma_buf_phys_addr();
        let shadow = st.filter_shadow;
        let submit_res =
            st.hal
                .mailbox_mut()
                .submit_oneshot(dma_ptr, total_blocks, reload_h, true, &shadow);
        if submit_res.is_err() {
            // MED-4: Latch Core 3 fault cleanly instead of retrying on every subsequent record.
            self.latch_fault(st);
            return None;
        }

        let mut job_guard = ActiveJobGuard {
            transport: self,
            armed: true,
        };
        let poll_res = st.poll_mailbox_complete(total_blocks >= 64);
        job_guard.armed = false;
        // Always volatile-scrub h_key and tag_y from uncached IFRAM0 (`XAUD-W4B-L02`).
        if reload_h.is_some() || poll_res.is_err() {
            st.hal.mailbox_mut().scrub_h_key();
        }
        st.hal.mailbox_mut().scrub_tag_y();

        match poll_res {
            Ok(res) => {
                if !key_hit {
                    st.last_h_words = *job.h_words;
                    st.has_cached_key = true;
                    st.key_reloads = st.key_reloads.saturating_add(1);
                } else {
                    st.key_cache_hits = st.key_cache_hits.saturating_add(1);
                }
                st.jobs_offloaded = st.jobs_offloaded.saturating_add(1);
                st.last_cycles_x31 = res.cycles_x31;
                st.last_precomp_cycles_x31 = res.precomp_cycles_x31;
                Some(res.tag_y)
            }
            Err(_) => {
                // Fail-safe: isolate faulted Core 3 and fall back transparently to CtBmulGhash!
                self.latch_fault(st);
                None
            }
        }
    }

    /// Pipelined `Zkne` AES-128-CTR || BIO Core 3 700 MHz Shoup GHASH (`OPT-4C` / `MED-5` /
    /// `Elegance #11 #5`): encrypts `buf` in place using adaptive ramp stripes (`512 -> 1,024 ->
    /// 2,048 -> 4,096 B`) across two disjoint 512-block ping-pong halves of `IFRAM0_GHASH_BUF`.
    #[inline]
    fn execute_pipelined_encrypt(
        &self,
        aes: &crate::aes128::Aes128Key,
        h_words: &[u32; 4],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Option<[u32; 4]> {
        self.run_pingpong_job(aes, h_words, nonce, aad, PingPongSource::InPlace { buf })
    }

    /// Fused 1-pass `Zkne` AES-128-CTR (`XIP RRAM -> dst_ct + IFRAM0_GHASH_BUF`) || BIO Core 3
    /// 700 MHz Shoup GHASH (`OPT-5I` / `MED-5` / `Elegance #11 #1 & #5`): streams `plaintext` +
    /// trailing 1-byte `inner_type` in adaptive ramp stripes (`512 -> 1,024 -> 2,048 -> 4,096 B`)
    /// directly into `dst_ct` while writing BIO-ordered ciphertext words straight from registers
    /// into disjoint ping-pong halves of `IFRAM0_GHASH_BUF` (zero indirect vtable calls on silicon).
    ///
    /// **Caller contract (`LOW-06`)**: If this method returns `None`, the contents of `dst_ct`
    /// are **unspecified** (partially encrypted stripes may have been written prior to a fault).
    /// Callers MUST overwrite `dst_ct` completely via the fallback encryption pass or zeroize
    /// and discard `dst_ct` before exposing or reusing the buffer.
    #[inline]
    fn execute_pipelined_encrypt_tls_record(
        &self,
        aes: &crate::aes128::Aes128Key,
        h_words: &[u32; 4],
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
        inner_type: u8,
        dst_ct: &mut [u8],
    ) -> Option<[u32; 4]> {
        if plaintext.len().checked_add(1) != Some(dst_ct.len()) {
            return None;
        }
        self.run_pingpong_job(
            aes,
            h_words,
            nonce,
            aad,
            PingPongSource::TlsRecord {
                plaintext,
                inner_type,
                dst_ct,
            },
        )
    }

    #[inline]
    fn with_idle_poll<R>(&self, on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R {
        BioCore3GhashTransport::with_idle_poll(self, on_idle, f)
    }

    #[inline]
    fn clear_cached_key(&self) -> bool {
        BioCore3GhashTransport::clear_cached_key(self)
    }
}

impl<H: BioCore3Hal> Drop for BioCore3GhashTransport<H> {
    fn drop(&mut self) {
        self.ready.store(false, Ordering::Release);
        let st = self.state.get_mut();
        st.last_h_words.zeroize();
        st.has_cached_key = false;
        if st.initialized {
            st.halt_and_scrub_core3();
        }
    }
}

/// Volatile-zero the `IframMailbox` (`0x5000_0000..0x5000_007F`) and 16 KiB `IFRAM0_GHASH_BUF`
/// (`0x5000_1000..0x5000_4FFF`) before warm reboot (`XAUD-01-H02` / `XAUD-W4B-M01`).
///
/// # Safety
/// Caller MUST have halted all BIO cores (`SFR_CTRL = 0`, CDC settled) and hold exclusive
/// ownership of `IFRAM0` Pages 0..=4 before calling this function so no live DMA can race.
#[inline(never)]
pub unsafe fn scrub_ifram0_core3_mailbox_and_buf() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        let mut p = bao1x_bio_loader::IFRAM0_MAILBOX_ADDR as usize;
        while p < (bao1x_bio_loader::IFRAM0_MAILBOX_ADDR as usize + 128) {
            write_volatile(p as *mut u32, 0);
            p += 4;
        }
        let mut b = IFRAM0_GHASH_BUF_ADDR as usize;
        while b < (IFRAM0_GHASH_BUF_ADDR as usize + IFRAM0_GHASH_BUF_LEN as usize) {
            write_volatile(b as *mut u32, 0);
            b += 4;
        }
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
    }
    compiler_fence(Ordering::SeqCst);
}

#[cfg(test)]
mod tests {
    extern crate std;
    use std::boxed::Box;
    use std::vec;

    use super::*;
    use crate::{Aes128GcmKey, BioGhashBackend, CtBmulGhash, sha256};
    use bao1x_bio_loader::{
        GUTTER_SENTINEL, IframMailbox, MailboxOpcode, SafeSfrConfig, mailbox_flags, mailbox_status,
    };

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

    struct MockBioBus {
        ctrl_en: u32,
        config: u32,
        extclock: u32,
        qdiv: [u32; 4],
        dbg3: core::cell::Cell<u32>,
        dbg3_advancing: bool,
        cfginfo_reads: core::cell::Cell<u32>,
        fifo_clr_writes: u32,
        event_clr_writes: u32,
        mem_gutter_wo: u32,
        peri_gutter_wo: u32,
        filter_base_wo: [u32; 4],
        filter_bounds_wo: [u32; 4],
        imem: [[u32; BIO_IMEM_WORDS]; 4],
        corrupt_imem_word: Option<(usize, u32)>,
        stuck_core3_halt: bool,
    }

    impl MockBioBus {
        fn new_with_cores012_running() -> Self {
            Self {
                ctrl_en: 0x00, // Cores 0..2 idle during init_core3 (`XAUD-W4B-M02` FIFO3 safety!)
                config: 0,
                extclock: 0x0F,
                qdiv: [0x1234_0000; 4],
                dbg3: core::cell::Cell::new(0),
                dbg3_advancing: false,
                cfginfo_reads: core::cell::Cell::new(0),
                fifo_clr_writes: 0,
                event_clr_writes: 0,
                mem_gutter_wo: 0,
                peri_gutter_wo: 0,
                filter_base_wo: [0; 4],
                filter_bounds_wo: [0; 4],
                imem: [[0; BIO_IMEM_WORDS]; 4],
                corrupt_imem_word: None,
                stuck_core3_halt: false,
            }
        }
    }

    impl BioBus for MockBioBus {
        fn read_sfr(&self, reg_offset: u32) -> u32 {
            assert!(
                !offset::is_blep003_write_only(reg_offset),
                "BLEP-003 violation: read of write-only SFR {reg_offset:#x}"
            );
            match reg_offset {
                // MED-03: Match real silicon (`bio_bdma.sv:2357`): `SFR_CTRL[11:4]` always reads 0!
                offset::SFR_CTRL => self.ctrl_en & 0x0F,
                offset::SFR_CFGINFO => {
                    self.cfginfo_reads.set(self.cfginfo_reads.get() + 1);
                    bao1x_bio_loader::BIO_CFGINFO_EXPECTED
                }
                offset::SFR_DBG3 => {
                    let cur = self.dbg3.get();
                    if self.dbg3_advancing {
                        self.dbg3.set(cur.wrapping_add(4) & 0x0FFF);
                    }
                    cur
                }
                offset::SFR_CONFIG => self.config,
                offset::SFR_EXTCLOCK => self.extclock,
                offset::SFR_QDIV0..=offset::SFR_QDIV3 => {
                    self.qdiv[((reg_offset - offset::SFR_QDIV0) / 4) as usize]
                }
                _ => 0,
            }
        }

        fn write_sfr(&mut self, reg_offset: u32, value: u32) {
            match reg_offset {
                offset::SFR_CTRL => {
                    let mut next = value & 0x0F;
                    if self.stuck_core3_halt {
                        next |= BIO_CORE3_MASK as u32;
                    }
                    self.ctrl_en = next;
                }
                offset::SFR_CONFIG => self.config = value & 0x3FF,
                offset::SFR_EXTCLOCK => self.extclock = value & 0x00FF_FFFF,
                offset::SFR_FIFO_CLR => self.fifo_clr_writes += 1,
                offset::SFR_EVENT_CLR => self.event_clr_writes += 1,
                offset::SFR_QDIV0..=offset::SFR_QDIV3 => {
                    self.qdiv[((reg_offset - offset::SFR_QDIV0) / 4) as usize] = value & 0xFFFF_FF00;
                }
                offset::SFR_MEM_GUTTER_WO => self.mem_gutter_wo = value,
                offset::SFR_PERI_GUTTER_WO => self.peri_gutter_wo = value,
                offset::SFR_FILTER_BASE_0_WO
                | offset::SFR_FILTER_BASE_1_WO
                | offset::SFR_FILTER_BASE_2_WO
                | offset::SFR_FILTER_BASE_3_WO => {
                    let k = ((reg_offset - offset::SFR_FILTER_BASE_0_WO) / 8) as usize;
                    self.filter_base_wo[k] = value;
                }
                offset::SFR_FILTER_BOUNDS_0_WO
                | offset::SFR_FILTER_BOUNDS_1_WO
                | offset::SFR_FILTER_BOUNDS_2_WO
                | offset::SFR_FILTER_BOUNDS_3_WO => {
                    let k = ((reg_offset - offset::SFR_FILTER_BOUNDS_0_WO) / 8) as usize;
                    self.filter_bounds_wo[k] = value;
                }
                _ => {}
            }
        }

        fn read_imem_word(&self, core: BioCore, word_idx: usize) -> u32 {
            if core == BioCore::Core3
                && let Some((bad_idx, bad_val)) = self.corrupt_imem_word
                && bad_idx == word_idx
            {
                return bad_val;
            }
            self.imem[core.index()][word_idx]
        }

        fn write_imem_word(&mut self, core: BioCore, word_idx: usize, value: u32) {
            assert_eq!(
                self.ctrl_en & core.bit(),
                0,
                "Attempted IMEM write while core {:?} was running!",
                core
            );
            assert_eq!(
                core,
                BioCore::Core3,
                "Core 3 GHASH driver must NEVER write Cores 0..2 IMEM!"
            );
            self.imem[core.index()][word_idx] = value;
        }

        fn fence(&self) {}
    }

    struct MockBioCore3Hal {
        bus: MockBioBus,
        // ZKNE-44-MT1: Raw heap allocation via `Box::into_raw` + `ManuallyDrop<IframMailboxHandle>`
        // avoids Stacked Borrows UB (no `Box` retagging invalidating `mb_ptr` / `mailbox.ptr`).
        mb_ptr: *mut IframMailbox,
        mailbox: core::mem::ManuallyDrop<IframMailboxHandle>,
        dma_buf: Box<[[u32; 4]; MAX_BIO_CORE3_BLOCKS as usize]>,
        expose_dma_ptr: bool,
        stripe_kicks: std::vec::Vec<u32>,
        cached_h: u128,
        has_cached_h: bool,
        acc_y: u128,
        inject_timeout: bool,
        inject_gutter_tamper: bool,
        delay_polls: u32,
        delay_countdown: u32,
        set_key_kicks: u32,
    }

    impl Drop for MockBioCore3Hal {
        fn drop(&mut self) {
            // SAFETY: Drop `IframMailboxHandle` first (volatile-zeroizes `h_key` / `tag_y` through
            // `self.mb_ptr`), then reclaim the `Box::into_raw` allocation.
            unsafe {
                core::mem::ManuallyDrop::drop(&mut self.mailbox);
                drop(Box::from_raw(self.mb_ptr));
            }
        }
    }

    impl MockBioCore3Hal {
        fn new() -> Self {
            let mb_ptr: *mut IframMailbox =
                Box::into_raw(Box::new(unsafe { core::mem::zeroed::<IframMailbox>() }));
            let mailbox = core::mem::ManuallyDrop::new(unsafe {
                IframMailboxHandle::from_raw_parts(mb_ptr, bao1x_bio_loader::IFRAM0_MAILBOX_ADDR)
            });
            Self {
                bus: MockBioBus::new_with_cores012_running(),
                mb_ptr,
                mailbox,
                dma_buf: Box::new([[0u32; 4]; MAX_BIO_CORE3_BLOCKS as usize]),
                expose_dma_ptr: false,
                stripe_kicks: std::vec::Vec::new(),
                cached_h: 0,
                has_cached_h: false,
                acc_y: 0,
                inject_timeout: false,
                inject_gutter_tamper: false,
                delay_polls: 0,
                delay_countdown: 0,
                set_key_kicks: 0,
            }
        }

        fn mb_h_key(&self) -> [u32; 4] {
            let p = self.mb_ptr;
            unsafe {
                [
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[0])),
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[1])),
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[2])),
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[3])),
                ]
            }
        }

        fn mb_tag_y(&self) -> [u32; 4] {
            let p = self.mb_ptr;
            unsafe {
                [
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[0])),
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[1])),
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[2])),
                    core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[3])),
                ]
            }
        }

        fn mb_peri_gutter_sink(&self) -> u32 {
            let p = self.mb_ptr;
            unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*p).peri_gutter_sink)) }
        }

        fn set_mb_h_key(&mut self, v: [u32; 4]) {
            let p = self.mb_ptr;
            unsafe {
                for i in 0..4 {
                    write_volatile(core::ptr::addr_of_mut!((*p).h_key[i]), v[i]);
                }
            }
        }

        fn set_mb_tag_y(&mut self, v: [u32; 4]) {
            let p = self.mb_ptr;
            unsafe {
                for i in 0..4 {
                    write_volatile(core::ptr::addr_of_mut!((*p).tag_y[i]), v[i]);
                }
            }
        }

        fn set_mb_magic(&mut self, v: u32) {
            let p = self.mb_ptr;
            unsafe {
                write_volatile(core::ptr::addr_of_mut!((*p).magic), v);
            }
        }

        fn emulate_core3_step(&mut self) {
            if (self.bus.ctrl_en & (BIO_CORE3_MASK as u32)) == 0 || self.inject_timeout {
                return;
            }
            let p = self.mb_ptr;
            // SAFETY: `p` is a live `Box::into_raw` allocation; all accesses use raw field
            // pointers (`addr_of!` / `addr_of_mut!`) + volatile ops so we never create a `&mut`
            // aliasing `IframMailboxHandle`'s raw pointer (`ZKNE-44-MT1`).
            unsafe {
                let cmd_seq = core::ptr::read_volatile(core::ptr::addr_of!((*p).cmd_seq));
                let ack_seq = core::ptr::read_volatile(core::ptr::addr_of!((*p).ack_seq));
                if cmd_seq == ack_seq {
                    return;
                }
                if self.delay_polls > 0 {
                    if self.delay_countdown == 0 {
                        self.delay_countdown = self.delay_polls;
                    }
                    self.delay_countdown -= 1;
                    if self.delay_countdown > 0 {
                        return;
                    }
                }
                if self.inject_gutter_tamper {
                    write_volatile(core::ptr::addr_of_mut!((*p).peri_gutter_sink), 0xBAD0_C0DE);
                }
                let op = core::ptr::read_volatile(core::ptr::addr_of!((*p).opcode));
                let mut pre_cyc = 0u32;
                let mut status = mailbox_status::OK;

                let read_h_key = move || -> [u32; 4] {
                    [
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[0])),
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[1])),
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[2])),
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).h_key[3])),
                    ]
                };
                let read_tag_y = move || -> [u32; 4] {
                    [
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[0])),
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[1])),
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[2])),
                        core::ptr::read_volatile(core::ptr::addr_of!((*p).tag_y[3])),
                    ]
                };
                let write_tag_y = move |v: [u32; 4]| {
                    for i in 0..4 {
                        write_volatile(core::ptr::addr_of_mut!((*p).tag_y[i]), v[i]);
                    }
                };
                let bump_jobs = move || {
                    let prev = core::ptr::read_volatile(core::ptr::addr_of!((*p).jobs_completed));
                    write_volatile(
                        core::ptr::addr_of_mut!((*p).jobs_completed),
                        prev.wrapping_add(1),
                    );
                };

                if op == MailboxOpcode::Nop as u32 {
                    write_volatile(core::ptr::addr_of_mut!((*p).cycles_x31), 120);
                    write_volatile(core::ptr::addr_of_mut!((*p).precomp_cycles_x31), 0);
                    bump_jobs();
                } else if op == MailboxOpcode::GhashResetState as u32 {
                    self.acc_y = 0;
                    write_tag_y([0; 4]);
                    write_volatile(core::ptr::addr_of_mut!((*p).cycles_x31), 140);
                    write_volatile(core::ptr::addr_of_mut!((*p).precomp_cycles_x31), 0);
                    bump_jobs();
                } else if op == MailboxOpcode::GhashSetKey as u32 {
                    self.set_key_kicks = self.set_key_kicks.saturating_add(1);
                    let hk = read_h_key();
                    self.cached_h = (hk[0] as u128)
                        | ((hk[1] as u128) << 32)
                        | ((hk[2] as u128) << 64)
                        | ((hk[3] as u128) << 96);
                    self.has_cached_h = true;
                    self.acc_y = 0;
                    write_tag_y([0; 4]);
                    write_volatile(core::ptr::addr_of_mut!((*p).precomp_cycles_x31), 19_910);
                    write_volatile(core::ptr::addr_of_mut!((*p).cycles_x31), 20_050);
                    bump_jobs();
                } else if op == MailboxOpcode::GhashUpdate as u32
                    || op == MailboxOpcode::GhashOneShot as u32
                {
                    let ptr = core::ptr::read_volatile(core::ptr::addr_of!((*p).data_ptr));
                    let n = core::ptr::read_volatile(core::ptr::addr_of!((*p).num_blocks));
                    let flags = core::ptr::read_volatile(core::ptr::addr_of!((*p).flags));
                    let buf_off = ptr.checked_sub(IFRAM0_GHASH_BUF_ADDR);
                    let start_blk = buf_off.map(|o| (o >> 4) as usize);
                    if (ptr & 3) != 0 || ptr < 0x5000_0080 || ptr >= 0x5001_F000 {
                        status = mailbox_status::INVALID_ADDR;
                    } else if n == 0
                        || n > MAX_BIO_CORE3_BLOCKS
                        || buf_off.is_none_or(|o| (o & 15) != 0)
                        || start_blk
                            .is_none_or(|sb| sb.saturating_add(n as usize) > MAX_BIO_CORE3_BLOCKS as usize)
                    {
                        status = mailbox_status::INVALID_LEN;
                    } else {
                        let sb = start_blk.unwrap();
                        self.stripe_kicks.push(n);
                        if op == MailboxOpcode::GhashOneShot as u32
                            && (flags & mailbox_flags::RELOAD_H_KEY) != 0
                        {
                            let hk = read_h_key();
                            self.cached_h = (hk[0] as u128)
                                | ((hk[1] as u128) << 32)
                                | ((hk[2] as u128) << 64)
                                | ((hk[3] as u128) << 96);
                            self.has_cached_h = true;
                            pre_cyc = 19_910;
                        }
                        assert!(self.has_cached_h, "GHASH invoked before key loaded");
                        let mut y = if (flags & mailbox_flags::RESET_ACC_Y) != 0 {
                            0u128
                        } else {
                            let ty = read_tag_y();
                            (ty[0] as u128)
                                | ((ty[1] as u128) << 32)
                                | ((ty[2] as u128) << 64)
                                | ((ty[3] as u128) << 96)
                        };
                        for b in 0..n as usize {
                            let w = self.dma_buf[sb + b];
                            let x = (w[0] as u128)
                                | ((w[1] as u128) << 32)
                                | ((w[2] as u128) << 64)
                                | ((w[3] as u128) << 96);
                            y = ghash_mul_ref(y ^ x, self.cached_h);
                        }
                        self.acc_y = y;
                        write_tag_y([
                            (y & 0xffff_ffff) as u32,
                            ((y >> 32) & 0xffff_ffff) as u32,
                            ((y >> 64) & 0xffff_ffff) as u32,
                            ((y >> 96) & 0xffff_ffff) as u32,
                        ]);
                        write_volatile(core::ptr::addr_of_mut!((*p).precomp_cycles_x31), pre_cyc);
                        write_volatile(
                            core::ptr::addr_of_mut!((*p).cycles_x31),
                            pre_cyc + n * 1_746,
                        );
                        bump_jobs();
                    }
                } else {
                    status = mailbox_status::INVALID_OPCODE;
                }

                write_volatile(core::ptr::addr_of_mut!((*p).status), status);
                write_volatile(core::ptr::addr_of_mut!((*p).ack_seq), cmd_seq);
            }
        }
    }

    // SAFETY: `self.dma_buf` is a uniquely owned heap-allocated `[[u32; 4]; MAX_BIO_CORE3_BLOCKS]`,
    // 4-byte aligned, valid for `MAX_BIO_CORE3_BLOCKS * 4` volatile `u32` writes, and disjoint
    // from all caller buffers, `Aes128Key`, and `nonce`.
    unsafe impl BioCore3Hal for MockBioCore3Hal {
        type Bus = MockBioBus;

        fn bus(&self) -> &Self::Bus {
            &self.bus
        }

        fn bus_mut(&mut self) -> &mut Self::Bus {
            &mut self.bus
        }

        fn mailbox(&self) -> &IframMailboxHandle {
            &self.mailbox
        }

        fn mailbox_mut(&mut self) -> &mut IframMailboxHandle {
            &mut self.mailbox
        }

        fn dma_buf_phys_addr(&self) -> u32 {
            IFRAM0_GHASH_BUF_ADDR
        }

        fn write_dma_block(&mut self, block_index: usize, words: [u32; 4]) {
            self.dma_buf[block_index] = words;
        }

        fn dma_buf_mut_ptr(&mut self) -> Option<*mut u32> {
            if self.expose_dma_ptr {
                Some(self.dma_buf.as_mut_ptr() as *mut u32)
            } else {
                None
            }
        }

        fn on_poll_tick(&mut self) {
            self.emulate_core3_step();
        }
    }

    #[test]
    fn embedded_core3_blob_matches_sha256_and_sram_budget() {
        assert_eq!(GHASH_SHOUP_DMA_C3_BIN.len(), 708);
        assert_eq!(GHASH_SHOUP_DMA_C3_BIN.len() % 4, 0);
        assert!(GHASH_SHOUP_DMA_C3_BIN.len() + 3_376 <= 4_096);
        assert_eq!(sha256(GHASH_SHOUP_DMA_C3_BIN), GHASH_SHOUP_DMA_C3_SHA256);
    }

    #[test]
    fn core3_init_preserves_cores012_runs_kats_and_caches_key_for_bulk_gcm() {
        // `XAUD-W4B-M02` / `HIGH-3`: verify init_core3 fails closed with Busy if Cores 0..2 are active,
        // without marking faulted!
        let mut busy_hal = MockBioCore3Hal::new();
        busy_hal.bus.ctrl_en = 0x07;
        let busy_transport = BioCore3GhashTransport::with_hal(busy_hal);
        assert_eq!(busy_transport.init_core3(), Err(BioCore3Error::Busy));
        assert!(!busy_transport.is_ready());
        assert!(!busy_transport.stats().faulted);

        let transport = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
        assert!(!transport.is_ready());

        let rep = transport.init_core3().expect("init_core3 KATs must pass");
        assert_eq!(rep.imem_words_verified, 708 / 4);
        assert_eq!(rep.kat_precomp_cycles_x31, 19_910);
        assert!(rep.kat_tc4_cached_cycles_x31 > 0);
        assert!(transport.is_ready());

        // Inspect hardware invariants: only Core 3 started, least-privilege Window 0, BLEP-002 enforced!
        {
            let st = unsafe { &*transport.state.get() };
            assert_eq!(st.hal.bus.ctrl_en, 0x08, "Core 3 started with Cores 0..2 idle");
            assert_eq!(st.hal.bus.config, SafeSfrConfig::ISOCHRONOUS_FILTERED.raw());
            assert_eq!(st.hal.bus.config & 0xC0, 0, "BLEP-002 violated");
            assert_eq!(st.hal.bus.extclock, 0x07, "xous-core#1039: only Core 3 extclock cleared");
            assert_eq!(st.hal.bus.qdiv[3], 0);
            assert_eq!(st.hal.bus.qdiv[0], 0x1234_0000, "Cores 0..2 QDIV untouched");
            assert_eq!(st.hal.bus.fifo_clr_writes, 0, "Core 3 init must never clear FIFOs");
            assert_eq!(st.hal.bus.event_clr_writes, 0, "Core 3 init must never clear events");
            assert_eq!(st.hal.bus.peri_gutter_wo, IFRAM0_PERI_GUTTER_ADDR);
            assert_eq!(st.hal.bus.mem_gutter_wo, DEFAULT_MEM_GUTTER_ADDR);
            let exp_win0 =
                DmaFilterWindow::new_ifram0_range(IFRAM0_MAILBOX_ADDR, IFRAM0_GHASH_REGION_LEN)
                    .unwrap();
            assert_eq!(st.hal.bus.filter_base_wo[0], exp_win0.base_page());
            assert_eq!(st.hal.bus.filter_bounds_wo[0], exp_win0.page_count());
            assert_eq!(st.hal.mb_h_key(), [0; 4], "h_key must be scrubbed after boot KATs");
            assert_eq!(st.hal.mb_tag_y(), [0; 4], "tag_y must be scrubbed after boot KATs");
            assert_eq!(st.hal.mb_peri_gutter_sink(), GUTTER_SENTINEL);
        }

        // End-to-end AES-128-GCM via BioGhashBackend (threshold = 16 blocks = 256 B)
        let backend = BioGhashBackend::with_threshold(transport, MIN_BIO_CORE3_BLOCKS);
        let key1 = [0x11u8; 16];
        let key2 = [0x22u8; 16];
        let nonce1 = [0xA1u8; 12];
        let nonce2 = [0xA2u8; 12];
        let aad = [0x17u8, 0x03, 0x03, 0x10, 0x11];

        let gcm_bio1 = Aes128GcmKey::with_ghash(&key1, &backend);
        let gcm_sw1 = Aes128GcmKey::with_ghash(&key1, CtBmulGhash);

        // 1. Small record (64 B = 4 CT + 1 AAD + 1 len = 6 blocks < 16): skips Core 3!
        let mut small_bio = [0x5Au8; 64];
        let mut small_sw = small_bio;
        let t_small_bio = gcm_bio1.encrypt_in_place(&nonce1, &aad, &mut small_bio).unwrap();
        let t_small_sw = gcm_sw1.encrypt_in_place(&nonce1, &aad, &mut small_sw).unwrap();
        assert_eq!(small_bio, small_sw);
        assert_eq!(t_small_bio, t_small_sw);
        assert_eq!(backend.transport().stats().jobs_offloaded, 0);

        // 2. First bulk record (4,096 B = 256 CT + 1 AAD + 1 len = 258 blocks): offloads + reloads key1
        let mut bulk1_bio = vec![0x3Cu8; 4096];
        let mut bulk1_sw = bulk1_bio.clone();
        let t1_bio = gcm_bio1.encrypt_in_place(&nonce1, &aad, &mut bulk1_bio).unwrap();
        let t1_sw = gcm_sw1.encrypt_in_place(&nonce1, &aad, &mut bulk1_sw).unwrap();
        assert_eq!(bulk1_bio, bulk1_sw);
        assert_eq!(t1_bio, t1_sw);
        let st1 = backend.transport().stats();
        assert_eq!(st1.jobs_offloaded, 1);
        assert_eq!(st1.key_reloads, 1);
        assert_eq!(st1.key_cache_hits, 0);
        assert_eq!(st1.last_precomp_cycles_x31, 19_910);

        // 3. Second bulk record with SAME key1 (decrypt + encrypt): 0 us precomp cache hits!
        gcm_bio1
            .decrypt_in_place(&nonce1, &aad, &mut bulk1_bio, &t1_bio)
            .unwrap();
        assert_eq!(bulk1_bio, vec![0x3Cu8; 4096]);
        let st2 = backend.transport().stats();
        assert_eq!(st2.jobs_offloaded, 2);
        assert_eq!(st2.key_reloads, 1);
        assert_eq!(st2.key_cache_hits, 1);
        assert_eq!(st2.last_precomp_cycles_x31, 0);

        // 4. Switch to key2: triggers reload + scrubs h_key from IFRAM0 mailbox!
        let gcm_bio2 = Aes128GcmKey::with_ghash(&key2, &backend);
        let gcm_sw2 = Aes128GcmKey::with_ghash(&key2, CtBmulGhash);
        let mut bulk2_bio = vec![0x7Eu8; 1024];
        let mut bulk2_sw = bulk2_bio.clone();
        let t2_bio = gcm_bio2.encrypt_in_place(&nonce2, &aad, &mut bulk2_bio).unwrap();
        let t2_sw = gcm_sw2.encrypt_in_place(&nonce2, &aad, &mut bulk2_sw).unwrap();
        assert_eq!(bulk2_bio, bulk2_sw);
        assert_eq!(t2_bio, t2_sw);
        let st3 = backend.transport().stats();
        assert_eq!(st3.jobs_offloaded, 3);
        assert_eq!(st3.key_reloads, 2);
        assert_eq!(st3.key_cache_hits, 1);
        unsafe {
            assert_eq!(
                (*backend.transport().state.get()).hal.mb_h_key(),
                [0; 4],
                "h_key must be scrubbed after reload"
            );
        }

        // 5. MED-5: Full 16 KiB pipelined encrypt (16,352 B = 1,024 blocks & 16,384 B = 1,026 blocks)
        //    offloads to Core 3 via ping-pong slots; single-shot decrypt (`execute_ghash`) offloads
        //    up to 1,024 blocks (16,352 B) and transparently falls back to CtBmulGhash above 1,024 (16,384 B)!
        for &big_len in &[16_352usize, 16_384] {
            let jobs_before = backend.transport().stats().jobs_offloaded;
            let mut huge_bio = vec![0x99u8; big_len];
            let mut huge_sw = huge_bio.clone();
            let th_bio = gcm_bio2.encrypt_in_place(&nonce1, &aad, &mut huge_bio).unwrap();
            let th_sw = gcm_sw2.encrypt_in_place(&nonce1, &aad, &mut huge_sw).unwrap();
            assert_eq!(huge_bio, huge_sw);
            assert_eq!(th_bio, th_sw);
            assert_eq!(
                backend.transport().stats().jobs_offloaded,
                jobs_before + 1,
                "MED-5: {big_len} B pipelined encrypt must offload via ping-pong"
            );

            // Decrypt uses single-shot `execute_ghash` (<= 1,024 blocks offloads; > 1,024 falls back)
            let jobs_before_dec = backend.transport().stats().jobs_offloaded;
            let dec_total_blks = aad.len().div_ceil(16) + big_len.div_ceil(16) + 1;
            gcm_bio2
                .decrypt_in_place(&nonce1, &aad, &mut huge_bio, &th_bio)
                .unwrap();
            assert_eq!(huge_bio, vec![0x99u8; big_len]);
            let exp_dec_jobs = if dec_total_blks <= MAX_BIO_CORE3_BLOCKS as usize {
                jobs_before_dec + 1
            } else {
                jobs_before_dec
            };
            assert_eq!(backend.transport().stats().jobs_offloaded, exp_dec_jobs);
        }
    }

    #[test]
    fn core3_fault_timeout_and_imem_mismatch_fail_safe_to_ctbmul() {
        // 1. IMEM verification mismatch fails closed during init_core3()
        let mut hal_bad_imem = MockBioCore3Hal::new();
        hal_bad_imem.bus.corrupt_imem_word = Some((5, 0xDEAD_BEEF));
        let t_bad = BioCore3GhashTransport::with_hal(hal_bad_imem);
        assert!(matches!(
            t_bad.init_core3(),
            Err(BioCore3Error::ImemVerifyMismatch { word_index: 5, .. })
        ));
        assert!(!t_bad.is_ready());
        assert!(t_bad.stats().faulted);

        // 2. Runtime timeout marks Core 3 faulted and falls back transparently to CtBmulGhash!
        let transport = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
        transport.set_max_polls(32);
        transport.init_core3().unwrap();
        unsafe {
            // Simulate Cores 0..2 actively running 3-core P-256 when Core 3 faults at runtime!
            (*transport.state.get()).hal.bus.ctrl_en |= 0x07;
            (*transport.state.get()).hal.inject_timeout = true;
        }
        let backend = BioGhashBackend::with_threshold(transport, MIN_BIO_CORE3_BLOCKS);
        let key = [0x44u8; 16];
        let nonce = [0x55u8; 12];
        let mut buf_bio = vec![0xABu8; 512];
        let mut buf_sw = buf_bio.clone();
        let tag_bio = Aes128GcmKey::with_ghash(&key, &backend)
            .encrypt_in_place(&nonce, b"aad", &mut buf_bio)
            .unwrap();
        let tag_sw = Aes128GcmKey::with_ghash(&key, CtBmulGhash)
            .encrypt_in_place(&nonce, b"aad", &mut buf_sw)
            .unwrap();
        assert_eq!(buf_bio, buf_sw);
        assert_eq!(tag_bio, tag_sw);
        assert!(!backend.transport().is_ready());
        assert!(backend.transport().stats().faulted);
        unsafe {
            let st = &*backend.transport().state.get();
            assert_eq!(st.hal.bus.ctrl_en, 0x07, "Timeout fault must halt ONLY Core 3, preserving Cores 0..2!");
        }

        // 3. Gutter tamper marks faulted and falls back cleanly
        let t_gut = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
        t_gut.init_core3().unwrap();
        unsafe {
            (*t_gut.state.get()).hal.inject_gutter_tamper = true;
        }
        let b_gut = BioGhashBackend::with_threshold(t_gut, MIN_BIO_CORE3_BLOCKS);
        let mut g_buf = vec![0xCDu8; 512];
        let g_tag = Aes128GcmKey::with_ghash(&key, &b_gut)
            .encrypt_in_place(&nonce, b"aad", &mut g_buf)
            .unwrap();
        let mut g_sw = vec![0xCDu8; 512];
        let g_sw_tag = Aes128GcmKey::with_ghash(&key, CtBmulGhash)
            .encrypt_in_place(&nonce, b"aad", &mut g_sw)
            .unwrap();
        assert_eq!(g_tag, g_sw_tag);
        assert!(!b_gut.transport().is_ready());
        assert!(b_gut.transport().stats().faulted);
    }

    #[test]
    fn fused_tls_record_encrypt_matches_ctbmul_across_all_lengths_and_fault_fallbacks() {
        use crate::{Aes128CtrDrbg, ZkneSymCrypto};
        use bao_traits::SymCrypto;

        const TEST_LENGTHS: &[usize] = &[
            0, 1, 15, 16, 17, 63, 64, 255, 256, 1022, 1023, 1024, 1025, 1039, 1040, 1364, 2047,
            2048, 2049, 2053, 4096, 8738, 16_336, 16_352, 16_384,
        ];

        let mut prng = 0x51A0_5101_2026_1226u64;
        let mut next_byte = || -> u8 {
            prng = prng
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (prng >> 33) as u8
        };

        let mut key = [0u8; 16];
        for b in key.iter_mut() {
            *b = next_byte();
        }
        let gcm_sw = Aes128GcmKey::with_ghash(&key, CtBmulGhash);

        // 1. Normal path via `&dyn SymCrypto` (verifies `&G` forwarding + BioCore3 fused 1-pass!)
        let transport = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
        transport.init_core3().expect("init_core3");
        let backend = BioGhashBackend::with_threshold(transport, MIN_BIO_CORE3_BLOCKS);
        let sym = ZkneSymCrypto::with_ghash(Aes128CtrDrbg::from_seed_512(&[0x42u8; 64]), backend);
        let sym_dyn: &dyn SymCrypto = &sym;

        // Invalid dst_ct length must fail with InvalidInput without panicking.
        let mut bad_dst = [0u8; 10];
        assert_eq!(
            sym_dyn.aes128_gcm_encrypt_tls_record(&key, &[0u8; 12], &[0u8; 5], &[1u8; 10], 23, &mut bad_dst),
            Err(bao_traits::CryptoError::InvalidInput)
        );

        let mut prev_jobs = 0u64;
        for (idx, &len) in TEST_LENGTHS.iter().enumerate() {
            let mut nonce = [0u8; 12];
            for b in nonce.iter_mut() {
                *b = next_byte();
            }
            let inner_type = if idx % 3 == 0 { 23 } else { 22 };
            let rec_len = (len + 1 + 16) as u16;
            let aad = [23u8, 0x03, 0x03, (rec_len >> 8) as u8, (rec_len & 0xff) as u8];
            let pt: std::vec::Vec<u8> = (0..len).map(|_| next_byte()).collect();

            // Reference: CtBmulGhash in-place over `pt || inner_type`
            let mut ref_buf = std::vec::Vec::with_capacity(len + 1);
            ref_buf.extend_from_slice(&pt);
            ref_buf.push(inner_type);
            let ref_tag = gcm_sw.encrypt_in_place(&nonce, &aad, &mut ref_buf).unwrap();

            // Target: unaligned `tx_out[5..5 + len + 1]` matching `tls-slim` `RecordScratch`!
            let mut tx_out = vec![0xA5u8; 5 + len + 1 + 16];
            let got_tag = sym_dyn
                .aes128_gcm_encrypt_tls_record(
                    &key,
                    &nonce,
                    &aad,
                    &pt,
                    inner_type,
                    &mut tx_out[5..5 + len + 1],
                )
                .unwrap();

            assert_eq!(
                &tx_out[5..5 + len + 1],
                &ref_buf[..],
                "fused TLS ciphertext mismatch at len={len}"
            );
            assert_eq!(got_tag, ref_tag, "fused TLS tag mismatch at len={len}");

            // Decrypt back with reference CtBmulGhash and verify exact plaintext + inner_type!
            let mut dec = tx_out[5..5 + len + 1].to_vec();
            gcm_sw.decrypt_in_place(&nonce, &aad, &mut dec, &got_tag).unwrap();
            assert_eq!(&dec[..len], &pt[..]);
            assert_eq!(dec[len], inner_type);

            // Verify Core 3 dispatch (including MED-5 16,352 B & 16,384 B full RFC 8446 TLS records!)
            // & XAUD-W4B mailbox scrubbing invariants.
            let total_blks = 1u32 + (len + 1).div_ceil(16) as u32 + 1u32;
            let cur_jobs = sym.ghash().transport().stats().jobs_offloaded;
            if total_blks >= MIN_BIO_CORE3_BLOCKS {
                assert_eq!(
                    cur_jobs,
                    prev_jobs + 1,
                    "len={len} (total_blks={total_blks}) must offload to Core 3"
                );
                prev_jobs = cur_jobs;
            } else {
                assert_eq!(
                    cur_jobs, prev_jobs,
                    "len={len} (total_blks={total_blks}) must fall back to CtBmulGhash"
                );
            }
            unsafe {
                let hal = &(*sym.ghash().transport().state.get()).hal;
                assert_eq!(hal.mb_h_key(), [0; 4], "h_key must be scrubbed after len={len}");
                assert_eq!(hal.mb_tag_y(), [0; 4], "tag_y must be scrubbed after len={len}");
            }
        }

        // 2. Respect custom `min_blocks_for_offload` (`XAUD-W4B`): threshold=200 blocks skips 1364 B & 2053 B!
        {
            let t_hi = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
            t_hi.init_core3().unwrap();
            let b_hi = BioGhashBackend::with_threshold(t_hi, 200);
            let sym_hi = ZkneSymCrypto::with_ghash(Aes128CtrDrbg::from_seed_512(&[0x11u8; 64]), b_hi);
            for &len in &[1364usize, 2053] {
                let pt = vec![0x33u8; len];
                let mut ct = vec![0u8; len + 1];
                let tag = sym_hi
                    .aes128_gcm_encrypt_tls_record(&key, &[0x77u8; 12], b"12345", &pt, 23, &mut ct)
                    .unwrap();
                let mut ref_ct = pt.clone();
                ref_ct.push(23);
                let ref_tag = gcm_sw.encrypt_in_place(&[0x77u8; 12], b"12345", &mut ref_ct).unwrap();
                assert_eq!(ct, ref_ct);
                assert_eq!(tag, ref_tag);
                assert_eq!(sym_hi.ghash().transport().stats().jobs_offloaded, 0);
            }
        }

        // 3. Core 3 fault-fallback across every required length (timeout + gutter tamper)!
        const FAULT_LENGTHS: &[usize] = &[
            0, 1, 15, 16, 17, 63, 64, 1023, 1024, 1025, 1364, 2053, 4096, 8738,
        ];
        for &inject_gutter in &[false, true] {
            for &len in FAULT_LENGTHS {
                let t_fault = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
                t_fault.set_max_polls(16);
                t_fault.init_core3().unwrap();
                unsafe {
                    // Simulate Cores 0..2 actively running 3-core P-256 during Core 3 fault!
                    (*t_fault.state.get()).hal.bus.ctrl_en |= 0x07;
                    if inject_gutter {
                        (*t_fault.state.get()).hal.inject_gutter_tamper = true;
                    } else {
                        (*t_fault.state.get()).hal.inject_timeout = true;
                    }
                }
                let b_fault = BioGhashBackend::with_threshold(t_fault, MIN_BIO_CORE3_BLOCKS);
                let sym_f =
                    ZkneSymCrypto::with_ghash(Aes128CtrDrbg::from_seed_512(&[0x55u8; 64]), b_fault);

                let mut nonce = [0u8; 12];
                for b in nonce.iter_mut() {
                    *b = next_byte();
                }
                let pt: std::vec::Vec<u8> = (0..len).map(|_| next_byte()).collect();
                let aad = [23u8, 0x03, 0x03, 0x01, 0x02];

                let mut ref_buf = pt.clone();
                ref_buf.push(23);
                let ref_tag = gcm_sw.encrypt_in_place(&nonce, &aad, &mut ref_buf).unwrap();

                let mut dst_ct = vec![0xEEu8; len + 1];
                let got_tag = sym_f
                    .aes128_gcm_encrypt_tls_record(&key, &nonce, &aad, &pt, 23, &mut dst_ct)
                    .unwrap();
                assert_eq!(dst_ct, ref_buf, "fault fallback CT mismatch len={len}, gutter={inject_gutter}");
                assert_eq!(got_tag, ref_tag, "fault fallback tag mismatch len={len}, gutter={inject_gutter}");

                let total_blks = 1u32 + (len + 1).div_ceil(16) as u32 + 1u32;
                if total_blks >= MIN_BIO_CORE3_BLOCKS {
                    assert!(!sym_f.ghash().transport().is_ready(), "faulted Core 3 must disable offload at len={len}");
                    assert!(sym_f.ghash().transport().stats().faulted);
                    unsafe {
                        let st = &*sym_f.ghash().transport().state.get();
                        assert_eq!(
                            st.hal.bus.ctrl_en, 0x07,
                            "Core 3 fault must halt ONLY Core 3, preserving Cores 0..2!"
                        );
                        assert_eq!(st.hal.mb_h_key(), [0; 4]);
                        assert_eq!(st.hal.mb_tag_y(), [0; 4]);
                    }
                }
            }
        }
    }

    #[test]
    fn high3_busy_reinit_preserves_ready_state_and_stuck_halt_skips_imem_writes() {
        // 1. Calling `init_core3()` while Cores 0..2 are active on an ALREADY-READY transport
        //    must return `Err(Busy)` WITHOUT clearing `is_ready()`, setting `faulted`, or wiping IMEM!
        let transport = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
        transport.init_core3().expect("initial init");
        assert!(transport.is_ready());
        let word0_before = unsafe { (*transport.state.get()).hal.bus.imem[3][0] };
        assert_ne!(word0_before, 0);

        unsafe {
            (*transport.state.get()).hal.bus.ctrl_en |= 0x07;
        }
        assert_eq!(transport.init_core3(), Err(BioCore3Error::Busy));
        assert!(transport.is_ready(), "HIGH-3: Busy must preserve ready=true");
        assert!(!transport.stats().faulted, "HIGH-3: Busy must NOT set faulted=true");
        unsafe {
            let st = &*transport.state.get();
            assert_eq!(st.hal.bus.ctrl_en, 0x0F, "HIGH-3: Core 3 must stay running");
            assert_eq!(st.hal.bus.imem[3][0], word0_before, "HIGH-3: IMEM must NOT be scrubbed");
        }

        // 2. If Core 3 refuses to halt (`SFR_CTRL[3]` stuck high), `halt_and_scrub_core3()`
        //    must NOT write Core 3 IMEM (which would panic MockBioBus!), while STILL scrubbing
        //    mailbox `h_key`, `tag_y`, `last_h_words`, and `has_cached_key`.
        unsafe {
            let st = &mut *transport.state.get();
            st.hal.bus.stuck_core3_halt = true;
            st.last_h_words = [0x1111, 0x2222, 0x3333, 0x4444];
            st.has_cached_key = true;
            st.hal.set_mb_h_key([0xAAAA; 4]);
            st.hal.set_mb_tag_y([0xBBBB; 4]);
            st.halt_and_scrub_core3();
            assert_eq!(st.hal.bus.imem[3][0], word0_before, "IMEM must be skipped when halt fails");
            assert_eq!(st.last_h_words, [0; 4]);
            assert!(!st.has_cached_key);
            assert_eq!(st.hal.mb_h_key(), [0; 4]);
            assert_eq!(st.hal.mb_tag_y(), [0; 4]);
            // Restore clean state so Drop doesn't leave stuck flag if checked.
            st.hal.bus.stuck_core3_halt = false;
        }
    }

    #[test]
    fn med4_stripe0_submit_failure_latches_fault_and_rolls_back_ctr() {
        use crate::{Aes128CtrDrbg, ZkneSymCrypto};
        use bao_traits::SymCrypto;

        let key = [0x33u8; 16];
        let nonce = [0x77u8; 12];
        let aad = [23u8, 0x03, 0x03, 0x04, 0x11];
        let gcm_sw = Aes128GcmKey::with_ghash(&key, CtBmulGhash);

        // 1. `execute_ghash` Stripe-0 `submit_oneshot` failure (bad mailbox magic) latches fault!
        {
            let t = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
            t.init_core3().unwrap();
            unsafe {
                (*t.state.get()).hal.bus.ctrl_en |= 0x07;
                (*t.state.get()).hal.set_mb_magic(0xBAD0_0000);
            }
            let backend = BioGhashBackend::with_threshold(t, MIN_BIO_CORE3_BLOCKS);
            let mut buf = vec![0x5Au8; 512]; // < 1024 B -> hits execute_ghash directly
            let mut ref_buf = buf.clone();
            let tag = Aes128GcmKey::with_ghash(&key, &backend)
                .encrypt_in_place(&nonce, &aad, &mut buf)
                .unwrap();
            let ref_tag = gcm_sw.encrypt_in_place(&nonce, &aad, &mut ref_buf).unwrap();
            assert_eq!(buf, ref_buf);
            assert_eq!(tag, ref_tag);
            assert!(!backend.transport().is_ready(), "MED-4: must latch ready=false");
            assert!(backend.transport().stats().faulted, "MED-4: must latch faulted=true");
            unsafe {
                assert_eq!((*backend.transport().state.get()).hal.bus.ctrl_en, 0x07);
            }
        }

        // 2. `execute_pipelined_encrypt` Stripe-0 `submit_oneshot` failure latches fault + rolls back CTR!
        {
            let t = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
            t.init_core3().unwrap();
            unsafe {
                (*t.state.get()).hal.bus.ctrl_en |= 0x07;
                (*t.state.get()).hal.set_mb_magic(0xBAD0_0000);
            }
            let backend = BioGhashBackend::with_threshold(t, MIN_BIO_CORE3_BLOCKS);
            let mut buf = vec![0x6Bu8; 2048]; // >= 1024 B -> hits execute_pipelined_encrypt
            let mut ref_buf = buf.clone();
            let tag = Aes128GcmKey::with_ghash(&key, &backend)
                .encrypt_in_place(&nonce, &aad, &mut buf)
                .unwrap();
            let ref_tag = gcm_sw.encrypt_in_place(&nonce, &aad, &mut ref_buf).unwrap();
            assert_eq!(buf, ref_buf, "MED-4: CTR rollback must leave exact ciphertext after fallback");
            assert_eq!(tag, ref_tag);
            assert!(!backend.transport().is_ready());
            assert!(backend.transport().stats().faulted);
        }

        // 3. `execute_pipelined_encrypt_tls_record` Stripe-0 `submit_oneshot` failure latches fault!
        {
            let t = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
            t.init_core3().unwrap();
            unsafe {
                (*t.state.get()).hal.bus.ctrl_en |= 0x07;
                (*t.state.get()).hal.set_mb_magic(0xBAD0_0000);
            }
            let backend = BioGhashBackend::with_threshold(t, MIN_BIO_CORE3_BLOCKS);
            let sym = ZkneSymCrypto::with_ghash(Aes128CtrDrbg::from_seed_512(&[0x99u8; 64]), backend);
            let pt = vec![0x7Cu8; 2048];
            let mut dst = vec![0u8; 2049];
            let tag = sym
                .aes128_gcm_encrypt_tls_record(&key, &nonce, &aad, &pt, 23, &mut dst)
                .unwrap();
            let mut ref_buf = pt.clone();
            ref_buf.push(23);
            let ref_tag = gcm_sw.encrypt_in_place(&nonce, &aad, &mut ref_buf).unwrap();
            assert_eq!(dst, ref_buf);
            assert_eq!(tag, ref_tag);
            assert!(!sym.ghash().transport().is_ready());
            assert!(sym.ghash().transport().stats().faulted);
        }
    }

    #[test]
    fn med03_and_low06_cdc_pacing_dbg3_stability_and_clear_cached_key() {
        // 1. MED-03: If Core 3 PC (`SFR_DBG3[11:0]`) keeps advancing, `halt_core3_only()`
        //    must fail closed and refuse IMEM3 writes!
        let mut hal_adv = MockBioCore3Hal::new();
        hal_adv.bus.dbg3_advancing = true;
        let t_adv = BioCore3GhashTransport::with_hal(hal_adv);
        assert_eq!(t_adv.init_core3(), Err(BioCore3Error::CtrlSettleTimeout));
        assert!(!t_adv.is_ready());
        assert!(t_adv.stats().faulted);
        unsafe {
            let st = &*t_adv.state.get();
            assert_eq!(st.hal.bus.imem[3][0], 0, "IMEM3 must not be written when DBG3 PC advances");
            assert!(st.hal.bus.cfginfo_reads.get() >= 12, "CDC pacing must read SFR_CFGINFO");
        }

        // 2. MED-03: `MockBioBus::read_sfr(SFR_CTRL)` masks to `& 0x0F` like real silicon.
        let mut bus = MockBioBus::new_with_cores012_running();
        bus.ctrl_en = 0x0FF8;
        assert_eq!(bus.read_sfr(offset::SFR_CTRL), 0x08);

        // 3. LOW-06 / ZKNE-44-L1: `clear_cached_key()` returns `true`, submits `GhashSetKey([0; 4])`
        //    to wipe Core 3's internal Shoup table, scrubs `h_key`/`tag_y`, and forces a fresh reload.
        let t = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
        t.init_core3().unwrap();
        let backend = BioGhashBackend::with_threshold(t, MIN_BIO_CORE3_BLOCKS);
        let key = [0x66u8; 16];
        let nonce = [0x88u8; 12];
        let aad = [0x17u8, 0x03, 0x03, 0x02, 0x11];
        let gcm = Aes128GcmKey::with_ghash(&key, &backend);
        let mut buf = vec![0x11u8; 512];
        let _ = gcm.encrypt_in_place(&nonce, &aad, &mut buf).unwrap();
        assert_eq!(backend.transport().stats().key_reloads, 1);
        assert_eq!(backend.transport().stats().key_cache_hits, 0);
        unsafe {
            assert_ne!((*backend.transport().state.get()).hal.cached_h, 0);
        }

        // Contended lock returns `false` without blocking.
        {
            let _held = backend.transport().try_lock().unwrap();
            assert!(!backend.transport().clear_cached_key());
        }

        assert!(backend.transport().clear_cached_key());
        unsafe {
            let st = &*backend.transport().state.get();
            assert!(!st.has_cached_key);
            assert_eq!(st.last_h_words, [0; 4]);
            assert_eq!(st.hal.cached_h, 0, "Core 3 cached H must be overwritten with zero");
            assert_eq!(st.hal.mb_h_key(), [0; 4]);
            assert_eq!(st.hal.mb_tag_y(), [0; 4]);
        }

        let _ = gcm.encrypt_in_place(&nonce, &aad, &mut buf).unwrap();
        assert_eq!(backend.transport().stats().key_reloads, 2);
        assert_eq!(backend.transport().stats().key_cache_hits, 0);
    }

    #[test]
    fn elegance11_direct_dma_ptr_and_adaptive_ramp_stripes_match_ctbmul() {
        use crate::{Aes128CtrDrbg, ZkneSymCrypto};
        use bao_traits::SymCrypto;

        // Exercise direct `dma_buf_mut_ptr() == Some(...)` (silicon zero-vtable-call path)
        // across every adaptive ramp boundary (512, 1024, 1536, 3584, 7680, 11776, 15872, 16384 B).
        let mut hal = MockBioCore3Hal::new();
        hal.expose_dma_ptr = true;
        let transport = BioCore3GhashTransport::with_hal(hal);
        transport.init_core3().expect("init_core3");
        let backend = BioGhashBackend::with_threshold(transport, MIN_BIO_CORE3_BLOCKS);
        let sym = ZkneSymCrypto::with_ghash(Aes128CtrDrbg::from_seed_512(&[0x5Au8; 64]), backend);

        let key = [0x9Au8; 16];
        let gcm_sw = Aes128GcmKey::with_ghash(&key, CtBmulGhash);
        let aad = [23u8, 0x03, 0x03, 0x40, 0x11];

        const RAMP_LENGTHS: &[usize] = &[
            255, 256, 257, 511, 512, 513, 767, 768, 769, 1023, 1024, 1025, 1535, 1536, 1537, 1791,
            1792, 1793, 3583, 3584, 3585, 3839, 3840, 3841, 7679, 7680, 7681, 15_871, 15_872,
            16_352, 16_384,
        ];
        for (idx, &len) in RAMP_LENGTHS.iter().enumerate() {
            let mut nonce = [0x31u8; 12];
            nonce[11] = idx as u8;
            let pt: std::vec::Vec<u8> = (0..len).map(|i| ((i * 29 + idx * 7) & 0xff) as u8).collect();

            // 1. In-place pipelined encrypt via `dma_buf_mut_ptr() == Some(...)`
            let mut buf_bio = pt.clone();
            let mut buf_sw = pt.clone();
            let tag_bio = sym
                .aes128_gcm_encrypt_in_place(&key, &nonce, &aad, &mut buf_bio)
                .unwrap();
            let tag_sw = gcm_sw
                .encrypt_in_place(&nonce, &aad, &mut buf_sw)
                .unwrap();
            assert_eq!(buf_bio, buf_sw, "direct DMA in-place CT mismatch at len={len}");
            assert_eq!(tag_bio, tag_sw, "direct DMA in-place tag mismatch at len={len}");

            // 2. Fused 1-pass TLS record encrypt via `dma_buf_mut_ptr() == Some(...)` (unaligned dst!)
            let mut tx_out = vec![0xEEu8; 5 + len + 1];
            let tls_tag = sym
                .aes128_gcm_encrypt_tls_record(&key, &nonce, &aad, &pt, 23, &mut tx_out[5..])
                .unwrap();
            let mut ref_tls = pt.clone();
            ref_tls.push(23);
            let ref_tls_tag = gcm_sw
                .encrypt_in_place(&nonce, &aad, &mut ref_tls)
                .unwrap();
            assert_eq!(&tx_out[5..], &ref_tls[..], "direct DMA TLS CT mismatch at len={len}");
            assert_eq!(tls_tag, ref_tls_tag, "direct DMA TLS tag mismatch at len={len}");
        }

        // Verify exact adaptive ramp kick schedule (`256 -> 512 -> 1024 -> 2048 -> 4096...`):
        // - 15,872 B in-place (`256+512+1024+2048+4096+4096+3840`) = 7 kicks!
        // - 16,384 B TLS record (`256+512+1024+2048+4096+4096+4096+256+tail+len`) = 8 kicks!
        unsafe {
            (*sym.ghash().transport().state.get())
                .hal
                .stripe_kicks
                .clear();
        }
        let mut buf_15872 = vec![0x42u8; 15_872];
        let _ = sym
            .aes128_gcm_encrypt_in_place(&key, &[0xBBu8; 12], &aad, &mut buf_15872)
            .unwrap();
        let kicks_15872 = unsafe {
            (*sym.ghash().transport().state.get())
                .hal
                .stripe_kicks
                .clone()
        };
        assert_eq!(
            kicks_15872,
            vec![17, 32, 64, 128, 256, 256, 241],
            "15,872 B adaptive ramp must use 7 kicks: [AAD+16, 32, 64, 128, 256, 256, 240+len]"
        );

        unsafe {
            (*sym.ghash().transport().state.get())
                .hal
                .stripe_kicks
                .clear();
        }
        let pt_16k = vec![0x77u8; 16_384];
        let mut dst_16k = vec![0u8; 16_385];
        let _ = sym
            .aes128_gcm_encrypt_tls_record(&key, &[0xCCu8; 12], &aad, &pt_16k, 23, &mut dst_16k)
            .unwrap();
        let kicks_16k = unsafe {
            (*sym.ghash().transport().state.get())
                .hal
                .stripe_kicks
                .clone()
        };
        assert_eq!(
            kicks_16k,
            vec![17, 32, 64, 128, 256, 256, 256, 18],
            "16,384 B TLS record adaptive ramp must use 8 kicks (256 B Stripe-0 ramp)"
        );
    }

    #[test]
    fn wave20b_idle_poll_callback_throttling_and_unwind_cleanup_plus_set_key_overlap() {
        use crate::{Aes128CtrDrbg, ZkneSymCrypto};
        use bao_traits::SymCrypto;

        let transport = BioCore3GhashTransport::with_hal(MockBioCore3Hal::new());
        transport.init_core3().expect("init_core3");
        let backend = BioGhashBackend::with_threshold(transport, MIN_BIO_CORE3_BLOCKS);
        let sym = ZkneSymCrypto::with_ghash(Aes128CtrDrbg::from_seed_512(&[0x33u8; 64]), backend);

        let key1 = [0xA1u8; 16];
        let key2 = [0xB2u8; 16];
        let nonce = [0x11u8; 12];
        let aad = [23u8, 0x03, 0x03, 0x08, 0x11];

        // 1. Multi-poll Core 3 wait (delay_polls = 70): `on_idle` MUST fire at iter 0, 32, 64
        //    (= 3 calls per mailbox wait), and Stripe-0 key miss MUST submit `GhashSetKey`!
        unsafe {
            let hal = &mut (*sym.ghash().transport().state.get()).hal;
            hal.delay_polls = 70;
            hal.set_key_kicks = 0;
        }
        let mut idle_calls = 0usize;
        let pt = vec![0x5Au8; 2_048];
        let mut dst = vec![0u8; 2_049];
        let tag = sym.with_idle_poll(
            &mut || {
                idle_calls += 1;
            },
            || {
                sym.aes128_gcm_encrypt_tls_record(&key1, &nonce, &aad, &pt, 23, &mut dst)
                    .unwrap()
            },
        );
        // Verify ciphertext & tag against software reference
        let mut ref_buf = pt.clone();
        ref_buf.push(23);
        let ref_tag = Aes128GcmKey::with_ghash(&key1, CtBmulGhash)
            .encrypt_in_place(&nonce, &aad, &mut ref_buf)
            .unwrap();
        assert_eq!(dst, ref_buf);
        assert_eq!(tag, ref_tag);

        // 2,048 B TLS record = GhashSetKey + 4 stripes (17, 32, 64, 18 blks).
        // `Neon #41 Q1 Rank 2`: short stripes (< 64 blks) and GhashSetKey skip `on_idle` so
        // Core 3 never starves; only Stripe 2 (64 blks) + Final Stripe (payload >= 1024 B) fire
        // `on_idle` at iter 0, 32, 64 = 2 * 3 = 6 calls (throttled, not 350!).
        assert_eq!(idle_calls, 6, "on_idle must fire only on large/final stripes (0, 32, 64)");
        unsafe {
            let st = &*sym.ghash().transport().state.get();
            assert!(st.idle_cb.is_none(), "idle_cb must be cleared on normal return");
            assert_eq!(st.hal.set_key_kicks, 1, "Core 3 key miss must overlap GhashSetKey before Stripe 0");
            assert_eq!(st.hal.mb_h_key(), [0; 4], "h_key must be scrubbed after GhashSetKey");
        }

        // 2. Second record with SAME key1 skips `GhashSetKey` (cached key hit -> same 6 calls).
        idle_calls = 0;
        let _ = sym.with_idle_poll(
            &mut || {
                idle_calls += 1;
            },
            || {
                sym.aes128_gcm_encrypt_tls_record(&key1, &[0x22u8; 12], &aad, &pt, 23, &mut dst)
                    .unwrap()
            },
        );
        assert_eq!(idle_calls, 6, "cached Core 3 key fires on_idle only on large/final stripes");
        unsafe {
            assert_eq!((*sym.ghash().transport().state.get()).hal.set_key_kicks, 1);
        }

        // 3. Panic/unwind inside `with_idle_poll` (both inside `f` and inside `on_idle`) MUST
        //    unconditionally clear `idle_cb` via `IdlePollGuard::drop`!
        let sym_ref = core::panic::AssertUnwindSafe(&sym);
        let res1 = std::panic::catch_unwind(|| {
            sym_ref.with_idle_poll(&mut || {}, || -> () {
                panic!("simulated closure panic");
            });
        });
        assert!(res1.is_err());
        unsafe {
            assert!(
                (*sym.ghash().transport().state.get()).idle_cb.is_none(),
                "idle_cb must be cleared on panic inside f()"
            );
        }

        let res2 = std::panic::catch_unwind(|| {
            let mut tmp = vec![0u8; 2_049];
            sym_ref.with_idle_poll(
                &mut || {
                    panic!("simulated on_idle panic");
                },
                || {
                    let _ = sym_ref.aes128_gcm_encrypt_tls_record(
                        &key2,
                        &nonce,
                        &aad,
                        &pt,
                        23,
                        &mut tmp,
                    );
                },
            );
        });
        assert!(res2.is_err());
        unsafe {
            let st = &*sym.ghash().transport().state.get();
            assert!(
                st.idle_cb.is_none(),
                "idle_cb must be cleared on panic inside on_idle()"
            );
            assert!(
                st.faulted,
                "Helium #119 LOW-1: ActiveJobGuard must latch Core 3 fault on mid-job unwind"
            );
            assert_eq!(
                st.hal.mb_h_key(),
                [0; 4],
                "Helium #119 LOW-1: ActiveJobGuard must scrub h_key on mid-job unwind"
            );
        }

        // 4. Subsequent normal encrypt after unwind works cleanly with zero stale callback!
        let mut post_dst = vec![0u8; 2_049];
        let post_tag = sym
            .aes128_gcm_encrypt_tls_record(&key1, &nonce, &aad, &pt, 23, &mut post_dst)
            .unwrap();
        assert_eq!(post_dst, ref_buf);
        assert_eq!(post_tag, ref_tag);
    }

    #[test]
    fn neon42_new_disabled_never_touches_hardware_and_runs_ctbmul() {
        use crate::{Aes128CtrDrbg, GhashBackend, ZkneSymCrypto};
        use bao_traits::SymCrypto;

        let transport = BioCore3GhashTransport::new_disabled();
        assert!(!transport.is_ready());
        assert_eq!(transport.init_core3(), Err(BioCore3Error::Disabled));
        assert!(!transport.is_ready());
        assert_eq!(
            transport.stats(),
            BioCore3Stats {
                initialized: false,
                faulted: false,
                jobs_offloaded: 0,
                key_cache_hits: 0,
                key_reloads: 0,
                last_cycles_x31: 0,
                last_precomp_cycles_x31: 0,
            }
        );
        assert!(transport.clear_cached_key());

        let backend = BioGhashBackend::with_threshold(transport, MIN_BIO_CORE3_BLOCKS);
        let sym = ZkneSymCrypto::with_ghash(Aes128CtrDrbg::from_seed_512(&[0x42u8; 64]), backend);
        let key = [0x5Au8; 16];
        let nonce = [0x19u8; 12];
        let aad = [23u8, 0x03, 0x03, 0x08, 0x11];
        let gcm_sw = Aes128GcmKey::with_ghash(&key, CtBmulGhash);

        // Exercise direct `ghash_aad_and_ct` above MIN_BIO_CORE3_BLOCKS (256 B),
        // `aes128_gcm_encrypt_in_place` / `decrypt_in_place` across <256 B, 512 B (`execute_ghash`),
        // and 2,048 B (`execute_pipelined_encrypt`), plus `aes128_gcm_encrypt_tls_record` (2,048 B).
        // On host Linux, ANY access to silicon MMIO (`0x5012_4000`) or `IFRAM0` (`0x5000_0000`)
        // would immediately SIGSEGV.
        let h_key = sym.ghash().init_key(&key);
        let sw_h_key = CtBmulGhash.init_key(&key);
        let big_ct = vec![0xA5u8; 1_024];
        assert_eq!(
            sym.ghash().ghash_aad_and_ct(&h_key, &aad, &big_ct),
            CtBmulGhash.ghash_aad_and_ct(&sw_h_key, &aad, &big_ct)
        );

        for len in [64usize, 512, 2_048] {
            let pt: std::vec::Vec<u8> = (0..len).map(|i| ((i * 13 + 7) & 0xFF) as u8).collect();
            let mut buf = pt.clone();
            let mut ref_buf = pt.clone();
            let tag = sym
                .aes128_gcm_encrypt_in_place(&key, &nonce, &aad, &mut buf)
                .unwrap();
            let ref_tag = gcm_sw.encrypt_in_place(&nonce, &aad, &mut ref_buf).unwrap();
            assert_eq!(buf, ref_buf);
            assert_eq!(tag, ref_tag);

            sym.aes128_gcm_decrypt_in_place(&key, &nonce, &aad, &mut buf, &tag)
                .unwrap();
            assert_eq!(buf, pt);

            let mut tls_dst = vec![0u8; len + 1];
            let tls_tag = sym
                .aes128_gcm_encrypt_tls_record(&key, &nonce, &aad, &pt, 23, &mut tls_dst)
                .unwrap();
            let mut tls_ref = pt.clone();
            tls_ref.push(23);
            let tls_ref_tag = gcm_sw.encrypt_in_place(&nonce, &aad, &mut tls_ref).unwrap();
            assert_eq!(tls_dst, tls_ref);
            assert_eq!(tls_tag, tls_ref_tag);
        }

        sym.clear_cached_keys();
        assert_eq!(sym.ghash().transport().stats().jobs_offloaded, 0);
        assert!(!sym.ghash().transport().is_ready());
        // Dropping `sym` (and inner `BioCore3GhashTransport`) must also never touch hardware.
        drop(sym);
    }
}
