//! Baochip-1x Hardware SCE SHA-256 (`0x4002_B000`, `combohash`) Driver.
//!
//! All register offsets, bitmasks, `SCERAM` segment layouts, `HF_INIT` constant table
//! ordering, `OPT3` DMA byte-swap bits, and `SUBCLKEN` clock-gate bits are verified
//! directly against Baochip-1x RTL (`baochip-1x/rtl/modules/crypto_top/rtl/{combohasha,
//! sce,sce_glbsfra,scedma_pkg,hash_pkg,sce_dmachnl}.sv`) and reference silicon drivers
//! (`dabao-sdk/src/bao1x/hardware_sha/sha_stream.c`, `xous-core/bao1x-boot/sha2-bao1x`).
//!
//! ## Concurrency & Safety Invariants
//! - **NEVER writes `SCE_SCEMODE` (`0x4002_8000`) or `SCE_RESETRAM` (`0x4002_801C`)** —
//!   writing `SCE_SCEMODE = 0` triggers `modequit` full-SCE reset and wipes concurrent SCE PKE,
//!   TRNG, and AES state in other SCERAM segments (`SEG_PCON` starts at `+0x0800`;
//!   `HF_INIT` reads `INITSIZE = 428` words = `0x0000..0x06B0`, strictly below `+0x0800`).
//! - **Fail-closed global/FSM hygiene (`HIGH-1`, `MED-1`, `MED-2`)**: fails closed if
//!   `SCE_SCEMODE != 0`, `SCE_AHBSOPT != 0`, `HASH_SRMFSM != 0`, or `SCE_ERRFR != 0`.
//! - **Preserves TRNG `FIFO5`**: only clears `SCE_FIFOEN` bits `[1:0]` (`LKEY`/`MSG`),
//!   never disturbing `FIFO5` (`bit 5`, `RNGB`).
//! - **Non-blocking reentrancy safety**: guarded by [`SCE_SHA256_LOCK`]; concurrent or
//!   reentrant callers immediately receive `false`/`None` and transparently fall back
//!   to software SHA-256.
//! - **Fail-closed boot KATs**: [`init_sce_sha256`] verifies FIPS 180-4 SHA-256 KATs
//!   (`""`, `"abc"`, 2-block `"abcdbcdecdef..."`, 9-block multi-kick `> 512 B`,
//!   `IFSTART = 0` mid-state resume) plus RFC 4231 HMAC-SHA256 TC2 before marking
//!   [`SCE_SHA256_READY`] `true`.
//! - **Fail-safe bounded polling**: any poll timeout on `HASH_FR[0]` immediately clears
//!   [`SCE_SHA256_READY`] to `false`, scrubs SCERAM, preserves caller `state` unmodified,
//!   and returns `false`/`None` for transparent software fallback.
//! - **Secret hygiene (`PRO-04-06`)**: volatile-scrubs all written `SEG_MSG` words,
//!   `SEG_HOUT` (8 words), and `SEG_KEY` (16 words, HMAC) before releasing the lock on
//!   every exit path (success or fault), and zeroizes all stack staging buffers.

use core::sync::atomic::{AtomicBool, Ordering};
#[cfg(target_arch = "riscv32")]
use core::sync::atomic::compiler_fence;

use bao_traits::CryptoError;
#[cfg(any(target_arch = "riscv32", test))]
use zeroize::Zeroize;

// ============================================================================
// RTL-Verified Baochip-1x SCE / COMBOHASH MMIO Map & Constants
// ============================================================================

/// Shared SCE RAM base (`scedma_pkg.sv`, 10 KiB total: `0x4002_0000..0x4002_2800`).
pub const SCERAM_BASE: usize = 0x4002_0000;

/// SCE global control register block base (`sce_glbsfra.sv`).
pub const SCE_CTRL_BASE: usize = 0x4002_8000;

/// SCE `combohash` APB register block base (`combohasha.sv`, `apbs[3]`).
pub const SCE_HASH_BASE: usize = 0x4002_B000;

/// `SCE_CTRL` register offsets (`sce_glbsfra.sv:78-94`).
#[cfg(any(target_arch = "riscv32", test))]
const SCE_SCEMODE_OFF: usize = 0x00;
#[cfg(any(target_arch = "riscv32", test))]
const SCE_SUBCLKEN_OFF: usize = 0x04;
#[cfg(any(target_arch = "riscv32", test))]
const SCE_AHBSOPT_OFF: usize = 0x08;
#[cfg(any(target_arch = "riscv32", test))]
const SCE_BUSYSR_OFF: usize = 0x10;
#[cfg(any(target_arch = "riscv32", test))]
const SCE_ERRFR_OFF: usize = 0x18;
#[cfg(any(target_arch = "riscv32", test))]
const SCE_FIFOEN_OFF: usize = 0x30;
// NOTE: `SCE_SCEMODE_OFF = 0x00` is read-only here (never written — `modequit` wipes PKE SCERAM)
// and `SCE_RESETRAM_OFF = 0x1C` is intentionally NEVER accessed by this driver so concurrent
// SCE PKE / TRNG / AES SCERAM segments are never wiped.

/// `SCE_BUSYSR` (`0x4002_8010`) bit 8: hardware RAM-clear (`ramclr`) in progress (`MED-02`).
#[cfg(any(target_arch = "riscv32", test))]
const SCE_BUSY_RAMCLR: u32 = 1 << 8;

/// `SCE_ERRFR` (`0x4002_8018`) SCERAM error bits `[7:6]` (`MED-02`).
#[cfg(any(target_arch = "riscv32", test))]
const SCE_ERR_SCERAM_MASK: u32 = 0xC0;

/// `SCE_ERRFR` (`0x4002_8018`) hash-only error bits `[5:4]` (`MED-02`).
#[cfg(any(target_arch = "riscv32", test))]
const SCE_ERR_HASH_ONLY_MASK: u32 = 0x30;

/// `SCE_ERRFR` (`0x4002_8018`) combined hash + SCERAM error mask `[7:4]` (`0xF0`), excluding
/// concurrent PKE `PRAM` error bits `[3:2]` (`0x0C`) so PKE faults cannot falsely disable
/// `combohash` (`MED-02`).
#[cfg(any(target_arch = "riscv32", test))]
const SCE_ERR_HASH_MASK: u32 = SCE_ERR_SCERAM_MASK | SCE_ERR_HASH_ONLY_MASK;

/// `SCE_SUBCLKEN` (`0x4002_8004`) bit masks.
///
/// RTL proof (`sce_glbsfra.sv:79`, `sce.sv:252-259,333,446,479,511,553`):
/// `cr_suben` is declared ascending `logic [0:SUBCNT-1]` (`SUBCNT = 5`, reset `0x1F`),
/// so APB bit `k` drives `cr_suben[4 - k] = clksub[4 - k]`:
/// - bit 0 (`0x01`) -> `clksub[4]` = `SDMA`
/// - bit 1 (`0x02`) -> `clksub[3]` = `AES`
/// - bit 2 (`0x04`) -> `clksub[2]` = `PKE`
/// - bit 3 (`0x08`) -> `clksub[1]` = `COMBOHASH` (`SCE_CLK_HASH`)
/// - bit 4 (`0x10`) -> `clksub[0]` = `ALU`
pub const SCE_CLK_HASH: u32 = 1 << 3;

/// `SCE_FIFOEN` (`0x4002_8030`) bits for hash input segments (`LKEY` = bit 0, `MSG` = bit 1).
/// Cleared on init to guarantee random-access RAM mode while preserving `FIFO5` (`bit 5`, TRNG).
#[cfg(any(target_arch = "riscv32", test))]
const SCE_FIFO_HASH_MASK: u32 = (1 << 0) | (1 << 1);

/// `COMBOHASH` register offsets from [`SCE_HASH_BASE`] (`combohasha.sv:212-223`).
#[cfg(any(target_arch = "riscv32", test))]
mod regs {
    pub const HASH_CRFUNC_OFF: usize = 0x00;
    pub const HASH_AR_OFF: usize = 0x04;
    pub const HASH_SRMFSM_OFF: usize = 0x08;
    pub const HASH_FR_OFF: usize = 0x0C;
    pub const HASH_OPT1_OFF: usize = 0x10;
    pub const HASH_OPT2_OFF: usize = 0x14;
    pub const HASH_OPT3_OFF: usize = 0x18;
    pub const HASH_SEGPTR_BASE_OFF: usize = 0x20;
    pub const HASH_SEGPTR_KEY_OFF: usize = 0x24;
    pub const HASH_SEGPTR_MSG_OFF: usize = 0x30;
    pub const HASH_SEGPTR_HOUT_OFF: usize = 0x34;
    pub const HASH_SEGPTR_HOUT2_OFF: usize = 0x3C;

    /// `COMBOHASH` function codes (`hash_pkg.sv:112-127`).
    pub const HF_SHA256: u32 = 0x00;
    pub const HF_HMAC256_PASS1: u32 = 0x50;
    pub const HF_HMAC256_PASS2: u32 = 0x60;
    pub const HF_INIT: u32 = 0xFF;

    /// Action register magic kick value (`combohasha.sv:213`).
    pub const HASH_AR_START: u32 = 0x5A;

    /// `HASH_FR` (`+0x0C`) W1C flag bits (`combohasha.sv:215`).
    pub const FR_MFSM_DONE: u32 = 1 << 0;
    pub const FR_CLEAR_ALL: u32 = 0x7F;

    /// `HASH_OPT2` (`+0x14`) bit 2 (`cr_opt.ifstart`): first block initializes state from
    /// private `HASHRAM` `H_INIT` instead of loading prior chaining state from `SEG_HOUT`.
    pub const OPT2_IFSTART: u32 = 1 << 2;

    /// `HASH_OPT3` (`+0x18`) DMA per-segment 32-bit byte-swap (`opt_ltx`) bits
    /// (`combohasha.sv:61-68,219,576-666,741`, `sce_dmachnl.sv:198`).
    pub const OPT3_SWAP_KEY: u32 = 1 << 1;
    pub const OPT3_SWAP_MSG: u32 = 1 << 4;
    pub const OPT3_SWAP_HOUT: u32 = 1 << 5;
    pub const OPT3_SWAP_RESULT: u32 = 1 << 7;

    /// Swap `SEG_MSG` bytes on load, `SEG_HOUT` on resume, and `SEG_HOUT2` on writeback:
    /// allows zero-byte-swap LE `u32` streaming of raw message bytes and digest bytes.
    pub const OPT3_ONESHOT_SHA256: u32 = OPT3_SWAP_MSG | OPT3_SWAP_HOUT | OPT3_SWAP_RESULT; // 0xB0

    /// Swap `SEG_KEY`, `SEG_MSG`, `SEG_HOUT`, and `SEG_HOUT2` for native hardware HMAC-SHA256.
    pub const OPT3_HMAC_SHA256: u32 =
        OPT3_SWAP_KEY | OPT3_SWAP_MSG | OPT3_SWAP_HOUT | OPT3_SWAP_RESULT; // 0xB2

    /// `SCERAM` segment word offsets from `SCERAM_BASE` (`scedma_pkg.sv:211-217`).
    pub const SEG_LKEY_WORD_OFF: usize = 0x000; // +0x0000, 64 words (256 B)
    pub const SEG_KEY_WORD_OFF: usize = 0x040; // +0x0100, 64 words (256 B)
    pub const SEG_MSG_WORD_OFF: usize = 0x100; // +0x0400, 128 words (512 B = 8 blocks)
    pub const SEG_HOUT_WORD_OFF: usize = 0x180; // +0x0600, 64 words (256 B)

    pub const SHA256_BLOCK_WORDS: usize = 16;
    pub const SHA256_STATE_WORDS: usize = 8;
}

#[cfg(any(target_arch = "riscv32", test))]
use regs::*;

/// SHA-256 block size in bytes (16 `u32` words).
pub const SHA256_BLOCK_LEN: usize = 64;

/// Maximum SHA-256 blocks per single hardware kick (`SEG_MSG` = 512 B = 8 × 64 B).
pub const MAX_BLOCKS_PER_KICK: usize = 8;

/// Bounded MMIO poll iterations waiting for `HASH_FR[0]` (`MFSM_DONE`).
/// At 350 MHz VexRiscv, 8 blocks complete in ~5–30 us while `200_000` volatile MMIO polls
/// span >10 ms (>300x headroom) yet guarantee bounded fail-safe recovery on hardware hang.
pub const DEFAULT_POLL_TIMEOUT: u32 = 200_000;

/// FIPS 180-4 SHA-256 `H_INIT[8] || K[64]` table loaded into private `HASHRAM[0..72]` via `HF_INIT`
/// (`hash_pkg.sv:90-91`, `combohasha.sv:580-588`).
#[rustfmt::skip]
pub const SHA256_INIT_TABLE: [u32; 72] = [
    // RAMSEG_SHA256_H (words 0..8)
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
    // RAMSEG_SHA256_K (words 8..72)
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7, 0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

// ============================================================================
// Global State & Reentrancy Guard
// ============================================================================

/// Set `true` only after [`init_sce_sha256`] loads `HASHRAM` and passes all fail-closed KATs.
/// Automatically cleared to `false` on any hardware poll timeout.
static SCE_SHA256_READY: AtomicBool = AtomicBool::new(false);

/// Non-blocking exclusion lock serializing access to `combohash` MMIO & SCERAM segments.
#[cfg(any(target_arch = "riscv32", test))]
static SCE_SHA256_LOCK: AtomicBool = AtomicBool::new(false);

#[cfg(any(target_arch = "riscv32", test))]
struct SceLockGuard;

#[cfg(any(target_arch = "riscv32", test))]
impl SceLockGuard {
    #[inline]
    fn try_acquire() -> Option<Self> {
        if SCE_SHA256_LOCK
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
        {
            Some(Self)
        } else {
            None
        }
    }
}

#[cfg(any(target_arch = "riscv32", test))]
impl Drop for SceLockGuard {
    #[inline]
    fn drop(&mut self) {
        SCE_SHA256_LOCK.store(false, Ordering::Release);
    }
}

// ============================================================================
// Internal MMIO Abstraction (`MmioSceHashHw` on `riscv32`, `MockSceHashHw` in tests)
// ============================================================================

#[cfg(any(target_arch = "riscv32", test))]
trait SceHashHw {
    fn read_ctrl(&self, offset: usize) -> u32;
    fn write_ctrl(&mut self, offset: usize, val: u32);
    fn read_hash(&self, offset: usize) -> u32;
    fn write_hash(&mut self, offset: usize, val: u32);
    fn read_sceram(&self, word_offset: usize) -> u32;
    fn write_sceram(&mut self, word_offset: usize, val: u32);
    fn fence(&self);
    #[inline]
    fn poll_timeout(&self) -> u32 {
        DEFAULT_POLL_TIMEOUT
    }
}

#[cfg(target_arch = "riscv32")]
struct MmioSceHashHw;

#[cfg(target_arch = "riscv32")]
impl SceHashHw for MmioSceHashHw {
    #[inline(always)]
    fn read_ctrl(&self, offset: usize) -> u32 {
        // SAFETY: `SCE_CTRL_BASE + offset` is a valid 32-bit aligned Baochip-1x SCE MMIO register.
        unsafe { core::ptr::read_volatile((SCE_CTRL_BASE + offset) as *const u32) }
    }

    #[inline(always)]
    fn write_ctrl(&mut self, offset: usize, val: u32) {
        // SAFETY: `SCE_CTRL_BASE + offset` is a valid 32-bit aligned Baochip-1x SCE MMIO register.
        unsafe { core::ptr::write_volatile((SCE_CTRL_BASE + offset) as *mut u32, val) }
    }

    #[inline(always)]
    fn read_hash(&self, offset: usize) -> u32 {
        // SAFETY: `SCE_HASH_BASE + offset` is a valid 32-bit aligned `combohash` MMIO register.
        unsafe { core::ptr::read_volatile((SCE_HASH_BASE + offset) as *const u32) }
    }

    #[inline(always)]
    fn write_hash(&mut self, offset: usize, val: u32) {
        // SAFETY: `SCE_HASH_BASE + offset` is a valid 32-bit aligned `combohash` MMIO register.
        unsafe { core::ptr::write_volatile((SCE_HASH_BASE + offset) as *mut u32, val) }
    }

    #[inline(always)]
    fn read_sceram(&self, word_offset: usize) -> u32 {
        // SAFETY: `SCERAM_BASE + word_offset * 4` is within the 10 KiB SCE SRAM window.
        unsafe { core::ptr::read_volatile((SCERAM_BASE as *const u32).add(word_offset)) }
    }

    #[inline(always)]
    fn write_sceram(&mut self, word_offset: usize, val: u32) {
        // SAFETY: `SCERAM_BASE + word_offset * 4` is within the 10 KiB SCE SRAM window.
        unsafe { core::ptr::write_volatile((SCERAM_BASE as *mut u32).add(word_offset), val) }
    }

    #[inline(always)]
    fn fence(&self) {
        // SAFETY: Hardware memory/IO ordering fence for SCE MMIO & SCERAM commits.
        unsafe {
            core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
        }
        compiler_fence(Ordering::SeqCst);
    }
}

// ============================================================================
// Low-Level Engine Helpers
// ============================================================================

#[cfg(any(target_arch = "riscv32", test))]
mod engine {
    use super::*;

    /// Write 16 LE `u32` words from a 64-byte block into `SCERAM` starting at `word_base`.
    /// Combined with `OPT3_SWAP_MSG` / `OPT3_SWAP_KEY`, hardware swaps each word to big-endian
    /// on DMA load at zero CPU cost.
    #[inline(never)]
    pub(super) fn write_block_le_words<H: SceHashHw>(
        hw: &mut H,
        word_base: usize,
        block: &[u8; SHA256_BLOCK_LEN],
    ) {
        #[cfg(target_endian = "little")]
        if (block.as_ptr() as usize & 3) == 0 {
            let ptr = block.as_ptr() as *const u32;
            for i in 0..SHA256_BLOCK_WORDS {
                // SAFETY: `block` is `[u8; 64]` (`16` `u32` words) and 4-byte aligned.
                let w = unsafe { *ptr.add(i) };
                hw.write_sceram(word_base + i, w);
            }
            return;
        }

        for i in 0..SHA256_BLOCK_WORDS {
            let o = i * 4;
            let w = u32::from_le_bytes([block[o], block[o + 1], block[o + 2], block[o + 3]]);
            hw.write_sceram(word_base + i, w);
        }
    }

    #[inline(never)]
    pub(super) fn scrub_sceram_range<H: SceHashHw>(hw: &mut H, word_base: usize, words: usize) {
        for i in 0..words {
            hw.write_sceram(word_base + i, 0);
        }
    }

    #[inline]
    pub(super) fn scrub_hout<H: SceHashHw>(hw: &mut H) {
        scrub_sceram_range(hw, SEG_HOUT_WORD_OFF, SHA256_STATE_WORDS);
    }

    /// `MED-3`: Scrub `SEG_HOUT`, then overwrite private `HASHRAM[RAMSEG_MSG]` and
    /// `HASHRAM[RAMSEG_ST]` by executing 1 dummy 1-block `HF_SHA256` kick over the
    /// caller-zeroed `SEG_MSG[0..16]` (without touching `SCE_RESETRAM` or `HASHRAM[0..72]`),
    /// and re-scrub `SEG_HOUT` (`Elegance #11 #4`).
    #[inline(never)]
    pub(super) fn scrub_hashram_and_hout<H: SceHashHw>(hw: &mut H) {
        scrub_hout(hw);
        hw.fence();
        if hw.read_hash(HASH_SRMFSM_OFF) == 0 {
            let _ = kick_and_wait(hw, HF_SHA256, 0, OPT2_IFSTART, 0);
            scrub_hout(hw);
            hw.fence();
        }
    }

    #[inline]
    pub(super) fn read_digest_le_words_into<H: SceHashHw>(hw: &H, out: &mut [u8; 32]) {
        for i in 0..SHA256_STATE_WORDS {
            let bytes = hw.read_sceram(SEG_HOUT_WORD_OFF + i).to_le_bytes();
            out[i * 4..i * 4 + 4].copy_from_slice(&bytes);
        }
    }

    /// Kick one `combohash` operation and bounded-poll `HASH_FR[0]` (`MFSM_DONE`, W1C).
    /// Fails closed (latching `SCE_SHA256_READY = false`) on non-zero `SCE_AHBSOPT`,
    /// busy `HASH_SRMFSM`, poll timeout (draining `HASH_SRMFSM` before returning so a late
    /// `MFSM_WB_HOUT` cannot race past `scrub_hout`), or non-zero `SCE_ERRFR`.
    #[inline(never)]
    pub(super) fn kick_and_wait<H: SceHashHw>(
        hw: &mut H,
        func: u32,
        opt1: u32,
        opt2: u32,
        opt3: u32,
    ) -> bool {
        // MED-1: Verify AHB slave option register is 0 (no active byte/word-swap override).
        if hw.read_ctrl(SCE_AHBSOPT_OFF) != 0 {
            SCE_SHA256_READY.store(false, Ordering::Release);
            return false;
        }
        // MED-2: Verify `combohash` MFSM is idle before writing any control/SEGPTR registers.
        if hw.read_hash(HASH_SRMFSM_OFF) != 0 {
            SCE_SHA256_READY.store(false, Ordering::Release);
            return false;
        }

        hw.write_hash(HASH_SEGPTR_KEY_OFF, 0);
        hw.write_hash(HASH_SEGPTR_MSG_OFF, 0);
        hw.write_hash(HASH_SEGPTR_HOUT_OFF, 0);
        hw.write_hash(HASH_SEGPTR_HOUT2_OFF, 0);
        hw.write_hash(HASH_OPT1_OFF, opt1);
        hw.write_hash(HASH_OPT2_OFF, opt2);
        hw.write_hash(HASH_OPT3_OFF, opt3);
        hw.write_hash(HASH_CRFUNC_OFF, func);
        hw.write_hash(HASH_FR_OFF, FR_CLEAR_ALL);
        hw.fence();
        hw.write_hash(HASH_AR_OFF, HASH_AR_START);
        hw.fence();

        let limit = hw.poll_timeout();
        let mut done = false;
        for _ in 0..limit {
            if (hw.read_hash(HASH_FR_OFF) & FR_MFSM_DONE) != 0 {
                done = true;
                break;
            }
        }
        if !done {
            SCE_SHA256_READY.store(false, Ordering::Release);
            // MED-2: Wait briefly for `HASH_SRMFSM == 0` before returning to caller's
            // `scrub_hout` so a late `MFSM_WB_HOUT` writeback cannot race past the scrub.
            let drain_limit = limit.min(1024);
            for _ in 0..drain_limit {
                if hw.read_hash(HASH_SRMFSM_OFF) == 0 {
                    break;
                }
            }
            hw.fence();
            return false;
        }

        hw.write_hash(HASH_FR_OFF, FR_CLEAR_ALL);
        hw.fence();

        // MED-02: Check `SCE_ERRFR` hash/SCERAM error mask (`0xF0`) after `MFSM_DONE`,
        // ignoring concurrent PKE `PRAM` bits (`0x0C`).
        if (hw.read_ctrl(SCE_ERRFR_OFF) & SCE_ERR_HASH_MASK) != 0 {
            SCE_SHA256_READY.store(false, Ordering::Release);
            return false;
        }

        true
    }

    /// Batches up to `MAX_BLOCKS_PER_KICK` (8 × 64 B = 512 B) blocks into `SEG_MSG` per kick.
    pub(super) struct MsgBatcher<'a, H: SceHashHw> {
        pub(super) hw: &'a mut H,
        func: u32,
        opt3: u32,
        first_kick: bool,
        queued_blocks: usize,
        max_written_blocks: usize,
    }

    impl<'a, H: SceHashHw> MsgBatcher<'a, H> {
        #[inline]
        pub(super) fn new(hw: &'a mut H, func: u32, opt3: u32) -> Self {
            Self {
                hw,
                func,
                opt3,
                first_kick: true,
                queued_blocks: 0,
                max_written_blocks: 0,
            }
        }

        #[inline(never)]
        pub(super) fn push_block(&mut self, block: &[u8; SHA256_BLOCK_LEN]) -> bool {
            let word_off = SEG_MSG_WORD_OFF + self.queued_blocks * SHA256_BLOCK_WORDS;
            write_block_le_words(self.hw, word_off, block);
            self.queued_blocks += 1;
            if self.queued_blocks > self.max_written_blocks {
                self.max_written_blocks = self.queued_blocks;
            }
            if self.queued_blocks == MAX_BLOCKS_PER_KICK {
                return self.flush();
            }
            true
        }

        #[inline]
        pub(super) fn flush(&mut self) -> bool {
            if self.queued_blocks == 0 {
                return true;
            }
            let opt1 = (self.queued_blocks - 1) as u32;
            let opt2 = if self.first_kick { OPT2_IFSTART } else { 0 };
            self.first_kick = false;
            self.queued_blocks = 0;
            kick_and_wait(self.hw, self.func, opt1, opt2, self.opt3)
        }

        #[inline]
        pub(super) fn max_written_blocks(&self) -> usize {
            self.max_written_blocks
        }

        #[inline]
        pub(super) fn scrub_msg(&mut self) {
            if self.max_written_blocks > 0 {
                scrub_sceram_range(
                    self.hw,
                    SEG_MSG_WORD_OFF,
                    self.max_written_blocks * SHA256_BLOCK_WORDS,
                );
                self.max_written_blocks = 0;
            }
        }
    }

    /// Stream arbitrary slices + FIPS 180-4 SHA-256 padding through `batcher`.
    /// `extra_prefix_bytes` is `0` for plain SHA-256 and `64` for `HF_HMAC256_PASS1`
    /// (where hardware hashes `K ^ 0x36` as block 0 before the first `SEG_MSG` block).
    #[inline(never)]
    pub(super) fn stream_padded_slices<H: SceHashHw>(
        batcher: &mut MsgBatcher<'_, H>,
        parts: &[&[u8]],
        extra_prefix_bytes: u64,
    ) -> bool {
        let mut tail = [0u8; SHA256_BLOCK_LEN];
        let mut tail_len = 0usize;
        let mut total_bytes = 0u64;

        for &part in parts {
            let Some(next_total) = total_bytes.checked_add(part.len() as u64) else {
                tail.zeroize();
                return false;
            };
            total_bytes = next_total;

            let mut rem = part;
            if tail_len > 0 {
                let take = rem.len().min(SHA256_BLOCK_LEN - tail_len);
                tail[tail_len..tail_len + take].copy_from_slice(&rem[..take]);
                tail_len += take;
                rem = &rem[take..];
                if tail_len == SHA256_BLOCK_LEN {
                    if !batcher.push_block(&tail) {
                        tail.zeroize();
                        return false;
                    }
                    tail_len = 0;
                }
            }

            let mut full_blocks = rem.chunks_exact(SHA256_BLOCK_LEN);
            for blk in &mut full_blocks {
                let Ok(arr) = <&[u8; SHA256_BLOCK_LEN]>::try_from(blk) else {
                    tail.zeroize();
                    return false;
                };
                if !batcher.push_block(arr) {
                    tail.zeroize();
                    return false;
                }
            }
            rem = full_blocks.remainder();

            if !rem.is_empty() {
                tail[..rem.len()].copy_from_slice(rem);
                tail_len = rem.len();
            }
        }

        let Some(bit_len) = total_bytes
            .checked_add(extra_prefix_bytes)
            .and_then(|n| n.checked_mul(8))
        else {
            tail.zeroize();
            return false;
        };

        tail[tail_len] = 0x80;
        tail_len += 1;
        if tail_len > 56 {
            tail[tail_len..SHA256_BLOCK_LEN].fill(0);
            if !batcher.push_block(&tail) {
                tail.zeroize();
                return false;
            }
            tail_len = 0;
        }
        tail[tail_len..56].fill(0);
        tail[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let ok = batcher.push_block(&tail) && batcher.flush();
        tail.zeroize();
        ok
    }

    // ========================================================================
    // Lock-Held Core Implementations (Shared by Silicon & Host Unit Tests)
    // ========================================================================

    /// Caller must hold `SceLockGuard`.
    /// Writes digest directly into caller-owned `out` (`LOW-05`: avoids unzeroized RV32 `sret`
    /// copy when hashing long `> 64 B` HMAC keys).
    #[inline(never)]
    pub(super) fn sha256_slices_locked_into<H: SceHashHw>(
        hw: &mut H,
        parts: &[&[u8]],
        out: &mut [u8; 32],
    ) -> bool {
        let mut batcher = MsgBatcher::new(hw, HF_SHA256, OPT3_ONESHOT_SHA256);
        let ok = stream_padded_slices(&mut batcher, parts, 0);
        if ok {
            read_digest_le_words_into(batcher.hw, out);
        }
        batcher.scrub_msg();
        scrub_hout(batcher.hw);
        batcher.hw.fence();
        ok
    }

    /// Caller must hold `SceLockGuard`.
    pub(super) fn sha256_slices_locked<H: SceHashHw>(
        hw: &mut H,
        parts: &[&[u8]],
    ) -> Option<[u8; 32]> {
        let mut out = [0u8; 32];
        if sha256_slices_locked_into(hw, parts, &mut out) {
            Some(out)
        } else {
            None
        }
    }

    /// Caller must hold `SceLockGuard`.
    /// Preserves `state` completely unmodified if any hardware kick fails or times out!
    pub(super) fn compress_blocks_locked<H: SceHashHw>(
        hw: &mut H,
        state: &mut [u32; 8],
        blocks: &[u8],
    ) -> bool {
        if blocks.is_empty() {
            return true;
        }
        if (blocks.len() % SHA256_BLOCK_LEN) != 0 {
            return false;
        }

        // Load initial chaining state as native u32 words into SEG_HOUT (OPT3[5]=0, OPT3[7]=0).
        for (i, &w) in state.iter().enumerate() {
            hw.write_sceram(SEG_HOUT_WORD_OFF + i, w);
        }

        let mut max_written_blocks = 0usize;
        let mut ok = true;

        for chunk in blocks.chunks(MAX_BLOCKS_PER_KICK * SHA256_BLOCK_LEN) {
            let n_blocks = chunk.len() / SHA256_BLOCK_LEN;
            if n_blocks > max_written_blocks {
                max_written_blocks = n_blocks;
            }
            for (b, blk) in chunk.chunks_exact(SHA256_BLOCK_LEN).enumerate() {
                let Ok(arr) = <&[u8; SHA256_BLOCK_LEN]>::try_from(blk) else {
                    ok = false;
                    break;
                };
                write_block_le_words(hw, SEG_MSG_WORD_OFF + b * SHA256_BLOCK_WORDS, arr);
            }
            if !ok {
                break;
            }
            // OPT3 = OPT3_SWAP_MSG only: MSG bytes swapped to BE words, SEG_HOUT stays native u32.
            // Between kicks, hardware leaves the updated chaining state directly in SEG_HOUT!
            if !kick_and_wait(hw, HF_SHA256, (n_blocks - 1) as u32, 0, OPT3_SWAP_MSG) {
                ok = false;
                break;
            }
        }

        if ok {
            for (i, slot) in state.iter_mut().enumerate() {
                *slot = hw.read_sceram(SEG_HOUT_WORD_OFF + i);
            }
        }

        if max_written_blocks > 0 {
            scrub_sceram_range(hw, SEG_MSG_WORD_OFF, max_written_blocks * SHA256_BLOCK_WORDS);
        }
        scrub_hout(hw);
        hw.fence();
        ok
    }

    /// Caller must hold `SceLockGuard`.
    /// Computes `inputs.len().min(outputs.len())` RFC 2104 HMAC-SHA256 tags under the same `key`
    /// using native `HF_HMAC256_PASS1` (`0x50`) + `HF_HMAC256_PASS2` (`0x60`), writing `SEG_KEY`
    /// ONCE and running ONE final `SEG_MSG` + `SEG_KEY` + `scrub_hashram_and_hout` scrub across
    /// the entire batch (`Neon #41 Q2 Rank 3`).
    ///
    /// On any error or timeout, volatile-zeroizes `outputs` and scrubs all SCERAM/HASHRAM state
    /// before returning `false` so the caller can fall back cleanly to software HMAC-SHA256.
    pub(super) fn hmac_sha256_batch_same_key_locked<H: SceHashHw>(
        hw: &mut H,
        key: &[u8],
        inputs: &[&[&[u8]]],
        outputs: &mut [[u8; 32]],
    ) -> bool {
        let count = inputs.len().min(outputs.len());
        if count == 0 {
            return true;
        }

        let mut k_block = [0u8; SHA256_BLOCK_LEN];
        if key.len() <= SHA256_BLOCK_LEN {
            k_block[..key.len()].copy_from_slice(key);
        } else {
            // LOW-05: Use out-parameter `sha256_slices_locked_into` to eliminate unzeroized
            // RV32 `Option<[u8; 32]>` `sret` copies of hashed long keys, and on error scrub
            // `outputs`, `SEG_MSG[0..16]`, and private `HASHRAM` via dummy `HF_SHA256` kick + `scrub_hout`.
            let mut hashed_key = [0u8; 32];
            if !sha256_slices_locked_into(hw, &[key], &mut hashed_key) {
                hashed_key.zeroize();
                k_block.zeroize();
                for out in &mut outputs[..count] {
                    out.zeroize();
                }
                scrub_sceram_range(hw, SEG_MSG_WORD_OFF, SHA256_BLOCK_WORDS);
                scrub_hashram_and_hout(hw);
                return false;
            }
            k_block[..32].copy_from_slice(&hashed_key);
            hashed_key.zeroize();
        }

        // Stage key block in SEG_KEY ONCE as LE u32 words (OPT3_SWAP_KEY swaps to BE in hardware).
        write_block_le_words(hw, SEG_KEY_WORD_OFF, &k_block);
        k_block.zeroize();

        let mut ok = true;
        let mut max_written_blocks = 0usize;
        for (parts, out) in inputs[..count].iter().zip(outputs[..count].iter_mut()) {
            // Pass 1: SHA-256((K ^ 0x36) || parts...) -> inner digest in SEG_HOUT.
            let mut batcher = MsgBatcher::new(hw, HF_HMAC256_PASS1, OPT3_HMAC_SHA256);
            let pass1_ok = stream_padded_slices(&mut batcher, parts, SHA256_BLOCK_LEN as u64);
            let written = batcher.max_written_blocks();
            if written > max_written_blocks {
                max_written_blocks = written;
            }
            // Pass 2: SHA-256((K ^ 0x5C) || inner_digest || hw_pad) -> final MAC in SEG_HOUT.
            if !pass1_ok
                || !kick_and_wait(
                    batcher.hw,
                    HF_HMAC256_PASS2,
                    0,
                    OPT2_IFSTART,
                    OPT3_HMAC_SHA256,
                )
            {
                ok = false;
                break;
            }
            read_digest_le_words_into(batcher.hw, out);
        }

        if !ok {
            for out in &mut outputs[..count] {
                out.zeroize();
            }
        }

        // PRO-04-06 + MED-3: scrub all written SEG_MSG words (at least block 0 so dummy
        // HASHRAM scrub hashes all-zero message), SEG_KEY, SEG_HOUT, and private HASHRAM[MSG/ST].
        scrub_sceram_range(hw, SEG_MSG_WORD_OFF, max_written_blocks.max(1) * SHA256_BLOCK_WORDS);
        scrub_sceram_range(hw, SEG_KEY_WORD_OFF, SHA256_BLOCK_WORDS);
        scrub_hashram_and_hout(hw);
        ok
    }

    /// Caller must hold `SceLockGuard`.
    /// Uses Baochip-1x native hardware `HF_HMAC256_PASS1` (`0x50`) + `HF_HMAC256_PASS2` (`0x60`)
    /// so `K ^ ipad`, `K ^ opad`, and outer-hash SHA-256 padding execute entirely in hardware!
    pub(super) fn hmac_sha256_locked<H: SceHashHw>(
        hw: &mut H,
        key: &[u8],
        parts: &[&[u8]],
    ) -> Option<[u8; 32]> {
        let mut out = [[0u8; 32]; 1];
        if hmac_sha256_batch_same_key_locked(hw, key, &[parts], &mut out) {
            Some(out[0])
        } else {
            None
        }
    }

    // ========================================================================
    // Fail-Closed Boot KAT Suite (FIPS 180-4 + RFC 4231)
    // ========================================================================

    /// FIPS 180-4 SHA-256("")
    pub(super) const KAT_EMPTY: [u8; 32] = [
        0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9,
        0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52,
        0xb8, 0x55,
    ];

    /// FIPS 180-4 SHA-256("abc")
    pub(super) const KAT_ABC: [u8; 32] = [
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22,
        0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00,
        0x15, 0xad,
    ];

    /// FIPS 180-4 2-block SHA-256("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    const KAT_2BLK_MSG: &[u8] = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    const KAT_2BLK: [u8; 32] = [
        0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60,
        0x39, 0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb,
        0x06, 0xc1,
    ];

    /// 9-block multi-kick (> 512 B) KAT: SHA-256(b'a' * 560) (560 + 1 + 8 = 569 B -> 9 blocks: 8 + 1).
    const KAT_9BLK_560A: [u8; 32] = [
        0xf0, 0x2b, 0xcb, 0x36, 0xb0, 0xe8, 0xca, 0x95, 0xf5, 0x96, 0xf6, 0x9e, 0x09, 0x74, 0xbe,
        0x8f, 0x20, 0x8d, 0x06, 0x49, 0x9f, 0xfb, 0x9b, 0x0a, 0x94, 0xa4, 0x2c, 0xd6, 0x29, 0x33,
        0xb3, 0x3b,
    ];

    /// RFC 4231 Test Case 2: HMAC-SHA256(b"Jefe", b"what do ya want for nothing?")
    const KAT_HMAC_TC2: [u8; 32] = [
        0x5b, 0xdc, 0xc1, 0x46, 0xbf, 0x60, 0x75, 0x4e, 0x6a, 0x04, 0x24, 0x26, 0x08, 0x95, 0x75,
        0xc7, 0x5a, 0x00, 0x3f, 0x08, 0x9d, 0x27, 0x39, 0x83, 0x9d, 0xec, 0x58, 0xb9, 0x64, 0xec,
        0x38, 0x43,
    ];

    pub(super) fn init_with_hw<H: SceHashHw>(hw: &mut H) -> Result<(), CryptoError> {
        let _guard = SceLockGuard::try_acquire().ok_or(CryptoError::QueueFull)?;
        SCE_SHA256_READY.store(false, Ordering::Release);

        // 1. Fail closed if SCE is not in mode 0 (HIGH-1: NEVER write `SCE_SCEMODE = 0`,
        //    which triggers `modequit` full-SCE reset and wipes PKE SCERAM!), if
        //    `SCE_AHBSOPT != 0` (MED-1), if hardware RAM-clear is active (`SCE_BUSYSR & RAMCLR`),
        //    or if SCERAM errors are latched (`SCE_ERRFR & SCE_ERR_SCERAM_MASK`, `MED-02`).
        //    Then enable COMBOHASH subclock (bit 3), disable FIFO mode on LKEY/MSG only
        //    (preserving FIFO5 for TRNG!), and W1C-clear hash-only error bits (`0x30`).
        if hw.read_ctrl(SCE_SCEMODE_OFF) != 0 {
            return Err(CryptoError::HardwareFault);
        }
        if hw.read_ctrl(SCE_AHBSOPT_OFF) != 0 {
            return Err(CryptoError::HardwareFault);
        }
        if (hw.read_ctrl(SCE_BUSYSR_OFF) & SCE_BUSY_RAMCLR) != 0
            || (hw.read_ctrl(SCE_ERRFR_OFF) & SCE_ERR_SCERAM_MASK) != 0
        {
            return Err(CryptoError::HardwareFault);
        }
        let suben = hw.read_ctrl(SCE_SUBCLKEN_OFF);
        hw.write_ctrl(SCE_SUBCLKEN_OFF, suben | SCE_CLK_HASH);
        hw.fence();

        // 2. Verify `combohash` MFSM is idle BEFORE modifying `SCE_FIFOEN[1:0]`, clearing
        //    `SCE_ERRFR[5:4]`, or writing any `combohash` registers (`MED-2` / `ZKNE-44-L3`),
        //    then zero all 8 SEGPTR registers defensively.
        if hw.read_hash(HASH_SRMFSM_OFF) != 0 {
            return Err(CryptoError::HardwareFault);
        }
        let fifoen = hw.read_ctrl(SCE_FIFOEN_OFF);
        if (fifoen & SCE_FIFO_HASH_MASK) != 0 {
            hw.write_ctrl(SCE_FIFOEN_OFF, fifoen & !SCE_FIFO_HASH_MASK);
        }
        // MED-02: W1C-clear stale hash-only error flags (`0x30`) before `HF_INIT` + KATs.
        hw.write_ctrl(SCE_ERRFR_OFF, SCE_ERR_HASH_ONLY_MASK);
        hw.fence();
        for i in 0..8 {
            hw.write_hash(HASH_SEGPTR_BASE_OFF + i * 4, 0);
        }

        // 3. Stage FIPS 180-4 SHA-256 H_INIT[8] + K[64] into SCERAM[0..72], zero SCERAM[72..428]
        //    so stale secrets cannot leak into private HASHRAM[72..428] (LOW-2), and run
        //    HF_INIT once (INITSIZE = 428 words = 0x0000..0x06B0 < PKE 0x0800).
        for (i, &w) in SHA256_INIT_TABLE.iter().enumerate() {
            hw.write_sceram(SEG_LKEY_WORD_OFF + i, w);
        }
        scrub_sceram_range(hw, SEG_LKEY_WORD_OFF + 72, 428 - 72);
        hw.fence();

        let init_ok = kick_and_wait(hw, HF_INIT, 0, 0, 0);
        // Clean SCERAM[0..72] (spans SEG_LKEY + first 8 words of SEG_KEY).
        scrub_sceram_range(hw, SEG_LKEY_WORD_OFF, SHA256_INIT_TABLE.len());
        hw.fence();
        if !init_ok {
            return Err(CryptoError::HardwareFault);
        }

        // 4. Fail-closed FIPS 180-4 SHA-256 KAT #1: ""
        if sha256_slices_locked(hw, &[b""]) != Some(KAT_EMPTY) {
            return Err(CryptoError::HardwareFault);
        }

        // 5. Fail-closed FIPS 180-4 SHA-256 KAT #2: "abc"
        if sha256_slices_locked(hw, &[b"abc"]) != Some(KAT_ABC) {
            return Err(CryptoError::HardwareFault);
        }

        // 6. Fail-closed FIPS 180-4 SHA-256 KAT #3: 2-block single-kick
        if sha256_slices_locked(hw, &[KAT_2BLK_MSG]) != Some(KAT_2BLK) {
            return Err(CryptoError::HardwareFault);
        }

        // 7. Fail-closed FIPS 180-4 SHA-256 KAT #4: 9-block multi-kick (> 512 B: 8 + 1 kicks!)
        let mut blk_a = [b'a'; 64];
        let parts_560: [&[u8]; 9] = [
            &blk_a[..],
            &blk_a[..],
            &blk_a[..],
            &blk_a[..],
            &blk_a[..],
            &blk_a[..],
            &blk_a[..],
            &blk_a[..],
            &blk_a[..48],
        ];
        let ok_9blk = sha256_slices_locked(hw, &parts_560) == Some(KAT_9BLK_560A);
        blk_a.zeroize();
        if !ok_9blk {
            return Err(CryptoError::HardwareFault);
        }

        // 8. Fail-closed `compress_blocks` (`IFSTART = 0`, native u32 state resume) KAT on 2-block vector
        let mut padded_2blk = [0u8; 128];
        padded_2blk[..56].copy_from_slice(KAT_2BLK_MSG);
        padded_2blk[56] = 0x80;
        padded_2blk[120..128].copy_from_slice(&(56u64 * 8).to_be_bytes());
        let mut st: [u32; 8] = [
            SHA256_INIT_TABLE[0],
            SHA256_INIT_TABLE[1],
            SHA256_INIT_TABLE[2],
            SHA256_INIT_TABLE[3],
            SHA256_INIT_TABLE[4],
            SHA256_INIT_TABLE[5],
            SHA256_INIT_TABLE[6],
            SHA256_INIT_TABLE[7],
        ];
        let ok_resume = compress_blocks_locked(hw, &mut st, &padded_2blk[..64])
            && compress_blocks_locked(hw, &mut st, &padded_2blk[64..128]);
        let mut st_bytes = [0u8; 32];
        for (i, &w) in st.iter().enumerate() {
            st_bytes[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
        }
        if !ok_resume || st_bytes != KAT_2BLK {
            return Err(CryptoError::HardwareFault);
        }

        // 9. Fail-closed RFC 4231 HMAC-SHA256 TC2 KAT (`HF_HMAC256_PASS1` + `HF_HMAC256_PASS2`)
        if hmac_sha256_locked(hw, b"Jefe", &[b"what do ya want for nothing?"]) != Some(KAT_HMAC_TC2)
        {
            return Err(CryptoError::HardwareFault);
        }

        SCE_SHA256_READY.store(true, Ordering::Release);
        Ok(())
    }

    /// `MED-1` (Helium #22) / `MED-02` (Neon #9): Verify global SCE & `combohash` health
    /// (`SCE_SCEMODE == 0`, `SCE_AHBSOPT == 0`, `SCE_SUBCLKEN & SCE_CLK_HASH != 0`,
    /// `SCE_FIFOEN & SCE_FIFO_HASH_MASK == 0`, `SCE_BUSYSR & SCE_BUSY_RAMCLR == 0`,
    /// `SCE_ERRFR & SCE_ERR_HASH_MASK == 0`, and `HASH_SRMFSM == 0`) BEFORE writing any
    /// secrets into `SCERAM` or scrubbing shared segments.
    #[inline(never)]
    fn precheck_idle_and_mode<H: SceHashHw>(hw: &H) -> bool {
        if hw.read_ctrl(SCE_SCEMODE_OFF) != 0
            || hw.read_ctrl(SCE_AHBSOPT_OFF) != 0
            || (hw.read_ctrl(SCE_SUBCLKEN_OFF) & SCE_CLK_HASH) == 0
            || (hw.read_ctrl(SCE_FIFOEN_OFF) & SCE_FIFO_HASH_MASK) != 0
            || (hw.read_ctrl(SCE_BUSYSR_OFF) & SCE_BUSY_RAMCLR) != 0
            || (hw.read_ctrl(SCE_ERRFR_OFF) & SCE_ERR_HASH_MASK) != 0
            || hw.read_hash(HASH_SRMFSM_OFF) != 0
        {
            SCE_SHA256_READY.store(false, Ordering::Release);
            return false;
        }
        true
    }

    /// Acquire `SceLockGuard` and verify `SCE_SHA256_READY` + `precheck_idle_and_mode(hw)`
    /// before invoking `f(hw)` (`Neon #48 Rank #5`).
    #[inline]
    fn with_ready_hw<H: SceHashHw, R>(
        hw: &mut H,
        f: impl FnOnce(&mut H) -> Option<R>,
    ) -> Option<R> {
        if !is_sce_sha256_ready() {
            return None;
        }
        let _guard = SceLockGuard::try_acquire()?;
        if !is_sce_sha256_ready() || !precheck_idle_and_mode(hw) {
            return None;
        }
        f(hw)
    }

    pub(super) fn compress_blocks_with_hw<H: SceHashHw>(
        hw: &mut H,
        state: &mut [u32; 8],
        blocks: &[u8],
    ) -> bool {
        if !is_sce_sha256_ready() {
            return false;
        }
        if blocks.is_empty() {
            return true;
        }
        if (blocks.len() % SHA256_BLOCK_LEN) != 0 {
            return false;
        }
        with_ready_hw(hw, |hw| Some(compress_blocks_locked(hw, state, blocks))).unwrap_or(false)
    }

    pub(super) fn sha256_slices_with_hw<H: SceHashHw>(
        hw: &mut H,
        parts: &[&[u8]],
    ) -> Option<[u8; 32]> {
        with_ready_hw(hw, |hw| sha256_slices_locked(hw, parts))
    }

    pub(super) fn hmac_sha256_with_hw<H: SceHashHw>(
        hw: &mut H,
        key: &[u8],
        parts: &[&[u8]],
    ) -> Option<[u8; 32]> {
        with_ready_hw(hw, |hw| hmac_sha256_locked(hw, key, parts))
    }

    pub(super) fn hmac_sha256_batch_same_key_with_hw<H: SceHashHw>(
        hw: &mut H,
        key: &[u8],
        inputs: &[&[&[u8]]],
        outputs: &mut [[u8; 32]],
    ) -> bool {
        if !is_sce_sha256_ready() {
            return false;
        }
        let count = inputs.len().min(outputs.len());
        if count == 0 {
            return true;
        }
        with_ready_hw(hw, |hw| {
            Some(hmac_sha256_batch_same_key_locked(
                hw,
                key,
                &inputs[..count],
                &mut outputs[..count],
            ))
        })
        .unwrap_or(false)
    }
}

#[cfg(any(target_arch = "riscv32", test))]
use engine::{
    compress_blocks_with_hw, hmac_sha256_batch_same_key_with_hw, hmac_sha256_with_hw, init_with_hw,
    sha256_slices_with_hw,
};

/// Dispatch an operation to [`MmioSceHashHw`] on `riscv32`, or evaluate `$fallback` on hosts.
macro_rules! on_riscv32_hw {
    (|$hw:ident| $body:expr, else $fallback:expr) => {{
        #[cfg(target_arch = "riscv32")]
        {
            let mut $hw = MmioSceHashHw;
            $body
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            $fallback
        }
    }};
}

// ============================================================================
// Public Baochip-1x Silicon API
// ============================================================================

/// Initialize the Baochip-1x SCE `combohash` SHA-256 hardware engine (`0x4002_B000`).
///
/// - Enables `SCE_SUBCLKEN |= SCE_CLK_HASH` (bit 3) without touching `SCE_RESETRAM`.
/// - Loads FIPS 180-4 SHA-256 `H_INIT`/`K` constants into private `HASHRAM` via `HF_INIT`.
/// - Runs fail-closed FIPS 180-4 SHA-256 KATs (`""`, `"abc"`, 2-block, 9-block multi-kick,
///   `IFSTART = 0` resume) + RFC 4231 HMAC-SHA256 TC2 before setting `is_sce_sha256_ready()`.
///
/// # Safety
/// Must be called on Baochip-1x hardware (M-mode or mapped SCE MMIO `0x4002_0000..0x4002_BFFF`)
/// with exclusive ownership of the `combohash` peripheral and SCERAM hash segments
/// (`0x4002_0000..0x4002_06FF`). Safe on non-`riscv32` hosts (returns `Err(HardwareFault)`
/// without touching MMIO).
pub unsafe fn init_sce_sha256() -> Result<(), CryptoError> {
    on_riscv32_hw!(|hw| init_with_hw(&mut hw), else {
        SCE_SHA256_READY.store(false, Ordering::Release);
        Err(CryptoError::HardwareFault)
    })
}

/// Returns `true` if [`init_sce_sha256`] passed all boot KATs and no hardware timeout has occurred.
#[inline]
pub fn is_sce_sha256_ready() -> bool {
    SCE_SHA256_READY.load(Ordering::Acquire)
}

/// Mark SCE `combohash` hardware as uninitialized (for example if another SCE subsystem
/// performed a global `SCE_RESETRAM` reset that invalidated private `HASHRAM`).
///
/// Subsequent callers transparently fall back to software SHA-256 until [`init_sce_sha256`]
/// is successfully re-run.
#[inline]
pub fn invalidate_sce_sha256() {
    SCE_SHA256_READY.store(false, Ordering::Release);
}

/// Compress one or more 64-byte SHA-256 blocks into `state` using SCE `combohash` hardware.
///
/// Processes up to 8 blocks (`512 B`) per hardware kick (`IFSTART = 0`, `OPT3 = OPT3_SWAP_MSG`).
/// Returns `false` (leaving `state` **completely unmodified**) if hardware is not ready,
/// busy/reentrant, `blocks.len()` is not a multiple of 64, or a hardware timeout occurs —
/// allowing the caller to transparently fall back to software SHA-256.
pub fn sce_sha256_compress_blocks(state: &mut [u32; 8], blocks: &[u8]) -> bool {
    on_riscv32_hw!(|hw| compress_blocks_with_hw(&mut hw, state, blocks), else {
        let _ = (state, blocks);
        false
    })
}

/// One-shot hardware SHA-256 over `data` using `IFSTART = 1` on the first chunk
/// and up to 8 blocks (`512 B`) per hardware kick with zero software byte-swaps.
///
/// Returns `None` if hardware is not ready, locked (reentrant), or times out.
#[inline]
pub fn sce_sha256(data: &[u8]) -> Option<[u8; 32]> {
    sce_sha256_slices(&[data])
}

/// Multi-slice one-shot hardware SHA-256 (avoids copying fragmented TLS/HKDF buffers).
///
/// Returns `None` if hardware is not ready, locked (reentrant), or times out.
pub fn sce_sha256_slices(parts: &[&[u8]]) -> Option<[u8; 32]> {
    on_riscv32_hw!(|hw| sha256_slices_with_hw(&mut hw, parts), else {
        let _ = parts;
        None
    })
}

/// Hardware-accelerated RFC 2104 HMAC-SHA256 over multi-slice input using native
/// `HF_HMAC256_PASS1` (`0x50`) + `HF_HMAC256_PASS2` (`0x60`) (2 kicks for messages `<= 447 B`).
///
/// Volatile-scrubs `SEG_KEY`, `SEG_MSG`, and `SEG_HOUT` before releasing the lock.
/// Returns `None` if hardware is not ready, locked (reentrant), or times out.
pub fn sce_hmac_sha256(key: &[u8], parts: &[&[u8]]) -> Option<[u8; 32]> {
    on_riscv32_hw!(|hw| hmac_sha256_with_hw(&mut hw, key, parts), else {
        let _ = (key, parts);
        None
    })
}

/// Hardware-accelerated batch RFC 2104 HMAC-SHA256 under a single shared `key`
/// (`Neon #41 Q2 Rank 3`).
///
/// Acquires the SCE lock ONCE, runs `precheck_idle_and_mode` ONCE, loads `SEG_KEY` ONCE,
/// executes Pass-1 + Pass-2 for every element in `inputs`/`outputs`, and performs ONE final
/// `SEG_MSG` + `SEG_KEY` + `HASHRAM` scrub before releasing the lock.
///
/// Returns `false` (leaving `outputs` scrubbed on any mid-batch fault/timeout) if hardware
/// is not ready, locked (reentrant), or faults, triggering transparent SW fallback.
pub fn sce_hmac_sha256_batch_same_key(
    key: &[u8],
    inputs: &[&[&[u8]]],
    outputs: &mut [[u8; 32]],
) -> bool {
    on_riscv32_hw!(
        |hw| hmac_sha256_batch_same_key_with_hw(&mut hw, key, inputs, outputs),
        else {
            let _ = (key, inputs, outputs);
            false
        }
    )
}

// ============================================================================
// Host Unit Tests & Cycle-Accurate `combohasha.sv` Register/SCERAM Simulator
// ============================================================================

#[cfg(test)]
mod tests {
    use super::engine::KAT_ABC;
    use super::*;
    use core::cell::Cell;
    use core::sync::atomic::Ordering;

    const SCE_RESETRAM_OFF: usize = 0x1C;
    const INITSIZE_WORDS: usize = 428; // hash_pkg.sv: RAMSEG_CHACHA20_H

    /// Serializes host tests that mutate the process-global `SCE_SHA256_READY`/`SCE_SHA256_LOCK`.
    static TEST_SERIAL: AtomicBool = AtomicBool::new(false);

    struct TestSerialGuard;
    impl TestSerialGuard {
        fn acquire() -> Self {
            while TEST_SERIAL
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
            {
                core::hint::spin_loop();
            }
            SCE_SHA256_READY.store(false, Ordering::SeqCst);
            SCE_SHA256_LOCK.store(false, Ordering::SeqCst);
            Self
        }
    }
    impl Drop for TestSerialGuard {
        fn drop(&mut self) {
            SCE_SHA256_READY.store(false, Ordering::SeqCst);
            SCE_SHA256_LOCK.store(false, Ordering::SeqCst);
            TEST_SERIAL.store(false, Ordering::Release);
        }
    }

    /// Faithfully models Baochip-1x `combohasha.sv` + `sce_dmachnl.sv` + `scedma_pkg.sv`:
    /// - Enforces `SCE_CLK_HASH` clock gate and `SCE_FIFOEN` hash bits `[1:0] == 0`.
    /// - Records (and asserts 0) writes to `SCE_RESETRAM` (`+0x1C`).
    /// - Models `SCERAM[0..512]` (2 KiB hash space below PKE `+0x0800`) and private `HASHRAM[0..428]`.
    /// - Executes `HF_INIT`, `HF_SHA256`, `HF_HMAC256_PASS1`, `HF_HMAC256_PASS2` using
    ///   exact `OPT1`, `OPT2[2]`, `OPT3[1,4,5,7]`, `SEGPTR[0..8]`, and `HASHRAM[0..72]`.
    struct MockSceHashHw {
        scemode: u32,
        subclken: u32,
        ahbsopt: u32,
        busysr: u32,
        errfr: u32,
        fifoen: u32,
        resetram_writes: usize,
        scemode_writes: usize,

        crfunc: u32,
        srmfsm: Cell<u32>,
        srmfsm_drain_reads: Cell<u32>,
        late_wb_on_drain: Cell<bool>,
        fr: u32,
        opt1: u32,
        opt2: u32,
        opt3: u32,
        segptr: [u32; 8],
        hash_reg_writes: usize,

        sceram: [Cell<u32>; 512], // 0x0000..0x0800 (strictly below PKE SEG_PCON)
        hashram: [u32; INITSIZE_WORDS],
        hashram_msg: [u32; 16], // Models private HASHRAM[RAMSEG_MSG]
        hashram_st: [u32; 8],   // Models private HASHRAM[RAMSEG_ST]

        kicks: usize,
        fail_on_kick: Option<usize>,
        inject_errfr_on_kick: Option<(usize, u32)>,
        corrupt_hout_word0: bool,
        poll_limit: u32,
    }

    impl MockSceHashHw {
        fn new() -> Self {
            Self {
                scemode: 0,
                subclken: 0x00, // Start unclocked to prove init enables bit 3!
                ahbsopt: 0,
                busysr: 0,
                errfr: 0,
                fifoen: 0x23,   // FIFO5 (TRNG) + FIFO0/1 set to prove init clears ONLY [1:0]!
                resetram_writes: 0,
                scemode_writes: 0,
                crfunc: 0,
                srmfsm: Cell::new(0),
                srmfsm_drain_reads: Cell::new(0),
                late_wb_on_drain: Cell::new(false),
                fr: 0,
                opt1: 0,
                opt2: 0,
                opt3: 0,
                segptr: [0; 8],
                hash_reg_writes: 0,
                sceram: core::array::from_fn(|_| Cell::new(0xDEAD_BEEF)),
                hashram: [0; INITSIZE_WORDS],
                hashram_msg: [0; 16],
                hashram_st: [0; 8],
                kicks: 0,
                fail_on_kick: None,
                inject_errfr_on_kick: None,
                corrupt_hout_word0: false,
                poll_limit: 64,
            }
        }

        fn maybe_swap(word: u32, opt3: u32, bit: u32) -> u32 {
            if (opt3 & bit) != 0 {
                word.swap_bytes()
            } else {
                word
            }
        }

        fn sha256_compress_from_hashram(&mut self, st: &mut [u32; 8], msg: &[u32; 16]) {
            self.hashram_msg = *msg;
            let mut w = [0u32; 64];
            w[..16].copy_from_slice(msg);
            for i in 16..64 {
                let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                w[i] = w[i - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[i - 7])
                    .wrapping_add(s1);
            }

            let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *st;
            for i in 0..64 {
                let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
                let ch = (e & f) ^ ((!e) & g);
                // Read K[i] from private HASHRAM[8 + i] just like silicon hashcore.sv!
                let k_i = self.hashram[8 + i];
                let temp1 = h
                    .wrapping_add(s1)
                    .wrapping_add(ch)
                    .wrapping_add(k_i)
                    .wrapping_add(w[i]);
                let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                let maj = (a & b) ^ (a & c) ^ (b & c);
                let temp2 = s0.wrapping_add(maj);

                h = g;
                g = f;
                f = e;
                e = d.wrapping_add(temp1);
                d = c;
                c = b;
                b = a;
                a = temp1.wrapping_add(temp2);
            }

            st[0] = st[0].wrapping_add(a);
            st[1] = st[1].wrapping_add(b);
            st[2] = st[2].wrapping_add(c);
            st[3] = st[3].wrapping_add(d);
            st[4] = st[4].wrapping_add(e);
            st[5] = st[5].wrapping_add(f);
            st[6] = st[6].wrapping_add(g);
            st[7] = st[7].wrapping_add(h);
            self.hashram_st = *st;
        }

        fn load_h_init(&self) -> [u32; 8] {
            let mut st = [0u32; 8];
            st.copy_from_slice(&self.hashram[0..8]);
            st
        }

        fn load_st_from_hout(&self) -> [u32; 8] {
            let ptr = self.segptr[5] as usize;
            let mut st = [0u32; 8];
            for i in 0..8 {
                let raw = self.sceram[SEG_HOUT_WORD_OFF + ((ptr + i) % 64)].get();
                st[i] = Self::maybe_swap(raw, self.opt3, OPT3_SWAP_HOUT);
            }
            st
        }

        fn write_st_to_hout(&mut self, st: &[u32; 8]) {
            let ptr = self.segptr[7] as usize;
            for i in 0..8 {
                let mut v = Self::maybe_swap(st[i], self.opt3, OPT3_SWAP_RESULT);
                if i == 0 && self.corrupt_hout_word0 {
                    v ^= 1;
                }
                self.sceram[SEG_HOUT_WORD_OFF + ((ptr + i) % 64)].set(v);
            }
        }

        fn load_msg_block(&self, block_idx: usize) -> [u32; 16] {
            let base = (self.segptr[4] as usize) + block_idx * 16;
            let mut m = [0u32; 16];
            for i in 0..16 {
                let raw = self.sceram[SEG_MSG_WORD_OFF + ((base + i) % 128)].get();
                m[i] = Self::maybe_swap(raw, self.opt3, OPT3_SWAP_MSG);
            }
            m
        }

        fn load_key_block_xored(&self, pad_word: u32) -> [u32; 16] {
            let base = self.segptr[1] as usize;
            let mut m = [0u32; 16];
            for i in 0..16 {
                let raw = self.sceram[SEG_KEY_WORD_OFF + ((base + i) % 64)].get();
                m[i] = Self::maybe_swap(raw, self.opt3, OPT3_SWAP_KEY) ^ pad_word;
            }
            m
        }

        fn execute_kick(&mut self) {
            let kick_id = self.kicks;
            self.kicks += 1;

            // Refuse to finish if unclocked, FIFO bits set, or fault injected.
            if (self.subclken & SCE_CLK_HASH) == 0 || (self.fifoen & SCE_FIFO_HASH_MASK) != 0 {
                return;
            }
            if self.fail_on_kick == Some(kick_id) {
                if self.srmfsm_drain_reads.get() > 0 {
                    // Model MFSM still busy during timeout until late WB completes.
                    self.srmfsm.set(0x05);
                }
                return;
            }

            let ifstart = (self.opt2 & OPT2_IFSTART) != 0;
            let n_blocks = (self.opt1 as usize) + 1;

            match self.crfunc {
                HF_INIT => {
                    for i in 0..INITSIZE_WORDS {
                        self.hashram[i] = Self::maybe_swap(self.sceram[i].get(), self.opt3, 1 << 0);
                    }
                }
                HF_SHA256 => {
                    assert!(n_blocks <= MAX_BLOCKS_PER_KICK);
                    let mut st = if ifstart {
                        self.load_h_init()
                    } else {
                        self.load_st_from_hout()
                    };
                    for b in 0..n_blocks {
                        let m = self.load_msg_block(b);
                        self.sha256_compress_from_hashram(&mut st, &m);
                    }
                    self.write_st_to_hout(&st);
                }
                HF_HMAC256_PASS1 => {
                    assert!(n_blocks <= MAX_BLOCKS_PER_KICK);
                    let mut st = if ifstart {
                        let mut s = self.load_h_init();
                        let k_ipad = self.load_key_block_xored(0x3636_3636);
                        self.sha256_compress_from_hashram(&mut s, &k_ipad);
                        s
                    } else {
                        self.load_st_from_hout()
                    };
                    for b in 0..n_blocks {
                        let m = self.load_msg_block(b);
                        self.sha256_compress_from_hashram(&mut st, &m);
                    }
                    self.write_st_to_hout(&st);
                }
                HF_HMAC256_PASS2 => {
                    // combohasha.sv:402-442,874-886:
                    // Block 0 = K ^ 0x5c5c5c5c (from H_INIT when IFSTART=1)
                    // Block 1 = SEG_HOUT[0..8] || 0x80000000 || 0..0 || 0x00000300 (768 bits)
                    let mut st = if ifstart {
                        self.load_h_init()
                    } else {
                        self.load_st_from_hout()
                    };
                    let k_opad = self.load_key_block_xored(0x5c5c_5c5c);
                    let inner = self.load_st_from_hout();
                    self.sha256_compress_from_hashram(&mut st, &k_opad);

                    let mut blk1 = [0u32; 16];
                    blk1[..8].copy_from_slice(&inner);
                    blk1[8] = 0x8000_0000;
                    blk1[15] = 0x0000_0300; // (64 + 32) * 8 = 768 bits
                    self.sha256_compress_from_hashram(&mut st, &blk1);
                    self.write_st_to_hout(&st);
                }
                other => panic!("unexpected CRFUNC 0x{other:02x}"),
            }

            if let Some((err_kick, err_bits)) = self.inject_errfr_on_kick
                && err_kick == kick_id
            {
                self.errfr |= err_bits;
            }
            self.fr |= FR_MFSM_DONE;
        }
    }

    impl SceHashHw for MockSceHashHw {
        fn read_ctrl(&self, offset: usize) -> u32 {
            match offset {
                SCE_SCEMODE_OFF => self.scemode,
                SCE_SUBCLKEN_OFF => self.subclken,
                SCE_AHBSOPT_OFF => self.ahbsopt,
                SCE_BUSYSR_OFF => self.busysr,
                SCE_ERRFR_OFF => self.errfr,
                SCE_FIFOEN_OFF => self.fifoen,
                _ => 0,
            }
        }

        fn write_ctrl(&mut self, offset: usize, val: u32) {
            match offset {
                SCE_SCEMODE_OFF => {
                    self.scemode_writes += 1;
                    panic!("FORBIDDEN write to SCE_SCEMODE (0x4002_8000, triggers modequit)!");
                }
                SCE_SUBCLKEN_OFF => self.subclken = val & 0x1F,
                SCE_ERRFR_OFF => self.errfr &= !val, // W1C
                SCE_FIFOEN_OFF => self.fifoen = val & 0x3F,
                SCE_RESETRAM_OFF => {
                    self.resetram_writes += 1;
                    panic!("FORBIDDEN write to SCE_RESETRAM (0x4002_801C)!");
                }
                _ => {}
            }
        }

        fn read_hash(&self, offset: usize) -> u32 {
            match offset {
                HASH_CRFUNC_OFF => self.crfunc,
                HASH_SRMFSM_OFF => {
                    let cur = self.srmfsm.get();
                    let rem = self.srmfsm_drain_reads.get();
                    if cur != 0 && rem > 0 {
                        let next = rem - 1;
                        self.srmfsm_drain_reads.set(next);
                        if next == 0 {
                            if self.late_wb_on_drain.get() {
                                // Simulate late MFSM_WB_HOUT writing dirty state right as MFSM finishes!
                                for i in 0..SHA256_STATE_WORDS {
                                    self.sceram[SEG_HOUT_WORD_OFF + i].set(0xCAFE_0000 | i as u32);
                                }
                                self.late_wb_on_drain.set(false);
                            }
                            self.srmfsm.set(0);
                        }
                    }
                    cur
                }
                HASH_FR_OFF => self.fr,
                HASH_OPT1_OFF => self.opt1,
                HASH_OPT2_OFF => self.opt2,
                HASH_OPT3_OFF => self.opt3,
                o if (HASH_SEGPTR_BASE_OFF..HASH_SEGPTR_BASE_OFF + 32).contains(&o) => {
                    self.segptr[(o - HASH_SEGPTR_BASE_OFF) / 4]
                }
                _ => 0,
            }
        }

        fn write_hash(&mut self, offset: usize, val: u32) {
            self.hash_reg_writes += 1;
            match offset {
                HASH_CRFUNC_OFF => self.crfunc = val & 0xFF,
                HASH_AR_OFF => {
                    if val == HASH_AR_START {
                        self.execute_kick();
                    }
                }
                HASH_FR_OFF => {
                    // W1C
                    self.fr &= !(val & FR_CLEAR_ALL);
                }
                HASH_OPT1_OFF => self.opt1 = val & 0xFFFF,
                HASH_OPT2_OFF => self.opt2 = val & 0x7F,
                HASH_OPT3_OFF => self.opt3 = val & 0xFF,
                o if (HASH_SEGPTR_BASE_OFF..HASH_SEGPTR_BASE_OFF + 32).contains(&o) => {
                    self.segptr[(o - HASH_SEGPTR_BASE_OFF) / 4] = val & 0x0FFF;
                }
                _ => {}
            }
        }

        fn read_sceram(&self, word_offset: usize) -> u32 {
            self.sceram[word_offset].get()
        }

        fn write_sceram(&mut self, word_offset: usize, val: u32) {
            assert!(
                word_offset < 512,
                "SCERAM write word {word_offset} encroached on PKE region (>= 512)!"
            );
            self.sceram[word_offset].set(val);
        }

        fn fence(&self) {}

        fn poll_timeout(&self) -> u32 {
            self.poll_limit
        }
    }

    fn assert_hash_segments_scrubbed(hw: &MockSceHashHw, msg_blocks: usize) {
        for i in 0..SHA256_STATE_WORDS {
            assert_eq!(
                hw.sceram[SEG_HOUT_WORD_OFF + i].get(),
                0,
                "SEG_HOUT[{i}] was not zeroized!"
            );
        }
        for i in 0..(msg_blocks * SHA256_BLOCK_WORDS) {
            assert_eq!(
                hw.sceram[SEG_MSG_WORD_OFF + i].get(),
                0,
                "SEG_MSG[{i}] was not zeroized!"
            );
        }
    }

    #[test]
    fn init_passes_kats_preserves_fifo5_and_never_resets_ram() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();

        assert!(!is_sce_sha256_ready());
        assert_eq!(init_with_hw(&mut hw), Ok(()));
        assert!(is_sce_sha256_ready());

        // Clock bit 3 enabled; FIFO5 (TRNG, bit 5) preserved while FIFO0/1 cleared; no RESETRAM/SCEMODE writes!
        assert_eq!(hw.subclken & SCE_CLK_HASH, SCE_CLK_HASH);
        assert_eq!(hw.fifoen, 0x20, "FIFO5 must be preserved and FIFO0/1 cleared");
        assert_eq!(hw.resetram_writes, 0);
        assert_eq!(hw.scemode_writes, 0);

        // Private HASHRAM[0..72] loaded accurately; HASHRAM[72..428] strictly zeroed (`LOW-2`)!
        assert_eq!(&hw.hashram[..72], &SHA256_INIT_TABLE[..]);
        assert!(
            hw.hashram[72..INITSIZE_WORDS].iter().all(|&w| w == 0),
            "LOW-2: HASHRAM[72..428] must not inherit stale SCERAM words"
        );

        // SCERAM scrubbed after init KATs
        for i in 0..72 {
            assert_eq!(hw.sceram[SEG_LKEY_WORD_OFF + i].get(), 0);
        }
        assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
        for i in 0..SHA256_BLOCK_WORDS {
            assert_eq!(hw.sceram[SEG_KEY_WORD_OFF + i].get(), 0);
        }
    }

    #[test]
    fn init_fails_closed_on_kat_mismatch_or_timeout() {
        let _serial = TestSerialGuard::acquire();

        // Case 1: hardware returns wrong digest during KAT
        let mut hw = MockSceHashHw::new();
        hw.corrupt_hout_word0 = true;
        assert_eq!(init_with_hw(&mut hw), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());

        // Case 2: hardware hangs on HF_INIT (kick 0)
        let mut hw2 = MockSceHashHw::new();
        hw2.fail_on_kick = Some(0);
        assert_eq!(init_with_hw(&mut hw2), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());

        // Case 3: hardware hangs during 9-block KAT (kick 5)
        let mut hw3 = MockSceHashHw::new();
        hw3.fail_on_kick = Some(5);
        assert_eq!(init_with_hw(&mut hw3), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());
    }

    #[test]
    fn oneshot_and_multislice_match_sw_across_all_boundaries() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        // Cover every SHA-256 padding and 8-block (512 B) kick boundary + unaligned offsets.
        let lengths = [
            0usize, 1, 3, 54, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 447, 448, 449, 503, 504,
            505, 511, 512, 513, 560, 575, 576, 1000, 1024, 1500, 2048,
        ];
        let mut buf = [0u8; 2051];
        for (i, b) in buf.iter_mut().enumerate() {
            *b = ((i * 37 + 11) & 0xFF) as u8;
        }

        for &len in &lengths {
            // Test both 4-byte aligned (offset 0) and unaligned (offset 1, 3) slices!
            for &align_off in &[0usize, 1, 3] {
                let data = &buf[align_off..align_off + len];
                let expected = bao_traits::sha256::sha256(data);

                let kicks_before = hw.kicks;
                let got = sha256_slices_with_hw(&mut hw, &[data]).expect("hw sha256");
                assert_eq!(got, expected, "mismatch at len={len}, align_off={align_off}");

                // Verify optimal kick count: ceil((len + 9) / 64 / 8)
                let total_blocks = (len + 9).div_ceil(64);
                let expected_kicks = total_blocks.div_ceil(MAX_BLOCKS_PER_KICK);
                assert_eq!(
                    hw.kicks - kicks_before,
                    expected_kicks,
                    "unexpected kick count at len={len}"
                );
                assert_hash_segments_scrubbed(&hw, total_blocks.min(MAX_BLOCKS_PER_KICK));
            }
        }

        // Fragmented multi-slice hashing (including empty slices & tiny cross-block pieces)
        let expected = bao_traits::sha256::sha256(&buf[..1000]);
        let parts: [&[u8]; 7] = [
            b"",
            &buf[0..1],
            &buf[1..63],
            &buf[63..65],
            b"",
            &buf[65..600],
            &buf[600..1000],
        ];
        let got = sha256_slices_with_hw(&mut hw, &parts).expect("multi-slice");
        assert_eq!(got, expected);
        assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
    }

    #[test]
    fn compress_blocks_multikick_resume_and_error_cases() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        // Non-multiple-of-64 returns false without panicking or mutating state
        let orig_state: [u32; 8] = SHA256_INIT_TABLE[..8].try_into().unwrap();
        let mut st = orig_state;
        assert!(!compress_blocks_with_hw(&mut hw, &mut st, &[0u8; 63]));
        assert_eq!(st, orig_state);
        assert!(!compress_blocks_with_hw(&mut hw, &mut st, &[0u8; 65]));
        assert_eq!(st, orig_state);

        // Empty slice succeeds as a no-op
        assert!(compress_blocks_with_hw(&mut hw, &mut st, &[]));
        assert_eq!(st, orig_state);

        // 19 blocks = 1,216 B -> 3 kicks (8 + 8 + 3 blocks) with IFSTART = 0
        let msg_len = 19 * 64 - 9; // leaves exact room for 0x80 + 8-byte length in block 18
        let mut padded = [0u8; 19 * 64];
        for (i, b) in padded[..msg_len].iter_mut().enumerate() {
            *b = ((i * 13 + 7) & 0xFF) as u8;
        }
        padded[msg_len] = 0x80;
        padded[19 * 64 - 8..].copy_from_slice(&((msg_len as u64) * 8).to_be_bytes());
        let expected = bao_traits::sha256::sha256(&padded[..msg_len]);

        // Test compressing all 19 blocks in one call (3 kicks)
        let kicks_before = hw.kicks;
        let mut st_all = orig_state;
        assert!(compress_blocks_with_hw(&mut hw, &mut st_all, &padded));
        assert_eq!(hw.kicks - kicks_before, 3);
        let mut out_all = [0u8; 32];
        for (i, &w) in st_all.iter().enumerate() {
            out_all[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
        }
        assert_eq!(out_all, expected);
        assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);

        // Test streaming resume across arbitrary block splits: 1 + 9 + 9 = 19 blocks
        let mut st_split = orig_state;
        assert!(compress_blocks_with_hw(&mut hw, &mut st_split, &padded[..64]));
        assert!(compress_blocks_with_hw(
            &mut hw,
            &mut st_split,
            &padded[64..10 * 64]
        ));
        assert!(compress_blocks_with_hw(
            &mut hw,
            &mut st_split,
            &padded[10 * 64..]
        ));
        assert_eq!(st_split, st_all);
        assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
    }

    #[test]
    fn reentrancy_lock_falls_back_cleanly() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        // Hold the lock externally to simulate concurrent/ISR reentrancy
        let _held = SceLockGuard::try_acquire().expect("acquire lock");
        assert!(sha256_slices_with_hw(&mut hw, &[b"abc"]).is_none());
        assert!(hmac_sha256_with_hw(&mut hw, b"key", &[b"msg"]).is_none());
        let mut batch_out = [[0u8; 32]; 1];
        assert!(!hmac_sha256_batch_same_key_with_hw(
            &mut hw,
            b"key",
            &[&[b"msg"]],
            &mut batch_out
        ));
        let mut st: [u32; 8] = SHA256_INIT_TABLE[..8].try_into().unwrap();
        assert!(!compress_blocks_with_hw(&mut hw, &mut st, &[0u8; 64]));
        assert!(is_sce_sha256_ready(), "contention must NOT mark engine faulted");
        drop(_held);

        // Immediately works again once lock is released
        assert_eq!(sha256_slices_with_hw(&mut hw, &[b"abc"]), Some(KAT_ABC));
    }

    #[test]
    fn mid_multikick_timeout_disables_ready_preserves_state_and_scrubs() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        // Inject timeout on the 2nd kick of a 2-kick (10-block) compress_blocks call!
        hw.fail_on_kick = Some(hw.kicks + 1);
        let orig_state: [u32; 8] = SHA256_INIT_TABLE[..8].try_into().unwrap();
        let mut st = orig_state;
        let blocks = [0xA5u8; 10 * 64];

        assert!(!compress_blocks_with_hw(&mut hw, &mut st, &blocks));
        // Caller state MUST remain completely untouched so SW fallback computes exact digest!
        assert_eq!(st, orig_state);
        // Engine MUST fail-closed to READY=false after timeout
        assert!(!is_sce_sha256_ready());
        // SCERAM MUST still be scrubbed even on timeout!
        assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);

        // Subsequent calls fail fast without touching hardware
        let kicks_after_fault = hw.kicks;
        assert!(sha256_slices_with_hw(&mut hw, &[b"abc"]).is_none());
        assert_eq!(hw.kicks, kicks_after_fault);
    }

    #[test]
    fn hw_hmac_sha256_matches_sw_short_long_empty_and_multikick_and_scrubs_key() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        let long_key = [0xAAu8; 131]; // RFC 4231 Test Case 6/7 (> 64 B key hashed first!)
        let big_msg = [b'B'; 1024]; // 16+ blocks -> multi-kick PASS1!

        let cases: [(&[u8], &[&[u8]]); 6] = [
            (b"", &[b""]),
            (b"Jefe", &[b"what do ya want for nothing?"]),
            (&[0x0Bu8; 20], &[b"Hi There"]),
            (
                &long_key,
                &[b"Test Using Larger Than Block-Size Key - Hash Key First"],
            ),
            (
                b"secret-key",
                &[&big_msg[..17], &big_msg[17..513], &big_msg[513..]],
            ),
            (&[0x55u8; 64], &[b"exact-64-byte-key", b"-two-parts"]),
        ];

        for (idx, (key, parts)) in cases.iter().enumerate() {
            let expected = bao_traits::sha256::hmac_sha256_slices(key, parts);
            let got = hmac_sha256_with_hw(&mut hw, key, parts)
                .unwrap_or_else(|| panic!("hmac case {idx} returned None"));
            assert_eq!(got, expected, "HMAC mismatch on case {idx}");

            // PRO-04-06: SEG_KEY, SEG_MSG, and SEG_HOUT must all be zeroized!
            for w in 0..SHA256_BLOCK_WORDS {
                assert_eq!(
                    hw.sceram[SEG_KEY_WORD_OFF + w].get(),
                    0,
                    "SEG_KEY[{w}] not zeroized on case {idx}"
                );
            }
            assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
        }

        // Verify 3-kick fast path for TLS 1.3 HKDF-Expand-Label (PASS1 + PASS2 + MED-3 dummy scrub kick)
        let kicks_before = hw.kicks;
        let _ = hmac_sha256_with_hw(&mut hw, &[0x11u8; 32], &[b"tls13 derived", &[1u8]]).unwrap();
        assert_eq!(
            hw.kicks - kicks_before,
            3,
            "short HMAC should take 3 hardware kicks (PASS1 + PASS2 + dummy HASHRAM scrub)"
        );
    }

    #[test]
    fn high1_scemode_nonzero_fails_closed_without_writing_scemode() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        hw.scemode = 1; // Non-zero mode: MUST NOT write SCE_SCEMODE = 0 (modequit wipes PKE!)

        assert_eq!(init_with_hw(&mut hw), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());
        assert_eq!(hw.scemode, 1);
        assert_eq!(hw.scemode_writes, 0);
        assert_eq!(hw.kicks, 0);
    }

    #[test]
    fn med1_ahbsopt_nonzero_fails_closed_in_init_and_runtime() {
        let _serial = TestSerialGuard::acquire();

        // 1. Non-zero SCE_AHBSOPT during init_with_hw fails closed immediately.
        let mut hw = MockSceHashHw::new();
        hw.ahbsopt = 1;
        assert_eq!(init_with_hw(&mut hw), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());
        assert_eq!(hw.kicks, 0);

        // 2. Non-zero SCE_AHBSOPT appearing at runtime fails closed in kick_and_wait and latches READY=false.
        let mut hw2 = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw2), Ok(()));
        assert!(is_sce_sha256_ready());
        hw2.ahbsopt = 0x04;
        let writes_before = hw2.hash_reg_writes;
        assert!(sha256_slices_with_hw(&mut hw2, &[b"abc"]).is_none());
        assert!(!is_sce_sha256_ready());
        assert_eq!(
            hw2.hash_reg_writes, writes_before,
            "MED-1: must not write combohash registers when SCE_AHBSOPT != 0"
        );
    }

    #[test]
    fn med2_busy_srmfsm_errfr_and_timeout_drain_fail_closed_safely() {
        let _serial = TestSerialGuard::acquire();

        // 1. Busy HASH_SRMFSM during init_with_hw refuses to modify SCE_FIFOEN[1:0], clear
        //    SCE_ERRFR[5:4], or write any combohash registers (`MED-2` / `ZKNE-44-L3`).
        let mut hw = MockSceHashHw::new();
        hw.fifoen = SCE_FIFO_HASH_MASK | (1 << 5);
        hw.errfr = SCE_ERR_HASH_ONLY_MASK;
        hw.srmfsm.set(0x03);
        assert_eq!(init_with_hw(&mut hw), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());
        assert_eq!(hw.hash_reg_writes, 0);
        assert_eq!(
            hw.fifoen,
            SCE_FIFO_HASH_MASK | (1 << 5),
            "ZKNE-44-L3: busy HASH_SRMFSM must not clear SCE_FIFOEN[1:0]"
        );
        assert_eq!(
            hw.errfr, SCE_ERR_HASH_ONLY_MASK,
            "ZKNE-44-L3: busy HASH_SRMFSM must not clear SCE_ERRFR[5:4]"
        );

        // 2. Busy HASH_SRMFSM at runtime refuses to write combohash registers and latches READY=false.
        let mut hw2 = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw2), Ok(()));
        hw2.srmfsm.set(0x02);
        let writes_before = hw2.hash_reg_writes;
        assert!(sha256_slices_with_hw(&mut hw2, &[b"abc"]).is_none());
        assert!(!is_sce_sha256_ready());
        assert_eq!(hw2.hash_reg_writes, writes_before);

        // 3. Hash/SCERAM SCE_ERRFR bit (0xF0) after MFSM_DONE latches READY=false, preserves state, scrubs SCERAM.
        let mut hw3 = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw3), Ok(()));
        hw3.inject_errfr_on_kick = Some((hw3.kicks, 1 << 4));
        let orig_st: [u32; 8] = SHA256_INIT_TABLE[..8].try_into().unwrap();
        let mut st = orig_st;
        assert!(!compress_blocks_with_hw(&mut hw3, &mut st, &[0x5Au8; 64]));
        assert_eq!(st, orig_st, "caller state must stay intact on SCE_ERRFR fault");
        assert!(!is_sce_sha256_ready());
        assert_hash_segments_scrubbed(&hw3, 1);

        // 4. Timeout with active MFSM waits for HASH_SRMFSM == 0 so late MFSM_WB_HOUT is scrubbed!
        let mut hw4 = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw4), Ok(()));
        hw4.fail_on_kick = Some(hw4.kicks);
        hw4.srmfsm_drain_reads.set(5);
        hw4.late_wb_on_drain.set(true);
        assert!(sha256_slices_with_hw(&mut hw4, &[b"secret-msg"]).is_none());
        assert!(!is_sce_sha256_ready());
        assert_eq!(hw4.srmfsm.get(), 0, "drain loop must wait for HASH_SRMFSM == 0");
        assert_hash_segments_scrubbed(&hw4, 1);
    }

    #[test]
    fn med3_hmac_overwrites_private_hashram_msg_and_st_without_resetting_constants() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        // Compute reference SHA-256 compression of 1 all-zero block from H_INIT.
        let mut dummy_st: [u32; 8] = SHA256_INIT_TABLE[..8].try_into().unwrap();
        hw.sha256_compress_from_hashram(&mut dummy_st, &[0u32; 16]);

        // Run HMAC with both short key and >64B key (exercises `hashed_key.zeroize()` path too).
        for key in [&b"super-secret-tls13-key"[..], &[0xCCu8; 96][..]] {
            let mac = hmac_sha256_with_hw(&mut hw, key, &[b"secret-hkdf-label"]).expect("hmac");
            let expected = bao_traits::sha256::hmac_sha256_slices(key, &[b"secret-hkdf-label"]);
            assert_eq!(mac, expected);

            // Private HASHRAM[RAMSEG_MSG] and HASHRAM[RAMSEG_ST] overwritten with dummy zero-block hash!
            assert_eq!(
                hw.hashram_msg, [0u32; 16],
                "MED-3: private HASHRAM[RAMSEG_MSG] must be overwritten with zeros"
            );
            assert_eq!(
                hw.hashram_st, dummy_st,
                "MED-3: private HASHRAM[RAMSEG_ST] must hold dummy zero-block state, not MAC"
            );
            // HASHRAM[0..72] SHA-256 constants untouched and SCE_RESETRAM never written!
            assert_eq!(&hw.hashram[..72], &SHA256_INIT_TABLE[..]);
            assert_eq!(hw.resetram_writes, 0);
            assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
        }
    }

    #[test]
    fn non_riscv32_public_api_is_safe_and_fails_closed() {
        let _serial = TestSerialGuard::acquire();
        // SAFETY: On non-riscv32 host, init_sce_sha256 does not touch MMIO.
        assert_eq!(unsafe { init_sce_sha256() }, Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());
        assert!(sce_sha256(b"abc").is_none());
        assert!(sce_sha256_slices(&[b"a", b"bc"]).is_none());
        assert!(sce_hmac_sha256(b"k", &[b"m"]).is_none());
        let mut batch_out = [[0u8; 32]; 1];
        assert!(!sce_hmac_sha256_batch_same_key(b"k", &[&[b"m"]], &mut batch_out));
        let mut st = [0u32; 8];
        assert!(!sce_sha256_compress_blocks(&mut st, &[0u8; 64]));
    }

    #[test]
    fn med02_busysr_errfr_mask_subclken_and_fifoen_hygiene() {
        let _serial = TestSerialGuard::acquire();

        // 1. `init_with_hw` fails closed if `SCE_BUSYSR & SCE_BUSY_RAMCLR != 0`.
        let mut hw = MockSceHashHw::new();
        hw.busysr = SCE_BUSY_RAMCLR;
        assert_eq!(init_with_hw(&mut hw), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());
        assert_eq!(hw.kicks, 0);

        // 2. `init_with_hw` fails closed if `SCE_ERRFR & SCE_ERR_SCERAM_MASK != 0`.
        let mut hw = MockSceHashHw::new();
        hw.errfr = 0x40;
        assert_eq!(init_with_hw(&mut hw), Err(CryptoError::HardwareFault));
        assert!(!is_sce_sha256_ready());
        assert_eq!(hw.kicks, 0);

        // 3. `init_with_hw` W1C-clears stale hash-only error bits (`0x30`) and ignores PKE PRAM (`0x0C`).
        let mut hw = MockSceHashHw::new();
        hw.errfr = SCE_ERR_HASH_ONLY_MASK | 0x0C;
        assert_eq!(init_with_hw(&mut hw), Ok(()));
        assert!(is_sce_sha256_ready());
        assert_eq!(hw.errfr, 0x0C, "init must clear ONLY 0x30 and leave PKE PRAM bits 0x0C intact");

        // 4. Concurrent PKE `PRAM` error bits (`0x0C`) in `SCE_ERRFR` do NOT falsely disable combohash!
        hw.inject_errfr_on_kick = Some((hw.kicks, 0x0C));
        assert_eq!(sha256_slices_with_hw(&mut hw, &[b"abc"]), Some(KAT_ABC));
        assert!(is_sce_sha256_ready());

        // 5. Runtime `precheck_idle_and_mode` fails closed on disabled clock, hash FIFO mode,
        //    active RAMCLR, or latched hash/SCERAM error bits!
        for case in 0..4 {
            let mut h = MockSceHashHw::new();
            assert_eq!(init_with_hw(&mut h), Ok(()));
            match case {
                0 => h.subclken &= !SCE_CLK_HASH,
                1 => h.fifoen |= 1 << 1,
                2 => h.busysr |= SCE_BUSY_RAMCLR,
                _ => h.errfr |= 0x20,
            }
            let kicks_before = h.kicks;
            assert!(
                sha256_slices_with_hw(&mut h, &[b"abc"]).is_none(),
                "precheck case {case} must fail closed"
            );
            assert!(!is_sce_sha256_ready(), "precheck case {case} must latch READY=false");
            assert_eq!(h.kicks, kicks_before, "precheck case {case} must not kick hardware");
        }
    }

    #[test]
    fn low05_hmac_long_key_error_scrubs_seg_msg_and_private_hashram() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        // Compute expected dummy zero-block state.
        let mut dummy_st: [u32; 8] = SHA256_INIT_TABLE[..8].try_into().unwrap();
        hw.sha256_compress_from_hashram(&mut dummy_st, &[0u32; 16]);

        // Use a > 512 B long key (2 kicks: 8 blocks + 2 blocks) and fail on the 2nd kick via
        // timeout (with MFSM draining back to 0) so private HASHRAM held secret key blocks!
        let long_key = [0xEEu8; 600];
        hw.fail_on_kick = Some(hw.kicks + 1);
        hw.srmfsm_drain_reads.set(2);
        assert!(hmac_sha256_with_hw(&mut hw, &long_key, &[b"msg"]).is_none());
        assert!(!is_sce_sha256_ready());
        assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
        assert_eq!(
            hw.hashram_msg, [0u32; 16],
            "LOW-05: long-key error must overwrite private HASHRAM[RAMSEG_MSG] with zero block"
        );
        assert_eq!(
            hw.hashram_st, dummy_st,
            "LOW-05: long-key error must overwrite private HASHRAM[RAMSEG_ST]"
        );
    }

    #[test]
    fn wave23c_batch_same_key_hmac_parity_kick_savings_and_fault_scrub() {
        let _serial = TestSerialGuard::acquire();
        let mut hw = MockSceHashHw::new();
        assert_eq!(init_with_hw(&mut hw), Ok(()));

        // Compute expected dummy zero-block state for MED-3 HASHRAM scrub verification.
        let mut dummy_st: [u32; 8] = SHA256_INIT_TABLE[..8].try_into().unwrap();
        hw.sha256_compress_from_hashram(&mut dummy_st, &[0u32; 16]);

        let prk32 = [0x37u8; 32];
        let long_key = [0xAAu8; 131]; // > 64 B key (hashed once for the whole batch!)
        let big_msg = [0x5Cu8; 600]; // > 512 B multi-kick message inside a batch!

        let p0: [&[u8]; 3] = [&[0, 32, 18], b"tls13 c hs traffic", &[0x01]];
        let p1: [&[u8]; 3] = [&[0, 32, 18], b"tls13 s hs traffic", &[0x01]];
        let p2: [&[u8]; 3] = [&[0, 32, 13], b"tls13 derived", &[0x01]];
        let p3: [&[u8]; 2] = [b"tls13 finished", &big_msg[..]];
        let short_inputs: [&[&[u8]]; 4] = [&p0, &p1, &p2, &[b"tls13 key", &[0x01]]];

        // 1. Test 0, 1, 2, 3, 4 labels with 32-byte PRK (hoisted SEG_KEY + single dummy scrub kick!).
        for n in 0..=4 {
            let mut outputs = [[0xDDu8; 32]; 4];
            let kicks_before = hw.kicks;
            assert!(hmac_sha256_batch_same_key_with_hw(
                &mut hw,
                &prk32,
                &short_inputs[..n],
                &mut outputs[..n],
            ));
            let expected_kicks = if n == 0 { 0 } else { 2 * n + 1 };
            assert_eq!(
                hw.kicks - kicks_before,
                expected_kicks,
                "n={n} short labels should take 2*n + 1 kicks (hoisted key & single scrub)"
            );
            for i in 0..n {
                assert_eq!(
                    outputs[i],
                    bao_traits::sha256::hmac_sha256_slices(&prk32, short_inputs[i]),
                    "32B PRK mismatch at n={n} i={i}"
                );
            }
            for w in 0..SHA256_BLOCK_WORDS {
                assert_eq!(hw.sceram[SEG_KEY_WORD_OFF + w].get(), 0);
            }
            assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
            if n > 0 {
                assert_eq!(hw.hashram_msg, [0u32; 16]);
                assert_eq!(hw.hashram_st, dummy_st);
            }
        }

        // 2. Test > 64 B key across 0, 1, 2, 3, 4 labels (including multi-kick >512 B item).
        let mixed_inputs: [&[&[u8]]; 4] = [&p0, &p1, &p2, &p3];
        for n in 0..=4 {
            let mut outputs = [[0xCCu8; 32]; 4];
            assert!(hmac_sha256_batch_same_key_with_hw(
                &mut hw,
                &long_key,
                &mixed_inputs[..n],
                &mut outputs[..n],
            ));
            for i in 0..n {
                assert_eq!(
                    outputs[i],
                    bao_traits::sha256::hmac_sha256_slices(&long_key, mixed_inputs[i]),
                    "long key mismatch at n={n} i={i}"
                );
            }
            for w in 0..SHA256_BLOCK_WORDS {
                assert_eq!(hw.sceram[SEG_KEY_WORD_OFF + w].get(), 0);
            }
            assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
        }

        // 3. Mid-batch timeout scrubs partial outputs, SEG_KEY, SEG_MSG, SEG_HOUT, and HASHRAM!
        //    Item 0 completes (2 kicks), item 1 fails on PASS1 (kick index +2).
        let mut outputs = [[0xBBu8; 32]; 3];
        hw.fail_on_kick = Some(hw.kicks + 2);
        hw.srmfsm_drain_reads.set(2);
        assert!(!hmac_sha256_batch_same_key_with_hw(
            &mut hw,
            &prk32,
            &short_inputs[..3],
            &mut outputs,
        ));
        assert!(!is_sce_sha256_ready());
        assert_eq!(
            outputs,
            [[0u8; 32]; 3],
            "partial batch outputs must be zeroized on mid-batch hardware fault"
        );
        for w in 0..SHA256_BLOCK_WORDS {
            assert_eq!(hw.sceram[SEG_KEY_WORD_OFF + w].get(), 0);
        }
        assert_hash_segments_scrubbed(&hw, MAX_BLOCKS_PER_KICK);
        assert_eq!(hw.hashram_msg, [0u32; 16]);
        assert_eq!(hw.hashram_st, dummy_st);
    }
}
