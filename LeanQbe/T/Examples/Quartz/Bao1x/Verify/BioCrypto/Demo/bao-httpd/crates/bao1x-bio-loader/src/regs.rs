//! Ground-truth Baochip-1x BIO-BDMA hardware register definitions and MMIO bus abstraction.
//!
//! Every address, register offset, and bitfield below is verified directly against:
//! - `bio_bdma.sv` (`bio_bdma` SFR bank lines 461-657, `axil_filter` lines 2470-2583,
//!   `apb_ac2r` lines 2331-2408, `imem` APB bridge lines 1703-1765, `regfifo` lines 1966-1982)
//! - `xous-core/libs/bao1x-hal/src/bio_hw.rs`
//! - `dabao-sdk/src/bao1x/hardware_bio/include/hardware/bio.h`
//! - `docs/errata/BAO1X_ERRATA_AND_ISSUES.md` (`BLEP-001`, `BLEP-002`, `BLEP-003`)

use core::marker::PhantomData;
use core::sync::atomic::{Ordering, compiler_fence};

/// BIO-BDMA APB SFR register block base (`0x5012_4000`, 4 KiB).
pub const BIO_BDMA_BASE: u32 = 0x5012_4000;
/// BIO-BDMA APB SFR region size (4 KiB).
pub const BIO_BDMA_LEN: u32 = 0x0000_1000;

/// BIO instruction memory base addresses (`4 KiB` = `1024 x u32` per core).
pub const BIO_IMEM_BASES: [u32; 4] = [
    0x5012_5000,
    0x5012_6000,
    0x5012_7000,
    0x5012_8000,
];
/// Size of each BIO core's private instruction/data SRAM in bytes.
pub const BIO_IMEM_BYTES: usize = 4096;
/// Size of each BIO core's private instruction/data SRAM in 32-bit words.
pub const BIO_IMEM_WORDS: usize = BIO_IMEM_BYTES / 4;

/// Page-mapped FIFO alias bases (`0x5012_9000..0x5012_CFFF`, same HW FIFOs as `SFR_TXF/RXF`).
pub const BIO_FIFO_ALIAS_BASES: [u32; 4] = [
    0x5012_9000,
    0x5012_A000,
    0x5012_B000,
    0x5012_C000,
];

/// Hardware FIFO depth in 32-bit words (`regfifo.v`: 8-word ring; up to 9 incl. output reg).
pub const BIO_FIFO_DEPTH: u8 = 8;

/// Expected `SFR_CFGINFO` readback on Baochip-1x (`{16'd4096, 8'd4, 8'd8}`, `bio_bdma.sv:503`).
pub const BIO_CFGINFO_EXPECTED: u32 = 0x1000_0408;

/// Two RV32C compressed `c.j 0` instructions (`0xA001`), used to safely park unused IMEM.
pub const BIO_HALT_WORD: u32 = 0xA001_A001;

/// RV32 `ebreak` instruction (`0x0010_0073`), causes PicoRV32 to assert `trap`.
pub const BIO_EBREAK_WORD: u32 = 0x0010_0073;

/// Default Baochip-1x BIO `fclk` frequency (700 MHz).
pub const BIO_DEFAULT_FCLK_HZ: u32 = 700_000_000;

/// DMA filter page size (`axil_filter` compares `addr[31:12]`, `bio_bdma.sv:2530,2550`).
pub const DMA_PAGE_SIZE: u32 = 4096;
pub const DMA_PAGE_SHIFT: u32 = 12;

// ============================================================================
// Baochip-1x Physical Memory Map Constants (Verified in BSP_MATRIX & Errata)
// ============================================================================

/// RRAM Controller (RRC) aliased MMIO region (`0x4000_0000..0x4000_FFFF`).
/// Reading `0x4000_0000` can permanently brick the chip; writing `+0xF0` wipes RRAM!
pub const RRC_MMIO_BASE: u32 = 0x4000_0000;
pub const RRC_MMIO_END: u32 = 0x4001_0000;

/// SCE crypto accelerator MMIO + SCERAM (`0x4002_0000..0x4003_FFFF`).
pub const SCE_MMIO_BASE: u32 = 0x4002_0000;
pub const SCE_MMIO_END: u32 = 0x4004_0000;

/// System Control, WDT, EVC, Bootchain registers (`0x4004_0000..0x4007_FFFF`).
pub const SYSCTRL_MMIO_BASE: u32 = 0x4004_0000;
pub const SYSCTRL_MMIO_END: u32 = 0x4008_0000;

/// IFRAM0 (128 KiB, uncached on VexRiscv, AHB DMA-accessible by BIO & UDMA).
pub const IFRAM0_BASE: u32 = 0x5000_0000;
pub const IFRAM0_LEN: u32 = 0x0002_0000;
pub const IFRAM0_END: u32 = IFRAM0_BASE + IFRAM0_LEN; // 0x5002_0000 (exclusive)

/// Top 4 KiB of IFRAM0 (`0x5001_F000..0x5001_FFFF`) reserved by `boot1` / `dabao.rs` UART TX DMA.
pub const IFRAM0_BOOT1_UART_RESERVED: u32 = 0x5001_F000;
/// Safe IFRAM0 length excluding the top 4 KiB `boot1` UART TX DMA page (124 KiB = 31 pages).
pub const IFRAM0_SAFE_LEN: u32 = IFRAM0_BOOT1_UART_RESERVED - IFRAM0_BASE;

/// IFRAM1 (128 KiB, uncached on VexRiscv; dedicated to Corigine USB 2.0 HS UDC rings/buffers).
pub const IFRAM1_BASE: u32 = 0x5002_0000;
pub const IFRAM1_LEN: u32 = 0x0002_0000;
pub const IFRAM1_END: u32 = IFRAM1_BASE + IFRAM1_LEN; // 0x5004_0000 (exclusive)

/// Full BIO MMIO span (SFR + IMEM0..3 + FIFO0..3: `0x5012_4000..0x5012_CFFF`).
pub const BIO_ALL_MMIO_BASE: u32 = 0x5012_4000;
pub const BIO_ALL_MMIO_END: u32 = 0x5012_D000;

/// Corigine USB 2.0 HS UDC MMIO (`0x5020_2000..0x5020_4FFF`).
pub const USB_UDC_MMIO_BASE: u32 = 0x5020_2000;
pub const USB_UDC_MMIO_END: u32 = 0x5020_5000;

/// On-chip ReRAM (4 MiB) + IFR (1 KiB @ `0x6040_0000`) — STRICTLY FORBIDDEN for BIO DMA!
/// Note: `axil_filter` has 4 KiB granularity, so the protected ceiling is `0x6040_1000`.
pub const RRAM_BASE: u32 = 0x6000_0000;
pub const RRAM_LEN: u32 = 0x0040_0000;
pub const RRAM_IFR_END: u32 = 0x6040_1000;

/// Main SRAM (`SRAM0` 1 MiB + `SRAM1` 1 MiB = 2 MiB, cached on VexRiscv).
pub const MAIN_SRAM_BASE: u32 = 0x6100_0000;
pub const MAIN_SRAM_LEN: u32 = 0x0020_0000;
pub const MAIN_SRAM_END: u32 = MAIN_SRAM_BASE + MAIN_SRAM_LEN; // 0x6120_0000 (exclusive)

/// Default sacrificial 4-byte AXI memory gutter at the very top of SRAM1 (`0x611F_FFFC`).
/// Matches `xous-bio-bdma/src/bio_tests/dma.rs:60`. NEVER points into RRAM or `0x0000_0000`.
pub const DEFAULT_MEM_GUTTER_ADDR: u32 = MAIN_SRAM_END - 4;

// ============================================================================
// BIO-BDMA SFR Register Byte Offsets (`bio_bdma.sv:502-627`)
// ============================================================================

pub mod offset {
    /// Core control: `[3:0]=EN`, `[7:4]=RESTART` (SC), `[11:8]=CLKDIV_RESTART` (SC).
    pub const SFR_CTRL: u32 = 0x00;
    /// Hardware configuration info (RO): `{16'd4096, 8'd4, 8'd8}` = `0x1000_0408`.
    pub const SFR_CFGINFO: u32 = 0x04;
    /// Global config (RW, 10b): `[9:8]=CLOCKING_MODE`, `[7]=DISABLE_FILTER_MEM` (FORBIDDEN!),
    /// `[6]=DISABLE_FILTER_PERI` (unconnected, FORBIDDEN!), `[5:0]=SNAP_*`.
    pub const SFR_CONFIG: u32 = 0x08;
    /// FIFO fill levels (RO): 4 bits per FIFO `[3:0]=F0, [7:4]=F1, [11:8]=F2, [15:12]=F3`.
    pub const SFR_FLEVEL: u32 = 0x0C;

    /// Host-to-BIO FIFO push registers (`TXF0..TXF3`).
    pub const SFR_TXF0: u32 = 0x10;
    pub const SFR_TXF1: u32 = 0x14;
    pub const SFR_TXF2: u32 = 0x18;
    pub const SFR_TXF3: u32 = 0x1C;

    /// BIO-to-Host FIFO pop registers (`RXF0..RXF3`).
    pub const SFR_RXF0: u32 = 0x20;
    pub const SFR_RXF1: u32 = 0x24;
    pub const SFR_RXF2: u32 = 0x28;
    pub const SFR_RXF3: u32 = 0x2C;

    /// SW event set/clear/status.
    pub const SFR_EVENT_SET: u32 = 0x38;
    pub const SFR_EVENT_CLR: u32 = 0x3C;
    pub const SFR_EVENT_STATUS: u32 = 0x40;

    /// External clock pin routing (`[3:0]=USE_EXTCLK`, `[23:4]=GPIO[3:0]`).
    pub const SFR_EXTCLOCK: u32 = 0x44;
    /// FIFO pointer reset (WO/ACR, `[3:0]` = FIFO 0..3).
    pub const SFR_FIFO_CLR: u32 = 0x48;

    /// Per-core quantum clock dividers (`[31:16]=div_int`, `[15:8]=div_frac`).
    pub const SFR_QDIV0: u32 = 0x50;
    pub const SFR_QDIV1: u32 = 0x54;
    pub const SFR_QDIV2: u32 = 0x58;
    pub const SFR_QDIV3: u32 = 0x5C;

    /// GPIO conditioning registers.
    pub const SFR_SYNC_BYPASS: u32 = 0x60;
    pub const SFR_IO_OE_INV: u32 = 0x64;
    pub const SFR_IO_O_INV: u32 = 0x68;
    pub const SFR_IO_I_INV: u32 = 0x6C;

    /// Interrupt routing.
    pub const SFR_IRQMASK_0: u32 = 0x70;
    pub const SFR_IRQMASK_1: u32 = 0x74;
    pub const SFR_IRQMASK_2: u32 = 0x78;
    pub const SFR_IRQMASK_3: u32 = 0x7C;
    pub const SFR_IRQ_EDGE: u32 = 0x80;

    /// BLEP-003: Unwired readback in `bio_bdma.sv:461-500` — DO NOT READ!
    pub const SFR_DBG_PADOUT_WO: u32 = 0x84;
    /// BLEP-003: Unwired readback in `bio_bdma.sv:461-500` — DO NOT READ!
    pub const SFR_DBG_PADOE_WO: u32 = 0x88;

    /// Core debug registers (RO, 13b): `[11:0]=dbg_pc`, `[12]=trap`.
    pub const SFR_DBG0: u32 = 0x90;
    pub const SFR_DBG1: u32 = 0x94;
    pub const SFR_DBG2: u32 = 0x98;
    pub const SFR_DBG3: u32 = 0x9C;

    /// BLEP-003: WRITE-ONLY AXI (`>= 0x6000_0000`) blocked-DMA gutter address.
    pub const SFR_MEM_GUTTER_WO: u32 = 0xA0;
    /// BLEP-003: WRITE-ONLY AHB (`0x4000_0000..0x5FFF_FFFF`) blocked-DMA gutter address.
    pub const SFR_PERI_GUTTER_WO: u32 = 0xA4;

    /// BLEP-003: WRITE-ONLY DMA range filter base/bounds pairs (20-bit page number / page count).
    pub const SFR_FILTER_BASE_0_WO: u32 = 0xE0;
    pub const SFR_FILTER_BOUNDS_0_WO: u32 = 0xE4;
    pub const SFR_FILTER_BASE_1_WO: u32 = 0xE8;
    pub const SFR_FILTER_BOUNDS_1_WO: u32 = 0xEC;
    pub const SFR_FILTER_BASE_2_WO: u32 = 0xF0;
    pub const SFR_FILTER_BOUNDS_2_WO: u32 = 0xF4;
    pub const SFR_FILTER_BASE_3_WO: u32 = 0xF8;
    pub const SFR_FILTER_BOUNDS_3_WO: u32 = 0xFC;

    /// Returns `true` if `reg_offset` (or any APB partial-decode alias `reg_offset & 0xFC`)
    /// maps to a write-only / missing-readback SFR per `BLEP-003`.
    #[inline(always)]
    pub const fn is_blep003_write_only(reg_offset: u32) -> bool {
        matches!(
            reg_offset & 0xFC,
            SFR_DBG_PADOUT_WO
                | SFR_DBG_PADOE_WO
                | SFR_MEM_GUTTER_WO
                | SFR_PERI_GUTTER_WO
                | SFR_FILTER_BASE_0_WO..=SFR_FILTER_BOUNDS_3_WO
        )
    }

    #[inline(always)]
    pub const fn filter_base_offset(window: usize) -> u32 {
        assert!(window < 4, "BIO filter window index out of bounds (0..4)");
        SFR_FILTER_BASE_0_WO + (window as u32) * 8
    }

    #[inline(always)]
    pub const fn filter_bounds_offset(window: usize) -> u32 {
        assert!(window < 4, "BIO filter window index out of bounds (0..4)");
        SFR_FILTER_BOUNDS_0_WO + (window as u32) * 8
    }

    #[inline(always)]
    pub const fn txf_offset(fifo: usize) -> u32 {
        assert!(fifo < 4, "BIO FIFO index out of bounds (0..4)");
        SFR_TXF0 + (fifo as u32) * 4
    }

    #[inline(always)]
    pub const fn rxf_offset(fifo: usize) -> u32 {
        assert!(fifo < 4, "BIO FIFO index out of bounds (0..4)");
        SFR_RXF0 + (fifo as u32) * 4
    }

    #[inline(always)]
    pub const fn qdiv_offset(core: usize) -> u32 {
        assert!(core < 4, "BIO core index out of bounds (0..4)");
        SFR_QDIV0 + (core as u32) * 4
    }

    #[inline(always)]
    pub const fn dbg_offset(core: usize) -> u32 {
        assert!(core < 4, "BIO core index out of bounds (0..4)");
        SFR_DBG0 + (core as u32) * 4
    }
}

/// Bitfield constants for `SFR_CONFIG` (`BIO_BDMA_BASE + 0x08`).
pub mod config_bits {
    /// BLEP-002: Disconnected in silicon (`bio_bdma.sv:1478`). Keep strictly 0.
    pub const DISABLE_FILTER_PERI: u32 = 1 << 6;
    /// BLEP-002: Disables BOTH mem AND peri DMA filters! MUST ALWAYS BE 0!
    pub const DISABLE_FILTER_MEM: u32 = 1 << 7;
    /// Combined forbidden mask (bits 7 and 6).
    pub const FORBIDDEN_FILTER_DISABLE_MASK: u32 = DISABLE_FILTER_MEM | DISABLE_FILTER_PERI;
    /// Clocking mode shift (`[9:8]`).
    pub const CLOCKING_MODE_SHIFT: u32 = 8;
}

/// AXI-Lite CDC clocking mode (`SFR_CONFIG[9:8]`, `bio_bdma.sv:200-205`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ClockingMode {
    /// `0b00`: Asynchronous (2-stage synchronizer, highest latency).
    Asynchronous = 0,
    /// `0b01`: Mechronous (1-stage synchronizer).
    Mechronous1 = 1,
    /// `0b10`: Mechronous (1-stage synchronizer).
    Mechronous2 = 2,
    /// `0b11`: Isochronous (edge-synced, 0 synchronizer stages — lowest latency, Baochip default).
    Isochronous = 3,
}

/// BIO core index (`0..=3`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum BioCore {
    Core0 = 0,
    Core1 = 1,
    Core2 = 2,
    Core3 = 3,
}

impl BioCore {
    pub const ALL: [BioCore; 4] = [BioCore::Core0, BioCore::Core1, BioCore::Core2, BioCore::Core3];

    #[inline]
    pub const fn index(self) -> usize {
        self as usize
    }

    #[inline]
    pub const fn bit(self) -> u32 {
        1u32 << (self as u32)
    }
}

/// BIO hardware FIFO channel (`0..=3`, corresponding to BIO registers `x16..x19`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum BioFifo {
    Fifo0 = 0,
    Fifo1 = 1,
    Fifo2 = 2,
    Fifo3 = 3,
}

impl BioFifo {
    pub const ALL: [BioFifo; 4] = [BioFifo::Fifo0, BioFifo::Fifo1, BioFifo::Fifo2, BioFifo::Fifo3];

    #[inline]
    pub const fn index(self) -> usize {
        self as usize
    }

    #[inline]
    pub const fn bit(self) -> u32 {
        1u32 << (self as u32)
    }
}

/// Low-level register & IMEM access bus trait.
///
/// Implemented by [`MmioBioBus`] for real Baochip-1x silicon and by mock backends in host tests.
pub trait BioBus {
    /// Volatile 32-bit read of a BIO-BDMA SFR at byte `offset` (`0x00..=0xFC`).
    ///
    /// Callers MUST NOT read `BLEP-003` write-only registers (`offset::is_blep003_write_only`).
    fn read_sfr(&self, reg_offset: u32) -> u32;

    /// Volatile 32-bit write to a BIO-BDMA SFR at byte `offset` (`0x00..=0xFC`).
    fn write_sfr(&mut self, reg_offset: u32, value: u32);

    /// Volatile 32-bit read of word `word_idx` (`0..1024`) in `core`'s 4 KiB IMEM.
    fn read_imem_word(&self, core: BioCore, word_idx: usize) -> u32;

    /// Volatile 32-bit write of word `word_idx` (`0..1024`) in `core`'s 4 KiB IMEM.
    ///
    /// Per `bio_bdma.sv:1760`, only full 32-bit writes are valid (`ram_wr_mask = 4'b1111`),
    /// and the target core MUST be halted (`en_sync[core] == 0`).
    fn write_imem_word(&mut self, core: BioCore, word_idx: usize, value: u32);

    /// Memory ordering barrier after programming DMA windows or before starting cores.
    fn fence(&self);
}

/// Hardware MMIO backend targeting Baochip-1x silicon (`BIO_BDMA_BASE = 0x5012_4000`).
///
/// Intentionally neither `Copy`, `Clone`, nor `Sync` (`PhantomData<*mut u32>`, `BIO-44-M1`) so
/// exclusive hardware ownership enforced by [`MmioBioBus::new_silicon`] and [`crate::BioController`]
/// cannot be duplicated or shared across concurrent contexts without external synchronization.
///
/// ```compile_fail
/// use bao1x_bio_loader::MmioBioBus;
/// fn assert_sync<T: Sync>() {}
/// assert_sync::<MmioBioBus>();
/// ```
#[derive(Debug)]
pub struct MmioBioBus {
    sfr_base: usize,
    imem_bases: [usize; 4],
    _not_sync: PhantomData<*mut u32>,
}

// SAFETY: `MmioBioBus` owns exclusive MMIO access to fixed Baochip-1x BIO-BDMA registers and may
// be moved across execution contexts; `!Sync` prevents unsynchronized shared `&MmioBioBus` aliasing.
unsafe impl Send for MmioBioBus {}

// Compile-time verification that silicon MMIO bases are 4-byte aligned and non-overflowing.
const _: () = {
    assert!((BIO_BDMA_BASE & 3) == 0);
    assert!((BIO_BDMA_BASE as usize).checked_add(0xFF).is_some());
    let mut i = 0;
    while i < 4 {
        assert!((BIO_IMEM_BASES[i] & 3) == 0);
        assert!(
            (BIO_IMEM_BASES[i] as usize)
                .checked_add(BIO_IMEM_BYTES - 1)
                .is_some()
        );
        i += 1;
    }
};

impl MmioBioBus {
    /// Construct the standard Baochip-1x physical MMIO backend.
    ///
    /// # Safety
    /// Caller must ensure exclusive ownership of BIO-BDMA MMIO (`0x5012_4000..0x5012_8FFF`)
    /// and that these physical addresses are validly mapped (identity-mapped in bare-metal/Sv32).
    #[inline]
    pub const unsafe fn new_silicon() -> Self {
        Self {
            sfr_base: BIO_BDMA_BASE as usize,
            imem_bases: [
                BIO_IMEM_BASES[0] as usize,
                BIO_IMEM_BASES[1] as usize,
                BIO_IMEM_BASES[2] as usize,
                BIO_IMEM_BASES[3] as usize,
            ],
            _not_sync: PhantomData,
        }
    }

    /// Construct an MMIO backend with custom mapped virtual base addresses (e.g., under Xous).
    ///
    /// Validates 4-byte alignment and non-overflow across the decoded SFR (`0x00..=0xFF`) and
    /// IMEM (`0..BIO_IMEM_BYTES`) windows once at construction (`BIO-44-M1` / `Neon #40 Rank 3`)
    /// so hot MMIO reads/writes fold to a single `lw`/`sw` with zero branch/call overhead.
    ///
    /// # Safety
    /// `sfr_base` must point to a valid, 4-byte-aligned 4 KiB BIO-BDMA mapping and each
    /// `imem_bases[i]` must point to a valid, 4-byte-aligned 4 KiB `IMEM{i}` mapping.
    #[inline]
    pub const unsafe fn from_raw_bases(sfr_base: usize, imem_bases: [usize; 4]) -> Self {
        assert!(
            (sfr_base & 3) == 0,
            "BIO SFR base address must be 4-byte aligned"
        );
        assert!(
            sfr_base.checked_add(0xFF).is_some(),
            "BIO SFR address overflow"
        );
        let mut i = 0;
        while i < 4 {
            assert!(
                (imem_bases[i] & 3) == 0,
                "BIO IMEM base address must be 4-byte aligned"
            );
            assert!(
                imem_bases[i].checked_add(BIO_IMEM_BYTES - 1).is_some(),
                "BIO IMEM address overflow"
            );
            i += 1;
        }
        Self {
            sfr_base,
            imem_bases,
            _not_sync: PhantomData,
        }
    }

    #[inline(always)]
    fn sfr_ptr(&self, reg_offset: u32) -> *mut u32 {
        // `new_silicon()` / `from_raw_bases()` already verified 4-byte alignment and non-overflow
        // for the full 256-byte decoded SFR window (`0x00..=0xFF`).
        debug_assert!((self.sfr_base & 3) == 0);
        debug_assert!(self.sfr_base.checked_add(reg_offset as usize).is_some());
        // MED-1: Restrict to the 256-byte decoded SFR window (`0x00..0x100`) so APB
        // partial-decode aliases (`0x108`, `0x1E0`, etc.) can never bypass BLEP-002/003 guards.
        // Constant-folded to 0 instructions for every constant / `offset::*_offset()` call.
        assert!(
            reg_offset < 0x100 && (reg_offset & 3) == 0,
            "BIO SFR offset out of bounds (< 0x100) or unaligned"
        );
        self.sfr_base.wrapping_add(reg_offset as usize) as *mut u32
    }

    #[inline(always)]
    fn imem_ptr(&self, core: BioCore, word_idx: usize) -> *mut u32 {
        assert!(word_idx < BIO_IMEM_WORDS, "BIO IMEM word index out of bounds");
        let base = self.imem_bases[core.index()];
        debug_assert!((base & 3) == 0);
        debug_assert!(base.checked_add(word_idx << 2).is_some());
        base.wrapping_add(word_idx << 2) as *mut u32
    }
}

/// Shared I/O and memory ordering barrier (`fence iorw, iorw` on `riscv32`) for uncached
/// BIO-BDMA MMIO and `IFRAM0` mailbox accesses.
#[inline(always)]
pub(crate) fn io_fence() {
    compiler_fence(Ordering::SeqCst);
    #[cfg(target_arch = "riscv32")]
    // SAFETY: Orders uncached MMIO/IFRAM0 volatile loads/stores on VexRiscv.
    unsafe {
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
    }
}

impl BioBus for MmioBioBus {
    #[inline(always)]
    fn read_sfr(&self, reg_offset: u32) -> u32 {
        assert!(
            !offset::is_blep003_write_only(reg_offset),
            "BLEP-003: reading write-only BIO DMA filter SFR"
        );
        let ptr = self.sfr_ptr(reg_offset);
        // SAFETY: `sfr_ptr` checks 4-byte alignment and `< 0x100`; caller guaranteed valid mapping.
        unsafe { core::ptr::read_volatile(ptr) }
    }

    #[inline(always)]
    fn write_sfr(&mut self, reg_offset: u32, value: u32) {
        let ptr = self.sfr_ptr(reg_offset);
        if reg_offset == offset::SFR_CONFIG {
            assert!(
                (value & config_bits::FORBIDDEN_FILTER_DISABLE_MASK) == 0,
                "BLEP-002: refusing to write SFR_CONFIG with DISABLE_FILTER_MEM/PERI (bits 7/6)"
            );
            assert!(
                (value & !0x3FF) == 0,
                "SFR_CONFIG reserved high bits (value & !0x3FF != 0) forbidden"
            );
        }
        // SAFETY: `sfr_ptr` checks 4-byte alignment and `< 0x100`; caller guaranteed valid mapping.
        unsafe { core::ptr::write_volatile(ptr, value) }
    }

    #[inline(always)]
    fn read_imem_word(&self, core: BioCore, word_idx: usize) -> u32 {
        // SAFETY: `imem_ptr` checks `word_idx < BIO_IMEM_WORDS`; caller guaranteed valid IMEM mapping.
        unsafe { core::ptr::read_volatile(self.imem_ptr(core, word_idx)) }
    }

    #[inline(always)]
    fn write_imem_word(&mut self, core: BioCore, word_idx: usize, value: u32) {
        // SAFETY: `imem_ptr` checks `word_idx < BIO_IMEM_WORDS`; caller guaranteed valid IMEM mapping.
        unsafe { core::ptr::write_volatile(self.imem_ptr(core, word_idx), value) }
    }

    #[inline(always)]
    fn fence(&self) {
        io_fence();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "BLEP-002")]
    fn mmio_bus_blocks_sfr_config_disable_filter_mem() {
        let mut backing = [0u32; 1024];
        let mut bus = unsafe {
            MmioBioBus::from_raw_bases(backing.as_mut_ptr() as usize, [0; 4])
        };
        bus.write_sfr(offset::SFR_CONFIG, config_bits::DISABLE_FILTER_MEM);
    }

    #[test]
    #[should_panic(expected = "BLEP-002")]
    fn mmio_bus_blocks_sfr_config_disable_filter_peri() {
        let mut backing = [0u32; 1024];
        let mut bus = unsafe {
            MmioBioBus::from_raw_bases(backing.as_mut_ptr() as usize, [0; 4])
        };
        bus.write_sfr(offset::SFR_CONFIG, config_bits::DISABLE_FILTER_PERI);
    }

    #[test]
    fn mmio_bus_allows_safe_sfr_config_write() {
        let mut backing = [0u32; 1024];
        let mut bus = unsafe {
            MmioBioBus::from_raw_bases(backing.as_mut_ptr() as usize, [0; 4])
        };
        let safe_val = 0x3 << config_bits::CLOCKING_MODE_SHIFT;
        bus.write_sfr(offset::SFR_CONFIG, safe_val);
        assert_eq!(backing[(offset::SFR_CONFIG / 4) as usize], safe_val);
    }

    #[test]
    #[should_panic(expected = "out of bounds")]
    fn mmio_bus_rejects_sfr_config_apb_alias_0x108() {
        let mut backing = [0u32; 1024];
        let mut bus = unsafe {
            MmioBioBus::from_raw_bases(backing.as_mut_ptr() as usize, [0; 4])
        };
        bus.write_sfr(0x108, config_bits::DISABLE_FILTER_MEM);
    }

    #[test]
    #[should_panic(expected = "BLEP-003")]
    fn mmio_bus_rejects_filter_apb_alias_read_0x1e0() {
        let mut backing = [0u32; 1024];
        let bus = unsafe {
            MmioBioBus::from_raw_bases(backing.as_mut_ptr() as usize, [0; 4])
        };
        let _ = bus.read_sfr(0x1E0);
    }

    #[test]
    #[should_panic(expected = "out of bounds")]
    fn mmio_bus_rejects_apb_alias_read_0x108() {
        let mut backing = [0u32; 1024];
        let bus = unsafe {
            MmioBioBus::from_raw_bases(backing.as_mut_ptr() as usize, [0; 4])
        };
        let _ = bus.read_sfr(0x108);
    }

    #[test]
    fn blep003_write_only_detects_apb_aliases() {
        assert!(offset::is_blep003_write_only(offset::SFR_FILTER_BASE_0_WO));
        assert!(offset::is_blep003_write_only(0x1E0));
        assert!(offset::is_blep003_write_only(0x1FC));
        assert!(offset::is_blep003_write_only(0x1A0));
        assert!(offset::is_blep003_write_only(0x1A4));
        assert!(offset::is_blep003_write_only(0x184));
        assert!(offset::is_blep003_write_only(0x188));
        assert!(!offset::is_blep003_write_only(offset::SFR_CONFIG));
        assert!(!offset::is_blep003_write_only(0x108));
        assert!(!offset::is_blep003_write_only(offset::SFR_DBG0));
    }

    #[test]
    fn mmio_bus_is_send() {
        fn assert_send<T: Send>() {}
        assert_send::<MmioBioBus>();
    }

    #[test]
    #[should_panic(expected = "4-byte aligned")]
    fn mmio_bus_rejects_unaligned_sfr_base() {
        let bus = unsafe { MmioBioBus::from_raw_bases(0x5012_4002, [0; 4]) };
        let _ = bus.sfr_ptr(offset::SFR_CFGINFO);
    }

    #[test]
    #[should_panic(expected = "overflow")]
    fn mmio_bus_rejects_sfr_base_overflow() {
        let bus = unsafe { MmioBioBus::from_raw_bases(usize::MAX - 3, [0; 4]) };
        let _ = bus.sfr_ptr(offset::SFR_CFGINFO);
    }

    #[test]
    #[should_panic(expected = "4-byte aligned")]
    fn mmio_bus_rejects_unaligned_imem_base() {
        let bus = unsafe { MmioBioBus::from_raw_bases(0, [0x5012_5002, 0, 0, 0]) };
        let _ = bus.imem_ptr(BioCore::Core0, 0);
    }

    #[test]
    #[should_panic(expected = "overflow")]
    fn mmio_bus_rejects_imem_base_overflow() {
        let bus = unsafe { MmioBioBus::from_raw_bases(0, [usize::MAX - 3, 0, 0, 0]) };
        let _ = bus.imem_ptr(BioCore::Core0, 1);
    }

    #[test]
    #[should_panic(expected = "reserved high bits")]
    fn mmio_bus_rejects_sfr_config_reserved_high_bits() {
        let mut backing = [0u32; 1024];
        let mut bus = unsafe {
            MmioBioBus::from_raw_bases(backing.as_mut_ptr() as usize, [0; 4])
        };
        bus.write_sfr(offset::SFR_CONFIG, 0x400);
    }

    #[test]
    #[should_panic(expected = "out of bounds")]
    fn offset_helpers_reject_out_of_bounds_indices() {
        let _ = offset::filter_base_offset(4);
    }
}
