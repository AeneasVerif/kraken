//! Ground-truth safe read-only hardware register & CSR definitions for Baochip-1x (`bao1x` / Dabao).
//!
//! Every address, CSR ID, and bitfield is verified directly against:
//! - `baochip-1x/VexRiscv/VexRiscv_CramSoC.v` & `GenCramSoC.scala`
//! - `baochip-1x/rtl/modules/sysctrl/rtl/{sysctrl.sv, freqmeter.sv}`
//! - `baochip-1x/rtl/modules/bio_bdma/rtl/bio_bdma.sv`
//! - `baochip-1x/rtl/modules/ao/rtl/ao_sysctrl.sv`
//! - `xous-core/utralib/src/generated/bao1x.rs`
//! - `docs/telemetry/STATUS_REGISTERS.md` & `docs/errata/BAO1X_ERRATA_AND_ISSUES.md`
//!
//! # Hard Safety Rules (Non-Negotiable)
//! - NEVER read `RRC` (`0x4000_0000..0x4001_0000`) — reading `RRC_CR` bricks Dabao!
//! - NEVER read `EVC` (`0x4004_4000..0x4004_5000`) — tamper / OWC routing!
//! - NEVER read `BLEP-003` write-only BIO SFRs (`0x5012_4084/88/A0/A4/E0..FC`) or destructive
//!   BIO FIFO pop registers (`0x5012_4020..2C`, `0x5012_9000..D000`)!
//! - NEVER read clock-gated `QFC` (`0x4001_0000..0x4001_1000`), `SCE`/`TRNG`
//!   (`0x4002_0000..0x4004_0000`), RRAM `boot0`/`boot1` (`0x6000_0000..0x6006_0000`),
//!   RRAM OWC/ACL/Slots/IFR (`0x603D_A000..0x6040_0400`), or AORAM erratum words
//!   (`0x5030_0000..20`, `0x5030_2000..20`)!

// ===========================================================================
// 1. VexRiscv Verified Safe Read-Only CSRs (`VexRiscv_CramSoC.v`)
// ===========================================================================
// Note: `mhpmcounter3..31` (0xB03..0xB1F) DO NOT EXIST on Baochip-1x VexRiscv
// and trap with Illegal Instruction (mcause = 2).

pub const CSR_MCYCLE: u16 = 0xB00;
pub const CSR_MINSTRET: u16 = 0xB02;
pub const CSR_MCYCLEH: u16 = 0xB80;
pub const CSR_MINSTRETH: u16 = 0xB82;
/// Custom VexRiscv `DBusCachedPlugin(csrInfo = true)`:
/// `[12:0]` = way size in bytes (4096), `[25:20]` = cache line size in bytes (32).
pub const CSR_DCACHE_INFO: u16 = 0xCC0;

/// Returns `true` if `csr` is a verified-present, side-effect-free VexRiscv telemetry CSR.
/// Excludes `satp`, `mtvec`, `mepc`, `stvec`, `mscratch`, `sscratch`, `mtval`, `stval`
/// (which could leak memory addresses / ASLR / stack layout) and absent `mhpmcounter3..31`.
#[inline]
pub const fn is_csr_whitelisted(csr: u16) -> bool {
    matches!(
        csr,
        CSR_MCYCLE | CSR_MINSTRET | CSR_MCYCLEH | CSR_MINSTRETH | CSR_DCACHE_INFO
    )
}

// ===========================================================================
// 2. SYSCTRL / CGU / RCU (`0x4004_0000`, `sysctrl.sv:819-887`)
// ===========================================================================
pub const HW_SYSCTRL_BASE: usize = 0x4004_0000;

pub const CGU_SEL0: usize = HW_SYSCTRL_BASE + 0x010;
pub const CGU_FD_FCLK: usize = HW_SYSCTRL_BASE + 0x014;
pub const CGU_FD_ACLK: usize = HW_SYSCTRL_BASE + 0x018;
pub const CGU_FD_PCLK: usize = HW_SYSCTRL_BASE + 0x024;
pub const CGU_SEL1: usize = HW_SYSCTRL_BASE + 0x030;
/// `[31:16]` = `FCLK`, `[15:0]` = `CLKPKE` (`sysctrl.sv:650,849`).
pub const CGU_FSFREQ0: usize = HW_SYSCTRL_BASE + 0x040;
/// `[31:16]` = `PLL0`, `[15:0]` = `PLL1`.
pub const CGU_FSFREQ3: usize = HW_SYSCTRL_BASE + 0x04C;
/// `[15:0]` reference interval (`48` when on 48 MHz XTAL).
pub const CGU_FSCR: usize = HW_SYSCTRL_BASE + 0x054;
pub const CGU_ICLKGR: usize = HW_SYSCTRL_BASE + 0x068;
/// Reset source flags (`[8:0]` valid; ignore `[15:9]`).
pub const RCU_SRCFR: usize = HW_SYSCTRL_BASE + 0x088;

pub const CGU_ICLKGR_UDC_BIT: u32 = 1 << 4;
pub const CGU_ICLKGR_BIO_BDMA_BIT: u32 = 1 << 7;

// ===========================================================================
// 3. ARM CMSDK APB Watchdog (`0x4004_1000`, `bao1x-hal/src/wdt.rs`)
// ===========================================================================
pub const HW_WDT_BASE: usize = 0x4004_1000;

pub const WDT_VALUE: usize = HW_WDT_BASE + 0x004;

// ===========================================================================
// 4. PMU / AO_SYSCTRL (`0x4006_0000`)
// ===========================================================================
pub const HW_AO_SYSCTRL_BASE: usize = 0x4006_0000;

pub const PMU_CR: usize = HW_AO_SYSCTRL_BASE + 0x010;
pub const PMU_TRM0: usize = HW_AO_SYSCTRL_BASE + 0x020;
pub const PMU_SR: usize = HW_AO_SYSCTRL_BASE + 0x038;
pub const PMU_FR: usize = HW_AO_SYSCTRL_BASE + 0x03C;

// ===========================================================================
// 5. BIO-BDMA Safe Read-Only Status (`0x5012_4000`, `bio_bdma.sv:465-560`)
// ===========================================================================
pub const HW_BIO_BDMA_BASE: usize = 0x5012_4000;

pub const BIO_SFR_CTRL: usize = HW_BIO_BDMA_BASE + 0x000;
pub const BIO_SFR_CONFIG: usize = HW_BIO_BDMA_BASE + 0x008;

/// `SFR_CONFIG[7]` (`BLEP-002` disables BOTH mem and peri filters!).
pub const BIO_CONFIG_DISABLE_FILTER_MEM_BIT: u32 = 1 << 7;

// ===========================================================================
// 6. Corigine USB 2.0 HS UDC Safe Read-Only Status (`0x5020_2400`)
// ===========================================================================
pub const HW_USB_DEV_BASE: usize = 0x5020_2400;

pub const USB_PORTSC: usize = HW_USB_DEV_BASE + 0x030;

// ===========================================================================
// 7. LiteX TickTimer (`0xE001_B000`)
// ===========================================================================
pub const HW_TICKTIMER_BASE: usize = 0xE001_B000;

pub const TICKTIMER_TIME1: usize = HW_TICKTIMER_BASE + 0x004;
pub const TICKTIMER_TIME0: usize = HW_TICKTIMER_BASE + 0x008;

// ===========================================================================
// 8. Strict Whitelist & Forbidden Region Guards
// ===========================================================================

/// Forbidden physical address regions (NON-NEGOTIABLE).
pub const FORBIDDEN_RRC_START: usize = 0x4000_0000;
pub const FORBIDDEN_RRC_END: usize = 0x4001_0000;

pub const FORBIDDEN_QFC_START: usize = 0x4001_0000;
pub const FORBIDDEN_QFC_END: usize = 0x4001_1000;

pub const FORBIDDEN_SCE_START: usize = 0x4002_0000;
pub const FORBIDDEN_SCE_END: usize = 0x4004_0000;

pub const FORBIDDEN_EVC_START: usize = 0x4004_4000;
pub const FORBIDDEN_EVC_END: usize = 0x4004_5000;

pub const FORBIDDEN_AORAM0_ERRATUM_START: usize = 0x5030_0000;
pub const FORBIDDEN_AORAM0_ERRATUM_END: usize = 0x5030_0020;
pub const FORBIDDEN_AORAM1_ERRATUM_START: usize = 0x5030_2000;
pub const FORBIDDEN_AORAM1_ERRATUM_END: usize = 0x5030_2020;

pub const FORBIDDEN_RRAM_BOOT_START: usize = 0x6000_0000;
pub const FORBIDDEN_RRAM_BOOT_END: usize = 0x6006_0000;

pub const FORBIDDEN_RRAM_SEC_START: usize = 0x603D_A000;
pub const FORBIDDEN_RRAM_SEC_END: usize = 0x6040_0400;

/// Exact `BLEP-003` write-only BIO SFR addresses (reading returns garbage/UB).
pub const BLEP_003_WO_BIO_ADDRS: [usize; 12] = [
    HW_BIO_BDMA_BASE + 0x084, // SFR_DBG_PADOUT
    HW_BIO_BDMA_BASE + 0x088, // SFR_DBG_PADOE
    HW_BIO_BDMA_BASE + 0x0A0, // SFR_MEM_GUTTER
    HW_BIO_BDMA_BASE + 0x0A4, // SFR_PERI_GUTTER
    HW_BIO_BDMA_BASE + 0x0E0, // SFR_FILTER_BASE_0
    HW_BIO_BDMA_BASE + 0x0E4, // SFR_FILTER_BOUNDS_0
    HW_BIO_BDMA_BASE + 0x0E8, // SFR_FILTER_BASE_1
    HW_BIO_BDMA_BASE + 0x0EC, // SFR_FILTER_BOUNDS_1
    HW_BIO_BDMA_BASE + 0x0F0, // SFR_FILTER_BASE_2
    HW_BIO_BDMA_BASE + 0x0F4, // SFR_FILTER_BOUNDS_2
    HW_BIO_BDMA_BASE + 0x0F8, // SFR_FILTER_BASE_3
    HW_BIO_BDMA_BASE + 0x0FC, // SFR_FILTER_BOUNDS_3
];

/// Exhaustive single-source whitelist of passive read-only MMIO registers sampled by `sample_hardware()`.
pub const WHITELISTED_RO_MMIO_ADDRS: [usize; 19] = [
    // SYSCTRL / CGU / RCU (10)
    CGU_SEL0,
    CGU_FD_FCLK,
    CGU_FD_ACLK,
    CGU_FD_PCLK,
    CGU_SEL1,
    CGU_FSFREQ0,
    CGU_FSFREQ3,
    CGU_FSCR,
    CGU_ICLKGR,
    RCU_SRCFR,
    // WDT (1)
    WDT_VALUE,
    // PMU (4)
    PMU_CR,
    PMU_TRM0,
    PMU_SR,
    PMU_FR,
    // BIO-BDMA safe RO (1)
    BIO_SFR_CTRL,
    // Corigine USB-HS safe RO (1)
    USB_PORTSC,
    // TickTimer (2)
    TICKTIMER_TIME1,
    TICKTIMER_TIME0,
];

#[inline]
const fn contains_addr(table: &[usize], addr: usize) -> bool {
    let mut i = 0;
    while i < table.len() {
        if table[i] == addr {
            return true;
        }
        i += 1;
    }
    false
}

/// Returns `true` if `addr` is in the strict passive read-only MMIO telemetry whitelist.
#[inline]
pub const fn is_mmio_whitelisted(addr: usize) -> bool {
    contains_addr(&WHITELISTED_RO_MMIO_ADDRS, addr)
}

/// Returns `true` if `addr` falls in ANY forbidden / bricking / destructive / `BLEP-003` region.
#[inline]
pub const fn is_mmio_forbidden(addr: usize) -> bool {
    // 1. RRC (0x4000_0000..0x4001_0000) — BRICKS CHIP!
    if addr >= FORBIDDEN_RRC_START && addr < FORBIDDEN_RRC_END {
        return true;
    }
    // 2. QFC (clock-gated / unbonded on Dabao)
    if addr >= FORBIDDEN_QFC_START && addr < FORBIDDEN_QFC_END {
        return true;
    }
    // 3. SCE / TRNG / SCERAM (secret crypto material)
    if addr >= FORBIDDEN_SCE_START && addr < FORBIDDEN_SCE_END {
        return true;
    }
    // 4. EVC (tamper / OWC event routing)
    if addr >= FORBIDDEN_EVC_START && addr < FORBIDDEN_EVC_END {
        return true;
    }
    // 5. BLEP-003 write-only BIO SFRs (single-sourced from `BLEP_003_WO_BIO_ADDRS` across all 4 bytes
    //    of each 32-bit word) + destructive FIFO pop registers.
    if contains_addr(&BLEP_003_WO_BIO_ADDRS, addr & !3)
        || matches!(addr, 0x5012_4020..=0x5012_402F | 0x5012_9000..=0x5012_CFFF)
    {
        return true;
    }
    // 6. Corigine USB DMA pointer registers (privacy/layout leak)
    if matches!(
        addr,
        0x5020_2428..=0x5020_242F | 0x5020_2510..=0x5020_251F
    ) {
        return true;
    }
    // 7. AORAM soft-reset erratum words
    if (addr >= FORBIDDEN_AORAM0_ERRATUM_START && addr < FORBIDDEN_AORAM0_ERRATUM_END)
        || (addr >= FORBIDDEN_AORAM1_ERRATUM_START && addr < FORBIDDEN_AORAM1_ERRATUM_END)
    {
        return true;
    }
    // 8. RRAM boot0/boot1 + OWC/ACL/Slots/IFR
    if (addr >= FORBIDDEN_RRAM_BOOT_START && addr < FORBIDDEN_RRAM_BOOT_END)
        || (addr >= FORBIDDEN_RRAM_SEC_START && addr < FORBIDDEN_RRAM_SEC_END)
    {
        return true;
    }
    false
}

/// Compile-time anti-brick disjointness proof: every entry in [`WHITELISTED_RO_MMIO_ADDRS`]
/// is strictly non-forbidden and 4-byte aligned.
const _: () = {
    let mut i = 0;
    while i < WHITELISTED_RO_MMIO_ADDRS.len() {
        let a = WHITELISTED_RO_MMIO_ADDRS[i];
        assert!(!is_mmio_forbidden(a), "whitelisted MMIO address is forbidden");
        assert!((a & 3) == 0, "whitelisted MMIO address must be 4-byte aligned");
        i += 1;
    }
};
