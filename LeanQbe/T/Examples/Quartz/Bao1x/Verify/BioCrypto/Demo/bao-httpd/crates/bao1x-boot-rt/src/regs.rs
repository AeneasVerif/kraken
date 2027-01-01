//! Ground-truth Baochip-1x MMIO register definitions verified directly against
//! `xous-core/utralib/src/generated/bao1x.rs`, `bao1x-hal/src/{wdt,clocks,iox,buram,usb/utra}.rs`,
//! and `dabao-sdk/src/bao1x/hardware_regs/`.
//!
//! ANTI-BRICK INVARIANT:
//!   This module intentionally defines ZERO constants inside forbidden regions:
//!   - RRC (`0x4000_0000..0x4000_FFFF`, reading `RRC_CR` can brick the chip; `0xF0` wipes all RRAM)
//!   - EVC (`0x4004_4000..0x4004_4FFF`, tamper / OWC routing)
//!   - RRAM boot0/boot1 (`0x6000_0000..0x6005_FFFF`)
//!   - RRAM OWC/ACL/Slots/IFR (`0x603D_A000..0x6040_03FF`)
//!   - AORAM soft-reset erratum banks (`0x5030_0000..0x5030_001F`, `0x5030_2000..0x5030_201F`)

// ---------------------------------------------------------------------------
// SYSCTRL / CGU (`0x4004_0000`, utralib/src/generated/bao1x.rs:2735-2850)
// ---------------------------------------------------------------------------
pub const HW_SYSCTRL_BASE: usize = 0x4004_0000;

pub const SYSCTRL_SFR_CGUSEC: usize = HW_SYSCTRL_BASE + 0 * 4;
pub const SYSCTRL_SFR_CGUSEL0: usize = HW_SYSCTRL_BASE + 4 * 4;
pub const SYSCTRL_SFR_CGUFD_FCLK: usize = HW_SYSCTRL_BASE + 5 * 4;
pub const SYSCTRL_SFR_CGUFD_ACLK: usize = HW_SYSCTRL_BASE + 6 * 4;
pub const SYSCTRL_SFR_CGUFD_HCLK: usize = HW_SYSCTRL_BASE + 7 * 4;
pub const SYSCTRL_SFR_CGUFD_ICLK: usize = HW_SYSCTRL_BASE + 8 * 4;
pub const SYSCTRL_SFR_CGUFD_PCLK: usize = HW_SYSCTRL_BASE + 9 * 4;
pub const SYSCTRL_SFR_CGUSET: usize = HW_SYSCTRL_BASE + 11 * 4;
pub const SYSCTRL_SFR_CGUSEL1: usize = HW_SYSCTRL_BASE + 12 * 4;
pub const SYSCTRL_SFR_CGUFDPKE: usize = HW_SYSCTRL_BASE + 13 * 4;
pub const SYSCTRL_SFR_CGUFDPER: usize = HW_SYSCTRL_BASE + 15 * 4;
pub const SYSCTRL_SFR_CGUFSSR_FSFREQ0: usize = HW_SYSCTRL_BASE + 16 * 4; // +0x40: fclk[31:16], pke[15:0]
pub const SYSCTRL_SFR_CGUFSSR_FSFREQ3: usize = HW_SYSCTRL_BASE + 19 * 4; // +0x4C: pll0[31:16], pll1[15:0]
pub const SYSCTRL_SFR_CGUFSVLD: usize = HW_SYSCTRL_BASE + 20 * 4;
pub const SYSCTRL_SFR_CGUFSCR: usize = HW_SYSCTRL_BASE + 21 * 4;
pub const SYSCTRL_SFR_ACLKGR: usize = HW_SYSCTRL_BASE + 24 * 4;
pub const SYSCTRL_SFR_HCLKGR: usize = HW_SYSCTRL_BASE + 25 * 4;
pub const SYSCTRL_SFR_ICLKGR: usize = HW_SYSCTRL_BASE + 26 * 4;
pub const SYSCTRL_SFR_PCLKGR: usize = HW_SYSCTRL_BASE + 27 * 4;
/// `SYSCTRL_SFR_ICLKGR` bit 4 (`0x10`): Corigine USB 2.0 HS UDC clock gate.
pub const ICLKGR_UDC_BIT: u32 = 1 << 4;
/// `SYSCTRL_SFR_ICLKGR` bit 7 (`0x80`): BIO-BDMA clock gate.
pub const ICLKGR_BIO_BIT: u32 = 1 << 7;
/// Full SoC software reset: write `0x0000_55AA` (`clocks.rs:606`, `boot1/src/repl.rs:136`).
pub const SYSCTRL_SFR_RCURST0: usize = HW_SYSCTRL_BASE + 32 * 4; // 0x4004_0080
pub const SYSCTRL_SFR_RCUSRCFR: usize = HW_SYSCTRL_BASE + 34 * 4; // 0x4004_0088
pub const SYSCTRL_SFR_IPCARIPFLOW: usize = HW_SYSCTRL_BASE + 36 * 4;
pub const SYSCTRL_SFR_IPCEN: usize = HW_SYSCTRL_BASE + 37 * 4;
pub const SYSCTRL_SFR_IPCLPEN: usize = HW_SYSCTRL_BASE + 38 * 4;
pub const SYSCTRL_SFR_IPCPLLMN: usize = HW_SYSCTRL_BASE + 40 * 4;
pub const SYSCTRL_SFR_IPCPLLF: usize = HW_SYSCTRL_BASE + 41 * 4;
pub const SYSCTRL_SFR_IPCPLLQ: usize = HW_SYSCTRL_BASE + 42 * 4;
pub const SYSCTRL_SFR_IPCCR: usize = HW_SYSCTRL_BASE + 43 * 4;

pub const RCURST_MAGIC: u32 = 0x0000_55AA;
pub const CGUSET_COMMIT: u32 = 0x32;
pub const IPCARIPFLOW_PLL_COMMIT: u32 = 0x32;
pub const IPCARIPFLOW_PMU_COMMIT: u32 = 0x57;

// ---------------------------------------------------------------------------
// Watchdog Timer — ARM CMSDK APB Watchdog (`0x4004_1000`, wdt.rs / pmu.h)
// ---------------------------------------------------------------------------
pub const HW_WDT_BASE: usize = 0x4004_1000;

pub const WDT_LOAD: usize = HW_WDT_BASE + 0x000;
pub const WDT_VALUE: usize = HW_WDT_BASE + 0x004;
pub const WDT_CONTROL: usize = HW_WDT_BASE + 0x008;
pub const WDT_INTCLR: usize = HW_WDT_BASE + 0x00C;
pub const WDT_RAWINTSTAT: usize = HW_WDT_BASE + 0x010;
pub const WDT_LOCK: usize = HW_WDT_BASE + 0xC00; // 0x4004_1C00

pub const WDT_LOCK_MAGIC: u32 = 0x1ACC_E551;
pub const WDT_LOCK_CLOSE: u32 = 0x0000_0000;
/// Exact hardware magic required by Baochip-1x WDT `INTCLR` (other values are silently ignored!).
pub const WDT_FEED_MAGIC: u32 = 0x5A;
/// CONTROL[0] = INTEN (enables down-counter), CONTROL[1] = RESEN (WDOGRES on 2nd expiry).
pub const WDT_CONTROL_ENABLE_RESET: u32 = 0b11;

// ---------------------------------------------------------------------------
// DUART — Debug UART (`0x4004_2000`, utralib:2600-2616)
// ---------------------------------------------------------------------------
pub const HW_DUART_BASE: usize = 0x4004_2000;
pub const DUART_SFR_TXD: usize = HW_DUART_BASE + 0 * 4;
pub const DUART_SFR_CR: usize = HW_DUART_BASE + 1 * 4;
pub const DUART_SFR_SR: usize = HW_DUART_BASE + 2 * 4;
pub const DUART_SFR_ETUC: usize = HW_DUART_BASE + 3 * 4;

// ---------------------------------------------------------------------------
// RBIST_WRP — SRAM Voltage Trim Wrapper (`0x4004_5000`, utralib:2618-2631)
// ---------------------------------------------------------------------------
pub const HW_RBIST_WRP_BASE: usize = 0x4004_5000;
pub const RBIST_SFRCR_TRM: usize = HW_RBIST_WRP_BASE + 0 * 4;
pub const RBIST_SFRSR_TRM: usize = HW_RBIST_WRP_BASE + 1 * 4;
pub const RBIST_SFRAR_TRM: usize = HW_RBIST_WRP_BASE + 2 * 4;
pub const RBIST_COMMIT_MAGIC: u32 = 0x5A;

// ---------------------------------------------------------------------------
// AO_SYSCTRL (`0x4006_0000`, utralib:4211-4282) & AOBUREG (`0x4006_5000`)
// ---------------------------------------------------------------------------
pub const HW_AO_SYSCTRL_BASE: usize = 0x4006_0000;
pub const AO_SFR_PMUTRM0CSR: usize = HW_AO_SYSCTRL_BASE + 8 * 4;
pub const AO_SFR_PMUTRM1CSR: usize = HW_AO_SYSCTRL_BASE + 9 * 4;

pub const HW_AOBUREG_BASE: usize = 0x4006_5000;
/// `BackupFlags` word at `AOBUREG[1]` (`buram.rs:6`, `bao1x-api/src/lib.rs:70-83`).
/// Bit 1 = `warm_boot` (must be 0 so `boot1` stays in recovery/REPL under `BootWaitCoding::Enable`).
pub const AOBUREG_FLAGS: usize = HW_AOBUREG_BASE + 1 * 4;
pub const BACKUP_FLAG_WARM_BOOT_BIT: u32 = 1 << 1;

// ---------------------------------------------------------------------------
// IOX — GPIO / Pin Mux (`0x5012_F000`, utralib:3082-3278)
// ---------------------------------------------------------------------------
pub const HW_IOX_BASE: usize = 0x5012_F000;
/// Port C (`IoxPort::PC = 2`) registers used for Dabao USB `SE0` pin (`PC13`).
pub const IOX_CRAFSEL5_PC8_15: usize = HW_IOX_BASE + 5 * 4;
pub const IOX_CRGO2_PC_OUT: usize = HW_IOX_BASE + 78 * 4;
pub const IOX_CRGOE2_PC_OE: usize = HW_IOX_BASE + 84 * 4;
pub const IOX_CRGPU2_PC_PU: usize = HW_IOX_BASE + 90 * 4;
pub const IOX_SCHMSEL2_PC: usize = HW_IOX_BASE + 142 * 4;
pub const IOX_SLEWSLOW2_PC: usize = HW_IOX_BASE + 148 * 4;
pub const IOX_DRVSEL2_PC: usize = HW_IOX_BASE + 154 * 4;

// ---------------------------------------------------------------------------
// Corigine USB 2.0 HS UDC (`0x5020_2000`, `DEV_OFFSET = 0x400`)
// ---------------------------------------------------------------------------
pub const HW_CORIGINE_USB_BASE: usize = 0x5020_2000;
pub const CORIGINE_DEV_OFFSET: usize = 0x400;
pub const CORIGINE_USBCMD: usize = HW_CORIGINE_USB_BASE + CORIGINE_DEV_OFFSET + 0x20; // 0x5020_2420
pub const CORIGINE_USBCMD_RUN_STOP: u32 = 1 << 0;
pub const CORIGINE_USBCMD_INT_ENABLE: u32 = 1 << 2;

// ---------------------------------------------------------------------------
// LiteX / VexRiscv SoC Timers (`0xE001_B000` & `0xE001_C000`)
// ---------------------------------------------------------------------------
pub const HW_TICKTIMER_BASE: usize = 0xE001_B000;
pub const TICKTIMER_CONTROL: usize = HW_TICKTIMER_BASE + 0 * 4;
pub const TICKTIMER_TIME1: usize = HW_TICKTIMER_BASE + 1 * 4; // upper 32 bits
pub const TICKTIMER_TIME0: usize = HW_TICKTIMER_BASE + 2 * 4; // lower 32 bits
pub const TICKTIMER_EV_PENDING: usize = HW_TICKTIMER_BASE + 6 * 4;
pub const TICKTIMER_EV_ENABLE: usize = HW_TICKTIMER_BASE + 7 * 4;
pub const TICKTIMER_CLOCKS_PER_TICK: usize = HW_TICKTIMER_BASE + 8 * 4;

pub const HW_TIMER0_BASE: usize = 0xE001_C000;
pub const TIMER0_LOAD: usize = HW_TIMER0_BASE + 0 * 4;
pub const TIMER0_RELOAD: usize = HW_TIMER0_BASE + 1 * 4;
pub const TIMER0_EN: usize = HW_TIMER0_BASE + 2 * 4;
pub const TIMER0_EV_PENDING: usize = HW_TIMER0_BASE + 6 * 4;
pub const TIMER0_EV_ENABLE: usize = HW_TIMER0_BASE + 7 * 4;

// ---------------------------------------------------------------------------
// Volatile MMIO Helpers
// ---------------------------------------------------------------------------

#[inline(always)]
pub unsafe fn reg_read(addr: usize) -> u32 {
    unsafe { core::ptr::read_volatile(addr as *const u32) }
}

#[inline(always)]
pub unsafe fn reg_write(addr: usize, val: u32) {
    unsafe { core::ptr::write_volatile(addr as *mut u32, val) }
}

#[inline(always)]
pub fn memory_fence() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
    }
    #[cfg(not(target_arch = "riscv32"))]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}
