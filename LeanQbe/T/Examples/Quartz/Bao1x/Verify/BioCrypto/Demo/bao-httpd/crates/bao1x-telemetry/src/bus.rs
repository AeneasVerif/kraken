//! Hardware MMIO & CSR read-only bus trait for testable, defense-in-depth telemetry sampling.
//!
//! `TelemetryBus` is intentionally **read-only** (no write methods) so passive telemetry
//! sampling can never mutate chip state. [`HardwareBus`] additionally enforces both the
//! strict MMIO whitelist and CSR whitelist before issuing any volatile load or `csrr`.

use crate::regs::{
    CGU_ICLKGR, CGU_ICLKGR_BIO_BDMA_BIT, CGU_ICLKGR_UDC_BIT, CSR_DCACHE_INFO, CSR_MCYCLE,
    CSR_MCYCLEH, CSR_MINSTRET, CSR_MINSTRETH, HW_BIO_BDMA_BASE, HW_USB_DEV_BASE,
    is_csr_whitelisted, is_mmio_forbidden, is_mmio_whitelisted,
};

/// Returns the `CGU_ICLKGR` clock-gate bit required before reading `addr` (`0` if always-clocked).
#[inline]
pub(crate) const fn required_iclkgr_bit(addr: usize) -> u32 {
    if addr >= HW_BIO_BDMA_BASE && addr < HW_BIO_BDMA_BASE + 0x1000 {
        CGU_ICLKGR_BIO_BDMA_BIT
    } else if addr >= HW_USB_DEV_BASE && addr < HW_USB_DEV_BASE + 0x200 {
        CGU_ICLKGR_UDC_BIT
    } else {
        0
    }
}

/// Strictly read-only abstraction over Baochip-1x CSRs and MMIO status registers.
///
/// Implemented by [`HardwareBus`] on `riscv32` silicon and by mock/auditing buses in host tests.
pub trait TelemetryBus {
    /// Read a 32-bit MMIO status register at physical address `addr`.
    fn read_mmio32(&self, addr: usize) -> u32;

    /// Read a 32-bit RISC-V CSR by its 12-bit CSR address.
    fn read_csr(&self, csr: u16) -> u32;

    /// Const-address MMIO read. Defaults to [`Self::read_mmio32`] so mock/audit buses intercept
    /// every access identically; [`HardwareBus`] overrides this with compile-time whitelist and
    /// clock-gate resolution.
    #[inline(always)]
    fn read_mmio32_const<const ADDR: usize>(&self) -> u32 {
        self.read_mmio32(ADDR)
    }

    /// Const-ID CSR read. Defaults to [`Self::read_csr`] so mock/audit buses intercept every
    /// access identically; [`HardwareBus`] overrides this with compile-time whitelist verification
    /// and a direct single `csrr` instruction.
    #[inline(always)]
    fn read_csr_const<const CSR: u16>(&self) -> u32 {
        self.read_csr(CSR)
    }
}

/// Real Baochip-1x hardware telemetry bus.
///
/// On `riscv32`, issues volatile reads **only** to strictly whitelisted, non-forbidden,
/// clock-enabled physical addresses (checking `CGU_ICLKGR` before any `BIO_SFR_*` or `USB_*`
/// read so clock-gated peripherals never hang the bus) and `csrr` **only** to verified-present
/// VexRiscv CSRs. Any out-of-whitelist or clock-gated call returns `0` without touching hardware.
/// On host targets (`not(target_arch = "riscv32")`), safely returns `0`.
#[derive(Clone, Copy, Debug)]
pub struct HardwareBus {
    _priv: (),
}

impl HardwareBus {
    /// Construct a hardware telemetry bus targeting Baochip-1x physical MMIO & CSRs.
    ///
    /// # Safety
    /// Caller must ensure execution is in a privilege mode where identity-mapped Baochip-1x
    /// SYSCTRL/WDT/PMU/BIO/USB/TickTimer MMIO addresses and verified VexRiscv M-mode CSRs
    /// are readable.
    #[inline]
    pub const unsafe fn new() -> Self {
        Self { _priv: () }
    }
}

impl TelemetryBus for HardwareBus {
    #[inline]
    fn read_mmio32(&self, addr: usize) -> u32 {
        if is_mmio_forbidden(addr) || !is_mmio_whitelisted(addr) {
            return 0;
        }
        let req_clk_bit = required_iclkgr_bit(addr);
        #[cfg(target_arch = "riscv32")]
        {
            if req_clk_bit != 0 {
                // SAFETY: `CGU_ICLKGR` is an always-clocked SYSCTRL RO status register.
                // Checking it before BIO-BDMA (`bit 7`) or Corigine USB-HS (`bit 4`) prevents
                // bus hangs when either peripheral is clock-gated (`HIGH-8`).
                let iclk_gr = unsafe { core::ptr::read_volatile(CGU_ICLKGR as *const u32) };
                if (iclk_gr & req_clk_bit) == 0 {
                    return 0;
                }
            }
            // SAFETY: `addr` passed `!is_mmio_forbidden`, `is_mmio_whitelisted`, and clock-gate
            // verification (all 4-byte aligned safe RO Baochip-1x MMIO registers verified in RTL).
            unsafe { core::ptr::read_volatile(addr as *const u32) }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            let _ = (addr, req_clk_bit, CGU_ICLKGR);
            0
        }
    }

    #[inline]
    fn read_csr(&self, csr: u16) -> u32 {
        #[cfg(target_arch = "riscv32")]
        {
            macro_rules! csrr {
                ($id:path) => {{
                    let val: u32;
                    // SAFETY: Verified-present, read-only, side-effect-free VexRiscv CSR
                    // (`VexRiscv_CramSoC.v`); absent `mhpmcounter3..31` are never emitted.
                    unsafe {
                        core::arch::asm!(
                            "csrr {0}, {csr}",
                            out(reg) val,
                            csr = const $id,
                            options(nomem, nostack, preserves_flags),
                        );
                    }
                    val
                }};
            }
            match csr {
                CSR_MCYCLE => csrr!(CSR_MCYCLE),
                CSR_MINSTRET => csrr!(CSR_MINSTRET),
                CSR_MCYCLEH => csrr!(CSR_MCYCLEH),
                CSR_MINSTRETH => csrr!(CSR_MINSTRETH),
                CSR_DCACHE_INFO => csrr!(CSR_DCACHE_INFO),
                _ => 0,
            }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            let _ = (
                csr,
                CSR_MCYCLE,
                CSR_MINSTRET,
                CSR_MCYCLEH,
                CSR_MINSTRETH,
                CSR_DCACHE_INFO,
            );
            0
        }
    }

    #[inline(always)]
    fn read_mmio32_const<const ADDR: usize>(&self) -> u32 {
        const {
            assert!(
                is_mmio_whitelisted(ADDR) && !is_mmio_forbidden(ADDR),
                "HardwareBus::read_mmio32_const address must be whitelisted and non-forbidden"
            );
        }
        let req_clk_bit: u32 = const { required_iclkgr_bit(ADDR) };
        #[cfg(target_arch = "riscv32")]
        {
            if req_clk_bit != 0 {
                // SAFETY: `CGU_ICLKGR` is an always-clocked SYSCTRL RO status register (`HIGH-8`).
                let iclk_gr = unsafe { core::ptr::read_volatile(CGU_ICLKGR as *const u32) };
                if (iclk_gr & req_clk_bit) == 0 {
                    return 0;
                }
            }
            // SAFETY: `ADDR` is compile-time verified whitelisted, non-forbidden, 4-byte aligned,
            // and clock-gated via `CGU_ICLKGR` when `req_clk_bit != 0`.
            unsafe { core::ptr::read_volatile(ADDR as *const u32) }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            let _ = (req_clk_bit, CGU_ICLKGR);
            0
        }
    }

    #[inline(always)]
    fn read_csr_const<const CSR: u16>(&self) -> u32 {
        const {
            assert!(
                is_csr_whitelisted(CSR),
                "HardwareBus::read_csr_const CSR must be whitelisted"
            );
        }
        #[cfg(target_arch = "riscv32")]
        {
            let val: u32;
            // SAFETY: `CSR` is compile-time verified against `is_csr_whitelisted(CSR)`
            // (verified-present, side-effect-free VexRiscv CSRs only).
            unsafe {
                core::arch::asm!(
                    "csrr {0}, {csr}",
                    out(reg) val,
                    csr = const CSR,
                    options(nomem, nostack, preserves_flags),
                );
            }
            val
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            0
        }
    }
}

/// Atomic 64-bit hi-lo-hi pair read (bounded to 4 attempts so mock buses cannot loop forever).
///
/// Always confirms `hi == hi2` on every iteration (including the final iteration, Audit #67 LOW)
/// so a torn `(old_hi, wrapped_lo)` 64-bit value can never be returned. If all 4 attempts observe
/// a concurrent high-word rollover, returns the conservative rollover boundary `(hi << 32)`.
#[inline]
fn read_pair64(mut read_lo: impl FnMut() -> u32, mut read_hi: impl FnMut() -> u32) -> u64 {
    let mut hi = read_hi();
    for _ in 0..4 {
        let lo = read_lo();
        let hi2 = read_hi();
        if hi == hi2 {
            return ((hi as u64) << 32) | (lo as u64);
        }
        hi = hi2;
    }
    (hi as u64) << 32
}

/// Atomic 64-bit hi-lo-hi CSR read (bounded to 4 attempts so mock buses cannot loop forever).
#[inline]
pub fn read_csr64<B: TelemetryBus>(bus: &B, csr_lo: u16, csr_hi: u16) -> u64 {
    read_pair64(|| bus.read_csr(csr_lo), || bus.read_csr(csr_hi))
}

/// Const-ID atomic 64-bit hi-lo-hi CSR read using [`TelemetryBus::read_csr_const`].
#[inline]
pub(crate) fn read_csr64_const<const CSR_LO: u16, const CSR_HI: u16, B: TelemetryBus>(
    bus: &B,
) -> u64 {
    read_pair64(|| bus.read_csr_const::<CSR_LO>(), || bus.read_csr_const::<CSR_HI>())
}

/// Atomic 64-bit hi-lo-hi MMIO read (e.g., `TICKTIMER_TIME1` / `TICKTIMER_TIME0`).
#[inline]
pub fn read_mmio64<B: TelemetryBus>(bus: &B, addr_lo: usize, addr_hi: usize) -> u64 {
    read_pair64(|| bus.read_mmio32(addr_lo), || bus.read_mmio32(addr_hi))
}

/// Const-address atomic 64-bit hi-lo-hi MMIO read using [`TelemetryBus::read_mmio32_const`].
#[inline]
pub(crate) fn read_mmio64_const<const ADDR_LO: usize, const ADDR_HI: usize, B: TelemetryBus>(
    bus: &B,
) -> u64 {
    read_pair64(
        || bus.read_mmio32_const::<ADDR_LO>(),
        || bus.read_mmio32_const::<ADDR_HI>(),
    )
}
