//! Baochip-1x CGU / PLL clock initialization (`init_clock_asic`) & reset reason inspection.
//!
//! Ported directly from `xous-core/libs/bao1x-hal/src/clocks.rs` and
//! `xous-core/libs/bao1x-api/src/clocks.rs`.
//!
//! Verified clock tree at default `DEFAULT_FCLK_HZ = 700_000_000` (16:8:4:2:1 ratios):
//! - `VCO`    = 2,100 MHz (`M = 4, N = 175, frac = 0, Q0 = 1, Q1 = 3`, 0 ppm error)
//! - `FCLK`   = 700.00 MHz (BIO fast clock when `fast_bio = true`, else 350 MHz)
//! - `ACLK`   = 350.00 MHz (VexRiscv CPU, SRAM AXI, TickTimer)
//! - `HCLK`   = 175.00 MHz (AHB fabric)
//! - `ICLK`   =  87.50 MHz (IFRAM / UDC / BIO APB fabric)
//! - `PCLK`   =  43.75 MHz (SYSCTRL / WDT / DUART APB)
//! - `PERCLK` = ~100.0 MHz (UDMA SPIM / UART / I2C peripheral clock)
//!
//! ERRATA SAFEGUARDS:
//! - NO `wfi` instruction anywhere (avoids `fclk_fd` stuck-at-`/2` erratum, `xous-core#843`).
//! - `SFR_CGUSEC` (`clktop` clock skipping) is kept OFF (`clock-generation.md:117`).
//! - Never touches `RRC` (`0x4000_0000`) or `EVC` (`0x4004_4000`).

use crate::MieGuard;
use crate::duart::Duart;
use crate::regs::{
    AO_SFR_PMUTRM0CSR, AO_SFR_PMUTRM1CSR, CGUSET_COMMIT, IPCARIPFLOW_PLL_COMMIT,
    IPCARIPFLOW_PMU_COMMIT, SYSCTRL_SFR_ACLKGR, SYSCTRL_SFR_CGUFD_ACLK, SYSCTRL_SFR_CGUFD_FCLK,
    SYSCTRL_SFR_CGUFD_HCLK, SYSCTRL_SFR_CGUFD_ICLK, SYSCTRL_SFR_CGUFD_PCLK, SYSCTRL_SFR_CGUFDPER,
    SYSCTRL_SFR_CGUFSCR, SYSCTRL_SFR_CGUFSSR_FSFREQ0, SYSCTRL_SFR_CGUFSSR_FSFREQ3,
    SYSCTRL_SFR_CGUFSVLD, SYSCTRL_SFR_CGUSEC, SYSCTRL_SFR_CGUSEL0, SYSCTRL_SFR_CGUSEL1,
    SYSCTRL_SFR_CGUSET, SYSCTRL_SFR_HCLKGR, SYSCTRL_SFR_ICLKGR, SYSCTRL_SFR_IPCARIPFLOW,
    SYSCTRL_SFR_IPCCR, SYSCTRL_SFR_IPCEN, SYSCTRL_SFR_IPCLPEN, SYSCTRL_SFR_IPCPLLF,
    SYSCTRL_SFR_IPCPLLMN, SYSCTRL_SFR_IPCPLLQ, SYSCTRL_SFR_PCLKGR, SYSCTRL_SFR_RCUSRCFR,
    memory_fence, reg_read, reg_write,
};
use crate::timer::delay_at_sysfreq;

pub const XTAL_HZ: u32 = 48_000_000;
pub const OSC_HZ: u32 = 32_000_000;
pub const FREQ_OSC_MHZ: u32 = 48;
pub const DEFAULT_FCLK_HZ: u32 = 700_000_000;
pub const DEFAULT_ACLK_HZ: u32 = DEFAULT_FCLK_HZ / 2; // 350 MHz
pub const DEFAULT_HCLK_HZ: u32 = DEFAULT_FCLK_HZ / 4; // 175 MHz
pub const DEFAULT_ICLK_HZ: u32 = DEFAULT_FCLK_HZ / 8; // 87.5 MHz
pub const DEFAULT_PCLK_HZ: u32 = DEFAULT_FCLK_HZ / 16; // 43.75 MHz
pub const TARGET_PERCLK_HZ: u32 = 100_000_000;

/// Hardware width mask of `SYSCTRL_SFR_IPCPLLQ` (`0x4004_00A8`, 15-bit `apb_cr`, `sysctrl.sv:883`).
pub const CGU_PLLQ_VALID_MASK: u32 = 0x7FFF;
/// Bitmask covering `PLL1` post-dividers in `SYSCTRL_SFR_IPCPLLQ`:
/// `[14:12]` = `pll1_q1` (`postdiv1_1`), `[10:8]` = `pll1_q0` (`postdiv0_1`).
pub const CGU_PLLQ_PLL1_MASK: u32 = (0x7 << 12) | (0x7 << 8);
/// `SYSCTRL_SFR_CGUFSVLD` (`0x4004_0050`) bit 6: `clkpke` frequency-sensor valid flag (`sysctrl.sv:650`).
pub const CGU_FSVLD_CLKPKE_BIT: u32 = 1 << 6;
/// `SYSCTRL_SFR_CGUFSVLD` (`0x4004_0050`) bit 1: `clkpll0` frequency-sensor valid flag (`sysctrl.sv:650`).
pub const CGU_FSVLD_CLKPLL0_BIT: u32 = 1 << 1;
/// `SYSCTRL_SFR_CGUFSVLD` (`0x4004_0050`) bit 0: `clkpll1` frequency-sensor valid flag (`sysctrl.sv:650`).
pub const CGU_FSVLD_CLKPLL1_BIT: u32 = 1 << 0;
/// Combined `clkpll0 | clkpll1` valid mask (`0b11`) verified in `SYSCTRL_SFR_CGUFSVLD`
/// before switching `CGUSEL0 = 1` (`MED-1`).
pub const CGU_FSVLD_PLLS_MASK: u32 = CGU_FSVLD_CLKPLL0_BIT | CGU_FSVLD_CLKPLL1_BIT;
/// Bounded poll iteration cap waiting for `SYSCTRL_SFR_CGUFSVLD` (`clkpll0 | clkpll1`)
/// while CPU runs on 48 MHz `clksys` (`~200 ms` upper bound; zero `wfi`).
pub const CGU_FSVLD_POLL_LIMIT: u32 = 200_000;
/// Minimum safe `PLL1` combined post-divisor (`q1 * q2 >= 7`), enforcing `<= 300 MHz`
/// at `2,100 MHz` VCO so `clkpke` never exceeds `PKERAM`'s 300 MHz datasheet ceiling.
pub const MIN_PKE_PLL1_DIVISOR: u16 = 7;

const MODULUS: u64 = 256;
const FREF_HZ: u64 = 48_000_000;
const VCO_MIN_HZ: u64 = 1_000_000_000;
const VCO_MAX_HZ: u64 = 3_000_000_000;
const FRAC_BITS: u32 = 24;
const FRAC_SCALE: u64 = 1 << FRAC_BITS;

/// Resulting clock frequencies after [`init_clock_asic()`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClockConfig {
    pub fclk_hz: u32,
    pub aclk_hz: u32,
    pub hclk_hz: u32,
    pub iclk_hz: u32,
    pub pclk_hz: u32,
    pub perclk_hz: u32,
    pub fast_bio: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClockDividerParams {
    pub fd0: u8,
    pub fd2: u8,
    pub actual_freq_hz: u32,
    pub error_ppm: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PllParams {
    pub m: u8,
    pub n: u16,
    pub frac: u32,
    pub q0: u8,
    pub q1: u8,
    pub vco_freq_hz: u32,
    pub actual_freq_hz: u32,
    pub error_ppm: u32,
}

/// Decoded hardware reset reason from `SYSCTRL.SFR_RCUSRCFR` (`0x4004_0088`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResetReason(pub u32);

impl ResetReason {
    #[inline]
    pub fn read() -> Self {
        #[cfg(target_arch = "riscv32")]
        {
            Self(unsafe { reg_read(SYSCTRL_SFR_RCUSRCFR) })
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            let _ = SYSCTRL_SFR_RCUSRCFR;
            Self(0)
        }
    }

    #[inline]
    pub const fn sw_core_reset(self) -> bool {
        (self.0 & (1 << 0)) != 0
    }
    #[inline]
    pub const fn wdt_reset(self) -> bool {
        (self.0 & (1 << 1)) != 0
    }
    #[inline]
    pub const fn cms_reset(self) -> bool {
        (self.0 & (1 << 2)) != 0
    }
    #[inline]
    pub const fn sys_reset(self) -> bool {
        (self.0 & (1 << 3)) != 0
    }
    #[inline]
    pub const fn xrst_pad(self) -> bool {
        (self.0 & (1 << 4)) != 0
    }
    #[inline]
    pub const fn sw_chip_reset(self) -> bool {
        (self.0 & (1 << 5)) != 0
    }
    #[inline]
    pub const fn security_reset(self) -> bool {
        (self.0 & (1 << 6)) != 0
    }
    #[inline]
    pub const fn voltage_detector_reset(self) -> bool {
        (self.0 & (1 << 7)) != 0
    }
    #[inline]
    pub const fn chip_reset(self) -> bool {
        (self.0 & (1 << 8)) != 0
    }
}

#[inline]
const fn div_round(a: u64, b: u64) -> u64 {
    (a + b / 2) / b
}

/// Find optimal `fd0`/`fd2` for `f_out = f_base * (fd2 + 1) / ((fd0 + 1) * 256)`.
/// Direct port of `bao1x_api::clocks::find_optimal_divider`.
pub fn find_optimal_divider(base_freq_hz: u32, target_freq_hz: u32) -> Option<ClockDividerParams> {
    let base = base_freq_hz as u64;
    let target = target_freq_hz as u64;
    if target == 0 || base == 0 || target > base || base > target * 65_536 {
        return None;
    }

    let mut best: Option<ClockDividerParams> = None;
    for fd0 in 0u32..=255 {
        let fd0_plus_1 = (fd0 as u64) + 1;
        let fd2_plus_1 = div_round(target * fd0_plus_1 * MODULUS, base);
        if !(1..=256).contains(&fd2_plus_1) {
            continue;
        }
        let fd2 = (fd2_plus_1 - 1) as u8;
        let divisor = fd0_plus_1 * MODULUS;
        let actual_freq_hz = div_round(base * fd2_plus_1, divisor) as u32;
        let actual_scaled = base * fd2_plus_1;
        let target_scaled = target * divisor;
        let diff = actual_scaled.abs_diff(target_scaled) as u128;
        let denom = target_scaled as u128;
        let error_ppm = ((diff * 1_000_000 + denom / 2) / denom).min(u32::MAX as u128) as u32;

        let is_better = match best {
            None => true,
            Some(b) => error_ppm < b.error_ppm || (error_ppm == b.error_ppm && fd0 < b.fd0 as u32),
        };
        if is_better {
            best = Some(ClockDividerParams {
                fd0: fd0 as u8,
                fd2,
                actual_freq_hz,
                error_ppm,
            });
        }
    }
    best
}

/// Exact precomputed PLL0 parameters for [`DEFAULT_FCLK_HZ`] (700 MHz @ 48 MHz XTAL, 0 ppm error).
pub const PLL0_700MHZ: PllParams = PllParams {
    m: 4,
    n: 175,
    frac: 0,
    q0: 1,
    q1: 3,
    vco_freq_hz: 2_100_000_000,
    actual_freq_hz: 700_000_000,
    error_ppm: 0,
};

/// Exact precomputed peripheral clock divider for [`TARGET_PERCLK_HZ`] (~100 MHz from 350 MHz ACLK).
pub const PERCLK_100MHZ_AT_350MHZ: ClockDividerParams = ClockDividerParams {
    fd0: 0,
    fd2: 72,
    actual_freq_hz: 99_804_688,
    error_ppm: 1953,
};

const COMMON_CLOCKS: [(u32, PllParams); 7] = [
    (DEFAULT_FCLK_HZ, PLL0_700MHZ),
    (
        696_000_000,
        PllParams {
            m: 1,
            n: 29,
            frac: 0,
            q0: 1,
            q1: 2,
            vco_freq_hz: 1_392_000_000,
            actual_freq_hz: 696_000_000,
            error_ppm: 5714,
        },
    ),
    (
        400_000_000,
        PllParams {
            m: 1,
            n: 25,
            frac: 0,
            q0: 1,
            q1: 3,
            vco_freq_hz: 1_200_000_000,
            actual_freq_hz: 400_000_000,
            error_ppm: 0,
        },
    ),
    (
        350_000_000,
        PllParams {
            m: 4,
            n: 175,
            frac: 0,
            q0: 1,
            q1: 6,
            vco_freq_hz: 2_100_000_000,
            actual_freq_hz: 350_000_000,
            error_ppm: 0,
        },
    ),
    (
        200_000_000,
        PllParams {
            m: 1,
            n: 25,
            frac: 0,
            q0: 1,
            q1: 6,
            vco_freq_hz: 1_200_000_000,
            actual_freq_hz: 200_000_000,
            error_ppm: 0,
        },
    ),
    (
        100_000_000,
        PllParams {
            m: 1,
            n: 25,
            frac: 0,
            q0: 2,
            q1: 6,
            vco_freq_hz: 1_200_000_000,
            actual_freq_hz: 100_000_000,
            error_ppm: 0,
        },
    ),
    (
        800_000_000,
        PllParams {
            m: 3,
            n: 100,
            frac: 0,
            q0: 1,
            q1: 2,
            vco_freq_hz: 1_600_000_000,
            actual_freq_hz: 800_000_000,
            error_ppm: 0,
        },
    ),
];

#[inline]
const fn is_valid_n(n: u16) -> bool {
    n >= 8 && n <= 4095 && n != 11
}

fn calc_vco_hz(m: u8, n: u16, frac: u32) -> Option<u64> {
    let n_plus_f_scaled = (n as u64) * FRAC_SCALE + (frac as u64);
    let numerator = FREF_HZ.checked_mul(n_plus_f_scaled)?;
    Some(numerator / ((m as u64) * FRAC_SCALE))
}

/// Find optimal PLL0 parameters for `target_freq_hz` (`Fref = 48 MHz`).
/// Direct port of `bao1x_api::clocks::find_pll_params`.
pub fn find_pll_params(target_freq_hz: u32, allow_frac: bool) -> Option<PllParams> {
    if let Some((_, p)) = COMMON_CLOCKS.iter().find(|(f, _)| *f == target_freq_hz) {
        return Some(*p);
    }
    let target = target_freq_hz as u64;
    if target == 0 {
        return None;
    }

    let mut best: Option<PllParams> = None;
    for m in 1u8..=4 {
        for q0 in 1u8..=8 {
            for q1 in 1u8..=8 {
                let total_div = (m as u64) * (q0 as u64) * (q1 as u64);
                let n_plus_f_scaled = div_round(target * total_div * FRAC_SCALE, FREF_HZ);
                let n_base = (n_plus_f_scaled / FRAC_SCALE) as u16;
                let frac_rem = (n_plus_f_scaled % FRAC_SCALE) as u32;

                let candidates: &[(u16, u32)] = if allow_frac {
                    &[(n_base, 0), (n_base.saturating_add(1), 0), (n_base, frac_rem)]
                } else {
                    &[(n_base, 0), (n_base.saturating_add(1), 0)]
                };

                for &(n, frac) in candidates {
                    if !is_valid_n(n) {
                        continue;
                    }
                    let Some(vco_hz) = calc_vco_hz(m, n, frac) else {
                        continue;
                    };
                    if !(VCO_MIN_HZ..=VCO_MAX_HZ).contains(&vco_hz) {
                        continue;
                    }
                    let actual_hz = vco_hz / (q0 as u64) / (q1 as u64);
                    if actual_hz > u32::MAX as u64 {
                        continue;
                    }
                    let actual_freq_hz = actual_hz as u32;
                    let diff = actual_freq_hz.abs_diff(target_freq_hz) as u64;
                    // BAORT-44-L6: Clamp `error_ppm` to `u32::MAX` instead of truncating large ratios
                    // when `target_freq_hz` is very small.
                    let error_ppm = (diff.saturating_mul(1_000_000) / target)
                        .min(u32::MAX as u64) as u32;
                    let cand = PllParams {
                        m,
                        n,
                        frac,
                        q0,
                        q1,
                        vco_freq_hz: vco_hz as u32,
                        actual_freq_hz,
                        error_ppm,
                    };
                    let dominated = best.is_some_and(|b| {
                        if error_ppm != b.error_ppm {
                            error_ppm > b.error_ppm
                        } else if frac > 0 && b.frac == 0 {
                            true
                        } else if frac == 0 && b.frac > 0 {
                            false
                        } else {
                            (q0 as u16) * (q1 as u16) >= (b.q0 as u16) * (b.q1 as u16)
                        }
                    });
                    if !dominated {
                        best = Some(cand);
                    }
                }
            }
        }
    }
    best
}

#[inline(always)]
fn spin_nop_loops(iters: u32) {
    for _ in 0..iters {
        #[cfg(target_arch = "riscv32")]
        unsafe {
            // Neon #13 RA13-LOW-4: Omit `nomem` so the compiler cannot reorder volatile MMIO
            // register commits across the hardware settle spin delay.
            core::arch::asm!("nop", "nop", "nop", "nop", options(nostack, preserves_flags));
        }
        #[cfg(not(target_arch = "riscv32"))]
        core::hint::spin_loop();
    }
}

/// Bounded-poll `SYSCTRL_SFR_CGUFSVLD` (`0x4004_0050`, clocked by `clksys`, so active while
/// `CGUSEL0 == 0`) until both `clkpll0` (`bit 1`) and `clkpll1` (`bit 0`) report valid (`MED-1`).
/// Zero `wfi`. Returns `false` on timeout so caller keeps CPU & WDT safely on 48 MHz `clksys`.
#[inline]
unsafe fn poll_pll_fsvld() -> bool {
    #[cfg(target_arch = "riscv32")]
    {
        for _ in 0..CGU_FSVLD_POLL_LIMIT {
            let vld = unsafe { reg_read(SYSCTRL_SFR_CGUFSVLD) };
            if (vld & CGU_FSVLD_PLLS_MASK) == CGU_FSVLD_PLLS_MASK {
                return true;
            }
            core::hint::spin_loop();
        }
        false
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        let _ = (SYSCTRL_SFR_CGUFSVLD, CGU_FSVLD_POLL_LIMIT);
        false
    }
}

/// Power the shared PLL VCO up (`on = true`) or down (`on = false`) via `IPCEN[1]` /
/// `IPCLPEN[1]` and commit with `IPCARIPFLOW = 0x32` (`CRIT-1`).
#[inline]
unsafe fn set_pll_power(on: bool) {
    unsafe {
        let ipcen = reg_read(SYSCTRL_SFR_IPCEN);
        reg_write(SYSCTRL_SFR_IPCEN, if on { ipcen | 0x2 } else { ipcen & !0x2 });
        let lpen = reg_read(SYSCTRL_SFR_IPCLPEN);
        reg_write(SYSCTRL_SFR_IPCLPEN, if on { lpen & !0x2 } else { lpen | 0x2 });
        reg_write(SYSCTRL_SFR_IPCARIPFLOW, IPCARIPFLOW_PLL_COMMIT);
        memory_fence();
    }
}

/// Configure Baochip-1x ASIC clocks (`init_clock_asic` from `bao1x-hal/src/clocks.rs`).
///
/// - `fclk_hz`: target PLL0 frequency (normally [`DEFAULT_FCLK_HZ`] = 700 MHz -> 350 MHz CPU `aclk`).
/// - `fast_bio`: `true` clocks BIO at `fclk` (700 MHz, `0x0700_01ff`); `false` clocks BIO at `fclk/2` (`0x0700_017f`).
/// - `reconfig_duart`: if `true`, updates DUART `ETUC` to 48 MHz XTAL timing.
///
/// **NOTE**: Keep `clktop` clock-skipping OFF (`SFR_CGUSEC = 0`) and NEVER invoke `wfi`.
///
/// # Safety
/// Must be called in M-mode on Baochip-1x after [`crate::sram_trim::apply_sram_trims()`].
pub unsafe fn init_clock_asic(fclk_hz: u32, fast_bio: bool, reconfig_duart: bool) -> ClockConfig {
    // Fast-path `DEFAULT_FCLK_HZ` (700 MHz) with compile-time constants so release firmware
    // never links the 256-iteration `u128` divider search or PLL search tables.
    // LOW-01: `sysctrl.sv:299` hardwires `.pll_f('0)` on `cgupll` (integer-N mode only),
    // so disallow fractional-N candidates; clamp `TARGET_PERCLK_HZ` to `fclk_hz / 2` so low
    // `fclk_hz` (< 200 MHz) never panics in `find_optimal_divider`.
    let (pll, peri) = if fclk_hz == DEFAULT_FCLK_HZ {
        (PLL0_700MHZ, PERCLK_100MHZ_AT_350MHZ)
    } else {
        let pll = find_pll_params(fclk_hz, false).expect("no valid PLL0 solution");
        let target_perclk = TARGET_PERCLK_HZ.min(fclk_hz / 2);
        let peri =
            find_optimal_divider(fclk_hz / 2, target_perclk).expect("no valid perclk divider");
        (pll, peri)
    };

    unsafe {
        // LOW-01: Mask M-mode global interrupts while switching `clktop` and re-locking PLL0.
        let _mie_guard = MieGuard::mask();

        // Ensure clock-skipping cipher is disabled (clock-generation.md:117 stability warning).
        reg_write(SYSCTRL_SFR_CGUSEC, 0);

        // Helium #57 MED-03: Switch clktop onto clksys (0: clksys, 1: clkpll0) BEFORE touching
        // `CGUFD_*` dividers, `CGUSEL1`, LDO trim, or PLL0 registers so live PLL0 never glitches.
        reg_write(SYSCTRL_SFR_CGUSEL0, 0);
        reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);
        memory_fence();

        // 16:8:4:2:1 ratio on fclk:aclk:hclk:iclk:pclk -> 700:350:175:87.5:43.75 MHz @ 700 MHz fclk.
        reg_write(SYSCTRL_SFR_CGUFD_FCLK, if fast_bio { 0x0700_01ff } else { 0x0700_017f });
        reg_write(SYSCTRL_SFR_CGUFD_ACLK, 0x0f00_0f7f);
        reg_write(SYSCTRL_SFR_CGUFD_HCLK, 0x1f00_073f);
        reg_write(SYSCTRL_SFR_CGUFD_ICLK, 0x3f00_031f);
        reg_write(SYSCTRL_SFR_CGUFD_PCLK, 0x7f00_010f);

        // Peripheral clock (~100 MHz for UDMA SPIM/UART/I2C).
        reg_write(
            SYSCTRL_SFR_CGUFDPER,
            ((peri.fd0 as u32) << 16) | ((peri.fd2 as u32) << 8) | (peri.fd2 as u32),
        );

        // Configure sub-clock gates matching xous-core clocks.rs:125-128:
        //   ACLKGR = 0x00 (mbox/qfc off)
        //   HCLKGR = 0x02 (mdma off, sce on)
        //   ICLKGR = 0x90 (bio + udc enabled)
        //   PCLKGR = 0x80 (mesh enabled)
        reg_write(SYSCTRL_SFR_ACLKGR, 0x00);
        reg_write(SYSCTRL_SFR_HCLKGR, 0x02);
        reg_write(SYSCTRL_SFR_ICLKGR, 0x90);
        reg_write(SYSCTRL_SFR_PCLKGR, 0x80);
        reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);

        // Select 48 MHz external crystal (0: RC, 1: XTAL).
        reg_write(SYSCTRL_SFR_CGUSEL1, 1);
        reg_write(SYSCTRL_SFR_CGUFSCR, FREQ_OSC_MHZ);
        reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);

        if reconfig_duart {
            Duart::init(FREQ_OSC_MHZ);
        }

        // Program internal VDD85 LDO trim matching requested fclk (clocks.rs:153-171).
        let pmu_trm0 = if fclk_hz > 700_000_000 {
            0x0842_1FF1 // ~0.893 V
        } else if fclk_hz > 350_000_000 {
            0x0842_1290 // ~0.810 V (default Dabao 700 MHz)
        } else {
            0x0842_0420 // ~0.720 V
        };
        reg_write(AO_SFR_PMUTRM0CSR, pmu_trm0);
        reg_write(AO_SFR_PMUTRM1CSR, 0x2);
        reg_write(SYSCTRL_SFR_IPCARIPFLOW, IPCARIPFLOW_PMU_COMMIT);
        delay_at_sysfreq(20, XTAL_HZ);

        // Power down PLL0 (`CRIT-1`: clear `IPCEN[1]` so `ipc_pllen = 0` cleanly powers down VCO).
        set_pll_power(false);
        // Helium #57 MED-03: Give VCO adequate settle cycles at 48 MHz clksys before polling FSVLD.
        spin_nop_loops(65_536);

        // Program PLL0 M/N/F/Q + bias (integer-N only per `sysctrl.sv:299`, so `IPCPLLF = 0`).
        reg_write(
            SYSCTRL_SFR_IPCPLLMN,
            (((pll.m as u32) << 12) & 0x0001_F000) | ((pll.n as u32) & 0x0000_0FFF),
        );
        reg_write(SYSCTRL_SFR_IPCPLLF, 0);
        // `MED-2`: encode PLL0 dividers in `[7:0]` and safe default `PLL1` dividers `(3, 4)`
        // (`VCO / 12 = 175 MHz` @ 2.1 GHz VCO) in `[14:8]` via `encode_pke_pll1_q`, avoiding the
        // upstream `((4 * (q1 - 1)) << 12)` 15-bit register overflow (`0x8020 -> 0x0020`).
        let pll0_bits = (((pll.q1 as u32 - 1) & 0x7) << 4) | ((pll.q0 as u32 - 1) & 0x7);
        let pllq = encode_pke_pll1_q(pll0_bits, 3, 4).unwrap_or(pll0_bits | 0x2300);
        reg_write(SYSCTRL_SFR_IPCPLLQ, pllq);
        // VCO bias = 1, CPP bias = 2, CPI bias = 3.
        reg_write(SYSCTRL_SFR_IPCCR, (1 << 6) | (2 << 3) | 3);
        reg_write(SYSCTRL_SFR_IPCARIPFLOW, IPCARIPFLOW_PLL_COMMIT);
        memory_fence();

        // Power up PLL0 (`CRIT-1`: MUST set `IPCEN[1] = 1` per `sysctrl.sv:685` so `ipc_pllen = 1`
        // while `CGUSEL0 == 0` -> VCO locks and `CGU_FSVLD[1:0]` asserts before switching `CGUSEL0`).
        set_pll_power(true);
        // Helium #57 MED-03: Give VCO adequate settle cycles at 48 MHz clksys before polling FSVLD.
        spin_nop_loops(65_536);

        // Switch clktop onto locked PLL0 ONLY after `CGU_FSVLD` confirms both `clkpll0` (bit 1)
        // and `clkpll1` (bit 0) are oscillating (`MED-1`). On timeout, do NOT write `CGUSEL0 = 1`
        // (keep CPU & WDT safely running on 48 MHz `clksys`) and cleanly reboot to `boot1` (`LOW-2`).
        if poll_pll_fsvld() {
            reg_write(SYSCTRL_SFR_CGUSEL0, 1);
            reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);
            memory_fence();
        }

        // Sanity check: if PLL failed to lock or clktop failed to switch onto PLL0, reboot cleanly to boot1.
        if (reg_read(SYSCTRL_SFR_CGUSEL0) & 1) == 0 {
            crate::soft_reboot_to_boot1();
        }

        // `_mie_guard` restores M-mode global interrupt enable on drop.
    }

    let actual = pll.actual_freq_hz;
    ClockConfig {
        fclk_hz: actual,
        aclk_hz: actual / 2,
        hclk_hz: actual / 4,
        iclk_hz: actual / 8,
        pclk_hz: actual / 16,
        perclk_hz: peri.actual_freq_hz,
        fast_bio,
    }
}

// ---------------------------------------------------------------------------
// SCE PKE `PLL1` (`SYSCTRL_SFR_IPCPLLQ`) Control & Hardware Frequency Telemetry
// ---------------------------------------------------------------------------
//
// Verified against Baochip-1x RTL (`sysctrl.sv`, `cgucore.sv`, `cgupll.sv`, `freqmeter.sv`):
// - `SYSCTRL_SFR_IPCPLLQ` (`0x4004_00A8`, 15-bit R/W `apb_cr`, `sysctrl.sv:209-212,883`):
//     - `[2:0]`   `pll0_q0` (`postdiv0_0`): divisor = field + 1 (1..=8), feeds `clkpll0` -> `clktop`
//     - `[6:4]`   `pll0_q1` (`postdiv1_0`): divisor = field + 1 (1..=8)
//     - `[10:8]`  `pll1_q0` (`postdiv0_1`): divisor = field + 1 (1..=8), feeds `clkpll1` -> `clkpke` ONLY
//     - `[14:12]` `pll1_q1` (`postdiv1_1`): divisor = field + 1 (1..=8)
// - `clkpll1` feeds ONLY `clkpketop` -> `fdupke` -> `clkpke` (`cgucore.sv:138-156`, `sysctrl.sv:525-545`),
//   NOT `clkper` (`sysctrl.sv:589` derives `clkper` from `clktop`), USB, SPI, DUART, or BIO.
// - Both `PLL0` and `PLL1` share a single `INNO_FNPLL_TOP` VCO (`cgupll.sv:83`). Committing
//   `IPCARIPFLOW = 0x32` (`ipc_setcfgpll`) temporarily gates both `clkpll0`/`clkpll1` and pulses
//   VCO `pd = 1` (`cgupll.sv:100-133`), so `clktop` MUST be switched to `clksys` (`CGUSEL0 = 0`)
//   for the duration of any `IPCPLLQ` update.
// - `CGU_FSFREQ0..3` (`0x4004_0040..0x4004_004C`) and `CGU_FSVLD` (`0x4004_0050`) are pure
//   read-only `apb_sr` status registers (`sysctrl.sv:849-850`, `freqmeter.sv:18-63`) continuously
//   updated every `2 * PRECNT * CGU_FSCR = 8 * 48 = 384` `clksys` cycles (8.0 us @ 48 MHz XTAL).
//   No trigger write is required; zero `BLEP-003` write-only reads, zero `RRC_CR` reads, zero `wfi`.

/// Pack validated `PLL1` post-dividers (`1 <= q1 <= 7`, `1 <= q2 <= 7`) into `existing_pllq`,
/// preserving all non-`PLL1` bits (including `PLL0` dividers in `[7:0]` and bit 11).
///
/// Field mapping (`sysctrl.sv:211-212`):
/// - `q1` -> `[14:12]` (`pll1_q1` / `postdiv1_1`), encoded as `q1 - 1`
/// - `q2` -> `[10:8]`  (`pll1_q0` / `postdiv0_1`), encoded as `q2 - 1`
///
/// Example: `encode_pke_pll1_q(0x0020, 3, 4)` returns `Some(0x2320)` (`VCO / 12 = 175 MHz`).
#[inline]
pub const fn encode_pke_pll1_q(existing_pllq: u32, q1: u8, q2: u8) -> Option<u32> {
    if q1 < 1 || q1 > 7 || q2 < 1 || q2 > 7 {
        return None;
    }
    let pll1_bits = (((q1 - 1) as u32) << 12) | (((q2 - 1) as u32) << 8);
    Some((existing_pllq & !CGU_PLLQ_PLL1_MASK) | pll1_bits)
}

/// Read raw 15-bit `SYSCTRL_SFR_IPCPLLQ` (`0x4004_00A8`) containing both `PLL0` (`[7:0]`)
/// and `PLL1` (`[14:8]`) post-divider encodings.
///
/// Safe read of an `apb_cr` register (`sysctrl.sv:883`); returns `0` on non-`riscv32` hosts.
#[inline]
pub fn read_cgu_pll1_q_raw() -> u32 {
    #[cfg(target_arch = "riscv32")]
    {
        unsafe { reg_read(SYSCTRL_SFR_IPCPLLQ) & CGU_PLLQ_VALID_MASK }
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        let _ = SYSCTRL_SFR_IPCPLLQ;
        0
    }
}

/// Compute nominal `PLL1` / `clkpke` output frequency in Hz from `vco_hz` and a raw
/// `SYSCTRL_SFR_IPCPLLQ` (`0x4004_00A8`) value (assuming `CGU_FDPKE = 0xFF` and `CGU_SEC[12] = 0`).
///
/// Formula (`clock-generation.md:545-550`, `sysctrl.sv:211-212`):
/// `f_pll1 = vco_hz / ((((pllq_raw >> 12) & 0x7) + 1) * (((pllq_raw >> 8) & 0x7) + 1))`.
#[inline]
pub const fn compute_pke_hz_from_pll1(vco_hz: u32, pllq_raw: u32) -> u32 {
    let q1_div = ((pllq_raw >> 12) & 0x7) + 1;
    let q2_div = ((pllq_raw >> 8) & 0x7) + 1;
    vco_hz / (q1_div * q2_div)
}

/// Compute live shared PLL VCO frequency in Hz from `SYSCTRL_SFR_IPCPLLMN` (`0x4004_00A0`)
/// and `SYSCTRL_SFR_CGUSEL1` (`0x4004_0030`).
///
/// Per `sysctrl.sv:299`, the RTL hardwires `.pll_f('0)` on `cgupll`, so hardware always runs
/// integer mode `F_vco = F_clksys * N / M`. Returns `None` on non-`riscv32` hosts or if `M == 0`.
pub fn read_pll_vco_hz() -> Option<u32> {
    #[cfg(target_arch = "riscv32")]
    {
        let (mn, sel1) = unsafe {
            (
                reg_read(SYSCTRL_SFR_IPCPLLMN),
                reg_read(SYSCTRL_SFR_CGUSEL1),
            )
        };
        let m = (mn >> 12) & 0x1F;
        let n = mn & 0x0FFF;
        if m == 0 || n == 0 {
            return None;
        }
        let fref_hz: u64 = if (sel1 & 1) != 0 {
            XTAL_HZ as u64
        } else {
            OSC_HZ as u64
        };
        let vco_hz = (fref_hz * (n as u64)) / (m as u64);
        u32::try_from(vco_hz).ok()
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        let _ = (SYSCTRL_SFR_IPCPLLMN, SYSCTRL_SFR_CGUSEL1);
        None
    }
}

/// Safely update the `PLL1` post-dividers (`q1` in `[14:12]`, `q2` in `[10:8]`) in
/// `SYSCTRL_SFR_IPCPLLQ` (`0x4004_00A8`), preserving all other bits (including `PLL0` in `[7:0]`).
///
/// - Validates `1 <= q1 <= 7`, `1 <= q2 <= 7`, and `q1 * q2 >= 7` (`<= 300 MHz` at `2.1 GHz` VCO,
///   never exceeding `PKERAM`'s 300 MHz datasheet ceiling); returns `Err(())` without touching
///   hardware if any constraint is violated.
/// - Because `PLL0` and `PLL1` share a single VCO (`cgupll.sv:83,100-133`), committing
///   `IPCARIPFLOW = 0x32` briefly stops `clkpll0`. On `riscv32`, this function masks M-mode
///   interrupts, glitchlessly switches `clktop` to `clksys` (`CGUSEL0 = 0`, `CGUSET = 0x32`),
///   power-cycles and commits `IPCPLLQ`, waits for VCO lock + bounded-polls `SYSCTRL_SFR_CGUFSVLD`
///   for both `clkpll0` (bit 1) AND `clkpll1` (bit 0) valid (`MED-1`, zero `wfi`), restores
///   `CGUSEL0 = 1` ONLY if `CGU_FSVLD` succeeded (otherwise keeps CPU & WDT safely on 48 MHz
///   `clksys` and returns `Err(())`), and returns the read-back 15-bit `IPCPLLQ` value.
/// - If `IPCPLLQ` already holds `(q1, q2)` while `CGUSEL0 == 1` and both PLLs are valid, returns
///   `Ok(current_raw)` immediately without re-locking the PLL.
/// - On non-`riscv32` hosts, validates arguments and returns `Ok(encoded_pll1_bits)`.
///
/// # Safety
/// Must be called in M-mode on Baochip-1x when no SCE PKE operation is in flight.
/// Briefly runs the CPU on `clksys` (48 MHz XTAL) while the shared PLL re-locks (~20 ms).
pub unsafe fn set_pke_pll1_dividers(q1: u8, q2: u8) -> Result<u32, ()> {
    if (q1 as u16).saturating_mul(q2 as u16) < MIN_PKE_PLL1_DIVISOR {
        return Err(());
    }
    let encoded_only = encode_pke_pll1_q(0, q1, q2).ok_or(())?;

    #[cfg(target_arch = "riscv32")]
    {
        unsafe {
            // BAORT-44-M2: Mask M-mode global interrupts BEFORE pre-check MMIO reads (`IPCPLLMN`,
            // `CGUSEL1`, `IPCPLLQ`, `CGUSEL0`, `CGUFSVLD`) so no ISR can race against clock-tree
            // state; RAII `MieGuard` restores `mstatus.MIE` on every exit path.
            let _mie_guard = MieGuard::mask();

            // `LOW-01`: Dynamically verify exact `vco_hz / div <= 300 MHz` (`PKERAM` ceiling)
            // without integer-division truncation against live VCO.
            let vco_hz = read_pll_vco_hz().ok_or(())?;
            let div = (q1 as u32) * (q2 as u32);
            if (vco_hz as u64) > 300_000_000u64 * (div as u64) {
                return Err(());
            }

            let old_q = reg_read(SYSCTRL_SFR_IPCPLLQ) & CGU_PLLQ_VALID_MASK;
            let new_q = (old_q & !CGU_PLLQ_PLL1_MASK) | encoded_only;
            let sel0_now = reg_read(SYSCTRL_SFR_CGUSEL0);
            if new_q == old_q
                && (sel0_now & 1) != 0
                && (reg_read(SYSCTRL_SFR_CGUFSVLD) & CGU_FSVLD_PLLS_MASK) == CGU_FSVLD_PLLS_MASK
            {
                return Ok(old_q);
            }

            // 0. Ensure `CGU_FSCR` is non-zero so `CGU_FSVLD` actively updates on `clksys`.
            if (reg_read(SYSCTRL_SFR_CGUFSCR) & 0xFFFF) == 0 {
                reg_write(SYSCTRL_SFR_CGUFSCR, FREQ_OSC_MHZ);
                reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);
                memory_fence();
            }

            // 1. Switch clktop (+ clkpketop via cgucore.sv:134) off PLL onto clksys (48 MHz XTAL).
            let orig_sel0 = reg_read(SYSCTRL_SFR_CGUSEL0);
            if (orig_sel0 & 1) != 0 {
                reg_write(SYSCTRL_SFR_CGUSEL0, orig_sel0 & !1);
                reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);
                memory_fence();
                spin_nop_loops(1_000);
            }

            // 2. Power down shared PLL VCO (`CRIT-1`: clear `IPCEN[1]`, set `IPCLPEN[1]`, `IPCARIPFLOW = 0x32`).
            set_pll_power(false);
            spin_nop_loops(4_096);

            // 3. Latch updated `IPCPLLQ` (preserving PLL0 dividers in `[7:0]` and all non-PLL1 bits).
            reg_write(SYSCTRL_SFR_IPCPLLQ, new_q);
            reg_write(SYSCTRL_SFR_IPCARIPFLOW, IPCARIPFLOW_PLL_COMMIT);
            memory_fence();

            // 4. Power PLL back up (`CRIT-1`: MUST set `IPCEN[1] = 1` per `sysctrl.sv:685` so `ipc_pllen = 1`
            //    while `CGUSEL0 == 0`), wait for VCO settle (~16 ms @ 24 MHz aclk; zero WFI), and
            //    bounded-poll `SYSCTRL_SFR_CGUFSVLD` for `clkpll0` (bit 1) + `clkpll1` (bit 0)
            //    valid BEFORE touching `CGUSEL0` (`MED-1`).
            set_pll_power(true);
            spin_nop_loops(65_536);

            let plls_valid = poll_pll_fsvld();
            let mut res: Result<u32, ()> = Err(());

            // 5. Switch `clktop` onto locked PLL ONLY if `CGU_FSVLD` confirmed both PLL outputs
            //    are valid; on timeout do NOT switch `CGUSEL0 = 1` (stay safely on 48 MHz `clksys`).
            if plls_valid {
                let target_sel0 = orig_sel0 | 1;
                reg_write(SYSCTRL_SFR_CGUSEL0, target_sel0);
                reg_write(SYSCTRL_SFR_CGUSET, CGUSET_COMMIT);
                memory_fence();
                spin_nop_loops(2_000);
                if (reg_read(SYSCTRL_SFR_CGUSEL0) & 1) != 0 {
                    res = Ok(reg_read(SYSCTRL_SFR_IPCPLLQ) & CGU_PLLQ_VALID_MASK);
                }
            }

            // `_mie_guard` restores `mstatus.MIE` unconditionally on drop.
            res
        }
    }

    #[cfg(not(target_arch = "riscv32"))]
    {
        Ok(encoded_only)
    }
}

/// Convert a raw 16-bit `CGU_FSFREQ*` count into Hz using the exact `freqmeter.sv` formula:
/// `f_in = raw_count * clksys_hz / fscr` (rounded to nearest Hz).
///
/// Returns `None` if `raw_count == 0`, `fscr == 0`, or the result overflows `u32`.
#[inline]
pub const fn decode_fsfreq_hz(raw_count: u16, clksys_hz: u32, fscr: u16) -> Option<u32> {
    if raw_count == 0 || fscr == 0 || clksys_hz == 0 {
        return None;
    }
    let denom = fscr as u64;
    let hz = ((raw_count as u64) * (clksys_hz as u64) + denom / 2) / denom;
    if hz > u32::MAX as u64 {
        None
    } else {
        Some(hz as u32)
    }
}

/// Measure live `clkpke` frequency in Hz from the CGU hardware frequency sensor
/// (`SYSCTRL_SFR_CGUFSSR_FSFREQ0[15:0]` @ `0x4004_0040`, valid bit `CGU_FSVLD[6]` @ `0x4004_0050`).
///
/// Verified safe read-only `apb_sr` access (`sysctrl.sv:643-653,849-851`, `freqmeter.sv:18-63`).
/// Resolution is `clksys_hz / CGU_FSCR` (= 1 MHz/LSB when on 48 MHz XTAL with `CGU_FSCR = 48`).
/// Returns `None` on non-`riscv32` hosts, when `clkpke` is stopped (`fsvld[6] == 0`), or if `CGU_FSCR == 0`.
pub fn measure_pke_freq_hz() -> Option<u32> {
    #[cfg(target_arch = "riscv32")]
    {
        let (fsvld, fsfreq0, fscr, sel1) = unsafe {
            (
                reg_read(SYSCTRL_SFR_CGUFSVLD),
                reg_read(SYSCTRL_SFR_CGUFSSR_FSFREQ0),
                reg_read(SYSCTRL_SFR_CGUFSCR),
                reg_read(SYSCTRL_SFR_CGUSEL1),
            )
        };
        if (fsvld & CGU_FSVLD_CLKPKE_BIT) == 0 {
            return None;
        }
        let clksys_hz = if (sel1 & 1) != 0 { XTAL_HZ } else { OSC_HZ };
        decode_fsfreq_hz((fsfreq0 & 0xFFFF) as u16, clksys_hz, (fscr & 0xFFFF) as u16)
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        let _ = (
            SYSCTRL_SFR_CGUFSVLD,
            SYSCTRL_SFR_CGUFSSR_FSFREQ0,
            SYSCTRL_SFR_CGUFSCR,
            SYSCTRL_SFR_CGUSEL1,
        );
        None
    }
}

/// Measure live raw `clkpll1` output frequency in Hz (before `CGU_FDPKE` / `CGU_SEC[12]`)
/// from `SYSCTRL_SFR_CGUFSSR_FSFREQ3[15:0]` (`0x4004_004C`, valid bit `CGU_FSVLD[0]`).
///
/// Verified safe read-only `apb_sr` access (`sysctrl.sv:650,849-850`). Returns `None` on
/// non-`riscv32` hosts or when `clkpll1` is not running (`fsvld[0] == 0`).
pub fn measure_pll1_freq_hz() -> Option<u32> {
    #[cfg(target_arch = "riscv32")]
    {
        let (fsvld, fsfreq3, fscr, sel1) = unsafe {
            (
                reg_read(SYSCTRL_SFR_CGUFSVLD),
                reg_read(SYSCTRL_SFR_CGUFSSR_FSFREQ3),
                reg_read(SYSCTRL_SFR_CGUFSCR),
                reg_read(SYSCTRL_SFR_CGUSEL1),
            )
        };
        if (fsvld & CGU_FSVLD_CLKPLL1_BIT) == 0 {
            return None;
        }
        let clksys_hz = if (sel1 & 1) != 0 { XTAL_HZ } else { OSC_HZ };
        decode_fsfreq_hz((fsfreq3 & 0xFFFF) as u16, clksys_hz, (fscr & 0xFFFF) as u16)
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        let _ = SYSCTRL_SFR_CGUFSSR_FSFREQ3;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pll_700mhz_is_exact() {
        let p = find_pll_params(700_000_000, false).unwrap();
        assert_eq!((p.m, p.n, p.frac, p.q0, p.q1), (4, 175, 0, 1, 3));
        assert_eq!(p.actual_freq_hz, 700_000_000);
        assert_eq!(p.error_ppm, 0);

        // LOW-01: Integer-only PLL search never emits non-zero `frac`, and clamped `perclk`
        // works even when `fclk_hz < 2 * TARGET_PERCLK_HZ` (e.g., 100 MHz fclk -> 50 MHz aclk).
        for &fclk in &[100_000_000u32, 150_000_000, 350_000_000, 700_000_000] {
            let pp = find_pll_params(fclk, false).unwrap();
            assert_eq!(pp.frac, 0);
            let target_perclk = TARGET_PERCLK_HZ.min(fclk / 2);
            assert!(find_optimal_divider(fclk / 2, target_perclk).is_some());
        }
    }

    #[test]
    fn pll_700mhz_and_perclk_100mhz_consts_match_solvers_exactly() {
        assert_eq!(find_pll_params(DEFAULT_FCLK_HZ, false), Some(PLL0_700MHZ));
        assert_eq!(
            find_optimal_divider(DEFAULT_ACLK_HZ, TARGET_PERCLK_HZ),
            Some(PERCLK_100MHZ_AT_350MHZ)
        );
    }

    #[test]
    fn perclk_divider_hits_100mhz_target() {
        let d = find_optimal_divider(350_000_000, TARGET_PERCLK_HZ).unwrap();
        // 350 MHz * (fd2+1) / ((fd0+1) * 256) should be within 0.2% of 100 MHz
        assert!(d.actual_freq_hz.abs_diff(100_000_000) < 250_000);
        assert!(d.error_ppm < 2_500);
    }

    #[test]
    fn compute_pke_hz_from_pll1_known_dividers() {
        const VCO_2100_MHZ: u32 = 2_100_000_000;

        // `pke_clock_init()` writes `0x2300` -> q1=3 (bits[14:12]=2), q2=4 (bits[10:8]=3), div=12.
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x2300), 175_000_000);
        // Preserved PLL0 bits (`0x0020` for 700 MHz) must not affect PLL1 calculation.
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x2320), 175_000_000);
        // Buggy `init_clock_asic(700 MHz)` writes `0x8020` -> hardware truncates to 15-bit `0x0020`
        // (q1=1, q2=1 -> div=1 -> 2.1 GHz out of spec!).
        let boot1_written: u32 = ((4 * (3u32 - 1)) << 12) | ((3u32 - 1) << 4);
        assert_eq!(boot1_written, 0x8020);
        let hw_latched = boot1_written & CGU_PLLQ_VALID_MASK;
        assert_eq!(hw_latched, 0x0020);
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, hw_latched), 2_100_000_000);

        // Other exact VCO = 2,100 MHz operating points:
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x0620), 300_000_000); // 1 * 7 = 7
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x1220), 350_000_000); // 2 * 3 = 6
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x1420), 210_000_000); // 2 * 5 = 10
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x2420), 140_000_000); // 3 * 5 = 15
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x6620), 42_857_142);  // 7 * 7 = 49
        assert_eq!(compute_pke_hz_from_pll1(VCO_2100_MHZ, 0x7720), 32_812_500);  // 8 * 8 = 64
    }

    #[test]
    fn encode_pke_pll1_q_validates_and_preserves_other_bits() {
        // Out-of-range arguments must be rejected.
        for bad in [0u8, 8, 9, 255] {
            assert_eq!(encode_pke_pll1_q(0x0020, bad, 4), None);
            assert_eq!(encode_pke_pll1_q(0x0020, 3, bad), None);
        }

        // Valid `(3, 4)` matches `0x2300` and preserves PLL0 `[7:0]` + bit 11.
        assert_eq!(encode_pke_pll1_q(0x0020, 3, 4), Some(0x2320));
        assert_eq!(encode_pke_pll1_q(0x08AB, 3, 4), Some(0x2BAB));

        // Exhaustive round-trip across all 49 valid `(q1, q2)` pairs.
        const VCO_2100_MHZ: u32 = 2_100_000_000;
        for q1 in 1u8..=7 {
            for q2 in 1u8..=7 {
                let raw = encode_pke_pll1_q(0x0020, q1, q2).unwrap();
                assert_eq!(raw & 0x00FF, 0x0020);
                assert_eq!(raw & !CGU_PLLQ_VALID_MASK, 0);
                let hz = compute_pke_hz_from_pll1(VCO_2100_MHZ, raw);
                assert_eq!(hz, VCO_2100_MHZ / ((q1 as u32) * (q2 as u32)));
            }
        }
    }

    #[test]
    fn set_pke_pll1_dividers_host_validation_and_encoding() {
        unsafe {
            assert_eq!(set_pke_pll1_dividers(0, 4), Err(()));
            assert_eq!(set_pke_pll1_dividers(3, 0), Err(()));
            assert_eq!(set_pke_pll1_dividers(8, 4), Err(()));
            assert_eq!(set_pke_pll1_dividers(3, 8), Err(()));
            // Enforce `q1 * q2 >= 7` (`<= 300 MHz` at 2.1 GHz VCO — PKERAM datasheet ceiling).
            for (bad_q1, bad_q2) in [(1, 1), (1, 6), (6, 1), (2, 2), (2, 3), (3, 2)] {
                assert_eq!(set_pke_pll1_dividers(bad_q1, bad_q2), Err(()));
            }
            // Valid Wave 6A ladder operating points (`175, 210, 233.3, 262.5, 300 MHz`) + max div.
            assert_eq!(set_pke_pll1_dividers(3, 4), Ok(0x2300));
            assert_eq!(set_pke_pll1_dividers(2, 5), Ok(0x1400));
            assert_eq!(set_pke_pll1_dividers(3, 3), Ok(0x2200));
            assert_eq!(set_pke_pll1_dividers(2, 4), Ok(0x1300));
            assert_eq!(set_pke_pll1_dividers(1, 7), Ok(0x0600));
            assert_eq!(set_pke_pll1_dividers(7, 7), Ok(0x6600));
        }
        // Verify `CGU_FSVLD` bit positions (`MED-1`).
        assert_eq!(CGU_FSVLD_CLKPLL1_BIT, 1 << 0);
        assert_eq!(CGU_FSVLD_CLKPLL0_BIT, 1 << 1);
        assert_eq!(CGU_FSVLD_PLLS_MASK, 0b11);
        assert_eq!(CGU_FSVLD_CLKPKE_BIT, 1 << 6);
    }

    #[test]
    fn decode_fsfreq_hz_matches_freqmeter_rtl() {
        // 48 MHz XTAL with default CGU_FSCR = 48 -> exact 1 MHz/LSB.
        assert_eq!(decode_fsfreq_hz(175, XTAL_HZ, 48), Some(175_000_000));
        assert_eq!(decode_fsfreq_hz(300, XTAL_HZ, 48), Some(300_000_000));
        assert_eq!(decode_fsfreq_hz(700, XTAL_HZ, 48), Some(700_000_000));
        // 32 MHz internal OSC with CGU_FSCR = 32 -> exact 1 MHz/LSB; with FSCR = 48 -> 2/3 MHz/LSB.
        assert_eq!(decode_fsfreq_hz(175, OSC_HZ, 32), Some(175_000_000));
        assert_eq!(decode_fsfreq_hz(262, OSC_HZ, 48), Some(174_666_667));
        // Zero count or zero reference divisor -> None.
        assert_eq!(decode_fsfreq_hz(0, XTAL_HZ, 48), None);
        assert_eq!(decode_fsfreq_hz(175, XTAL_HZ, 0), None);
        assert_eq!(decode_fsfreq_hz(175, 0, 48), None);
    }

    #[test]
    fn host_safe_pke_clock_helpers_do_not_touch_mmio() {
        assert_eq!(read_cgu_pll1_q_raw(), 0);
        assert_eq!(read_pll_vco_hz(), None);
        assert_eq!(measure_pke_freq_hz(), None);
        assert_eq!(measure_pll1_freq_hz(), None);
    }

    #[test]
    fn find_pll_params_clamps_error_ppm_on_tiny_targets() {
        // BAORT-44-L6: Very small targets where actual_freq / target > u32::MAX / 1e6 must
        // saturate `error_ppm` at `u32::MAX` instead of truncating to a bogus small error.
        if let Some(p) = find_pll_params(1, false) {
            assert_eq!(p.error_ppm, u32::MAX);
        }
    }
}
