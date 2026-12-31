//! Compact, zero-alloc hardware telemetry snapshot (`ChipTelemetrySnapshot`).
//!
//! `sample_hardware()` / `sample_with_bus()` performs **strictly read-only** reads of
//! whitelisted Baochip-1x CSRs and MMIO status registers — zero writes, zero side effects,
//! zero `RRC`/`EVC`/`BLEP-003` accesses, and zero sensitive pointer/secret disclosures.

use crate::bus::{HardwareBus, TelemetryBus, read_csr64_const, read_mmio64_const};
use crate::regs::*;

/// Silicon metal-mask stepping (`BLEP-004`).
///
/// NOTE: Cannot be detected safely at runtime without touching `RRC_CR` (`0x4000_0000`),
/// which is strictly forbidden. Populate from build metadata / `boot1 audit` output.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum SiliconStepping {
    #[default]
    Unknown = 0,
    A0 = 1,
    A1 = 2,
}

/// Decoded Corigine USB 2.0 UDC negotiated link speed (`PORTSC[13:10]`).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum UsbLinkSpeed {
    #[default]
    Disconnected = 0,
    FullSpeed12Mbps = 1,
    HighSpeed480Mbps = 3,
}

/// Safe read-only VexRiscv cache geometry (`VexRiscv_CramSoC.v`).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct CpuIdSnapshot {
    /// Custom CSR `0xCC0`: `[12:0]` = way size in bytes (`4096`), `[25:20]` = line bytes (`32`).
    pub dcache_info: u32,
}

impl CpuIdSnapshot {
    /// Bytes per D-cache way (`dcache_info[12:0]`, `4096` on Baochip-1x).
    #[inline]
    pub const fn dcache_way_bytes(&self) -> u32 {
        self.dcache_info & 0x1FFF
    }

    /// Total D-cache size in bytes assuming 4-way Baochip-1x `DBusCachedPlugin` (`16,384 B`).
    #[inline]
    pub const fn dcache_total_bytes(&self) -> u32 {
        self.dcache_way_bytes() * 4
    }

    /// D-cache line size in bytes (`dcache_info[25:20]`, `32` on Baochip-1x).
    #[inline]
    pub const fn dcache_line_bytes(&self) -> u32 {
        (self.dcache_info >> 20) & 0x3F
    }
}

/// Hardware CGU frequency meter readings & derived bus frequencies (zero-float integer math).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockSnapshot {
    /// Measured `FCLK` (BIO clock) in MHz (`CGU_FSFREQ0[31:16]`).
    pub fclk_mhz: u16,
    /// Derived `ACLK` (VexRiscv CPU) in kHz (e.g. `350_000`).
    pub aclk_khz: u32,
    /// Derived `PCLK` (SYSCTRL/WDT/DUART) in kHz (e.g. `43_750`).
    pub pclk_khz: u32,
}

/// PMU supply rail status and nominal LDO target.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowerThermalSnapshot {
    /// `PMU_SR[4:0]` real-time ready flags (`0x1F` = POR, VR85D, VR85A, VR25, BG all ready).
    pub pmu_ready_mask: u8,
    /// `PMU_FR[4:0]` sticky under-voltage / brownout flags since POR (`0` = healthy).
    pub pmu_fault_mask: u8,
    /// Nominal digital core `VDD85D` LDO target in mV decoded from `PMU_CR` + `PMU_TRM0`.
    pub vdd85d_target_mv: u16,
}

impl PowerThermalSnapshot {
    /// Returns `true` if all 5 PMU rails (`POR`, `VR85D`, `VR85A`, `VR25`, `BG`) report ready.
    #[inline]
    pub const fn all_rails_ready(&self) -> bool {
        (self.pmu_ready_mask & 0x1F) == 0x1F
    }

    /// Die junction temperature in tenths of °C (always `None`; passive-only telemetry).
    #[inline]
    pub const fn die_temp_tenths_c(&self) -> Option<i16> {
        None
    }
}

/// ARM CMSDK Watchdog & RCU reset source snapshot.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct WatchdogResetSnapshot {
    /// Estimated milliseconds until next WDT expiry (computed from `pclk_khz`).
    pub wdt_remaining_ms: u32,
    /// Masked `RCUSRCFR[8:0]` hardware reset reason bits.
    pub reset_reason_bits: u16,
}

impl WatchdogResetSnapshot {
    #[inline]
    pub const fn reset_by_wdt(&self) -> bool {
        (self.reset_reason_bits & (1 << 1)) != 0
    }
    #[inline]
    pub const fn reset_by_sw_chip(&self) -> bool {
        (self.reset_reason_bits & (1 << 5)) != 0
    }
    #[inline]
    pub const fn reset_by_por(&self) -> bool {
        (self.reset_reason_bits & (1 << 8)) != 0
    }
    #[inline]
    pub const fn reset_by_voltage_detector(&self) -> bool {
        (self.reset_reason_bits & (1 << 7)) != 0
    }
    #[inline]
    pub const fn reset_by_security(&self) -> bool {
        (self.reset_reason_bits & (1 << 6)) != 0
    }
}

/// Safe read-only BIO-BDMA coprocessor status (`bio_bdma.sv`).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct BioStatusSnapshot {
    /// Bitmask `[3:0]` of enabled BIO cores (`SFR_CTRL[3:0]`).
    pub cores_enabled_mask: u8,
    /// `true` if `CGU_ICLKGR[7]` (`Bio_bdma`) clock is enabled.
    pub clock_enabled: bool,
}

/// Safe read-only Corigine USB 2.0 HS UDC status (`0x5020_2400`).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct UsbStatusSnapshot {
    pub portsc: u32,
    /// `true` if `CGU_ICLKGR[4]` (`UDC`) clock is enabled.
    pub clock_enabled: bool,
}

impl UsbStatusSnapshot {
    /// Negotiated USB link speed (`PORTSC[13:10]`: `3` = HS 480 Mbps, `1` = FS 12 Mbps).
    #[inline]
    pub const fn speed(&self) -> UsbLinkSpeed {
        match (self.portsc >> 10) & 0x0F {
            1 => UsbLinkSpeed::FullSpeed12Mbps,
            3 => UsbLinkSpeed::HighSpeed480Mbps,
            _ => UsbLinkSpeed::Disconnected,
        }
    }
}

/// Complete compact Baochip-1x hardware telemetry snapshot (zero heap, `Copy`, `#![no_std]`).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChipTelemetrySnapshot {
    /// Monotonic 64-bit `TickTimer` uptime in milliseconds.
    pub uptime_ms: u64,
    /// 64-bit VexRiscv `mcycle` counter.
    pub mcycle: u64,
    /// 64-bit VexRiscv `minstret` counter.
    pub minstret: u64,
    pub cpu: CpuIdSnapshot,
    pub clocks: ClockSnapshot,
    pub power: PowerThermalSnapshot,
    pub wdt: WatchdogResetSnapshot,
    pub bio: BioStatusSnapshot,
    pub usb: UsbStatusSnapshot,
    pub stepping: SiliconStepping,
}

impl ChipTelemetrySnapshot {
    /// Sample all safe read-only Baochip-1x CSRs and MMIO status registers directly from hardware.
    ///
    /// Preserves `self.stepping` and any previously recorded opt-in `die_temp_*` fields.
    ///
    /// Note: Assumes bare-metal M-mode execution with identity-mapped Baochip-1x MMIO (matching
    /// `HardwareBus::new()`); callers in non-M-mode environments should construct an appropriate
    /// [`TelemetryBus`] and call [`Self::sample_with_bus`].
    pub fn sample_hardware(&mut self) {
        // SAFETY: `sample_hardware` is strictly for bare-metal M-mode Baochip-1x firmware with
        // identity-mapped read-only telemetry MMIO & CSRs; `HardwareBus` enforces strict MMIO/CSR
        // whitelists and `CGU_ICLKGR` clock-gate checks before any volatile read or `csrr`.
        let bus = unsafe { HardwareBus::new() };
        self.sample_with_bus(&bus);
    }

    /// Sample all safe read-only telemetry registers through an arbitrary [`TelemetryBus`].
    ///
    /// Strictly read-only: issues ZERO MMIO writes and NEVER touches `RRC`, `EVC`, `QFC`,
    /// `BLEP-003` write-only BIO SFRs, destructive BIO FIFO pops, `SCE`/`TRNG`, or RRAM.
    pub fn sample_with_bus<B: TelemetryBus>(&mut self, bus: &B) {
        // 1. VexRiscv CSRs (verified present in `VexRiscv_CramSoC.v`, zero HPM reads)
        self.mcycle = read_csr64_const::<CSR_MCYCLE, CSR_MCYCLEH, _>(bus);
        self.minstret = read_csr64_const::<CSR_MINSTRET, CSR_MINSTRETH, _>(bus);
        self.cpu = CpuIdSnapshot {
            dcache_info: bus.read_csr_const::<CSR_DCACHE_INFO>(),
        };

        // 2. TickTimer uptime
        self.uptime_ms = read_mmio64_const::<TICKTIMER_TIME0, TICKTIMER_TIME1, _>(bus);

        // 3. CGU Frequency Meters, Bus Dividers & Peripheral Clock Gates
        let sel0 = bus.read_mmio32_const::<CGU_SEL0>();
        let sel1 = bus.read_mmio32_const::<CGU_SEL1>();
        let fd_fclk = bus.read_mmio32_const::<CGU_FD_FCLK>() as u8;
        let fd_aclk = bus.read_mmio32_const::<CGU_FD_ACLK>() as u8;
        let fd_pclk = bus.read_mmio32_const::<CGU_FD_PCLK>() as u8;

        let f0 = bus.read_mmio32_const::<CGU_FSFREQ0>();
        let f3 = bus.read_mmio32_const::<CGU_FSFREQ3>();
        let fscr = bus.read_mmio32_const::<CGU_FSCR>() as u16;
        let iclk_gates = bus.read_mmio32_const::<CGU_ICLKGR>();

        let clksys_mhz: u32 = if (sel1 & 1) != 0 { 48 } else { 32 };
        let fclk_mhz = scale_fsfreq_mhz(f0 >> 16, clksys_mhz, fscr);
        let pll0_mhz = scale_fsfreq_mhz(f3 >> 16, clksys_mhz, fscr);

        // Derive clktop_khz from measured PLL0 (if selected and non-zero) else clksys or FCLK.
        let clktop_khz: u32 = if (sel0 & 1) != 0 {
            if pll0_mhz != 0 {
                (pll0_mhz as u32) * 1_000
            } else if fd_fclk != 0 && fclk_mhz != 0 {
                compute_clktop_khz_from_fclk(fclk_mhz, fd_fclk)
            } else {
                0
            }
        } else {
            clksys_mhz * 1_000
        };

        let aclk_khz = divide_khz_by_fd(clktop_khz, fd_aclk);
        let pclk_khz = divide_khz_by_fd(clktop_khz, fd_pclk);
        self.clocks = ClockSnapshot {
            fclk_mhz,
            aclk_khz,
            pclk_khz,
        };

        // 4. PMU supply rails & nominal VDD85D target
        let pmu_cr = bus.read_mmio32_const::<PMU_CR>();
        let pmu_trm0 = bus.read_mmio32_const::<PMU_TRM0>();
        self.power.pmu_ready_mask = (bus.read_mmio32_const::<PMU_SR>() & 0x1F) as u8;
        self.power.pmu_fault_mask = (bus.read_mmio32_const::<PMU_FR>() & 0x1F) as u8;
        self.power.vdd85d_target_mv =
            decode_vdd85_target_mv(((pmu_trm0 >> 3) & 0x1F) as u8, (pmu_cr & (1 << 0)) != 0);

        // 5. Watchdog & RCU reset source
        let wdt_value = bus.read_mmio32_const::<WDT_VALUE>();
        let reset_reason_bits = (bus.read_mmio32_const::<RCU_SRCFR>() & 0x01FF) as u16;
        // Default PCLK fallback = 43_750 kHz (43.75 MHz) if frequency meter hasn't settled yet.
        let pclk_khz_eff = if pclk_khz != 0 { pclk_khz } else { 43_750 };
        self.wdt = WatchdogResetSnapshot {
            wdt_remaining_ms: wdt_value / pclk_khz_eff,
            reset_reason_bits,
        };

        // 6. BIO-BDMA safe read-only status (ONLY if `CGU_ICLKGR[7]` is enabled!)
        if (iclk_gates & CGU_ICLKGR_BIO_BDMA_BIT) != 0 {
            let ctrl = bus.read_mmio32_const::<BIO_SFR_CTRL>();
            self.bio = BioStatusSnapshot {
                cores_enabled_mask: (ctrl & 0x0F) as u8,
                clock_enabled: true,
            };
        } else {
            self.bio = BioStatusSnapshot::default();
        }

        // 7. Corigine USB-HS safe read-only status (ONLY if `CGU_ICLKGR[4]` is enabled!)
        if (iclk_gates & CGU_ICLKGR_UDC_BIT) != 0 {
            self.usb = UsbStatusSnapshot {
                portsc: bus.read_mmio32_const::<USB_PORTSC>(),
                clock_enabled: true,
            };
        } else {
            self.usb = UsbStatusSnapshot::default();
        }
    }
}

/// Compute nominal `VDD85` regulator target in millivolts from `PMU_CR` & `PMU_TRM0`.
///
/// Exact integer reproduction of `pmu.md:538-573` VDD85 Trim Table (`0 mV` error across all 32 steps).
#[inline]
pub const fn decode_vdd85_target_mv(trim5: u8, high_perf_mode: bool) -> u16 {
    let voutp60_mv: u32 = 520 + 5 * ((trim5 & 0x1F) as u32);
    let num = if high_perf_mode { 19 } else { 16 };
    ((voutp60_mv * num) / 12) as u16
}

/// Exact pure-`u32` calculation of `min(u32::MAX, (fclk_mhz * 1000 * 256) / (fd_fclk + 1))`,
/// avoiding 64-bit `__udivdi3` on RV32IMAC while remaining bit-exact across all `u16 x u8` inputs.
#[inline]
pub(crate) const fn compute_clktop_khz_from_fclk(fclk_mhz: u16, fd_fclk: u8) -> u32 {
    let d = (fd_fclk as u32) + 1;
    let n = (fclk_mhz as u32) * 1_000;
    (n / d)
        .saturating_mul(256)
        .saturating_add(((n % d) * 256) / d)
}

/// Convert raw 16-bit `CGU_FSFREQ*` halfword to integer MHz: `raw * clksys_mhz / fscr`.
#[inline]
const fn scale_fsfreq_mhz(raw: u32, clksys_mhz: u32, fscr: u16) -> u16 {
    if fscr == 0 || fscr == clksys_mhz as u16 {
        return raw as u16;
    }
    let val = (raw * clksys_mhz + (fscr as u32 / 2)) / (fscr as u32);
    if val > u16::MAX as u32 { u16::MAX } else { val as u16 }
}

/// Apply CGU 8-bit frequency divider (`0xFF` = 1/1, `0x7F` = 1/2, `0x3F` = 1/4, `0x00` = off).
#[inline]
const fn divide_khz_by_fd(in_khz: u32, fd: u8) -> u32 {
    if fd == 0 {
        return 0;
    }
    ((in_khz as u64 * ((fd as u64) + 1)) / 256) as u32
}
