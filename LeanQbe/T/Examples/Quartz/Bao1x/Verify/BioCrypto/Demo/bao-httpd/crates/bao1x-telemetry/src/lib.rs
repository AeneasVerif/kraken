//! Zero-alloc `#![no_std]` safe hardware telemetry crate for Baochip-1x (`bao1x` / Dabao).
//!
//! # Guarantees
//! - **100% `#![no_std]`, zero heap allocations, zero floating-point math**.
//! - **Strictly Read-Only Passive Sampling**: [`ChipTelemetrySnapshot::sample_hardware`] reads
//!   ONLY whitelisted, verified-present VexRiscv CSRs and side-effect-free MMIO status registers.
//! - **Hard Anti-Brick & Errata Enforcement**:
//!   - ZERO reads/writes in `RRC` (`0x4000_0000..0x4001_0000`).
//!   - ZERO reads/writes in `EVC` (`0x4004_4000..0x4004_5000`).
//!   - ZERO reads of `BLEP-003` write-only BIO SFRs or destructive BIO `SFR_RXF0..3` pops.
//!   - ZERO reads of clock-gated `QFC`, `SCE`/`TRNG`, RRAM `boot0`/`boot1`, or OWC/ACL/Slots/IFR.
//!   - ZERO reads of absent `mhpmcounter3..31` CSRs (which trap with Illegal Instruction on VexRiscv).
//!   - ZERO exposure of secret keys, raw TRNG entropy, or CPU/DMA memory pointers.

#![cfg_attr(not(test), no_std)]

pub mod bus;
pub mod perf;
pub mod regs;
pub mod snapshot;

pub use bus::{HardwareBus, TelemetryBus, read_csr64, read_mmio64};
pub use perf::{
    DeltaPerfCounters, PerfDelta, compute_active_permille, compute_milli_ipc, compute_rate_per_sec,
};
pub use snapshot::{
    BioStatusSnapshot, ChipTelemetrySnapshot, ClockSnapshot, CpuIdSnapshot, PowerThermalSnapshot,
    SiliconStepping, UsbLinkSpeed, UsbStatusSnapshot, WatchdogResetSnapshot,
    decode_vdd85_target_mv,
};

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    use super::*;
    use crate::regs::*;

    /// Auditing mock bus that records EVERY single MMIO address and CSR read.
    struct AuditBus {
        mmio: BTreeMap<usize, u32>,
        csrs: BTreeMap<u16, u32>,
        mmio_reads: RefCell<Vec<usize>>,
        csr_reads: RefCell<Vec<u16>>,
    }

    impl AuditBus {
        fn new() -> Self {
            Self {
                mmio: BTreeMap::new(),
                csrs: BTreeMap::new(),
                mmio_reads: RefCell::new(Vec::new()),
                csr_reads: RefCell::new(Vec::new()),
            }
        }

        fn realistic_dabao(bio_clk_on: bool, usb_clk_on: bool) -> Self {
            let mut b = Self::new();
            // VexRiscv verified hardware CSRs (`VexRiscv_CramSoC.v`)
            b.csrs.insert(CSR_DCACHE_INFO, 0x0200_1000); // 4096 B/way * 4 = 16 KiB, 32 B/line
            b.csrs.insert(CSR_MCYCLEH, 0x0000_0001);
            b.csrs.insert(CSR_MCYCLE, 0x2345_6789);
            b.csrs.insert(CSR_MINSTRETH, 0x0000_0000);
            b.csrs.insert(CSR_MINSTRET, 0xD000_0000);

            // TickTimer (1 ms ticks @ 350 MHz ACLK)
            b.mmio.insert(TICKTIMER_TIME1, 0);
            b.mmio.insert(TICKTIMER_TIME0, 123_456);

            // CGU: 700 MHz PLL0/FCLK, 350 MHz ACLK, 43.75 MHz PCLK
            b.mmio.insert(CGU_SEL0, 1); // PLL0
            b.mmio.insert(CGU_SEL1, 1); // XTAL 48 MHz
            b.mmio.insert(CGU_FD_FCLK, 0x0700_01FF);
            b.mmio.insert(CGU_FD_ACLK, 0x0F00_0F7F);
            b.mmio.insert(CGU_FD_PCLK, 0x7F00_010F);
            b.mmio.insert(CGU_FSFREQ0, (700 << 16) | 175); // FCLK=700, CLKPKE=175
            b.mmio.insert(CGU_FSFREQ3, (700 << 16) | 175); // PLL0=700, PLL1=175
            b.mmio.insert(CGU_FSCR, 48);
            let mut iclk_gr = 0u32;
            if usb_clk_on {
                iclk_gr |= CGU_ICLKGR_UDC_BIT;
            }
            if bio_clk_on {
                iclk_gr |= CGU_ICLKGR_BIO_BDMA_BIT;
            }
            b.mmio.insert(CGU_ICLKGR, iclk_gr);
            b.mmio.insert(RCU_SRCFR, 0xFA00 | (1 << 8) | (1 << 5)); // POR + SW chip + reserved high bits

            // PMU (`clocks.rs` 700 MHz LDO trim `0x0842_1290`: VR85D trim=18 -> 813 mV, VR85A trim=18 -> 813 mV)
            b.mmio.insert(PMU_CR, 0x0000_007C);
            b.mmio.insert(PMU_TRM0, 0x0842_1290);
            b.mmio.insert(PMU_SR, 0x1F);
            b.mmio.insert(PMU_FR, 0x00);

            // WDT (25s load @ 43.75 MHz = 1_093_750_000, half remaining = 12_500 ms)
            b.mmio.insert(WDT_VALUE, 546_875_000);

            // BIO-BDMA
            b.mmio.insert(BIO_SFR_CTRL, 0b0101); // cores 0 & 2 running
            b.mmio.insert(BIO_SFR_CONFIG, 0x0300); // filters ACTIVE (bit 7 == 0!)

            // Corigine USB-HS (connected, VBUS present, U0, HS 480 Mbps)
            b.mmio.insert(USB_PORTSC, (3 << 10) | (1 << 3) | (1 << 0)); // HS, PP, CCS, PLS=U0

            b
        }
    }

    impl TelemetryBus for AuditBus {
        fn read_mmio32(&self, addr: usize) -> u32 {
            self.mmio_reads.borrow_mut().push(addr);
            *self.mmio.get(&addr).unwrap_or(&0)
        }

        fn read_csr(&self, csr: u16) -> u32 {
            self.csr_reads.borrow_mut().push(csr);
            *self.csrs.get(&csr).unwrap_or(&0)
        }
    }

    #[test]
    fn audit_zero_forbidden_mmio_and_csr_reads() {
        for (bio_on, usb_on) in [(true, true), (true, false), (false, true), (false, false)] {
            let bus = AuditBus::realistic_dabao(bio_on, usb_on);
            let mut snap = ChipTelemetrySnapshot::default();
            snap.sample_with_bus(&bus);

            let mmio_reads = bus.mmio_reads.borrow();
            let csr_reads = bus.csr_reads.borrow();
            assert!(!mmio_reads.is_empty(), "must read whitelisted MMIO status registers");
            assert!(!csr_reads.is_empty(), "must read whitelisted CSRs");

            for &addr in mmio_reads.iter() {
                // 1. ZERO reads in RRC (0x4000_0000..0x4000_FFFF) — bricks Dabao!
                assert!(
                    !(FORBIDDEN_RRC_START..FORBIDDEN_RRC_END).contains(&addr),
                    "FORBIDDEN RRC read at 0x{addr:08X}!"
                );
                // 2. ZERO reads in EVC (0x4004_4000..0x4004_4FFF)!
                assert!(
                    !(FORBIDDEN_EVC_START..FORBIDDEN_EVC_END).contains(&addr),
                    "FORBIDDEN EVC read at 0x{addr:08X}!"
                );
                // 3. ZERO BLEP-003 write-only BIO SFR reads!
                assert!(
                    !BLEP_003_WO_BIO_ADDRS.contains(&addr),
                    "FORBIDDEN BLEP-003 WO BIO SFR read at 0x{addr:08X}!"
                );
                // 4. ZERO destructive BIO FIFO pops (0x5012_4020..2C or 0x5012_9000..CFFF)!
                assert!(
                    !(0x5012_4020..=0x5012_402F).contains(&addr)
                        && !(0x5012_9000..=0x5012_CFFF).contains(&addr),
                    "FORBIDDEN destructive BIO FIFO read at 0x{addr:08X}!"
                );
                // 5. ZERO QFC / SCE / TRNG / RRAM boot / RRAM OWC-ACL-IFR / AORAM erratum reads!
                assert!(
                    !is_mmio_forbidden(addr),
                    "FORBIDDEN MMIO read at 0x{addr:08X}!"
                );
                // 6. Strictly inside explicit whitelist!
                assert!(
                    is_mmio_whitelisted(addr),
                    "NON-WHITELISTED MMIO read at 0x{addr:08X}!"
                );
                // 7. Respect peripheral clock gates!
                if !bio_on {
                    assert!(
                        !(HW_BIO_BDMA_BASE..HW_BIO_BDMA_BASE + 0x1000).contains(&addr),
                        "BIO read at 0x{addr:08X} while CGU_ICLKGR[7] == 0!"
                    );
                }
                if !usb_on {
                    assert!(
                        !(HW_USB_DEV_BASE..HW_USB_DEV_BASE + 0x200).contains(&addr),
                        "USB read at 0x{addr:08X} while CGU_ICLKGR[4] == 0!"
                    );
                }
            }

            for &csr in csr_reads.iter() {
                assert!(
                    is_csr_whitelisted(csr),
                    "NON-WHITELISTED CSR read at 0x{csr:03X}!"
                );
                // Explicitly confirm zero absent mhpmcounter3..31 reads (would trap!)
                assert!(
                    !(0xB03..=0xB1F).contains(&csr) && !(0xB83..=0xB9F).contains(&csr),
                    "ABSENT HPM CSR read at 0x{csr:03X}!"
                );
            }
        }
    }

    #[test]
    fn whitelist_and_blacklist_are_strictly_disjoint() {
        for &addr in WHITELISTED_RO_MMIO_ADDRS.iter() {
            assert!(is_mmio_whitelisted(addr));
            assert!(
                !is_mmio_forbidden(addr),
                "Address 0x{addr:08X} is both whitelisted and forbidden!"
            );
            assert_eq!(addr & 0x3, 0, "Address 0x{addr:08X} must be 4-byte aligned!");
        }
        // Spot-check forbidden probes
        assert!(is_mmio_forbidden(0x4000_0000));
        assert!(is_mmio_forbidden(0x4000_00F0));
        assert!(is_mmio_forbidden(0x4000_FFF0));
        assert!(is_mmio_forbidden(0x4004_4000));
        assert!(is_mmio_forbidden(0x4004_4090));
        assert!(is_mmio_forbidden(0x4001_0000));
        assert!(is_mmio_forbidden(0x4002_E000));
        assert!(is_mmio_forbidden(0x6000_0000));
        assert!(is_mmio_forbidden(0x6002_0000));
        assert!(is_mmio_forbidden(0x603D_A000));
        assert!(is_mmio_forbidden(0x6040_0180));
        assert!(is_mmio_forbidden(0x5030_0000));
        assert!(is_mmio_forbidden(0x5030_2000));
        for &wo in BLEP_003_WO_BIO_ADDRS.iter() {
            assert!(is_mmio_forbidden(wo));
            assert!(!is_mmio_whitelisted(wo));
        }
    }

    #[test]
    fn realistic_dabao_snapshot_decodes_all_fields() {
        let bus = AuditBus::realistic_dabao(true, true);
        let mut snap = ChipTelemetrySnapshot::default();
        snap.stepping = SiliconStepping::A1;
        snap.sample_with_bus(&bus);

        assert_eq!(snap.stepping, SiliconStepping::A1);
        assert_eq!(snap.uptime_ms, 123_456);
        assert_eq!(snap.mcycle, 0x0000_0001_2345_6789);
        assert_eq!(snap.minstret, 0x0000_0000_D000_0000);

        // D-cache geometry
        assert_eq!(snap.cpu.dcache_way_bytes(), 4096);
        assert_eq!(snap.cpu.dcache_total_bytes(), 16_384);
        assert_eq!(snap.cpu.dcache_line_bytes(), 32);

        // Clocks
        assert_eq!(snap.clocks.fclk_mhz, 700);
        assert_eq!(snap.clocks.aclk_khz, 350_000);
        assert_eq!(snap.clocks.pclk_khz, 43_750);

        // Power rails
        assert!(snap.power.all_rails_ready());
        assert_eq!(snap.power.pmu_fault_mask, 0);
        assert_eq!(snap.power.vdd85d_target_mv, 813);
        assert_eq!(snap.power.die_temp_tenths_c(), None);

        // Watchdog & RCU reset reason (high reserved bits masked off)
        assert_eq!(snap.wdt.wdt_remaining_ms, 12_500);
        assert_eq!(snap.wdt.reset_reason_bits, (1 << 8) | (1 << 5));
        assert!(snap.wdt.reset_by_por());
        assert!(snap.wdt.reset_by_sw_chip());
        assert!(!snap.wdt.reset_by_wdt());

        // BIO-BDMA
        assert!(snap.bio.clock_enabled);
        assert_eq!(snap.bio.cores_enabled_mask, 0b0101);

        // Corigine USB-HS
        assert!(snap.usb.clock_enabled);
        assert_eq!(snap.usb.speed(), UsbLinkSpeed::HighSpeed480Mbps);

        // Snapshot compactness
        assert!(core::mem::size_of::<ChipTelemetrySnapshot>() <= 256);
        assert!(core::mem::size_of::<DeltaPerfCounters>() <= 128);
    }

    #[test]
    fn delta_perf_counters_ipc_duty_and_rolling_1s_rates() {
        let mut perf = DeltaPerfCounters::new();
        let mut snap = ChipTelemetrySnapshot::default();
        snap.uptime_ms = 1_000;
        snap.mcycle = 350_000_000;
        snap.minstret = 200_000_000;

        // First call seeds baseline
        assert!(perf.update_window(&snap, 100_000_000, 1_000).is_none());
        assert!(perf.is_initialized());

        // 500 ms later: window not elapsed yet
        snap.uptime_ms = 1_500;
        snap.mcycle += 175_000_000;
        snap.minstret += 120_000_000;
        assert!(perf.update_window(&snap, 225_000_000, 1_000).is_none());

        // 1,000 ms after baseline: +350M cycles, +245M instret (0.700 IPC), +280M idle (20.0% active)
        snap.uptime_ms = 2_000;
        snap.mcycle = 700_000_000;
        snap.minstret = 445_000_000;
        let d = perf.update_window(&snap, 380_000_000, 1_000).unwrap();
        assert_eq!(d.delta_ms, 1_000);
        assert_eq!(d.delta_cycles, 350_000_000);
        assert_eq!(d.delta_instret, 245_000_000);
        assert_eq!(d.milli_ipc, 700);
        assert_eq!(d.active_duty_permille, 200);
        assert_eq!(d.idle_duty_permille(), 800);
        assert_eq!(d.cycles_per_sec(), 350_000_000);
        assert_eq!(d.instret_per_sec(), 245_000_000);
        assert_eq!(d.kips(), 245_000);

        // Overflow-safe large u64 fallback & zero-denominator safety
        assert_eq!(compute_milli_ipc(100, 0), 0);
        assert_eq!(compute_active_permille(0, 0), 0);
        assert_eq!(compute_rate_per_sec(100, 0), 0);
        let huge = u64::MAX / 2;
        assert_eq!(compute_milli_ipc(huge, huge), 1000);
        assert_eq!(compute_milli_ipc(huge / 2, huge), 500);
    }

    #[test]
    fn vdd85_trim_table_exact_calibration() {
        // Spot-check `pmu.md:540-573` VDD85 trim table
        assert_eq!(decode_vdd85_target_mv(0, false), 693);
        assert_eq!(decode_vdd85_target_mv(0, true), 823);
        assert_eq!(decode_vdd85_target_mv(16, false), 800);
        assert_eq!(decode_vdd85_target_mv(16, true), 950);
        assert_eq!(decode_vdd85_target_mv(31, false), 900);
        assert_eq!(decode_vdd85_target_mv(31, true), 1068);
    }

    #[test]
    fn atomic_64bit_hi_lo_hi_rollover_handles_mid_read_carry() {
        struct RolloverBus {
            step: RefCell<u32>,
        }
        impl TelemetryBus for RolloverBus {
            fn read_mmio32(&self, _addr: usize) -> u32 {
                0
            }
            fn read_csr(&self, csr: u16) -> u32 {
                let mut s = self.step.borrow_mut();
                *s += 1;
                match (csr, *s) {
                    (CSR_MCYCLEH, 1) => 0x0000_0001,
                    (CSR_MCYCLE, 2) => 0x0000_0002, // rolled over right before lo read!
                    (CSR_MCYCLEH, 3) => 0x0000_0002, // mismatch detected!
                    (CSR_MCYCLE, 4) => 0x0000_0005,
                    (CSR_MCYCLEH, 5) => 0x0000_0002, // stable!
                    _ => 0,
                }
            }
        }
        let bus = RolloverBus { step: RefCell::new(0) };
        assert_eq!(read_csr64(&bus, CSR_MCYCLE, CSR_MCYCLEH), 0x0000_0002_0000_0005);
        // Audit #67 LOW: Never return a torn `(old_hi, wrapped_lo)` if `hi` keeps changing
        // across all 4 retry iterations — returns conservative boundary `(hi << 32)`.
        struct AlwaysChangingBus {
            hi: RefCell<u32>,
        }
        impl TelemetryBus for AlwaysChangingBus {
            fn read_mmio32(&self, _addr: usize) -> u32 {
                0
            }
            fn read_csr(&self, csr: u16) -> u32 {
                if csr == CSR_MCYCLEH {
                    let mut h = self.hi.borrow_mut();
                    *h += 1;
                    *h
                } else {
                    0xDEAD_BEEF
                }
            }
        }
        let changing = AlwaysChangingBus { hi: RefCell::new(0) };
        let val = read_csr64(&changing, CSR_MCYCLE, CSR_MCYCLEH);
        assert_eq!(val & 0xFFFF_FFFF, 0, "must never emit unconfirmed low word on rollover storm");
        assert_eq!(val >> 32, 5);
    }

    #[test]
    fn audit67_low_mul1000_div_round_near_u64_max_no_saturation_bias() {
        // When `num = a * 1000` is close to `u64::MAX`, `num + den/2` would saturate to `u64::MAX`
        // under the old formula, whereas remainder-based rounding stays exact!
        let a = (u64::MAX - 1000) / 1000;
        let num = a * 1000;
        assert_eq!(compute_rate_per_sec(a, num), 1);
        assert_eq!(compute_rate_per_sec(a, num + 1), 1);
        // With `den = (num / 3) * 2`, `num / den = 1` and `rem = num - den = num / 3 >= den/2`
        // (ratio = 1.5 -> rounds up to 2!), whereas old `num.saturating_add(den/2) / den` would
        // saturate to `u64::MAX / den = 1`!
        let den = (num / 3) * 2;
        assert_eq!(compute_rate_per_sec(a, den), 2);
        // Exact 0.5 boundary with smaller numerator:
        assert_eq!(compute_rate_per_sec(1, 2000), 1); // 1000 / 2000 = 0.5 -> 1
        assert_eq!(compute_rate_per_sec(1, 2001), 0); // 1000 / 2001 < 0.5 -> 0
    }

    #[test]
    fn high8_clock_gate_bits_and_med8_clktop_no_u32_overflow() {
        // HIGH-8: Verify HardwareBus::new() and required_iclkgr_bit() cover all BIO & USB regs.
        let hw = unsafe { HardwareBus::new() };
        assert_eq!(hw.read_mmio32(FORBIDDEN_RRC_START), 0);
        for &bio_addr in &[BIO_SFR_CTRL, BIO_SFR_CONFIG] {
            assert_eq!(crate::bus::required_iclkgr_bit(bio_addr), CGU_ICLKGR_BIO_BDMA_BIT);
        }
        assert_eq!(crate::bus::required_iclkgr_bit(USB_PORTSC), CGU_ICLKGR_UDC_BIT);
        assert_eq!(crate::bus::required_iclkgr_bit(CGU_ICLKGR), 0);
        assert_eq!(crate::bus::required_iclkgr_bit(WDT_VALUE), 0);
        assert_eq!(crate::bus::required_iclkgr_bit(PMU_SR), 0);
        assert_eq!(crate::bus::required_iclkgr_bit(TICKTIMER_TIME0), 0);

        // MED-8: fclk_mhz = 65535, pll0_mhz = 0, fd_fclk = 1 must NOT overflow u32 multiplication!
        let mut bus = AuditBus::realistic_dabao(false, false);
        bus.mmio.insert(CGU_SEL0, 1);
        bus.mmio.insert(CGU_FSFREQ3, 0); // pll0_mhz = 0 -> takes FCLK fallback branch
        bus.mmio.insert(CGU_FSCR, 0); // raw = f0 >> 16 directly
        bus.mmio.insert(CGU_FSFREQ0, 0xFFFF_0000); // fclk_mhz = 65535
        bus.mmio.insert(CGU_FD_FCLK, 1); // fd_fclk = 1 -> (65535 * 1000 * 256) / 2 > u32::MAX
        bus.mmio.insert(CGU_FD_ACLK, 0xFF); // 1/1 -> clamps to u32::MAX
        let mut snap = ChipTelemetrySnapshot::default();
        snap.sample_with_bus(&bus);
        assert_eq!(snap.clocks.fclk_mhz, u16::MAX);
        assert_eq!(snap.clocks.aclk_khz, u32::MAX);
    }

    #[test]
    fn pure_u32_clktop_khz_matches_u64_reference_exhaustively() {
        // Test every `fd_fclk` in `1..=255` across edge, typical, saturation-boundary, and
        // strided `fclk_mhz` values (bit-exact against the 64-bit reference formula).
        for fd_fclk in 1u8..=255 {
            let d = (fd_fclk as u64) + 1;
            let sat_threshold = ((u32::MAX as u64) * d) / (1_000 * 256);
            let interesting = [
                0u32,
                1,
                32,
                48,
                100,
                350,
                700,
                1000,
                sat_threshold.saturating_sub(2) as u32,
                sat_threshold.saturating_sub(1) as u32,
                sat_threshold as u32,
                sat_threshold.saturating_add(1) as u32,
                sat_threshold.saturating_add(2) as u32,
                u16::MAX as u32 - 1,
                u16::MAX as u32,
            ];
            for f in interesting {
                if f <= u16::MAX as u32 {
                    let fclk = f as u16;
                    let expected =
                        (((fclk as u64) * 1_000 * 256) / d).min(u32::MAX as u64) as u32;
                    let got = crate::snapshot::compute_clktop_khz_from_fclk(fclk, fd_fclk);
                    assert_eq!(
                        got, expected,
                        "mismatch for fclk_mhz={fclk}, fd_fclk={fd_fclk}"
                    );
                }
            }
            for fclk in (0u16..=u16::MAX).step_by(257) {
                let expected = (((fclk as u64) * 1_000 * 256) / d).min(u32::MAX as u64) as u32;
                let got = crate::snapshot::compute_clktop_khz_from_fclk(fclk, fd_fclk);
                assert_eq!(
                    got, expected,
                    "strided mismatch for fclk_mhz={fclk}, fd_fclk={fd_fclk}"
                );
            }
        }
    }
}
