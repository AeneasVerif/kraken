//! Dabao USB hardware `SE0` / `PROG` switch pin (`PC13`) control via `IOX @ 0x5012_F000`.
//!
//! Verified against `xous-core/libs/bao1x-hal/src/board/dabao.rs:35-65` and
//! `BAO1X_ERRATA_AND_ISSUES.md` §2 P1-1.1:
//! - Clearing Corigine `USBCMD.RUN_STOP` alone does NOT drop `D+` on the wire on Dabao.
//! - Firmware MUST drive `PC13` Output LOW for ~200 ms to force a clean USB disconnect (SE0),
//!   then drive HIGH and tri-state `PC13` back to Input (with pull-up) to re-enumerate cleanly!

#[cfg(target_arch = "riscv32")]
use crate::MieGuard;
#[cfg(target_arch = "riscv32")]
use crate::regs::{
    IOX_CRAFSEL5_PC8_15, IOX_CRGO2_PC_OUT, IOX_CRGOE2_PC_OE, IOX_CRGPU2_PC_PU, IOX_DRVSEL2_PC,
    IOX_SCHMSEL2_PC, IOX_SLEWSLOW2_PC, memory_fence, reg_read, reg_write,
};

#[cfg(target_arch = "riscv32")]
const PC13_PIN: u32 = 13;
#[cfg(target_arch = "riscv32")]
const PC13_MASK: u32 = 1u32 << PC13_PIN;
/// Bit shift of PC13 inside `CRAFSEL5` (covers PC8..PC15, 2 bits per pin -> `(13 - 8) * 2 = 10`).
#[cfg(target_arch = "riscv32")]
const PC13_AF_SHIFT: u32 = (PC13_PIN - 8) * 2;
/// Bit shift of PC13 inside `DRVSEL2` (2 bits per pin -> `13 * 2 = 26`).
#[cfg(target_arch = "riscv32")]
const PC13_DRV_SHIFT: u32 = PC13_PIN * 2;

/// Assert USB `SE0` disconnect on Dabao (`PC13` configured as GPIO Output driven LOW).
pub fn usb_se0_assert() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        // Helium #48 9D-L1: Mask M-mode global interrupts around Port C `IOX` RMWs (omitting
        // `nomem` so the compiler cannot hoist MMIO accesses outside the critical section).
        let _mie_guard = MieGuard::mask();

        // Select GPIO function (0b00) on PC13.
        let af = reg_read(IOX_CRAFSEL5_PC8_15);
        reg_write(IOX_CRAFSEL5_PC8_15, af & !(0b11 << PC13_AF_SHIFT));

        // Enable pull-up & slow slew, 2 mA drive strength (matches board/dabao.rs:38-48).
        let pu = reg_read(IOX_CRGPU2_PC_PU);
        reg_write(IOX_CRGPU2_PC_PU, pu | PC13_MASK);

        let slew = reg_read(IOX_SLEWSLOW2_PC);
        reg_write(IOX_SLEWSLOW2_PC, slew | PC13_MASK);

        let drv = reg_read(IOX_DRVSEL2_PC);
        reg_write(IOX_DRVSEL2_PC, drv & !(0b11 << PC13_DRV_SHIFT));

        // Drive output LOW, then enable output driver.
        let out = reg_read(IOX_CRGO2_PC_OUT);
        reg_write(IOX_CRGO2_PC_OUT, out & !PC13_MASK);

        let oe = reg_read(IOX_CRGOE2_PC_OE);
        reg_write(IOX_CRGOE2_PC_OE, oe | PC13_MASK);
        memory_fence();
    }
}

/// Release USB `SE0` on Dabao so the host enumerates the device:
/// drives `PC13` HIGH briefly, then switches `PC13` to tri-state Input with pull-up + Schmitt trigger
/// (matches `board/dabao.rs:setup_usb_pins` + `setup_boot_pin`).
pub fn usb_se0_release() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        // Helium #48 9D-L1: Mask M-mode global interrupts around Port C `IOX` RMWs (omitting
        // `nomem` so the compiler cannot hoist MMIO accesses outside the critical section).
        let _mie_guard = MieGuard::mask();

        // Ensure GPIO function (0b00).
        let af = reg_read(IOX_CRAFSEL5_PC8_15);
        reg_write(IOX_CRAFSEL5_PC8_15, af & !(0b11 << PC13_AF_SHIFT));

        // Drive HIGH first so D+ switch releases cleanly.
        let out = reg_read(IOX_CRGO2_PC_OUT);
        reg_write(IOX_CRGO2_PC_OUT, out | PC13_MASK);
        let oe = reg_read(IOX_CRGOE2_PC_OE);
        reg_write(IOX_CRGOE2_PC_OE, oe | PC13_MASK);

        // Enable pull-up + Schmitt trigger and return PC13 to Input (tri-state).
        let pu = reg_read(IOX_CRGPU2_PC_PU);
        reg_write(IOX_CRGPU2_PC_PU, pu | PC13_MASK);
        let schm = reg_read(IOX_SCHMSEL2_PC);
        reg_write(IOX_SCHMSEL2_PC, schm | PC13_MASK);
        // BAORT-44-L5: Re-read `IOX_CRGOE2_PC_OE` immediately before clearing `PC13_MASK`.
        let oe = reg_read(IOX_CRGOE2_PC_OE);
        reg_write(IOX_CRGOE2_PC_OE, oe & !PC13_MASK);
        memory_fence();
    }
}
