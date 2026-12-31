//! Dabao hardware `PC13` (`SE0` / `EMS4000RSW` USB switch) and `IRQARRAY1` helpers.
//!
//! **Silicon Erratum (`BAO1X_ERRATA_AND_ISSUES.md` §P1-1 #1)**:
//! Clearing `USBCMD.RUN_STOP` does NOT drop `D+` on the USB wire! Firmware MUST
//! drive `PC13` LOW (output) for 100–250 ms to force a real wire-level SE0
//! disconnect from `boot1` or before rebooting, then drive HIGH and release
//! `PC13` back to Input (with internal pull-up enabled) so the host re-enumerates.

use crate::regs::{
    DABAO_SE0_AF_MASK, DABAO_SE0_MASK, HW_IOX_BASE, HW_IRQARRAY1_BASE, IOX_CRAFSEL5_OFFSET,
    IOX_GPIOOE_PC_OFFSET, IOX_GPIOOUT_PC_OFFSET, IOX_GPIOPU_PC_OFFSET, IRQARRAY_EV_ENABLE_OFFSET,
    IRQARRAY_EV_PENDING_OFFSET, IRQARRAY1_USBC_BIT, dma_fence, reg_read, reg_write,
};

/// Perform a 32-bit MMIO read-modify-write at `addr`, masking `mstatus.MIE` on `riscv32`
/// (`USB-44-M2`) so no local interrupt handler can race on sibling bits in shared registers
/// (such as `IOX` Port C or `IRQARRAY1.EV_ENABLE`).
///
/// # Safety
/// - `addr` must be a valid, 4-byte-aligned MMIO (or host test RAM) address.
/// - On `riscv32`, caller MUST execute in M-mode because this helper executes `csrrci`/`csrs`
///   on `mstatus`.
#[inline]
unsafe fn reg_rmw(addr: usize, clear: u32, set: u32) {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        let prev_mstatus: u32;
        // Omit `nomem` so LLVM cannot reorder MMIO accesses outside the MIE-masked window.
        core::arch::asm!(
            "csrrci {0}, mstatus, 8",
            out(reg) prev_mstatus,
            options(nostack, preserves_flags),
        );
        reg_write(addr, (reg_read(addr) & !clear) | set);
        dma_fence();
        let mie = prev_mstatus & 8;
        if mie != 0 {
            core::arch::asm!(
                "csrs mstatus, {0}",
                in(reg) mie,
                options(nostack, preserves_flags),
            );
        }
    }
    #[cfg(not(target_arch = "riscv32"))]
    unsafe {
        reg_write(addr, (reg_read(addr) & !clear) | set);
    }
}

#[inline]
unsafe fn irqarray1_clear_and_enable_at(base: usize, pending_mask: u32) {
    unsafe {
        reg_write(base + IRQARRAY_EV_PENDING_OFFSET, pending_mask);
        // USB-44-M2: Order W1C `EV_PENDING` clear strictly before enabling `EV_ENABLE`.
        dma_fence();
        reg_rmw(base + IRQARRAY_EV_ENABLE_OFFSET, 0, IRQARRAY1_USBC_BIT);
        dma_fence();
    }
}

#[inline]
unsafe fn irqarray1_disable_usb_at(base: usize) {
    unsafe {
        reg_rmw(base + IRQARRAY_EV_ENABLE_OFFSET, IRQARRAY1_USBC_BIT, 0);
        // USB-44-M2: Order `EV_ENABLE` mask strictly before W1C `EV_PENDING` clear.
        dma_fence();
        reg_write(base + IRQARRAY_EV_PENDING_OFFSET, IRQARRAY1_USBC_BIT);
        dma_fence();
    }
}

#[inline]
unsafe fn irqarray1_ack_usb_at(base: usize) {
    unsafe {
        reg_write(base + IRQARRAY_EV_PENDING_OFFSET, IRQARRAY1_USBC_BIT);
        dma_fence();
    }
}

/// Configure Dabao `PC13` as GPIO with pull-up enabled and drive it LOW (assert SE0).
///
/// Shorts USB D+/D- via Dabao's `EMS4000RSW` switch to force a true bus disconnect.
///
/// # Safety
/// Accesses Baochip-1x IOX MMIO registers (`0x5012_F000`) and executes M-mode `mstatus.MIE`
/// masking on `riscv32`. Only call in M-mode on Baochip-1x hardware.
pub unsafe fn dabao_se0_assert() {
    unsafe {
        // Select GPIO alternate function (0b00) for PC13 in CRAFSEL5
        reg_rmw(HW_IOX_BASE + IOX_CRAFSEL5_OFFSET, DABAO_SE0_AF_MASK, 0);
        // Enable internal pull-up on PC13 (matches dabao.rs:45)
        reg_rmw(HW_IOX_BASE + IOX_GPIOPU_PC_OFFSET, 0, DABAO_SE0_MASK);
        // Drive output LOW before enabling output driver (glitch-free)
        reg_rmw(HW_IOX_BASE + IOX_GPIOOUT_PC_OFFSET, DABAO_SE0_MASK, 0);
        // Enable output driver on PC13
        reg_rmw(HW_IOX_BASE + IOX_GPIOOE_PC_OFFSET, 0, DABAO_SE0_MASK);
        dma_fence();
    }
}

/// Release Dabao `PC13` (drive HIGH briefly, then tri-state to Input with pull-up).
///
/// Matches `dabao-sdk` `TUD_CORIGINE_SE0_DEASSERT()` and `baochip/dabao#3`.
///
/// # Safety
/// Accesses Baochip-1x IOX MMIO registers (`0x5012_F000`) and executes M-mode `mstatus.MIE`
/// masking on `riscv32`. Only call in M-mode on Baochip-1x hardware.
pub unsafe fn dabao_se0_release() {
    unsafe {
        // Ensure pull-up is enabled, drive HIGH, then switch PC13 to Input (tri-state)
        reg_rmw(HW_IOX_BASE + IOX_GPIOPU_PC_OFFSET, 0, DABAO_SE0_MASK);
        reg_rmw(HW_IOX_BASE + IOX_GPIOOUT_PC_OFFSET, 0, DABAO_SE0_MASK);
        reg_rmw(HW_IOX_BASE + IOX_GPIOOE_PC_OFFSET, DABAO_SE0_MASK, 0);
        dma_fence();
    }
}

/// Clear pending `USBC` interrupt (`bit 0` only) and enable `USBC` in `IRQARRAY1` (`0xE000_5000`).
///
/// # Safety
/// Accesses Baochip-1x `IRQARRAY1` MMIO registers and executes M-mode `mstatus.MIE` masking on
/// `riscv32`. Only call in M-mode on Baochip-1x hardware.
pub unsafe fn irqarray1_enable_usb() {
    unsafe {
        irqarray1_clear_and_enable_at(HW_IRQARRAY1_BASE, IRQARRAY1_USBC_BIT);
    }
}

/// Disable `USBC` (`bit 0`) and clear only `USBC` pending status in `IRQARRAY1` (`0xE000_5000`).
///
/// # Safety
/// Accesses Baochip-1x `IRQARRAY1` MMIO registers and executes M-mode `mstatus.MIE` masking on
/// `riscv32`. Only call in M-mode on Baochip-1x hardware.
pub unsafe fn irqarray1_disable_usb() {
    unsafe {
        irqarray1_disable_usb_at(HW_IRQARRAY1_BASE);
    }
}

/// Acknowledge pending `USBC` interrupt (`bit 0` only) via atomic W1C write in `IRQARRAY1`
/// (`0xE000_5000`), without performing a non-atomic `EV_ENABLE` read-modify-write.
///
/// # Safety
/// Accesses Baochip-1x `IRQARRAY1` MMIO registers.
pub unsafe fn irqarray1_ack_usb() {
    unsafe {
        irqarray1_ack_usb_at(HW_IRQARRAY1_BASE);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn f09_irqarray1_enable_disable_clears_only_usbc_bit() {
        // Mock IRQARRAY1 register block: EV_PENDING @ +0x10 (word 4), EV_ENABLE @ +0x14 (word 5).
        let mut regs = [0u32; 8];
        let base = regs.as_mut_ptr() as usize;
        let other_irqs: u32 = 0xA5A5_FFFE; // non-USBC sibling IRQ bits in IRQARRAY1

        // Pre-populate sibling enable bits
        regs[IRQARRAY_EV_ENABLE_OFFSET / 4] = other_irqs;
        regs[IRQARRAY_EV_PENDING_OFFSET / 4] = 0;

        unsafe {
            irqarray1_clear_and_enable_at(base, IRQARRAY1_USBC_BIT);
        }
        // Must write ONLY IRQARRAY1_USBC_BIT (never 0xFFFF_FFFF!) to W1C EV_PENDING
        assert_eq!(regs[IRQARRAY_EV_PENDING_OFFSET / 4], IRQARRAY1_USBC_BIT);
        // Must enable USBC while preserving all sibling IRQ enable bits
        assert_eq!(
            regs[IRQARRAY_EV_ENABLE_OFFSET / 4],
            other_irqs | IRQARRAY1_USBC_BIT
        );

        // Reset mock pending latch and test disable
        regs[IRQARRAY_EV_PENDING_OFFSET / 4] = 0;
        unsafe {
            irqarray1_disable_usb_at(base);
        }
        // Must write ONLY IRQARRAY1_USBC_BIT (never 0xFFFF_FFFF!) to W1C EV_PENDING
        assert_eq!(regs[IRQARRAY_EV_PENDING_OFFSET / 4], IRQARRAY1_USBC_BIT);
        // Must clear ONLY USBC bit in EV_ENABLE, preserving sibling enables
        assert_eq!(regs[IRQARRAY_EV_ENABLE_OFFSET / 4], other_irqs);
    }

    #[test]
    fn med02_irqarray1_ack_usb_is_atomic_w1c_without_ev_enable_rmw() {
        let mut regs = [0u32; 8];
        let base = regs.as_mut_ptr() as usize;
        let initial_enable: u32 = 0x5A5A_1234; // bit 0 intentionally 0 to prove EV_ENABLE is untouched

        regs[IRQARRAY_EV_ENABLE_OFFSET / 4] = initial_enable;
        regs[IRQARRAY_EV_PENDING_OFFSET / 4] = 0;

        unsafe {
            irqarray1_ack_usb_at(base);
        }
        // Must perform ONLY the atomic W1C write of IRQARRAY1_USBC_BIT to EV_PENDING
        assert_eq!(regs[IRQARRAY_EV_PENDING_OFFSET / 4], IRQARRAY1_USBC_BIT);
        // Must NOT touch EV_ENABLE at all
        assert_eq!(regs[IRQARRAY_EV_ENABLE_OFFSET / 4], initial_enable);
    }
}
