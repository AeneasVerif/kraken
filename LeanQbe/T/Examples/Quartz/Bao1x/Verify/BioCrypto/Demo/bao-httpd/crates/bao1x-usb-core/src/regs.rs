//! Hardware MMIO register definitions for Baochip-1x Corigine USB 2.0 HS UDC,
//! Dabao IOX (`PC13` SE0 switch), `IRQARRAY1`, and IFRAM apertures.
//!
//! Every address and bitfield is grounded directly in:
//! - `baochip-1x/docs/src/ch05-00-usb.md`
//! - `xous-core/libs/bao1x-hal/src/usb/{utra.rs, driver.rs}`
//! - `xous-core/libs/bao1x-hal/src/board/dabao.rs`
//! - `dabao-sdk/third_party/tinyusb/src/portable/corigine/udc/{udc_regs.h, dcd_corigine_udc.c}`
//! - `dabao-sdk/src/bao1x/hardware_regs/include/hardware/regs/iox.h`

// ---------------------------------------------------------------------------
// IFRAM DMA Apertures (Uncached AHB SRAM accessible by Corigine UDC DMA)
// ---------------------------------------------------------------------------

/// IFRAM0 physical base address (128 KiB: `0x5000_0000..0x5002_0000`; test-only negative-bound probe).
#[cfg(test)]
pub const HW_IFRAM0_MEM: usize = 0x5000_0000;

/// IFRAM1 physical base address (128 KiB: `0x5002_0000..0x5004_0000`).
/// Preferred DMA region for Corigine USB 2.0 HS UDC rings and buffers.
pub const HW_IFRAM1_MEM: usize = 0x5002_0000;
pub const HW_IFRAM1_LEN: usize = 0x0002_0000;

/// End of IFRAM1 (`0x5004_0000`, exclusive).
pub const HW_IFRAM1_END: usize = HW_IFRAM1_MEM + HW_IFRAM1_LEN;

// ---------------------------------------------------------------------------
// Corigine USB 2.0 HS UDC MMIO Window (`0x5020_2000`, 12 KiB)
// ---------------------------------------------------------------------------

pub const CORIGINE_USB_BASE: usize = 0x5020_2000;
const CORIGINE_DEV_OFFSET: usize = 0x400;
const CORIGINE_UICR_OFFSET: usize = CORIGINE_DEV_OFFSET + 0x100;

pub const CORIGINE_DEV_BASE: usize = CORIGINE_USB_BASE + CORIGINE_DEV_OFFSET;
pub const CORIGINE_UICR_BASE: usize = CORIGINE_USB_BASE + CORIGINE_UICR_OFFSET;

// Device-level register offsets from CORIGINE_DEV_BASE (`0x5020_2400`)
pub const REG_DEVCONFIG: usize = 0x10;
pub const REG_EVENTCONFIG: usize = 0x14;
pub const REG_USBCMD: usize = 0x20;
pub const REG_USBSTS: usize = 0x24;
pub const REG_DCBAPLO: usize = 0x28;
pub const REG_DCBAPHI: usize = 0x2C;
pub const REG_PORTSC: usize = 0x30;
pub const REG_U3PORTPMSC: usize = 0x34;
pub const REG_U2PORTPMSC: usize = 0x38;
pub const REG_DOORBELL: usize = 0x40;
pub const REG_EPENABLE: usize = 0x60;
pub const REG_EPRUNNING: usize = 0x64;
pub const REG_CMDPARA0: usize = 0x70;
pub const REG_CMDPARA1: usize = 0x74;
pub const REG_CMDCTRL: usize = 0x78;

// Interrupter register offsets from CORIGINE_UICR_BASE (`0x5020_2500`)
pub const REG_IMAN: usize = 0x00;
pub const REG_IMOD: usize = 0x04;
pub const REG_ERSTSZ: usize = 0x08;
pub const REG_ERSTBALO: usize = 0x10;
pub const REG_ERSTBAHI: usize = 0x14;
pub const REG_ERDPLO: usize = 0x18;
pub const REG_ERDPHI: usize = 0x1C;

// DEVCONFIG bitfields
pub const DEVCONFIG_MAX_SPEED_FS: u32 = 0x01;
pub const DEVCONFIG_MAX_SPEED_HS: u32 = 0x03;
/// Preserves USB3 disable count = 8 (`0x80`), matching `bao1x-hal/src/usb/driver.rs:1310`.
pub const DEVCONFIG_USB3_DISABLE_DEFAULT: u32 = 0x80;

// EVENTCONFIG bitfields
pub const EVENTCONFIG_CSC: u32 = 1 << 0;
pub const EVENTCONFIG_PEC: u32 = 1 << 1;
pub const EVENTCONFIG_PPC: u32 = 1 << 3;
pub const EVENTCONFIG_PRC: u32 = 1 << 4;
pub const EVENTCONFIG_PLC: u32 = 1 << 5;
pub const EVENTCONFIG_CEC: u32 = 1 << 6;
pub const EVENTCONFIG_INACTIVE_PLC: u32 = 1 << 12;
pub const EVENTCONFIG_USB3_RESUME_NO_PLC: u32 = 1 << 13;
pub const EVENTCONFIG_USB2_RESUME_NO_PLC: u32 = 1 << 14;
pub const EVENTCONFIG_SETUP: u32 = 1 << 16;

// USBCMD bitfields
pub const USBCMD_RUN_STOP: u32 = 1 << 0;
pub const USBCMD_SOFT_RESET: u32 = 1 << 1;
pub const USBCMD_INT_ENABLE: u32 = 1 << 2;
pub const USBCMD_SYS_ERR_ENABLE: u32 = 1 << 3;
pub const USBCMD_FORCE_TERMINATION: u32 = 1 << 11;

// USBSTS bitfields
pub const USBSTS_CTL_HALTED: u32 = 1 << 0;
pub const USBSTS_SYSTEM_ERR: u32 = 1 << 2;
pub const USBSTS_EINT: u32 = 1 << 3;

// PORTSC bitfields
pub const PORTSC_CCS: u32 = 1 << 0;
pub const PORTSC_PP: u32 = 1 << 3;
pub const PORTSC_PR: u32 = 1 << 4;
pub const PORTSC_SPEED_SHIFT: u32 = 10;
pub const PORTSC_SPEED_MASK: u32 = 0x0F << PORTSC_SPEED_SHIFT;
pub const PORTSC_CSC: u32 = 1 << 17;
pub const PORTSC_PPC: u32 = 1 << 20;
pub const PORTSC_PRC: u32 = 1 << 21;

// DOORBELL
pub const DOORBELL_TARGET_MASK: u32 = 0x1F;

// CMDCTRL
pub const CMDCTRL_ACTIVE: u32 = 1 << 0;
pub const CMDCTRL_TYPE_SHIFT: u32 = 4;
pub const CMDCTRL_STATUS_SHIFT: u32 = 16;
pub const CMDCTRL_STATUS_MASK: u32 = 0x0F << CMDCTRL_STATUS_SHIFT;

// CMDPARA0 helpers
pub const CMDPARA0_INIT_EP0_DCS: u32 = 1 << 0;
pub const CMDPARA0_UPDATE_EP0_MPS_SHIFT: u32 = 16;

// IMAN / ERDPLO
pub const IMAN_IP: u32 = 1 << 0;
pub const IMAN_IE: u32 = 1 << 1;
pub const ERDPLO_EHB: u32 = 1 << 3;
pub const ERDPLO_DQ_PTR_MASK: u32 = 0xFFFF_FFF0;

/// Undocumented 18-write Corigine USB 2.0 PHY initialization table.
///
/// Offsets are byte offsets relative to [`CORIGINE_USB_BASE`] (`0x5020_2000`).
/// Must be written BEFORE Phase-1 `SOFT_RESET`; otherwise `PORTSC` reports
/// connected while zero `SETUP` packets ever reach the Event Ring.
/// Verified identically in `bao1x-hal/src/usb/driver.rs:1226-1245` and
/// `dabao-sdk/third_party/tinyusb/src/portable/corigine/udc/dcd_corigine_udc.c:330-349`.
pub const PHY_MAGIC_TABLE: [(usize, u32); 18] = [
    (0x0FC, 0x0000_0001),
    (0x084, 0x0140_1388),
    (0x0F4, 0x0000_F023),
    (0x088, 0x3B06_6409),
    (0x08C, 0x0D02_0407),
    (0x090, 0x0405_5050),
    (0x094, 0x0303_0A07),
    (0x098, 0x0513_1304),
    (0x09C, 0x3B4B_0D15),
    (0x0A0, 0x1416_8C6E),
    (0x0A4, 0x1806_0408),
    (0x0A8, 0x4B12_0C0F),
    (0x0AC, 0x0319_0D05),
    (0x0B0, 0x0808_0D09),
    (0x0B4, 0x2006_0B03),
    (0x0B8, 0x040A_8C0E),
    (0x0BC, 0x4408_7D5A),
    (0x110, 0x0000_0000),
];

/// Number of 32-bit words (288 B) read back from `CORIGINE_USB_BASE` after Phase-1 `SOFT_RESET`.
pub const RESET_DUMMY_READ_WORDS: usize = 72;

// ---------------------------------------------------------------------------
// IRQARRAY1 (`0xE000_5000`) — Primary USB Interrupt Controller
// ---------------------------------------------------------------------------

pub const HW_IRQARRAY1_BASE: usize = 0xE000_5000;
pub const IRQARRAY_EV_PENDING_OFFSET: usize = 0x10;
pub const IRQARRAY_EV_ENABLE_OFFSET: usize = 0x14;
/// Bit 0 of `IRQARRAY1`: primary `USBC` interrupt source (`EV_ENABLE_USBC_DUPE`).
pub const IRQARRAY1_USBC_BIT: u32 = 1 << 0;

// ---------------------------------------------------------------------------
// IOX (`0x5012_F000`) — Dabao USB `SE0` / `EMS4000RSW` Switch Pin (`PC13`)
// ---------------------------------------------------------------------------

pub const HW_IOX_BASE: usize = 0x5012_F000;
/// `CRAFSEL5` covers `PC[15:8]` (2 bits per pin; `PC13` is bits `[11:10]`, `0b00` = GPIO).
pub const IOX_CRAFSEL5_OFFSET: usize = 0x014;
pub const IOX_GPIOOUT_PC_OFFSET: usize = 0x138;
pub const IOX_GPIOOE_PC_OFFSET: usize = 0x150;
pub const IOX_GPIOPU_PC_OFFSET: usize = 0x168;
/// Dabao hardware SE0 / `PROG` pin: Port C, Pin 13 (`1 << 13`).
const DABAO_SE0_PIN: u32 = 13;
pub const DABAO_SE0_MASK: u32 = 1 << DABAO_SE0_PIN;
const DABAO_SE0_AF_SHIFT: u32 = (DABAO_SE0_PIN - 8) * 2;
pub const DABAO_SE0_AF_MASK: u32 = 0b11 << DABAO_SE0_AF_SHIFT;

// ---------------------------------------------------------------------------
// Volatile MMIO Read / Write Helpers
// ---------------------------------------------------------------------------

/// Volatile 32-bit MMIO read.
///
/// # Safety
/// `addr` must be a valid, 4-byte aligned MMIO register address on Baochip-1x.
#[inline(always)]
pub unsafe fn reg_read(addr: usize) -> u32 {
    unsafe { core::ptr::read_volatile(addr as *const u32) }
}

/// Volatile 32-bit MMIO write.
///
/// # Safety
/// `addr` must be a valid, 4-byte aligned MMIO register address on Baochip-1x.
#[inline(always)]
pub unsafe fn reg_write(addr: usize, val: u32) {
    unsafe { core::ptr::write_volatile(addr as *mut u32, val) }
}

/// Hardware I/O + memory ordering barrier (`fence iorw, iorw` on RV32).
///
/// Orders CPU reads/writes to uncached IFRAM1 DMA buffers and TRBs against
/// Corigine UDC MMIO register reads/writes (especially `dw3` cycle-bit commits,
/// `EventTrb` reads, and `REG_DOORBELL` writes).
#[inline(always)]
pub fn dma_fence() {
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    #[cfg(target_arch = "riscv32")]
    unsafe {
        core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
    }
}

/// Volatile copy from CPU memory into uncached DMA IFRAM1 memory without
/// constructing a `&mut [u8]` reference over DMA-shared memory.
///
/// # Safety
/// `dst` must be valid for writes of `src.len()` bytes inside idle DMA memory.
#[inline]
pub unsafe fn dma_write_bytes(dst: *mut u8, src: &[u8]) {
    let mut i = 0usize;
    let len = src.len();
    if (dst as usize) & 3 == 0 {
        while i + 4 <= len {
            let w = u32::from_le_bytes([src[i], src[i + 1], src[i + 2], src[i + 3]]);
            unsafe { core::ptr::write_volatile(dst.add(i) as *mut u32, w) };
            i += 4;
        }
    }
    while i < len {
        unsafe { core::ptr::write_volatile(dst.add(i), src[i]) };
        i += 1;
    }
}

/// Volatile copy from uncached DMA IFRAM1 memory into CPU memory without
/// constructing a `&[u8]` reference over DMA-shared memory.
///
/// # Safety
/// `src` must be valid for reads of `dst.len()` bytes inside completed DMA memory.
#[inline]
pub unsafe fn dma_read_bytes(src: *const u8, dst: &mut [u8]) {
    let mut i = 0usize;
    let len = dst.len();
    if (src as usize) & 3 == 0 {
        while i + 4 <= len {
            let w = unsafe { core::ptr::read_volatile(src.add(i) as *const u32) };
            let b = w.to_le_bytes();
            dst[i] = b[0];
            dst[i + 1] = b[1];
            dst[i + 2] = b[2];
            dst[i + 3] = b[3];
            i += 4;
        }
    }
    while i < len {
        dst[i] = unsafe { core::ptr::read_volatile(src.add(i)) };
        i += 1;
    }
}
