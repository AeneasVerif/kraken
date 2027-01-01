//! Baochip-1x SRAM voltage trim tables (`RBIST_WRP @ 0x4004_5000`).
//!
//! Ported bit-for-bit from `xous-core/libs/bao1x-hal/src/sram_trim.rs`.
//! Dabao boots at `CPU_VDD_LDO_BOOT_MV = 810` mV (`offsets/dabao.rs:30`), which selects
//! the 0.8V trim table (`<= 850 mV`). Apply before raising `fclk` to 700 MHz.

#[cfg(target_arch = "riscv32")]
use crate::regs::{
    RBIST_COMMIT_MAGIC, RBIST_SFRAR_TRM, RBIST_SFRCR_TRM, RBIST_SFRSR_TRM, memory_fence, reg_read,
    reg_write,
};

/// 24-bit committed trim value mask in `RBIST_SFRSR_TRM` (`0x4004_5004`, `rbist_wrp.sv:187-199`).
pub const RBIST_TRM_STATUS_MASK: u32 = 0x00FF_FFFF;
/// Bounded CDC poll iterations waiting for `RBIST_SFRSR_TRM` (`pclk -> clksys` handshake).
pub const RBIST_CDC_POLL_LIMIT: u32 = 64;

/// Dabao default boot LDO voltage (`xous-core/libs/bao1x-api/src/offsets/dabao.rs:30`).
pub const DABAO_VDD_LDO_BOOT_MV: u32 = 810;

/// Bit-exact packing of `bao1x_hal::sram_trim::SramTrimSpec`.
#[inline]
pub const fn pack_trim(
    target: u8,
    ema: u8,
    emab: u8,
    emaw: u8,
    emas: bool,
    wabl: bool,
    wablm: u8,
    rawl: bool,
    rawlm: u8,
) -> u32 {
    ((rawlm as u32) & 0x3)
        | ((rawl as u32) << 2)
        | (((wablm as u32) & 0x7) << 3)
        | ((wabl as u32) << 6)
        | ((emas as u32) << 7)
        | (((emaw as u32) & 0x3) << 8)
        | (((emab as u32) & 0x7) << 10)
        | (((ema as u32) & 0x7) << 13)
        | ((target as u32) << 16)
}

/// 27 SRAM macro trim entries for 0.8V operation (`voltage_mv <= 850`).
pub const SRAM_TRIM_08V: [u32; 27] = [
    pack_trim(26, 4, 0, 0, false, true, 0, true, 1),  // ACRAM2KX64
    pack_trim(27, 4, 0, 0, false, true, 1, false, 0), // AORAM1KX36
    pack_trim(19, 4, 0, 1, false, true, 1, false, 0), // BIORAM1KX32
    pack_trim(6, 4, 0, 1, false, true, 0, false, 0),  // DTCM8KX36
    pack_trim(8, 4, 0, 0, false, true, 1, true, 3),   // IFRAM32KX36
    pack_trim(7, 4, 0, 1, false, true, 0, false, 0),  // ITCM32KX18
    pack_trim(0, 4, 0, 0, false, true, 0, true, 1),   // RAM32KX72
    pack_trim(1, 4, 0, 1, false, true, 0, false, 0),  // RAM8KX72
    pack_trim(5, 4, 0, 1, false, true, 1, false, 0),  // RF128X31
    pack_trim(2, 4, 0, 1, false, true, 1, false, 0),  // RF1KX72
    pack_trim(3, 4, 0, 1, false, true, 1, false, 0),  // RF256X27
    pack_trim(4, 4, 0, 1, false, true, 1, false, 0),  // RF512X39
    pack_trim(11, 4, 0, 0, false, true, 1, false, 0), // SCEAESRAM1K
    pack_trim(13, 4, 0, 0, false, true, 1, false, 0), // SCEALURAM3K
    pack_trim(10, 4, 0, 0, false, true, 1, false, 0), // SCEHASHRAM3K
    pack_trim(12, 4, 0, 0, false, true, 1, false, 0), // SCEPKERAM4K
    pack_trim(9, 4, 0, 1, false, true, 0, false, 0),  // SCESCERAM10K
    pack_trim(22, 3, 4, 0, false, false, 0, false, 0), // FIFO32X19
    pack_trim(17, 3, 4, 0, false, false, 0, false, 0), // RDRAM128X22
    pack_trim(15, 3, 4, 0, false, false, 0, false, 0), // RDRAM1KX32
    pack_trim(16, 3, 4, 0, false, false, 0, false, 0), // RDRAM512X64
    pack_trim(21, 3, 4, 0, false, false, 0, false, 0), // RXFIFO128X32
    pack_trim(14, 3, 4, 0, false, false, 0, false, 0), // SCEMIMMDPRAM
    pack_trim(20, 3, 4, 0, false, false, 0, false, 0), // TXFIFO128X32
    pack_trim(25, 3, 4, 0, false, false, 0, false, 0), // UDCMEM256X64
    pack_trim(24, 3, 4, 0, false, false, 0, false, 0), // UDCMEMODB1088X64
    pack_trim(23, 3, 4, 0, false, false, 0, false, 0), // UDCMEMSHARE1088X64
];

/// Apply all 27 Dabao 0.8V (`810 mV`) SRAM trims to `RBIST_WRP @ 0x4004_5000`.
///
/// After each `RBIST_SFRCR_TRM` + `RBIST_SFRAR_TRM = 0x5A` commit, bounded-polls
/// `RBIST_SFRSR_TRM` (`0x4004_5004`) up to [`RBIST_CDC_POLL_LIMIT`] iterations until
/// `(RBIST_SFRSR_TRM & 0x00FF_FFFF) == expected` so back-to-back APB writes never race
/// the `pclk -> clksys` CDC latch in `rbist_wrp.sv:187-199` (`MED-01`).
pub fn apply_sram_trims(_voltage_mv: u32) {
    #[cfg(target_arch = "riscv32")]
    {
        for &entry in SRAM_TRIM_08V.iter() {
            let expected = entry & RBIST_TRM_STATUS_MASK;
            unsafe {
                reg_write(RBIST_SFRCR_TRM, entry);
                memory_fence();
                reg_write(RBIST_SFRAR_TRM, RBIST_COMMIT_MAGIC);
                memory_fence();
                for _ in 0..RBIST_CDC_POLL_LIMIT {
                    if (reg_read(RBIST_SFRSR_TRM) & RBIST_TRM_STATUS_MASK) == expected {
                        break;
                    }
                    core::hint::spin_loop();
                }
            }
        }
        memory_fence();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trim_encoding_spot_check() {
        // ACRAM2KX64 @ 0.8V: target=26, ema=4, wabl=1, rawl=1, rawlm=1
        let v = SRAM_TRIM_08V[0];
        assert_eq!((v >> 16) & 0xFF, 26);
        assert_eq!((v >> 13) & 0x7, 4);
        assert_eq!((v >> 6) & 1, 1);
        assert_eq!((v >> 2) & 1, 1);
        assert_eq!(v & 0x3, 1);

        // UDCMEMSHARE1088X64 @ 0.8V: target=23, ema=3, emab=4
        let u = SRAM_TRIM_08V[26];
        assert_eq!((u >> 16) & 0xFF, 23);
        assert_eq!((u >> 13) & 0x7, 3);
        assert_eq!((u >> 10) & 0x7, 4);

        // MED-01: Every packed trim entry fits inside the 24-bit RBIST_SFRSR_TRM status mask.
        for &entry in SRAM_TRIM_08V.iter() {
            assert_eq!(entry & !RBIST_TRM_STATUS_MASK, 0);
        }
    }
}
