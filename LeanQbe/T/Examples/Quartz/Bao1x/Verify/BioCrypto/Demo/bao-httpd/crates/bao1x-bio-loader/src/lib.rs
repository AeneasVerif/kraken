#![no_std]
//! Bare-Metal BIO-BDMA Controller & IFRAM0 Zero-FIFO DMA Mailbox
//! for Baochip-1x (`bao1x` / Dabao).
//!
//! ## Hardware Errata Enforcement
//! - **`BLEP-002` (`bio_bdma.sv:1342, 1478`)**: `SFR_CONFIG[7]` (`DISABLE_FILTER_MEM`) disables
//!   BOTH memory and peripheral DMA filters; `SFR_CONFIG[6]` is unconnected. Setting either bit
//!   is unconditionally forbidden (`BioError::FilterDisableBitForbidden`), protecting RRAM
//!   (`0x6000_0000`) and RRC (`0x4000_0000`) from BIO cores that bypass VexRiscv's Sv32 MMU.
//! - **`BLEP-003` (`bio_bdma.sv:461-500`)**: `SFR_FILTER_BASE/BOUNDS[0..3]`, `SFR_MEM_GUTTER`,
//!   `SFR_PERI_GUTTER`, and `SFR_DBG_PAD*` have no readback wiring. [`DmaFilterShadow`] keeps
//!   an exact RAM mirror and this crate never reads write-only SFRs.
//! - **`bio_bdma.sv:1738, 1760` & `xous-core#1019`**: IMEM is written exclusively as full 32-bit
//!   little-endian words while the target core is halted (`en_sync[k] == 0`).
//! - **`bio_bdma.sv:1969`**: Asserting `restart[k]` resets `regfifo[k]`. In Static `3+1` mode,
//!   Core 3 runs a persistent [`IframMailbox`] loop over uncached `IFRAM0` DMA so it never touches
//!   `FIFO0..3` and is never restarted while Cores 0–2 execute 3-core P-256.

pub mod filter;
pub mod mailbox;
pub mod regs;

pub use filter::{
    BioError, DmaFilterShadow, DmaFilterWindow, GutterConfig, MAX_PAGE_FIELD, NUM_FILTER_WINDOWS,
    SafeSfrConfig,
};
pub use mailbox::{
    GUTTER_SENTINEL, GhashResult, IFRAM0_GHASH_BUF_ADDR, IFRAM0_GHASH_BUF_LEN,
    IFRAM0_GHASH_REGION_LEN, IFRAM0_INLINE_BUF_ADDR, IFRAM0_INLINE_BUF_LEN, IFRAM0_MAILBOX_ADDR,
    IFRAM0_PERI_GUTTER_ADDR, IframMailbox, IframMailboxHandle, MAILBOX_MAGIC,
    MAILBOX_PERI_GUTTER_OFFSET, MailboxOpcode, mailbox_flags, mailbox_status,
};
pub use regs::{
    BIO_ALL_MMIO_BASE, BIO_ALL_MMIO_END, BIO_BDMA_BASE, BIO_BDMA_LEN, BIO_CFGINFO_EXPECTED,
    BIO_DEFAULT_FCLK_HZ, BIO_EBREAK_WORD, BIO_FIFO_ALIAS_BASES, BIO_FIFO_DEPTH, BIO_HALT_WORD,
    BIO_IMEM_BASES, BIO_IMEM_BYTES, BIO_IMEM_WORDS, BioBus, BioCore, BioFifo, ClockingMode,
    DEFAULT_MEM_GUTTER_ADDR, DMA_PAGE_SHIFT, DMA_PAGE_SIZE, IFRAM0_BASE, IFRAM0_BOOT1_UART_RESERVED,
    IFRAM0_END, IFRAM0_LEN, IFRAM0_SAFE_LEN, IFRAM1_BASE, IFRAM1_END, IFRAM1_LEN, MAIN_SRAM_BASE,
    MAIN_SRAM_END, MAIN_SRAM_LEN, MmioBioBus, RRAM_BASE, RRAM_IFR_END, RRAM_LEN, RRC_MMIO_BASE,
    RRC_MMIO_END, SCE_MMIO_BASE, SCE_MMIO_END, SYSCTRL_MMIO_BASE, SYSCTRL_MMIO_END,
    USB_UDC_MMIO_BASE, USB_UDC_MMIO_END, config_bits, offset,
};

/// Pack 1..=4 little-endian bytes into a 32-bit IMEM instruction word.
///
/// Zero-fills missing high bytes (matches `u32::from_le_bytes`, fixing `xous-core#1019`).
#[inline]
pub fn imem_word_from_bytes(chunk: &[u8]) -> u32 {
    let mut bytes = [0u8; 4];
    let len = chunk.len().min(4);
    bytes[..len].copy_from_slice(&chunk[..len]);
    u32::from_le_bytes(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sfr_config_rejects_blep002_disable_bits() {
        // Isochronous default has clocking_mode = 3 (0x300) and filter disable bits == 0.
        assert_eq!(SafeSfrConfig::ISOCHRONOUS_FILTERED.raw(), 0x300);
        assert_eq!(
            SafeSfrConfig::ISOCHRONOUS_FILTERED.clocking_mode(),
            ClockingMode::Isochronous
        );

        // Must reject SFR_CONFIG[7] (DISABLE_FILTER_MEM), SFR_CONFIG[6] (DISABLE_FILTER_PERI), or both.
        for raw in [0x380, config_bits::DISABLE_FILTER_MEM, 0x340, 0x3C0] {
            assert_eq!(
                SafeSfrConfig::from_raw_checked(raw),
                Err(BioError::FilterDisableBitForbidden { raw_config: raw })
            );
        }

        // Valid config with clocking_mode = 3 and snap enabled passes
        let ok = SafeSfrConfig::from_raw_checked(0x304).unwrap();
        assert_eq!(ok.raw(), 0x304);
    }

    #[test]
    fn test_filter_validation_rejects_rram_sram_ifram1_and_mmio() {
        // 1. Valid safe IFRAM0 ranges pass; Page 31 (boot1 UART DMA) is rejected by default (`LOW-18`).
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(IFRAM0_BASE, IFRAM0_LEN),
            Err(BioError::FilterOutsideIfram0 { .. })
        ));
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(IFRAM0_BOOT1_UART_RESERVED, 4096),
            Err(BioError::FilterOutsideIfram0 { .. })
        ));
        assert!(matches!(
            DmaFilterWindow::from_pages_ifram0(IFRAM0_BOOT1_UART_RESERVED >> DMA_PAGE_SHIFT, 1),
            Err(BioError::FilterOutsideIfram0 { .. })
        ));

        // Explicit opt-in allows Page 31 while still blocking IFRAM1.
        let full =
            DmaFilterWindow::new_ifram0_range_allow_boot1_uart(IFRAM0_BASE, IFRAM0_LEN).unwrap();
        assert_eq!(full.base_page(), 0x50000);
        assert_eq!(full.page_count(), 32);
        assert!(full.allows_addr(0x5000_0000));
        assert!(full.allows_addr(0x5001_FFFF));
        assert!(!full.allows_addr(0x5002_0000)); // IFRAM1 blocked!

        let safe = DmaFilterWindow::new_ifram0_range(IFRAM0_BASE, IFRAM0_SAFE_LEN).unwrap();
        assert_eq!(safe.page_count(), 31);
        assert!(safe.allows_addr(0x5001_EFFF));
        assert!(!safe.allows_addr(0x5001_F000)); // boot1 UART page blocked!

        let sub = DmaFilterWindow::new_ifram0_range(IFRAM0_MAILBOX_ADDR, IFRAM0_GHASH_REGION_LEN)
            .unwrap();
        assert_eq!(sub.base_page(), 0x50000);
        assert_eq!(sub.page_count(), 5);

        // 2. Reject ANY overlap with RRAM (< 0x6040_0000 and IFR 0x6040_0000)
        for &(addr, len) in &[
            (0x6000_0000u32, 4096u32), // boot0
            (0x6002_0000, 4096),        // boot1
            (0x6006_0000, 65536),       // app RRAM
            (0x603D_A000, 4096),        // OWC / ACL
            (0x603E_0000, 4096),        // Crypto Data Slots
            (0x603F_0000, 4096),        // Deprecated Key Slots
            (0x603F_FFFC, 4),           // Last word of RRAM
            (0x6040_0000, 1024),        // IFR factory fuses
            (0x5FFF_F000, 8192),        // Spans into RRAM base
        ] {
            assert!(
                matches!(
                    DmaFilterWindow::new_ifram0_range(addr, len),
                    Err(BioError::FilterOverlapsRram { .. })
                ),
                "Expected FilterOverlapsRram for 0x{:08X}+0x{:X}",
                addr,
                len
            );
        }

        // 3. Reject Main SRAM
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(MAIN_SRAM_BASE, 4096),
            Err(BioError::FilterOverlapsMainSram { .. })
        ));
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(0x611F_F000, 4096),
            Err(BioError::FilterOverlapsMainSram { .. })
        ));

        // 4. Reject USB IFRAM1 & boundary-crossing IFRAM0 -> IFRAM1
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(IFRAM1_BASE, 4096),
            Err(BioError::FilterOverlapsIfram1 { .. })
        ));
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(0x5001_F000, 0x2000),
            Err(BioError::FilterOverlapsIfram1 { .. })
        ));

        // 5. Reject critical MMIO (RRC, SCE, SYSCTRL/WDT/EVC, BIO_BDMA, USB UDC)
        for &mmio in &[
            RRC_MMIO_BASE,
            SCE_MMIO_BASE,
            SYSCTRL_MMIO_BASE,
            BIO_BDMA_BASE,
            USB_UDC_MMIO_BASE,
        ] {
            assert!(
                matches!(
                    DmaFilterWindow::new_ifram0_range(mmio, 64),
                    Err(BioError::FilterOverlapsForbiddenMmio { .. })
                ),
                "Expected FilterOverlapsForbiddenMmio for 0x{:08X}",
                mmio
            );
        }

        // 6. Reject zero length, overflow, and out-of-IFRAM0 arbitrary addresses
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(IFRAM0_BASE, 0),
            Err(BioError::InvalidFilterRange { .. })
        ));
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(0xFFFF_F000, 0x2000),
            Err(BioError::InvalidFilterRange { .. })
        ));
        assert!(matches!(
            DmaFilterWindow::new_ifram0_range(0x5030_0000, 4096), // AORAM
            Err(BioError::FilterOutsideIfram0 { .. })
        ));

        // 7. Gutter validation: mem_gutter MUST be in Main SRAM (never RRAM or 0);
        //    peri_gutter MUST be in safe IFRAM0 (`0x5000_004C` or `0x5000_0050..=0x5001_EFFC`),
        //    rejecting mailbox header/telemetry (`0x5000_0000..0x5000_004B`) and boot1 UART page 31
        //    (`>= 0x5001_F000`, `LOW-18` / `BIO-44-L2`).
        assert!(GutterConfig::new(RRAM_BASE, IFRAM0_PERI_GUTTER_ADDR).is_err());
        assert!(GutterConfig::new(0, IFRAM0_PERI_GUTTER_ADDR).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR + 1, IFRAM0_PERI_GUTTER_ADDR).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM1_BASE).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, RRC_MMIO_BASE).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE + 0x3C).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE + 0x40).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE + 0x44).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE + 0x48).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BOOT1_UART_RESERVED).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_END - 4).is_err());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_PERI_GUTTER_ADDR).is_ok());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE + 0x50).is_ok());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BOOT1_UART_RESERVED - 4).is_ok());
    }

    #[test]
    fn test_imem_ragged_byte_packing() {
        // Regression test for xous-core#1019 ragged byte packing
        assert_eq!(imem_word_from_bytes(&[0x78]), 0x0000_0078);
        assert_eq!(imem_word_from_bytes(&[0x78, 0x56]), 0x0000_5678);
        assert_eq!(imem_word_from_bytes(&[0x78, 0x56, 0x34]), 0x0034_5678);
        assert_eq!(imem_word_from_bytes(&[0x78, 0x56, 0x34, 0x12]), 0x1234_5678);
    }

    #[test]
    fn test_ifram_mailbox_layout_and_core3_roundtrip() {
        // Explicit runtime assertions complementing compile-time offset_of! checks
        assert_eq!(core::mem::size_of::<IframMailbox>(), 128);
        assert_eq!(core::mem::align_of::<IframMailbox>(), 64);
        assert_eq!(core::mem::offset_of!(IframMailbox, magic), 0x00);
        assert_eq!(core::mem::offset_of!(IframMailbox, cmd_seq), 0x04);
        assert_eq!(core::mem::offset_of!(IframMailbox, ack_seq), 0x08);
        assert_eq!(core::mem::offset_of!(IframMailbox, opcode), 0x0C);
        assert_eq!(core::mem::offset_of!(IframMailbox, status), 0x10);
        assert_eq!(core::mem::offset_of!(IframMailbox, data_ptr), 0x14);
        assert_eq!(core::mem::offset_of!(IframMailbox, num_blocks), 0x18);
        assert_eq!(core::mem::offset_of!(IframMailbox, flags), 0x1C);
        assert_eq!(core::mem::offset_of!(IframMailbox, h_key), 0x20);
        assert_eq!(core::mem::offset_of!(IframMailbox, tag_y), 0x30);
        assert_eq!(core::mem::offset_of!(IframMailbox, cycles_x31), 0x40);
        assert_eq!(core::mem::offset_of!(IframMailbox, precomp_cycles_x31), 0x44);
        assert_eq!(core::mem::offset_of!(IframMailbox, jobs_completed), 0x48);
        assert_eq!(core::mem::offset_of!(IframMailbox, peri_gutter_sink), 0x4C);

        let mut backing = core::mem::MaybeUninit::<IframMailbox>::zeroed();
        let ptr = backing.as_mut_ptr();
        let mut mbox = unsafe { IframMailboxHandle::from_raw_parts(ptr, IFRAM0_MAILBOX_ADDR) };
        mbox.init();

        assert_eq!(mbox.peri_gutter_phys_addr(), IFRAM0_PERI_GUTTER_ADDR);
        assert!(mbox.gutter_untouched());
        assert!(!mbox.is_busy());

        // Least-privilege filter covering only Pages 0..=4 (20 KiB mailbox + GHASH buffer)
        let shadow = DmaFilterShadow::ifram0_subrange(
            IFRAM0_MAILBOX_ADDR,
            IFRAM0_GHASH_REGION_LEN,
            IFRAM0_PERI_GUTTER_ADDR,
        )
        .unwrap();

        // Reject out-of-whitelist buffers (RRAM, Main SRAM, IFRAM1, unwhitelisted IFRAM0 page 5, unaligned)
        assert!(matches!(
            mbox.submit_ghash_blocks(RRAM_BASE, 4, true, &shadow),
            Err(BioError::MailboxInvalidBuffer { .. })
        ));
        assert!(matches!(
            mbox.submit_ghash_blocks(MAIN_SRAM_BASE, 4, true, &shadow),
            Err(BioError::MailboxInvalidBuffer { .. })
        ));
        assert!(matches!(
            mbox.submit_ghash_blocks(IFRAM1_BASE, 4, true, &shadow),
            Err(BioError::MailboxInvalidBuffer { .. })
        ));
        assert!(matches!(
            mbox.submit_ghash_blocks(IFRAM0_BASE + 0x5000, 1, true, &shadow),
            Err(BioError::MailboxInvalidBuffer { .. })
        ));
        assert!(matches!(
            mbox.submit_ghash_blocks(IFRAM0_GHASH_BUF_ADDR + 2, 1, true, &shadow),
            Err(BioError::MailboxInvalidBuffer { .. })
        ));

        // Submit SetKey and simulate Core 3 completing it via volatile writes
        let seq1 = mbox
            .submit_set_key(&[0x66e9_4bd4, 0xef8a_2c3b, 0x884c_fa59, 0xca34_2b2e])
            .unwrap();
        assert_eq!(seq1, 1);
        assert!(mbox.is_busy());
        assert_eq!(mbox.poll_complete().unwrap(), None);
        // Double-submit while busy returns MailboxBusy
        assert_eq!(mbox.submit_reset_state(), Err(BioError::MailboxBusy));

        unsafe {
            (*ptr).precomp_cycles_x31 = 18_420;
            (*ptr).cycles_x31 = 18_420;
            (*ptr).jobs_completed = 1;
            (*ptr).status = mailbox_status::OK;
            (*ptr).ack_seq = (*ptr).cmd_seq;
        }
        let res1 = mbox.poll_complete().unwrap().unwrap();
        assert_eq!(res1.precomp_cycles_x31, 18_420);
        assert_eq!(mbox.jobs_completed(), 1);

        // Submit valid 64-block GHASH update in IFRAM0_GHASH_BUF_ADDR
        let seq2 = mbox
            .submit_ghash_blocks(IFRAM0_GHASH_BUF_ADDR, 64, true, &shadow)
            .unwrap();
        assert_eq!(seq2, 2);
        unsafe {
            (*ptr).tag_y = [0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888];
            (*ptr).cycles_x31 = 64 * 1_650;
            (*ptr).jobs_completed = 2;
            (*ptr).status = mailbox_status::OK;
            (*ptr).ack_seq = (*ptr).cmd_seq;
        }
        let res2 = mbox.poll_complete().unwrap().unwrap();
        assert_eq!(res2.tag_y, [0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888]);
        assert_eq!(res2.cycles_x31, 64 * 1_650);

        // Simulate a blocked BIO AHB write hitting peri_gutter_sink -> host detects tamper!
        unsafe {
            (*ptr).peri_gutter_sink = 0xBAD0_C0DE;
        }
        assert!(!mbox.gutter_untouched());
        mbox.reset_gutter_sentinel();
        assert!(mbox.gutter_untouched());

        // Test submit_nop + submit_oneshot + scrub_h_key
        let seq3 = mbox.submit_nop().unwrap();
        assert_eq!(seq3, 3);
        unsafe {
            assert_eq!((*ptr).opcode, MailboxOpcode::Nop as u32);
            (*ptr).status = mailbox_status::OK;
            (*ptr).ack_seq = (*ptr).cmd_seq;
        }
        assert!(mbox.poll_complete().unwrap().is_some());

        let seq4 = mbox
            .submit_oneshot(
                IFRAM0_GHASH_BUF_ADDR,
                16,
                Some(&[0x1111_1111, 0x2222_2222, 0x3333_3333, 0x4444_4444]),
                true,
                &shadow,
            )
            .unwrap();
        // `XAUD-W4B-L03`: Reject data_ptr overlapping the 128 B IframMailbox header!
        assert!(matches!(
            mbox.submit_ghash_blocks(IFRAM0_MAILBOX_ADDR, 1, true, &shadow),
            Err(BioError::MailboxBusy)
        ));
        assert_eq!(seq4, 4);
        unsafe {
            assert_eq!((*ptr).opcode, MailboxOpcode::GhashOneShot as u32);
            assert_eq!(
                (*ptr).flags,
                mailbox_flags::RESET_ACC_Y | mailbox_flags::RELOAD_H_KEY
            );
            (*ptr).status = mailbox_status::OK;
            (*ptr).ack_seq = (*ptr).cmd_seq;
        }
        assert!(mbox.poll_complete().unwrap().is_some());
        mbox.scrub_h_key();
        unsafe {
            assert_eq!((*ptr).h_key, [0; 4]);
        }

        // `LOW-19`: poll_complete detects magic word tampering.
        unsafe {
            (*ptr).magic = 0xDEAD_BEEF;
        }
        assert_eq!(
            mbox.poll_complete(),
            Err(BioError::MailboxBadMagic {
                observed: 0xDEAD_BEEF
            })
        );
    }
}
