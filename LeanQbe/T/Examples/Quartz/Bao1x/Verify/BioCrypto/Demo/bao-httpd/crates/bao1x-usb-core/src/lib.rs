#![no_std]
//! `bao1x-usb-core`: Shared bare-metal `#![no_std]` hardware primitives for the
//! Baochip-1x Corigine USB 2.0 High-Speed UDC (`0x5020_2000`), Dabao `PC13` SE0 /
//! `IRQARRAY1` helpers, and TRB / `EpContext` / `ErstEntry` / IFRAM1 DMA guards.
//!
//! Re-exported by both `bao1x-usb-ncm` (CDC-NCM NTB16) and `bao1x-usb-hs` (CDC-ACM)
//! so all silicon errata constants and volatile DMA ordering rules live in one place.

pub mod regs;
pub mod se0;
pub mod trb;

#[cfg(test)]
mod tests {
    use crate::regs::*;
    use crate::trb::*;

    #[test]
    fn phy_table_and_ifram1_bounds_match_silicon() {
        assert_eq!(PHY_MAGIC_TABLE.len(), 18);
        assert_eq!(PHY_MAGIC_TABLE[0], (0x0FC, 0x0000_0001));
        assert_eq!(PHY_MAGIC_TABLE[17], (0x110, 0x0000_0000));
        assert_eq!(RESET_DUMMY_READ_WORDS, 72);
        assert_eq!(CORIGINE_DEV_BASE, 0x5020_2400);
        assert_eq!(CORIGINE_UICR_BASE, 0x5020_2500);
        assert_eq!(DABAO_SE0_MASK, 1 << 13);
        assert_eq!(DABAO_SE0_AF_MASK, 0b11 << 10);

        assert!(is_in_ifram1(HW_IFRAM1_MEM, HW_IFRAM1_LEN));
        assert!(!is_in_ifram1(HW_IFRAM0_MEM, 16));
        assert!(!is_in_ifram1(0x6100_0000, 16));
        assert!(!is_in_ifram1(usize::MAX, 1));
        assert!(udc_pointer_valid(0x5002_1000, 64, 0x5002_0000, 0x2000));
        assert!(!udc_pointer_valid(0x5002_2000, 16, 0x5002_0000, 0x2000));
        assert!(!udc_pointer_valid(0x5002_0000, 16, 0x5001_F000, 0x2000));
    }

    #[test]
    fn dma_byte_copy_handles_aligned_and_unaligned_slices() {
        let mut src = [0u8; 31];
        for (i, b) in src.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(17).wrapping_add(3);
        }
        let mut buf = [0u32; 9];
        let ptr = buf.as_mut_ptr() as *mut u8;
        let mut dst = [0u8; 31];
        unsafe {
            dma_write_bytes(ptr, &src);
            dma_fence();
            dma_read_bytes(ptr, &mut dst);
        }
        assert_eq!(dst, src);

        let mut dst_unaligned = [0u8; 29];
        unsafe {
            dma_write_bytes(ptr.add(1), &src[..29]);
            dma_read_bytes(ptr.add(1), &mut dst_unaligned);
        }
        assert_eq!(&dst_unaligned[..], &src[..29]);
    }

    #[test]
    fn trb_epcx_erst_and_port_speed_encoding() {
        assert_eq!(PortSpeed::from_portsc(1 << PORTSC_SPEED_SHIFT), PortSpeed::FullSpeed);
        assert_eq!(PortSpeed::from_portsc(2 << PORTSC_SPEED_SHIFT), PortSpeed::LowSpeed);
        assert_eq!(PortSpeed::from_portsc(3 << PORTSC_SPEED_SHIFT), PortSpeed::HighSpeed);
        assert_eq!(PortSpeed::from_portsc(0), PortSpeed::Invalid);
        assert_eq!(PortSpeed::FullSpeed.bulk_mps(), 64);
        assert_eq!(PortSpeed::HighSpeed.bulk_mps(), 512);
        assert_eq!(PortSpeed::Invalid.bulk_mps(), 512);
        assert_eq!(PortSpeed::FullSpeed.link_bps(), 12_000_000);
        assert_eq!(PortSpeed::HighSpeed.link_bps(), 480_000_000);

        let mut trb = TransferTrb::default();
        unsafe {
            TransferTrb::write_bulk_normal_ptr(&mut trb, 0x5002_0000, 512, true, true, false, true);
        }
        assert_eq!(trb.trb_type(), TrbType::XferNormal);
        assert_eq!(trb.transfer_len(), 512);
        assert_eq!((trb.dw2 & TRB_DW2_TD_SIZE_MASK) >> TRB_DW2_TD_SIZE_SHIFT, CRG_BULK_TD_SIZE);
        assert_eq!(trb.dw3 & (TRB_DW3_ISP | TRB_DW3_DIR), 0);
        assert_ne!(trb.dw3 & TRB_DW3_APPEND_ZLP, 0);

        unsafe {
            TransferTrb::write_control_data_ptr(&mut trb, 0x5002_1000, 64, DIR_IN, 2, true, true, true);
        }
        assert_eq!(trb.trb_type(), TrbType::DataStage);
        assert_ne!(trb.dw3 & TRB_DW3_ISP, 0);
        assert_ne!(trb.dw3 & TRB_DW3_APPEND_ZLP, 0);

        unsafe { TransferTrb::zeroize_ptr(&mut trb) };
        assert_eq!(trb, TransferTrb::default());

        let mut ep = EpContext::default();
        unsafe { EpContext::write_config_ptr(&mut ep, 2, EpType::BulkIn, 512, 0, 0x5002_0400, true) };
        assert_eq!((ep.dw1 >> 8) & 0xFF, CRG_MAX_BURST);
        assert_eq!(ep.dw2, 0x5002_0401);
        unsafe { EpContext::zeroize_ptr(&mut ep) };
        assert_eq!(ep, EpContext::default());

        let mut erst = ErstEntry::default();
        unsafe { ErstEntry::write_ptr(&mut erst, 0x5002_0800, 64) };
        assert_eq!(erst.seg_addr_lo, 0x5002_0800);
        assert_eq!(erst.seg_size, 64);

        let evt_raw = EventTrb {
            dw0: 0x0680_0100,
            dw1: 0x0012_0000,
            dw2: (CompletionCode::ShortPacket as u32) << 24 | 42,
            dw3: 1 | ((TrbType::SetupPkt as u32) << 10) | (5 << 16) | (3 << 21),
        };
        let evt = unsafe { EventTrb::read_volatile(&evt_raw) };
        assert!(evt.cycle_bit());
        assert_eq!(evt.trb_type(), TrbType::SetupPkt);
        assert_eq!(evt.endpoint_id(), 5);
        assert_eq!(evt.setup_tag(), 3);
        assert_eq!(evt.completion_code(), CompletionCode::ShortPacket);
        assert_eq!(evt.residual_len(), 42);
    }
}
