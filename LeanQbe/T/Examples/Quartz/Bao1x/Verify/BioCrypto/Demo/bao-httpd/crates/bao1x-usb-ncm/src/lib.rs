#![no_std]
//! `bao1x-usb-ncm`: Standalone bare-metal `#![no_std]` Corigine USB 2.0 High-Speed
//! (`0x5020_2000`) **`CDC-NCM 1.0` (`NTB16`)** driver directly implementing [`bao_traits::NetDevice`].
//!
//! # Key Properties
//! - **VID:PID `1d50:6196`** — auto-named **`bao0`** by Linux `99-bao.rules` rule #4.
//! - **Endpoint allocation**: `EP0` Control, `EP1 IN` (`PEI 2`) 16 B Interrupt notifications,
//!   `EP2 IN`/`EP2 OUT` (`PEI 4/5`) 512 B Bulk NTB16 — leaving `EP3`/`EP4` free for optional
//!   composite `CDC-ACM` debug console!
//! - **`IFRAM1` DMA layout (`0x5002_0000`)**: `4 × 8 KiB` RX (`32 KiB`) + `4 × 16 KiB` TX (`64 KiB`)
//!   = **`96 KiB`** NTB16 ring + `12 KiB` UDC control/ring metadata (`108 KiB` total, leaving `20 KiB`
//!   of `IFRAM1` + `124 KiB` of `IFRAM0` free).
//! - **Zero-alloc, zero-panic `NTB16`** aggregator/parser packing up to **10× 1,514 B** MTU frames or
//!   **32× 64 B** TCP ACKs per single `16 KiB` Corigine Bulk IN TRB, with +4 B ZLP elimination.
//! - **All Corigine silicon errata enforced**: `PC13` (`EMS4000RSW`) SE0, 18-write PHY table,
//!   double `SOFT_RESET` + 72-word dummy read, `MAX_BURST = 15`, `TD_SIZE = 1`, `ISP = 0` on Bulk /
//!   `ISP = 1` on EP0, `EVENTCONFIG |= SETUP` re-arm, clean `ep_disable` without `RESET_EP`,
//!   and `USBSTS.EINT` IRQ-wedge polling with 4-pass ERDP drain.

pub mod descriptors;
pub mod layout;
pub mod ncm;
pub mod ntb16;
pub use bao1x_usb_core::{regs, se0, trb};

pub use descriptors::{
    ACM_COMM_IF_NUM, ACM_DATA_EP_IN_ADDR, ACM_DATA_EP_NUM, ACM_DATA_EP_OUT_ADDR, ACM_DATA_IF_NUM,
    ACM_INT_MPS, ACM_NOTIF_EP_IN_ADDR, ACM_NOTIF_EP_NUM, CDC_NOTIF_CONNECTION_SPEED_CHANGE,
    CDC_NOTIF_NETWORK_CONNECTION, CDC_REQ_GET_LINE_CODING, CDC_REQ_GET_NTB_FORMAT,
    CDC_REQ_GET_NTB_INPUT_SIZE, CDC_REQ_GET_NTB_PARAMETERS, CDC_REQ_SET_CONTROL_LINE_STATE,
    CDC_REQ_SET_ETHERNET_PACKET_FILTER, CDC_REQ_SET_LINE_CODING, CDC_REQ_SET_NTB_FORMAT,
    CDC_REQ_SET_NTB_INPUT_SIZE, COMPOSITE_CONFIG_DESC_LEN, CONFIG_DESC_FS, CONFIG_DESC_HS,
    DEFAULT_ACM_LINE_CODING, DEFAULT_DEVICE_MAC, DEFAULT_HOST_MAC, DEVICE_DESCRIPTOR,
    DEVICE_QUALIFIER_DESCRIPTOR, NCM_COMM_IF_NUM, NCM_CONFIG_DESC_LEN, NCM_DATA_EP_IN_ADDR,
    NCM_DATA_EP_NUM, NCM_DATA_EP_OUT_ADDR, NCM_DATA_IF_NUM, NCM_NOTIF_EP_IN_ADDR,
    NCM_NOTIF_EP_NUM, NTB_PARAMETERS_LEN, NtbParameters, OTHER_SPEED_DESC_FS, OTHER_SPEED_DESC_HS,
    SetupPacket, USB_PRODUCT_ID, USB_VENDOR_ID, VENDOR_DIAG_MAGIC, VENDOR_REQ_BAO_DIAG,
    build_network_connection_notif, build_speed_change_notif, encode_mac_string_descriptor,
    encode_string_descriptor, mac_pair_from_uuid,
};
pub use layout::{
    ACM_RX_BUF_BYTES, ACM_TX_BUF_BYTES, DEFAULT_UDC_IFRAM_BASE, FREE_IFRAM1_BYTES,
    NCM_DATA_RINGS_BYTES, NCM_NTB_SLOT_BYTES, NCM_RX_RING_BYTES, NCM_RX_SLOT_BYTES, NCM_RX_SLOTS,
    NCM_TX_RING_BYTES, NCM_TX_SLOT_BYTES, NCM_TX_SLOTS, UDC_IFRAM_LEN, UDC_IFRAM_PAGES,
};
pub use ncm::{
    BackendEvent, CorigineHwBackend, CorigineNcm, NcmDiag, TxCoalesceMode, UdcBackend, UdcError,
    trb_pointer_in_ep_ring,
};
pub use ntb16::{
    ETH_MAX_FRAME_LEN, ETH_MIN_FRAME_LEN, NDP16_ALIGNMENT, NDP16_DIVISOR, NDP16_SIGNATURE_CRC,
    NDP16_SIGNATURE_NO_CRC, NTB16_MAX_DATAGRAMS, NTB16_MAX_NDPS, NTB16_MAX_SIZE, NTB16_MIN_SIZE,
    NTB16_RX_MAX_SIZE, NTH16_LEN, NTH16_SIGNATURE, Ntb16Builder, NtbError, ParsedNtb16, pack_ntb16,
};
pub use trb::{
    CRG_BULK_TD_SIZE, CRG_MAX_BURST, CompletionCode, DIR_IN, DIR_OUT, EpContext, EpType, ErstEntry,
    EventTrb, PortSpeed, TransferTrb, TrbType, UsbDeviceState, is_in_ifram1, pei_of,
    udc_pointer_valid,
};

#[cfg(test)]
mod tests {
    extern crate std;
    use std::collections::VecDeque;
    use std::vec;
    use std::vec::Vec;

    use bao_traits::{NetDevice, NetError};

    use super::*;
    use crate::descriptors::{
        CDC_CS_ACM, CDC_CS_CALL_MGMT, CDC_CS_ETHERNET, CDC_CS_HEADER, CDC_CS_NCM, CDC_CS_UNION,
        NCM_INT_MPS, NCM_MAX_SEGMENT_SIZE, STR_IDX_LANGID, STR_IDX_MAC_ADDRESS,
        STR_IDX_MANUFACTURER, STR_IDX_PRODUCT, STR_IDX_SERIAL, USB_CLASS_CDC_COMM,
        USB_CLASS_CDC_DATA, USB_DT_CONFIG, USB_DT_CS_INTERFACE, USB_DT_DEVICE,
        USB_DT_DEVICE_QUALIFIER, USB_DT_ENDPOINT, USB_DT_IAD, USB_DT_INTERFACE,
        USB_DT_OTHER_SPEED_CONFIG, USB_DT_STRING, USB_PROTO_NCM_NTB, USB_REQ_GET_CONFIGURATION,
        USB_REQ_GET_DESCRIPTOR, USB_REQ_GET_INTERFACE, USB_REQ_SET_ADDRESS,
        USB_REQ_SET_CONFIGURATION, USB_REQ_SET_INTERFACE, USB_SUBCLASS_ACM, USB_SUBCLASS_NCM,
    };
    use crate::layout::{
        OFF_EP0_BUF, OFF_EP0_TR, OFF_EP1_INTR_BUF, OFF_EP_TR, OFF_EPCX, OFF_ERST, OFF_EVENT_RING,
        OFF_RX_NTB_RING, OFF_TX_NTB_RING, UDC_USED_BYTES,
    };
    use crate::regs::{HW_IFRAM1_END, HW_IFRAM1_MEM, PHY_MAGIC_TABLE};
    const HW_IFRAM0_MEM: usize = 0x5000_0000;
    use crate::trb::{
        PEI_COUNT, TRB_DW2_TD_SIZE_MASK, TRB_DW2_TD_SIZE_SHIFT, TRB_DW3_CYCLE, TRB_DW3_DIR,
        TRB_DW3_IOC, TRB_DW3_ISP, TRB_DW3_STATUS_SET_ADDR, TRB_DW3_STATUS_STALL,
    };

    // -----------------------------------------------------------------------
    // Deterministic MockUdcBackend simulating Corigine UDC + 4×8 KiB IFRAM1 rings
    // -----------------------------------------------------------------------

    #[derive(Debug, Clone, PartialEq, Eq)]
    enum Ep0Action {
        SetAddress(u8),
        Send { data: Vec<u8>, req_len: usize },
        Ack,
        Receive(usize),
        Stall(bool),
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    struct EpEnableLog {
        ep_num: u8,
        dir: bool,
        mps: u16,
        ep_type: EpType,
        interval: u8,
    }

    struct MockUdcBackend {
        initialized: bool,
        rx_bufs: [[u8; NCM_RX_SLOT_BYTES]; NCM_RX_SLOTS],
        tx_bufs: [[u8; NCM_TX_SLOT_BYTES]; NCM_TX_SLOTS],
        rx_armed: [bool; NCM_RX_SLOTS],
        tx_submitted: VecDeque<(usize, Vec<u8>)>,
        intr_submitted: VecDeque<(usize, Vec<u8>)>,
        acm_tx_submitted: VecDeque<Vec<u8>>,
        acm_rx_armed: Option<usize>,
        ep_enabled: [bool; PEI_COUNT],
        ep_halted: [bool; PEI_COUNT],
        ep0_log: Vec<Ep0Action>,
        ep_enable_log: Vec<EpEnableLog>,
        ep_disable_log: Vec<(u8, bool)>,
        reset_ep_count: usize,
        events: VecDeque<BackendEvent>,
    }

    impl MockUdcBackend {
        fn new() -> Self {
            Self {
                initialized: true,
                rx_bufs: [[0u8; NCM_RX_SLOT_BYTES]; NCM_RX_SLOTS],
                tx_bufs: [[0u8; NCM_TX_SLOT_BYTES]; NCM_TX_SLOTS],
                rx_armed: [false; NCM_RX_SLOTS],
                tx_submitted: VecDeque::new(),
                intr_submitted: VecDeque::new(),
                acm_tx_submitted: VecDeque::new(),
                acm_rx_armed: None,
                ep_enabled: [false; PEI_COUNT],
                ep_halted: [false; PEI_COUNT],
                ep0_log: Vec::new(),
                ep_enable_log: Vec::new(),
                ep_disable_log: Vec::new(),
                reset_ep_count: 0,
                events: VecDeque::new(),
            }
        }

        fn push_event(&mut self, evt: BackendEvent) {
            self.events.push_back(evt);
        }

        /// Simulate host sending a Bulk OUT NTB16 into the first armed RX slot.
        fn host_send_ntb(&mut self, ntb: &[u8]) -> Option<usize> {
            let slot = self.rx_armed.iter().position(|&a| a)?;
            assert!(ntb.len() <= NCM_RX_SLOT_BYTES);
            self.rx_bufs[slot][..ntb.len()].copy_from_slice(ntb);
            self.rx_armed[slot] = false;
            let residual = (NCM_RX_SLOT_BYTES - ntb.len()) as u32;
            let comp_code = if ntb.len() == NCM_RX_SLOT_BYTES {
                CompletionCode::Success as u8
            } else {
                CompletionCode::ShortPacket as u8
            };
            self.events.push_back(BackendEvent::BulkOutComplete {
                slot: slot as u8,
                actual_len: ntb.len(),
                residual,
                comp_code,
            });
            Some(slot)
        }

        /// Simulate host completing one in-flight Bulk IN NTB16 from `EP2 IN`.
        fn host_recv_ntb(&mut self) -> Option<Vec<u8>> {
            let (slot, data) = self.tx_submitted.pop_front()?;
            let len = data.len();
            self.events.push_back(BackendEvent::BulkInComplete {
                slot: slot as u8,
                actual_len: len,
            });
            Some(data)
        }

        /// Simulate host reading one Interrupt IN notification from `EP1 IN`.
        fn host_recv_intr(&mut self) -> Option<Vec<u8>> {
            let (slot, data) = self.intr_submitted.pop_front()?;
            self.events.push_back(BackendEvent::IntrInComplete {
                slot: slot as u8,
            });
            Some(data)
        }

        /// Simulate host reading one CDC-ACM Bulk IN log packet from `EP4 IN`.
        fn host_recv_acm(&mut self) -> Option<Vec<u8>> {
            let data = self.acm_tx_submitted.pop_front()?;
            let len = data.len();
            self.events
                .push_back(BackendEvent::AcmTxComplete { actual_len: len });
            Some(data)
        }

        /// Simulate host writing bytes to CDC-ACM Bulk OUT (`EP4 OUT`).
        fn host_send_acm(&mut self, bytes: &[u8]) -> bool {
            let Some(cap) = self.acm_rx_armed else {
                return false;
            };
            assert!(bytes.len() <= cap);
            self.acm_rx_armed = None;
            self.events.push_back(BackendEvent::AcmRxComplete {
                actual_len: bytes.len(),
            });
            true
        }
    }

    impl UdcBackend for MockUdcBackend {
        fn is_initialized(&self) -> bool {
            self.initialized
        }

        fn ep0_set_address(&mut self, addr: u8, _setup_tag: u8) {
            self.ep0_log.push(Ep0Action::SetAddress(addr));
        }

        fn ep0_send(&mut self, data: &[u8], req_len: usize, _setup_tag: u8) {
            let len = data.len().min(req_len);
            self.ep0_log.push(Ep0Action::Send {
                data: data[..len].to_vec(),
                req_len,
            });
        }

        fn ep0_ack_no_data(&mut self, _setup_tag: u8) {
            self.ep0_log.push(Ep0Action::Ack);
        }

        fn ep0_receive_bounded(&mut self, len: usize, _setup_tag: u8) -> bool {
            self.ep0_log.push(Ep0Action::Receive(len));
            len <= 256
        }

        fn ep0_stall(&mut self, dir_out: bool, _setup_tag: u8) {
            self.ep0_log.push(Ep0Action::Stall(dir_out));
        }

        fn ep_enable(
            &mut self,
            ep_num: u8,
            dir: bool,
            mps: u16,
            ep_type: EpType,
            interval: u8,
        ) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            self.ep_enabled[pei] = true;
            self.ep_halted[pei] = false;
            self.ep_enable_log.push(EpEnableLog {
                ep_num,
                dir,
                mps,
                ep_type,
                interval,
            });
            Ok(())
        }

        fn ep_disable(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            if self.ep_enabled[pei] {
                self.ep_enabled[pei] = false;
                self.ep_halted[pei] = false;
                self.ep_disable_log.push((ep_num, dir));
                if ep_num == NCM_DATA_EP_NUM && dir == DIR_OUT {
                    self.rx_armed = [false; NCM_RX_SLOTS];
                } else if ep_num == ACM_DATA_EP_NUM && dir == DIR_OUT {
                    self.acm_rx_armed = None;
                }
            }
            Ok(())
        }

        fn ep_halt(&mut self, ep_num: u8, dir: bool, _setup_tag: u8) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            self.ep_halted[pei] = true;
            Ok(())
        }

        fn ep_unhalt(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            self.ep_halted[pei] = false;
            if ep_num == NCM_DATA_EP_NUM && dir == DIR_OUT {
                self.rx_armed = [false; NCM_RX_SLOTS];
            }
            Ok(())
        }

        fn ep_is_halted(&self, ep_num: u8, dir: bool) -> bool {
            self.ep_halted[pei_of(ep_num, dir)]
        }

        fn ep_is_enabled(&self, ep_num: u8, dir: bool) -> bool {
            self.ep_enabled[pei_of(ep_num, dir)]
        }

        fn submit_intr_in(&mut self, slot: usize, data: &[u8]) -> bool {
            if !self.ep_is_enabled(NCM_NOTIF_EP_NUM, DIR_IN) {
                return false;
            }
            self.intr_submitted.push_back((slot, data.to_vec()));
            true
        }

        fn submit_bulk_out(&mut self, slot: usize, len: usize) -> bool {
            if !self.ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT)
                || slot >= NCM_RX_SLOTS
                || len != NCM_RX_SLOT_BYTES
            {
                return false;
            }
            self.rx_armed[slot] = true;
            true
        }

        fn submit_bulk_in(&mut self, slot: usize, len: usize) -> bool {
            if !self.ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN)
                || slot >= NCM_TX_SLOTS
                || len == 0
                || len > NCM_TX_SLOT_BYTES
            {
                return false;
            }
            self.tx_submitted
                .push_back((slot, self.tx_bufs[slot][..len].to_vec()));
            true
        }

        fn submit_acm_tx(&mut self, data: &[u8]) -> bool {
            if !self.ep_is_enabled(ACM_DATA_EP_NUM, DIR_IN)
                || data.is_empty()
                || data.len() > ACM_TX_BUF_BYTES
            {
                return false;
            }
            self.acm_tx_submitted.push_back(data.to_vec());
            true
        }

        fn submit_acm_rx(&mut self, len: usize) -> bool {
            if !self.ep_is_enabled(ACM_DATA_EP_NUM, DIR_OUT)
                || len == 0
                || len > ACM_RX_BUF_BYTES
                || self.acm_rx_armed.is_some()
            {
                return false;
            }
            self.acm_rx_armed = Some(len);
            true
        }

        fn rx_slot_read(&self, slot: usize, offset: usize, dst: &mut [u8]) -> bool {
            let Some(raw) = self.rx_bufs.get(slot) else {
                return false;
            };
            if let Some(src) = offset
                .checked_add(dst.len())
                .and_then(|end| raw.get(offset..end))
            {
                dst.copy_from_slice(src);
                true
            } else {
                false
            }
        }

        fn rx_slot_parse(&self, slot: usize, actual_len: usize) -> Result<ParsedNtb16, NtbError> {
            let Some(raw) = self.rx_bufs.get(slot) else {
                return Err(NtbError::BufferTooSmall);
            };
            ParsedNtb16::parse(&raw[..actual_len.min(raw.len())])
        }

        fn rx_slot_parse_into(
            &self,
            slot: usize,
            actual_len: usize,
            out: &mut ParsedNtb16,
        ) -> Result<(), NtbError> {
            out.clear();
            let Some(raw) = self.rx_bufs.get(slot) else {
                return Err(NtbError::BufferTooSmall);
            };
            ParsedNtb16::parse_into(out, &raw[..actual_len.min(raw.len())])
        }

        fn tx_slot_push_frame(
            &mut self,
            slot: usize,
            builder: &mut Ntb16Builder,
            frame: &[u8],
        ) -> Result<(), NtbError> {
            let Some(dst) = self.tx_bufs.get_mut(slot) else {
                return Err(NtbError::BufferTooSmall);
            };
            builder.push_frame(dst, frame)
        }

        fn tx_slot_finish(
            &mut self,
            slot: usize,
            builder: &mut Ntb16Builder,
            seq: u16,
            mps: usize,
        ) -> Result<usize, NtbError> {
            let Some(buf) = self.tx_bufs.get_mut(slot) else {
                return Err(NtbError::BufferTooSmall);
            };
            builder.finish(buf, seq, mps)
        }

        fn begin_event_drain(&mut self, _from_irq: bool) -> bool {
            !self.events.is_empty()
        }

        fn pop_event(&mut self) -> Option<BackendEvent> {
            self.events.pop_front()
        }

        fn commit_erdp_and_check_more(&mut self) -> bool {
            !self.events.is_empty()
        }

        fn finish_event_drain(&mut self) {}
    }

    fn send_setup(ncm: &mut CorigineNcm<MockUdcBackend>, setup: SetupPacket) -> Ep0Action {
        let before = ncm.backend().ep0_log.len();
        ncm.backend_mut().push_event(BackendEvent::Setup {
            setup,
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert_eq!(
            ncm.backend().ep0_log.len(),
            before + 1,
            "expected exactly 1 EP0 action for {:?}",
            setup
        );
        ncm.backend().ep0_log.last().unwrap().clone()
    }

    fn make_eth_frame(len: usize, seed: u8) -> Vec<u8> {
        let mut f = vec![0u8; len];
        // Dst MAC (Baochip) + Src MAC (Host) + EtherType IPv4 (0x0800)
        f[0..6].copy_from_slice(&DEFAULT_DEVICE_MAC);
        f[6..12].copy_from_slice(&DEFAULT_HOST_MAC);
        f[12] = 0x08;
        f[13] = 0x00;
        for (i, b) in f[14..].iter_mut().enumerate() {
            *b = seed.wrapping_add((i & 0xFF) as u8).wrapping_mul(31);
        }
        f
    }

    // -----------------------------------------------------------------------
    // 1. IFRAM1 Layout & Pointer Guard Tests
    // -----------------------------------------------------------------------

    #[test]
    fn ifram1_96k_ntb16_ring_layout_and_pointer_guards() {
        assert_eq!(DEFAULT_UDC_IFRAM_BASE, HW_IFRAM1_MEM); // 0x5002_0000
        assert_eq!(OFF_RX_NTB_RING, 0x0_0000);
        assert_eq!(OFF_TX_NTB_RING, 0x0_8000);
        assert_eq!(NCM_RX_SLOTS, 4);
        assert_eq!(NCM_TX_SLOTS, 4);
        assert_eq!(NCM_RX_SLOT_BYTES, 8192);
        assert_eq!(NCM_TX_SLOT_BYTES, 16384);
        assert_eq!(NCM_RX_RING_BYTES, 32_768);
        assert_eq!(NCM_TX_RING_BYTES, 65_536);
        assert_eq!(NCM_DATA_RINGS_BYTES, 98_304); // 32 KiB RX + 64 KiB TX = 96 KiB NTB16 rings!

        assert_eq!(OFF_ERST, 0x1_8000);
        assert_eq!(OFF_EVENT_RING % 64, 0);
        assert_eq!(OFF_EPCX % 64, 0);
        assert_eq!(OFF_EP0_TR % 64, 0);
        assert_eq!(OFF_EP_TR % 64, 0);
        assert_eq!(OFF_EP0_BUF % 64, 0);
        assert_eq!(OFF_EP1_INTR_BUF % 64, 0);

        assert!(UDC_USED_BYTES <= UDC_IFRAM_LEN);
        assert_eq!(UDC_IFRAM_PAGES, 27); // 108 KiB total (96 KiB NTB16 + 12 KiB UDC meta)
        assert_eq!(UDC_IFRAM_LEN, 108 * 1024);
        assert_eq!(FREE_IFRAM1_BYTES, 20 * 1024);
        assert_eq!(DEFAULT_UDC_IFRAM_BASE + UDC_IFRAM_LEN, 0x5003_B000);

        // Valid IFRAM1 pointer checks (first 8 KiB RX slot & last 16 KiB TX slot #3 at 0x5003_4000)
        assert!(udc_pointer_valid(
            0x5002_0000,
            NCM_RX_SLOT_BYTES,
            DEFAULT_UDC_IFRAM_BASE,
            UDC_IFRAM_LEN
        ));
        assert!(udc_pointer_valid(
            0x5003_4000,
            NCM_TX_SLOT_BYTES,
            DEFAULT_UDC_IFRAM_BASE,
            UDC_IFRAM_LEN
        ));

        // Reject Main SRAM (0x6100_0000), IFRAM0 (0x5000_0000), and past-end pointers
        assert!(!is_in_ifram1(0x6100_0000, 8192));
        assert!(!is_in_ifram1(HW_IFRAM0_MEM, 8192));
        assert!(!udc_pointer_valid(
            0x5003_B000,
            16,
            DEFAULT_UDC_IFRAM_BASE,
            UDC_IFRAM_LEN
        ));
        assert!(!udc_pointer_valid(
            HW_IFRAM1_END - 8,
            16,
            DEFAULT_UDC_IFRAM_BASE,
            UDC_IFRAM_LEN
        ));

        // CorigineNcm::new rejects Main SRAM, IFRAM0, misaligned base, and overflow base
        unsafe {
            assert_eq!(
                CorigineNcm::new(0x6100_0000).err(),
                Some(UdcError::InvalidIframRegion)
            );
            assert_eq!(
                CorigineNcm::new(HW_IFRAM0_MEM).err(),
                Some(UdcError::InvalidIframRegion)
            );
            assert_eq!(
                CorigineNcm::new(HW_IFRAM1_MEM + 16).err(),
                Some(UdcError::InvalidIframRegion)
            );
            assert_eq!(
                CorigineNcm::new(HW_IFRAM1_END - 0x1_0000).err(),
                Some(UdcError::InvalidIframRegion)
            );
            assert!(CorigineNcm::new(DEFAULT_UDC_IFRAM_BASE).is_ok());
        }
    }

    // -----------------------------------------------------------------------
    // 2. Corigine Silicon Errata Bitfield Verification
    // -----------------------------------------------------------------------

    #[test]
    fn corigine_errata_trb_epcx_and_pei_allocation() {
        assert_eq!(PHY_MAGIC_TABLE.len(), 18);
        assert_eq!(PHY_MAGIC_TABLE[0], (0x0FC, 0x0000_0001));
        assert_eq!(PHY_MAGIC_TABLE[17], (0x110, 0x0000_0000));

        // Verify NCM PEI map (EP1 IN = PEI 2, EP2 IN = PEI 4, EP2 OUT = PEI 5; EP3/EP4 free!)
        assert_eq!(pei_of(NCM_NOTIF_EP_NUM, DIR_IN), 2);
        assert_eq!(pei_of(NCM_DATA_EP_NUM, DIR_IN), 4);
        assert_eq!(pei_of(NCM_DATA_EP_NUM, DIR_OUT), 5);
        assert_eq!(pei_of(3, DIR_IN), 6); // free!
        assert_eq!(pei_of(3, DIR_OUT), 7); // free!
        assert_eq!(pei_of(4, DIR_IN), 8); // free!

        // EPCX must enforce MAX_BURST = 15, exact EpType, 16 B aligned DQ pointer
        let mut epcx = EpContext::default();
        unsafe { EpContext::write_config_ptr(&mut epcx, 2, EpType::BulkOut, 512, 0, 0x5003_1000, true) };
        assert_eq!((epcx.dw0 >> 3) & 0xF, 2);
        assert_eq!((epcx.dw1 >> 3) & 0x7, EpType::BulkOut as u32);
        assert_eq!((epcx.dw1 >> 8) & 0xFF, 15); // MAX_BURST = 15!
        assert_eq!((epcx.dw1 >> 16) & 0xFFFF, 512);
        assert_eq!(epcx.dw2, 0x5003_1001);

        // Zeroize wipes entire 16 B EPCX entry (no stale DQ ptr on Alt 0 disable!)
        unsafe { EpContext::zeroize_ptr(&mut epcx) };
        assert_eq!(epcx, EpContext::default());

        // Single 8 KiB Bulk XferNormal TRB: TD_SIZE=1, ISP=0, DIR=0, IOC=1
        let mut trb = TransferTrb::default();
        unsafe { TransferTrb::write_bulk_normal_ptr(&mut trb, 0x5002_0000, 8192, true, true, false, false) };
        assert_eq!(trb.dplo, 0x5002_0000);
        assert_eq!(trb.transfer_len(), 8192);
        assert_eq!(
            (trb.dw2 & TRB_DW2_TD_SIZE_MASK) >> TRB_DW2_TD_SIZE_SHIFT,
            1
        );
        assert_eq!(trb.trb_type(), TrbType::XferNormal);
        assert_ne!(trb.dw3 & TRB_DW3_CYCLE, 0);
        assert_ne!(trb.dw3 & TRB_DW3_IOC, 0);
        assert_eq!(trb.dw3 & TRB_DW3_ISP, 0); // ISP=0 on Bulk!
        assert_eq!(trb.dw3 & TRB_DW3_DIR, 0); // DIR=0 on Bulk!

        // EP0 DataStage TRB: ISP=1 REQUIRED!
        let mut ep0_data = TransferTrb::default();
        unsafe { TransferTrb::write_control_data_ptr(&mut ep0_data, 0x5003_2800, 94, DIR_IN, 2, true, true, false) };
        assert_eq!(ep0_data.trb_type(), TrbType::DataStage);
        assert_ne!(ep0_data.dw3 & TRB_DW3_ISP, 0);
        assert_eq!(ep0_data.dw3 & TRB_DW3_DIR, 0);
        assert_eq!((ep0_data.dw3 >> 17) & 0x3, 2);

        // EP0 StatusStage TRB: SET_ADDR vs STALL
        let mut st = TransferTrb::default();
        unsafe { TransferTrb::write_control_status_ptr(&mut st, DIR_IN, 3, true, false, true) };
        assert_eq!(st.trb_type(), TrbType::StatusStage);
        assert_ne!(st.dw3 & TRB_DW3_STATUS_SET_ADDR, 0);
        assert_eq!(st.dw3 & TRB_DW3_STATUS_STALL, 0);

        unsafe { TransferTrb::write_control_status_ptr(&mut st, DIR_OUT, 1, false, true, false) };
        assert_eq!(st.dw3 & TRB_DW3_STATUS_SET_ADDR, 0);
        assert_ne!(st.dw3 & TRB_DW3_STATUS_STALL, 0);
        assert_ne!(st.dw3 & TRB_DW3_DIR, 0);
    }

    // -----------------------------------------------------------------------
    // 3. Complete USB 2.0 HS CDC-NCM Descriptor Validation (VID:PID 1d50:6196)
    // -----------------------------------------------------------------------

    #[test]
    fn descriptors_match_usb_ncm_1_0_and_1d50_6196() {
        // Device descriptor: 18 B, USB 2.00, IAD EF/02/01, EP0=64, VID:PID=1d50:6196
        assert_eq!(DEVICE_DESCRIPTOR.len(), 18);
        assert_eq!(DEVICE_DESCRIPTOR[0], 18);
        assert_eq!(DEVICE_DESCRIPTOR[1], USB_DT_DEVICE);
        assert_eq!(
            u16::from_le_bytes([DEVICE_DESCRIPTOR[2], DEVICE_DESCRIPTOR[3]]),
            0x0200
        );
        assert_eq!(&DEVICE_DESCRIPTOR[4..8], &[0xEF, 0x02, 0x01, 64]);
        assert_eq!(
            u16::from_le_bytes([DEVICE_DESCRIPTOR[8], DEVICE_DESCRIPTOR[9]]),
            0x1D50
        );
        assert_eq!(
            u16::from_le_bytes([DEVICE_DESCRIPTOR[10], DEVICE_DESCRIPTOR[11]]),
            0x6196
        );

        // Device qualifier
        assert_eq!(DEVICE_QUALIFIER_DESCRIPTOR.len(), 10);
        assert_eq!(DEVICE_QUALIFIER_DESCRIPTOR[1], USB_DT_DEVICE_QUALIFIER);

        // Walk every descriptor in CONFIG_DESC_HS (160 B) and verify exact composite NCM + ACM structure
        assert_eq!(CONFIG_DESC_HS.len(), 160);
        assert_eq!(CONFIG_DESC_HS[1], USB_DT_CONFIG);
        assert_eq!(
            u16::from_le_bytes([CONFIG_DESC_HS[2], CONFIG_DESC_HS[3]]),
            160
        );
        assert_eq!(CONFIG_DESC_HS[4], 4); // 4 interfaces: NCM IF 0..1 + ACM IF 2..3

        let mut off = 0usize;
        let mut iads = Vec::new();
        let mut cs_subtypes = Vec::new();
        let mut unions = Vec::new();
        let mut ifaces = Vec::new();
        let mut endpoints = Vec::new();

        while off < CONFIG_DESC_HS.len() {
            let blen = CONFIG_DESC_HS[off] as usize;
            let btype = CONFIG_DESC_HS[off + 1];
            assert!(blen >= 2 && off + blen <= CONFIG_DESC_HS.len());
            let slice = &CONFIG_DESC_HS[off..off + blen];
            match btype {
                USB_DT_IAD => {
                    assert_eq!(blen, 8);
                    iads.push((slice[2], slice[3], slice[4], slice[5], slice[6]));
                }
                USB_DT_INTERFACE => {
                    assert_eq!(blen, 9);
                    ifaces.push((slice[2], slice[3], slice[4], slice[5], slice[6], slice[7]));
                }
                USB_DT_CS_INTERFACE => {
                    cs_subtypes.push(slice[2]);
                    match slice[2] {
                        CDC_CS_HEADER => {
                            assert_eq!(blen, 5);
                            assert_eq!(u16::from_le_bytes([slice[3], slice[4]]), 0x0120);
                        }
                        CDC_CS_CALL_MGMT => {
                            assert_eq!(blen, 5);
                            assert_eq!((slice[3], slice[4]), (0x00, ACM_DATA_IF_NUM));
                        }
                        CDC_CS_ACM => {
                            assert_eq!(blen, 4);
                            assert_eq!(slice[3], 0x02);
                        }
                        CDC_CS_UNION => {
                            assert_eq!(blen, 5);
                            unions.push((slice[3], slice[4]));
                        }
                        CDC_CS_ETHERNET => {
                            assert_eq!(blen, 13);
                            assert_eq!(slice[3], STR_IDX_MAC_ADDRESS);
                            assert_eq!(
                                u16::from_le_bytes([slice[8], slice[9]]),
                                NCM_MAX_SEGMENT_SIZE
                            );
                        }
                        CDC_CS_NCM => {
                            assert_eq!(blen, 6);
                            assert_eq!(u16::from_le_bytes([slice[3], slice[4]]), 0x0100);
                            assert_eq!(slice[5], 0x00); // NTB16 only, no CRC
                        }
                        other => panic!("unexpected CS subtype {:#x}", other),
                    }
                }
                USB_DT_ENDPOINT => {
                    assert_eq!(blen, 7);
                    let addr = slice[2];
                    let attr = slice[3];
                    let mps = u16::from_le_bytes([slice[4], slice[5]]);
                    let iv = slice[6];
                    endpoints.push((addr, attr, mps, iv));
                }
                USB_DT_CONFIG => assert_eq!(blen, 9),
                other => panic!("unexpected descriptor type {:#x}", other),
            }
            off += blen;
        }
        assert_eq!(off, 160);
        assert_eq!(
            iads,
            [
                (0, 2, USB_CLASS_CDC_COMM, USB_SUBCLASS_NCM, 0x00),
                (2, 2, USB_CLASS_CDC_COMM, USB_SUBCLASS_ACM, 0x00),
            ]
        );
        assert_eq!(unions, [(0, 1), (2, 3)]);
        assert_eq!(
            cs_subtypes,
            [
                CDC_CS_HEADER,
                CDC_CS_UNION,
                CDC_CS_ETHERNET,
                CDC_CS_NCM,
                CDC_CS_HEADER,
                CDC_CS_CALL_MGMT,
                CDC_CS_ACM,
                CDC_CS_UNION,
            ]
        );
        // NCM IF 0/1 (Alt 0 & Alt 1) + ACM IF 2/3
        assert_eq!(
            ifaces,
            [
                (0, 0, 1, USB_CLASS_CDC_COMM, USB_SUBCLASS_NCM, 0x00),
                (1, 0, 0, USB_CLASS_CDC_DATA, 0x00, USB_PROTO_NCM_NTB),
                (1, 1, 2, USB_CLASS_CDC_DATA, 0x00, USB_PROTO_NCM_NTB),
                (2, 0, 1, USB_CLASS_CDC_COMM, USB_SUBCLASS_ACM, 0x00),
                (3, 0, 2, USB_CLASS_CDC_DATA, 0x00, 0x00),
            ]
        );
        // EP1 IN, EP2 OUT/IN (NCM) + EP3 IN, EP4 OUT/IN (ACM)
        assert_eq!(
            endpoints,
            [
                (0x81, 0x03, NCM_INT_MPS, 9),
                (0x02, 0x02, 512, 0),
                (0x82, 0x02, 512, 0),
                (0x83, 0x03, ACM_INT_MPS, 9),
                (0x04, 0x02, 512, 0),
                (0x84, 0x02, 512, 0),
            ]
        );

        // FS & Other-Speed descriptors
        assert_eq!(CONFIG_DESC_FS[1], USB_DT_CONFIG);
        assert_eq!(OTHER_SPEED_DESC_FS[1], USB_DT_OTHER_SPEED_CONFIG);
        assert_eq!(OTHER_SPEED_DESC_HS[1], USB_DT_OTHER_SPEED_CONFIG);
        // FS bulk MPS is 64 B on both NCM EP2 OUT/IN and ACM EP4 OUT/IN
        assert_eq!(u16::from_le_bytes([CONFIG_DESC_FS[84], CONFIG_DESC_FS[85]]), 64);
        assert_eq!(u16::from_le_bytes([CONFIG_DESC_FS[91], CONFIG_DESC_FS[92]]), 64);
        assert_eq!(u16::from_le_bytes([CONFIG_DESC_FS[150], CONFIG_DESC_FS[151]]), 64);
        assert_eq!(u16::from_le_bytes([CONFIG_DESC_FS[157], CONFIG_DESC_FS[158]]), 64);

        // MAC string descriptor: 26 bytes UTF-16LE uppercase hex
        let mut sbuf = [0u8; 64];
        let mlen = encode_mac_string_descriptor([0x02, 0xBA, 0x01, 0xAF, 0x00, 0x5E], &mut sbuf);
        assert_eq!(mlen, 26);
        assert_eq!(sbuf[0], 26);
        assert_eq!(sbuf[1], USB_DT_STRING);
        let decoded: Vec<u8> = (0..12).map(|i| sbuf[2 + i * 2]).collect();
        assert_eq!(&decoded, b"02BA01AF005E");
        for i in 0..12 {
            assert_eq!(sbuf[2 + i * 2 + 1], 0);
        }

        // UUID-derived MAC pair must be locally administered, unicast, and distinct!
        let (dev_mac, host_mac) = mac_pair_from_uuid(b"baochip-1x-unique-uuid-0123456789");
        assert_eq!(dev_mac[0] & 0x03, 0x02);
        assert_eq!(host_mac[0] & 0x03, 0x02);
        assert_ne!(dev_mac, host_mac);
    }

    // -----------------------------------------------------------------------
    // 4. NTB16 Multi-Frame Pack/Unpack Roundtrip Tests
    //    (5 × 1,514 B MTU frames + 32 × 64 B TCP ACKs + ZLP elimination + Chained NDP)
    // -----------------------------------------------------------------------

    #[test]
    fn ntb16_roundtrip_5x1514b_8kib_and_10x1514b_16kib_mtu_frames() {
        // 1. 8 KiB NTB16 (`NTB16_RX_MAX_SIZE`): 5 × 1,514 B MTU frames -> 7,624 B
        let frames5: Vec<Vec<u8>> = (0..5).map(|i| make_eth_frame(1514, i as u8 + 1)).collect();
        let mut buf8 = [0xAAu8; NTB16_RX_MAX_SIZE];
        let mut builder8 = Ntb16Builder::new(NTB16_RX_MAX_SIZE, NTB16_MAX_DATAGRAMS);

        for f in &frames5 {
            builder8.push_frame(&mut buf8, f).unwrap();
        }
        assert_eq!(builder8.frame_count(), 5);
        let extra = make_eth_frame(1514, 99);
        assert_eq!(builder8.push_frame(&mut buf8, &extra), Err(NtbError::Full));
        assert_eq!(builder8.frame_count(), 5);

        let total8 = builder8.finish(&mut buf8, 0x1234, 512).unwrap();
        // 12 (NTH) + 5 * align4(1514)=5*1516=7580 -> NDP at 7592, len 32 -> total = 7624
        assert_eq!(total8, 7624);
        assert!(total8 <= NTB16_RX_MAX_SIZE);
        assert_ne!(total8 % 512, 0);

        let parsed8 = ParsedNtb16::parse(&buf8[..total8]).unwrap();
        assert_eq!(parsed8.sequence, 0x1234);
        assert_eq!(parsed8.block_len as usize, total8);
        assert_eq!(parsed8.len(), 5);
        for (i, expected) in frames5.iter().enumerate() {
            assert_eq!(parsed8.frame(&buf8[..total8], i).unwrap(), expected.as_slice());
        }
        assert_eq!(parsed8.frame(&buf8[..total8], 5), None);

        // 2. 16 KiB TX NTB16 (`NTB16_MAX_SIZE`): 10 × 1,514 B MTU frames -> 15,224 B!
        let frames10: Vec<Vec<u8>> = (0..10).map(|i| make_eth_frame(1514, i as u8 + 11)).collect();
        let mut buf16 = [0x55u8; NTB16_MAX_SIZE];
        let mut builder16 = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);

        for f in &frames10 {
            builder16.push_frame(&mut buf16, f).unwrap();
        }
        assert_eq!(builder16.frame_count(), 10);
        // 11th 1514 B frame must return Full without corrupting builder!
        assert_eq!(builder16.push_frame(&mut buf16, &extra), Err(NtbError::Full));
        assert_eq!(builder16.frame_count(), 10);

        let total16 = builder16.finish(&mut buf16, 0x5678, 512).unwrap();
        // 12 (NTH) + 10 * align4(1514)=10*1516=15160 -> NDP at 15172, len 8+4*11=52 -> total = 15224
        assert_eq!(total16, 15224);
        assert!(total16 <= NTB16_MAX_SIZE);
        assert_ne!(total16 % 512, 0);

        let parsed16 = ParsedNtb16::parse(&buf16[..total16]).unwrap();
        assert_eq!(parsed16.sequence, 0x5678);
        assert_eq!(parsed16.block_len as usize, total16);
        assert_eq!(parsed16.len(), 10);
        for (i, expected) in frames10.iter().enumerate() {
            assert_eq!(
                parsed16.frame(&buf16[..total16], i).unwrap(),
                expected.as_slice()
            );
        }
        assert_eq!(parsed16.frame(&buf16[..total16], 10), None);
    }

    #[test]
    fn ntb16_roundtrip_32x64b_tcp_acks() {
        let frames: Vec<Vec<u8>> = (0..32).map(|i| make_eth_frame(64, i as u8)).collect();
        let mut buf = [0u8; NTB16_MAX_SIZE];
        let mut builder = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);

        for f in &frames {
            builder.push_frame(&mut buf, f).unwrap();
        }
        assert_eq!(builder.frame_count(), 32);
        // 33rd frame must be rejected cleanly by max_datagrams = 32 cap!
        let extra = make_eth_frame(64, 0xEE);
        assert_eq!(builder.push_frame(&mut buf, &extra), Err(NtbError::Full));

        let total = builder.finish(&mut buf, 42, 512).unwrap();
        // 12 (NTH) + 32*64 (2048) = 2060, NDP len = 8 + 4*(32+1) = 140 -> 2200 B
        assert_eq!(total, 2200);
        assert_ne!(total % 512, 0);

        let parsed = ParsedNtb16::parse(&buf[..total]).unwrap();
        assert_eq!(parsed.sequence, 42);
        assert_eq!(parsed.len(), 32);
        for (i, expected) in frames.iter().enumerate() {
            assert_eq!(parsed.frame(&buf[..total], i).unwrap(), expected.as_slice());
        }
    }

    #[test]
    fn ntb16_zlp_elimination_and_chained_ndp() {
        // Construct a single frame whose raw NTB length hits an exact 512 B multiple:
        // NTH(12) + frame(484) + NDP(16) = 512 B!
        let f = make_eth_frame(484, 7);
        let mut buf = [0xFFu8; NTB16_MAX_SIZE];
        let total = pack_ntb16(&[f.as_slice()], 9, NTB16_MAX_SIZE, 512, &mut buf).unwrap();
        // ZLP elimination must pad +4 B -> 516 B (NOT 512 B!)
        assert_eq!(total, 516);
        assert_eq!(total % 512, 4);
        assert_eq!(&buf[512..516], &[0, 0, 0, 0]);
        let parsed = ParsedNtb16::parse(&buf[..total]).unwrap();
        assert_eq!(parsed.len(), 1);
        assert_eq!(parsed.frame(&buf[..total], 0).unwrap(), f.as_slice());

        // Also test valid chained multi-NDP16 (2 NDPs in one NTB16)
        let f1 = make_eth_frame(60, 1);
        let f2 = make_eth_frame(64, 2);
        let mut chained = [0u8; 256];
        // NTH16 at 0..12, NDP1 at 12..28, Frame1 at 32..92, NDP2 at 96..112, Frame2 at 112..176
        chained[0..4].copy_from_slice(&NTH16_SIGNATURE.to_le_bytes());
        chained[4..6].copy_from_slice(&12u16.to_le_bytes());
        chained[6..8].copy_from_slice(&5u16.to_le_bytes());
        chained[8..10].copy_from_slice(&176u16.to_le_bytes());
        chained[10..12].copy_from_slice(&12u16.to_le_bytes());
        // NDP1 at 12..28 -> points to Frame1 (32, 60), next = 96
        chained[12..16].copy_from_slice(&NDP16_SIGNATURE_NO_CRC.to_le_bytes());
        chained[16..18].copy_from_slice(&16u16.to_le_bytes());
        chained[18..20].copy_from_slice(&96u16.to_le_bytes());
        chained[20..22].copy_from_slice(&32u16.to_le_bytes());
        chained[22..24].copy_from_slice(&60u16.to_le_bytes());
        // Frame1 at 32..92
        chained[32..92].copy_from_slice(&f1);
        // NDP2 at 96..112 -> points to Frame2 (112, 64), next = 0
        chained[96..100].copy_from_slice(&NDP16_SIGNATURE_NO_CRC.to_le_bytes());
        chained[100..102].copy_from_slice(&16u16.to_le_bytes());
        chained[102..104].copy_from_slice(&0u16.to_le_bytes());
        chained[104..106].copy_from_slice(&112u16.to_le_bytes());
        chained[106..108].copy_from_slice(&64u16.to_le_bytes());
        // Frame2 at 112..176
        chained[112..176].copy_from_slice(&f2);

        let p = ParsedNtb16::parse(&chained[..176]).unwrap();
        assert_eq!(p.len(), 2);
        assert_eq!(p.frame(&chained[..176], 0).unwrap(), f1.as_slice());
        assert_eq!(p.frame(&chained[..176], 1).unwrap(), f2.as_slice());
    }

    // -----------------------------------------------------------------------
    // 5. Adversarial Malformed NTB16 Rejection + 15,000-Iteration Fuzzing (0 Panics!)
    // -----------------------------------------------------------------------

    #[test]
    fn ntb16_rejects_all_crafted_malformed_and_overlapping_attacks() {
        // 1. Truncated buffers 0..12
        for len in 0..12 {
            assert_eq!(
                ParsedNtb16::parse(&vec![0u8; len]),
                Err(NtbError::BufferTooSmall)
            );
        }

        // Helper: build a clean 2-frame NTB16 to mutate
        let f1 = make_eth_frame(64, 1);
        let f2 = make_eth_frame(64, 2);
        let mut base = [0u8; 512];
        let base_len = pack_ntb16(&[&f1, &f2], 1, NTB16_MAX_SIZE, 512, &mut base).unwrap();
        let ndp_off = u16::from_le_bytes([base[10], base[11]]) as usize;
        assert!(ParsedNtb16::parse(&base[..base_len]).is_ok());

        // 2. Bad NTH signature
        let mut bad = base[..base_len].to_vec();
        bad[0] ^= 0x01;
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidNthHeader));

        // 3. Bad wHeaderLength != 12
        let mut bad = base[..base_len].to_vec();
        bad[4..6].copy_from_slice(&14u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidNthHeader));

        // 4. wBlockLength exceeds actual buffer or < 12 (while wBlockLength == 0 means buf.len() per NCM 1.0 Table 3-1!)
        for &bl in &[1u16, 11u16, (base_len as u16) + 1, 9000u16] {
            let mut bad = base[..base_len].to_vec();
            bad[8..10].copy_from_slice(&bl.to_le_bytes());
            assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidBlockLength));
        }
        // wBlockLength == 0 is valid when buf.len() <= 8192!
        let mut zero_bl = base[..base_len].to_vec();
        zero_bl[8..10].copy_from_slice(&0u16.to_le_bytes());
        let parsed_zero = ParsedNtb16::parse(&zero_bl).unwrap();
        assert_eq!(parsed_zero.len(), 2);
        assert_eq!(parsed_zero.block_len as usize, base_len);

        // 5. wNdpIndex invalid (0, < 12, unaligned, OOB)
        for &ni in &[0u16, 8u16, (ndp_off as u16) + 2, (base_len as u16) - 4] {
            let mut bad = base[..base_len].to_vec();
            bad[10..12].copy_from_slice(&ni.to_le_bytes());
            assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidNdpOffset));
        }

        // 6. Bad NDP16 signature ("NCM1" CRC mode rejected!)
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off..ndp_off + 4].copy_from_slice(&NDP16_SIGNATURE_CRC.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidNdpHeader));

        // 7. Bad NDP16 wLength (< 16, unaligned, OOB)
        for &nl in &[12u16, 18u16, 400u16] {
            let mut bad = base[..base_len].to_vec();
            bad[ndp_off + 4..ndp_off + 6].copy_from_slice(&nl.to_le_bytes());
            assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidNdpHeader));
        }

        // 8. Missing (0, 0) terminator inside NDP16
        let mut bad = base[..base_len].to_vec();
        let term_off = ndp_off + 8 + 2 * 4;
        bad[term_off..term_off + 2].copy_from_slice(&12u16.to_le_bytes());
        bad[term_off + 2..term_off + 4].copy_from_slice(&14u16.to_le_bytes());
        assert!(ParsedNtb16::parse(&bad).is_err());

        // 9. Half-zero entry (0, 64) and (12, 0)
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 8..ndp_off + 10].copy_from_slice(&0u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::MalformedNdpEntry));
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 10..ndp_off + 12].copy_from_slice(&0u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::MalformedNdpEntry));

        // 10. Self-looping NDP16 cycle (wNextNdpIndex == ndp_off)
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 6..ndp_off + 8].copy_from_slice(&(ndp_off as u16).to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::NdpCycleOrOverlap));

        // 11. Overlapping datagrams (entry 1 starts inside entry 0!)
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 12..ndp_off + 14].copy_from_slice(&40u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::DatagramOverlap));

        // 12. Datagram overlapping NTH16 (offset 8 < 12)
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 8..ndp_off + 10].copy_from_slice(&8u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::DatagramOverlap));

        // 13. Datagram overlapping NDP16!
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 12..ndp_off + 14].copy_from_slice(&((ndp_off - 10) as u16).to_le_bytes());
        bad[ndp_off + 14..ndp_off + 16].copy_from_slice(&20u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::DatagramOverlap));

        // 14. Reverse-order attack: NDP #2 placed INSIDE a datagram already referenced by NDP #1!
        let mut rev = [0u8; 256];
        rev[0..4].copy_from_slice(&NTH16_SIGNATURE.to_le_bytes());
        rev[4..6].copy_from_slice(&12u16.to_le_bytes());
        rev[8..10].copy_from_slice(&200u16.to_le_bytes());
        rev[10..12].copy_from_slice(&12u16.to_le_bytes());
        // NDP #1 at 12..28 -> references datagram [40..140), chains to NDP #2 at 80!
        rev[12..16].copy_from_slice(&NDP16_SIGNATURE_NO_CRC.to_le_bytes());
        rev[16..18].copy_from_slice(&16u16.to_le_bytes());
        rev[18..20].copy_from_slice(&80u16.to_le_bytes());
        rev[20..22].copy_from_slice(&40u16.to_le_bytes());
        rev[22..24].copy_from_slice(&100u16.to_le_bytes());
        // NDP #2 at 80..96 (INSIDE [40..140)!) -> references datagram [140..180)
        rev[80..84].copy_from_slice(&NDP16_SIGNATURE_NO_CRC.to_le_bytes());
        rev[84..86].copy_from_slice(&16u16.to_le_bytes());
        rev[86..88].copy_from_slice(&0u16.to_le_bytes());
        rev[88..90].copy_from_slice(&140u16.to_le_bytes());
        rev[90..92].copy_from_slice(&40u16.to_le_bytes());
        assert_eq!(
            ParsedNtb16::parse(&rev[..200]),
            Err(NtbError::DatagramOverlap)
        );

        // 15. Datagram OOB & u16 overflow (idx = 0xFFF0, len = 64)
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 8..ndp_off + 10].copy_from_slice(&0xFFF0u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::DatagramOutOfBounds));

        // 16. Runt (< 14 B) and oversize (> 1514 B) datagrams
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 10..ndp_off + 12].copy_from_slice(&13u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidFrameLen));
        let mut bad = base[..base_len].to_vec();
        bad[ndp_off + 10..ndp_off + 12].copy_from_slice(&1515u16.to_le_bytes());
        assert_eq!(ParsedNtb16::parse(&bad), Err(NtbError::InvalidFrameLen));

        // 17. > 32 datagrams (33 non-overlapping 16 B datagrams) -> TooManyDatagrams
        let mut big = [0u8; 2048];
        let ndp_at = 12 + 33 * 16; // 540 (multiple of 4)
        let ndp_sz = 8 + 4 * 34; // 144
        let tot = ndp_at + ndp_sz; // 684
        big[0..4].copy_from_slice(&NTH16_SIGNATURE.to_le_bytes());
        big[4..6].copy_from_slice(&12u16.to_le_bytes());
        big[8..10].copy_from_slice(&(tot as u16).to_le_bytes());
        big[10..12].copy_from_slice(&(ndp_at as u16).to_le_bytes());
        big[ndp_at..ndp_at + 4].copy_from_slice(&NDP16_SIGNATURE_NO_CRC.to_le_bytes());
        big[ndp_at + 4..ndp_at + 6].copy_from_slice(&(ndp_sz as u16).to_le_bytes());
        for i in 0..33 {
            let e = ndp_at + 8 + i * 4;
            big[e..e + 2].copy_from_slice(&((12 + i * 16) as u16).to_le_bytes());
            big[e + 2..e + 4].copy_from_slice(&16u16.to_le_bytes());
        }
        assert_eq!(
            ParsedNtb16::parse(&big[..tot]),
            Err(NtbError::TooManyDatagrams)
        );
    }

    #[test]
    fn ntb16_adversarial_fuzz_15000_cases_zero_panics() {
        // Deterministic xorshift64* PRNG
        let mut rng: u64 = 0xBA01_C0DE_DEAD_BEEF;
        let mut next_u64 = || -> u64 {
            rng ^= rng >> 12;
            rng ^= rng << 25;
            rng ^= rng >> 27;
            rng.wrapping_mul(0x2545_F491_4F6C_DD1D)
        };

        // Seed with a valid 3-frame NTB16 for structure-aware mutation
        let f1 = make_eth_frame(64, 1);
        let f2 = make_eth_frame(200, 2);
        let f3 = make_eth_frame(1514, 3);
        let mut seed_ntb = [0u8; NTB16_MAX_SIZE];
        let seed_len =
            pack_ntb16(&[&f1, &f2, &f3], 7, NTB16_MAX_SIZE, 512, &mut seed_ntb).unwrap();

        let mut accepted = 0usize;
        let mut rejected = 0usize;
        let mut work = vec![0u8; 8256];

        for iter in 0..15_000usize {
            let mode = iter % 3;
            let slice = match mode {
                0 => {
                    // Pure random garbage of varying lengths (0..=8256)
                    let len = (next_u64() as usize) % (work.len() + 1);
                    for b in &mut work[..len] {
                        *b = (next_u64() & 0xFF) as u8;
                    }
                    &work[..len]
                }
                1 => {
                    // Structure-aware mutation of valid NTB16 (flip 1..8 random bytes / truncate)
                    work[..seed_len].copy_from_slice(&seed_ntb[..seed_len]);
                    let flips = 1 + ((next_u64() as usize) % 8);
                    for _ in 0..flips {
                        let pos = (next_u64() as usize) % seed_len;
                        work[pos] ^= 1u8.wrapping_shl((next_u64() & 7) as u32)
                            .wrapping_add((next_u64() & 0xFF) as u8);
                    }
                    let len = if (next_u64() & 3) == 0 {
                        (next_u64() as usize) % (seed_len + 1)
                    } else {
                        seed_len
                    };
                    &work[..len]
                }
                _ => {
                    // Valid NTH16 + NDP16 signatures with adversarial random header fields!
                    let len = 12 + ((next_u64() as usize) % 2048);
                    for b in &mut work[..len] {
                        *b = (next_u64() & 0xFF) as u8;
                    }
                    work[0..4].copy_from_slice(&NTH16_SIGNATURE.to_le_bytes());
                    work[4..6].copy_from_slice(&12u16.to_le_bytes());
                    let blk = (len as u16).min(NTB16_MAX_SIZE as u16);
                    work[8..10].copy_from_slice(&blk.to_le_bytes());
                    let ndp = (12 + ((next_u64() as usize) % len.saturating_sub(12).max(1))) & !3;
                    work[10..12].copy_from_slice(&(ndp as u16).to_le_bytes());
                    if ndp + 16 <= len {
                        work[ndp..ndp + 4].copy_from_slice(&NDP16_SIGNATURE_NO_CRC.to_le_bytes());
                    }
                    &work[..len]
                }
            };

            match ParsedNtb16::parse(slice) {
                Ok(parsed) => {
                    accepted += 1;
                    // Verify invariants on EVERY accepted packet: bounds + pairwise non-overlap!
                    assert!(parsed.len() <= NTB16_MAX_DATAGRAMS);
                    assert!((parsed.block_len as usize) <= slice.len());
                    for i in 0..parsed.len() {
                        let (s1, l1) = parsed.entry(i).unwrap();
                        assert!(s1 >= NTH16_LEN);
                        assert!((ETH_MIN_FRAME_LEN..=ETH_MAX_FRAME_LEN).contains(&l1));
                        assert!(s1 + l1 <= parsed.block_len as usize);
                        assert_eq!(parsed.frame(slice, i).unwrap().len(), l1);
                        for j in (i + 1)..parsed.len() {
                            let (s2, l2) = parsed.entry(j).unwrap();
                            assert!(
                                !(s1 < s2 + l2 && s2 < s1 + l1),
                                "accepted overlapping datagrams!"
                            );
                        }
                    }
                }
                Err(_) => {
                    rejected += 1;
                }
            }
        }
        assert!(rejected > 10_000);
        assert_eq!(accepted + rejected, 15_000);
    }

    // -----------------------------------------------------------------------
    // 6. Full Linux `cdc_ncm` EP0 Enumeration Sequence Test
    // -----------------------------------------------------------------------

    #[test]
    fn linux_cdc_ncm_full_ep0_enumeration_and_alt_interface_sequence() {
        let mut ncm = CorigineNcm::with_backend(MockUdcBackend::new());

        // Step 1: Bus Reset at High-Speed (480 Mbps)
        ncm.backend_mut().push_event(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.device_state(), UsbDeviceState::Default);
        assert_eq!(ncm.speed(), PortSpeed::HighSpeed);

        // Step 2: GET_DESCRIPTOR(Device, 18)
        let act = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_DESCRIPTOR,
                w_value: (USB_DT_DEVICE as u16) << 8,
                w_index: 0,
                w_length: 18,
            },
        );
        assert_eq!(
            act,
            Ep0Action::Send {
                data: DEVICE_DESCRIPTOR.to_vec(),
                req_len: 18
            }
        );

        // Step 3: SET_ADDRESS(7)
        let act = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 7,
                w_index: 0,
                w_length: 0,
            },
        );
        assert_eq!(act, Ep0Action::SetAddress(7));
        assert_eq!(ncm.device_state(), UsbDeviceState::Address);

        // Step 4: GET_DESCRIPTOR(Config, 9) then GET_DESCRIPTOR(Config, 160)
        let act9 = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_DESCRIPTOR,
                w_value: (USB_DT_CONFIG as u16) << 8,
                w_index: 0,
                w_length: 9,
            },
        );
        assert_eq!(
            act9,
            Ep0Action::Send {
                data: CONFIG_DESC_HS[..9].to_vec(),
                req_len: 9
            }
        );
        let act_cfg = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_DESCRIPTOR,
                w_value: (USB_DT_CONFIG as u16) << 8,
                w_index: 0,
                w_length: NCM_CONFIG_DESC_LEN as u16,
            },
        );
        assert_eq!(
            act_cfg,
            Ep0Action::Send {
                data: CONFIG_DESC_HS.to_vec(),
                req_len: NCM_CONFIG_DESC_LEN
            }
        );

        // Step 5: GET_DESCRIPTOR(Strings 0..4 including iMACAddress!)
        let act_lang = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_DESCRIPTOR,
                w_value: ((USB_DT_STRING as u16) << 8) | (STR_IDX_LANGID as u16),
                w_index: 0,
                w_length: 255,
            },
        );
        assert_eq!(
            act_lang,
            Ep0Action::Send {
                data: vec![4, USB_DT_STRING, 0x09, 0x04],
                req_len: 255
            }
        );
        let act_mac = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_DESCRIPTOR,
                w_value: ((USB_DT_STRING as u16) << 8) | (STR_IDX_MAC_ADDRESS as u16),
                w_index: 0x0409,
                w_length: 255,
            },
        );
        if let Ep0Action::Send { data, .. } = act_mac {
            assert_eq!(data.len(), 26);
            let ascii: Vec<u8> = (0..12).map(|i| data[2 + i * 2]).collect();
            assert_eq!(&ascii, b"02BA01000001");
        } else {
            panic!("expected Send for MAC string");
        }
        // Also verify strings 1, 2, 3 succeed and string 99 stalls
        for idx in [STR_IDX_MANUFACTURER, STR_IDX_PRODUCT, STR_IDX_SERIAL] {
            let a = send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x80,
                    b_request: USB_REQ_GET_DESCRIPTOR,
                    w_value: ((USB_DT_STRING as u16) << 8) | (idx as u16),
                    w_index: 0x0409,
                    w_length: 255,
                },
            );
            assert!(matches!(a, Ep0Action::Send { .. }));
        }
        assert!(matches!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x80,
                    b_request: USB_REQ_GET_DESCRIPTOR,
                    w_value: ((USB_DT_STRING as u16) << 8) | 99,
                    w_index: 0x0409,
                    w_length: 255,
                },
            ),
            Ep0Action::Stall(true)
        ));

        // Step 6: SET_CONFIGURATION(1) -> enables ONLY EP1 IN (NOT Bulk EP2 yet!)
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x00,
                    b_request: USB_REQ_SET_CONFIGURATION,
                    w_value: 1,
                    w_index: 0,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert!(ncm.is_configured());
        assert!(!ncm.is_link_up());
        assert!(ncm.backend().ep_is_enabled(NCM_NOTIF_EP_NUM, DIR_IN));
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN));
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT));

        // Verify GET_CONFIGURATION returns 1
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x80,
                    b_request: USB_REQ_GET_CONFIGURATION,
                    w_value: 0,
                    w_index: 0,
                    w_length: 1,
                },
            ),
            Ep0Action::Send {
                data: vec![1],
                req_len: 1
            }
        );

        // Step 7: Linux `cdc_ncm_bind_common()` -> SET_INTERFACE(IF 1, Alt 0)
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x01,
                    b_request: USB_REQ_SET_INTERFACE,
                    w_value: 0,
                    w_index: 1,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert_eq!(ncm.data_if_alt(), 0);

        // Step 8: GET_NTB_PARAMETERS (28 bytes)
        let act_params = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0xA1,
                b_request: CDC_REQ_GET_NTB_PARAMETERS,
                w_value: 0,
                w_index: 0,
                w_length: 28,
            },
        );
        assert_eq!(
            act_params,
            Ep0Action::Send {
                data: NtbParameters::BAO1X_DEFAULT.to_le_bytes().to_vec(),
                req_len: 28,
            }
        );

        // Step 9: GET_NTB_FORMAT -> 0x0000; SET_NTB_FORMAT(0) -> ACK; SET_NTB_FORMAT(1) -> STALL
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0xA1,
                    b_request: CDC_REQ_GET_NTB_FORMAT,
                    w_value: 0,
                    w_index: 0,
                    w_length: 2,
                },
            ),
            Ep0Action::Send {
                data: vec![0x00, 0x00],
                req_len: 2
            }
        );
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_NTB_FORMAT,
                    w_value: 0,
                    w_index: 0,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_NTB_FORMAT,
                    w_value: 1, // NTB-32 unsupported!
                    w_index: 0,
                    w_length: 0,
                },
            ),
            Ep0Action::Stall(false)
        );

        // Step 10: GET_NTB_INPUT_SIZE -> 16384; SET_NTB_INPUT_SIZE(8192), clamping, & 8-byte form (16384)
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0xA1,
                    b_request: CDC_REQ_GET_NTB_INPUT_SIZE,
                    w_value: 0,
                    w_index: 0,
                    w_length: 4,
                },
            ),
            Ep0Action::Send {
                data: 16384u32.to_le_bytes().to_vec(),
                req_len: 4
            }
        );
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_NTB_INPUT_SIZE,
                    w_value: 0,
                    w_index: 0,
                    w_length: 4,
                },
            ),
            Ep0Action::Receive(4)
        );
        let mut d4 = [0u8; 8];
        d4[0..4].copy_from_slice(&8192u32.to_le_bytes());
        ncm.backend_mut()
            .push_event(BackendEvent::Ep0OutDataComplete {
                data: d4,
                len: 4,
                setup_tag: 1,
            });
        ncm.poll_pending_events();
        assert_eq!(ncm.ntb_in_max_size(), 8192);

        // Clamp < 2048 -> 2048, and 8-byte form clamping 32768 -> 16384 + max_datagrams = 24
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_NTB_INPUT_SIZE,
                    w_value: 0,
                    w_index: 0,
                    w_length: 4,
                },
            ),
            Ep0Action::Receive(4)
        );
        d4[0..4].copy_from_slice(&512u32.to_le_bytes());
        ncm.backend_mut()
            .push_event(BackendEvent::Ep0OutDataComplete {
                data: d4,
                len: 4,
                setup_tag: 1,
            });
        ncm.poll_pending_events();
        assert_eq!(ncm.ntb_in_max_size(), 2048);

        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_NTB_INPUT_SIZE,
                    w_value: 0,
                    w_index: 0,
                    w_length: 8,
                },
            ),
            Ep0Action::Receive(8)
        );
        let mut d8 = [0u8; 8];
        d8[0..4].copy_from_slice(&32768u32.to_le_bytes()); // clamped -> 16384
        d8[4..6].copy_from_slice(&24u16.to_le_bytes());
        ncm.backend_mut()
            .push_event(BackendEvent::Ep0OutDataComplete {
                data: d8,
                len: 8,
                setup_tag: 1,
            });
        ncm.poll_pending_events();
        assert_eq!(ncm.ntb_in_max_size(), 16384);
        assert_eq!(ncm.ntb_in_max_datagrams(), 24);

        // Step 11: SET_ETHERNET_PACKET_FILTER
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_ETHERNET_PACKET_FILTER,
                    w_value: 0x000F,
                    w_index: 0,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert_eq!(ncm.eth_packet_filter(), 0x000F);

        // Step 12: SET_INTERFACE(IF 1, Alt 1) -> enables EP2 OUT/IN, arms 4 RX TRBs,
        //          and queues NETWORK_CONNECTION(1) + CONNECTION_SPEED_CHANGE(480 Mbps) on EP1 IN!
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x01,
                    b_request: USB_REQ_SET_INTERFACE,
                    w_value: 1,
                    w_index: 1,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert_eq!(ncm.data_if_alt(), 1);
        assert!(ncm.is_link_up());
        assert!(ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT));
        assert!(ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN));
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);

        // Verify GET_INTERFACE(1) returns 1
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x81,
                    b_request: USB_REQ_GET_INTERFACE,
                    w_value: 0,
                    w_index: 1,
                    w_length: 1,
                },
            ),
            Ep0Action::Send {
                data: vec![1],
                req_len: 1
            }
        );

        // Verify exact EP1 IN notifications!
        let n1 = ncm.backend_mut().host_recv_intr().unwrap();
        assert_eq!(n1, build_network_connection_notif(true));
        assert_eq!(n1, [0xA1, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]);
        let n2 = ncm.backend_mut().host_recv_intr().unwrap();
        assert_eq!(n2, build_speed_change_notif(480_000_000, 480_000_000));
        assert_eq!(n2.len(), 16);
        assert_eq!(u32::from_le_bytes(n2[8..12].try_into().unwrap()), 480_000_000);
        assert_eq!(
            u32::from_le_bytes(n2[12..16].try_into().unwrap()),
            480_000_000
        );
        ncm.poll_pending_events();

        // Step 13: SET_INTERFACE(IF 1, Alt 0) disables bulk EPs cleanly WITHOUT RESET_EP!
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x01,
                    b_request: USB_REQ_SET_INTERFACE,
                    w_value: 0,
                    w_index: 1,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert!(!ncm.is_link_up());
        assert_eq!(ncm.data_if_alt(), 0);
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN));
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT));
        assert!(ncm.backend().ep_is_enabled(NCM_NOTIF_EP_NUM, DIR_IN)); // EP1 IN stays up!
        assert_eq!(ncm.backend().reset_ep_count, 0); // NEVER RESET_EP!
        assert_eq!(
            ncm.backend().ep_disable_log,
            vec![(NCM_DATA_EP_NUM, DIR_IN), (NCM_DATA_EP_NUM, DIR_OUT)]
        );

        // Step 14: Re-activate SET_INTERFACE(IF 1, Alt 1) cleanly after Alt 0 teardown!
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x01,
                    b_request: USB_REQ_SET_INTERFACE,
                    w_value: 1,
                    w_index: 1,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert!(ncm.is_link_up());
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
        assert!(ncm.backend_mut().host_recv_intr().is_some()); // NETWORK_CONNECTION=1
        assert!(ncm.backend_mut().host_recv_intr().is_some()); // CONNECTION_SPEED_CHANGE

        // Step 15: Verify DEVICE_QUALIFIER & OTHER_SPEED_CONFIG responses
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x80,
                    b_request: USB_REQ_GET_DESCRIPTOR,
                    w_value: (USB_DT_DEVICE_QUALIFIER as u16) << 8,
                    w_index: 0,
                    w_length: 10,
                },
            ),
            Ep0Action::Send {
                data: DEVICE_QUALIFIER_DESCRIPTOR.to_vec(),
                req_len: 10,
            }
        );
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x80,
                    b_request: USB_REQ_GET_DESCRIPTOR,
                    w_value: (USB_DT_OTHER_SPEED_CONFIG as u16) << 8,
                    w_index: 0,
                    w_length: NCM_CONFIG_DESC_LEN as u16,
                },
            ),
            Ep0Action::Send {
                data: OTHER_SPEED_DESC_FS.to_vec(),
                req_len: NCM_CONFIG_DESC_LEN,
            }
        );

        // Verify hardware CorigineNcm<CorigineHwBackend> implements NetDevice and stays compact!
        fn assert_net_device<T: NetDevice>() {}
        assert_net_device::<CorigineNcm>();
        let hw_struct_bytes = core::mem::size_of::<CorigineNcm>();
        assert!(
            hw_struct_bytes <= 2560,
            "CorigineNcm SRAM footprint unexpectedly large: {} B",
            hw_struct_bytes
        );
    }

    #[test]
    fn linux_cdc_ncm_ndp_to_end_false_and_vendor_ep0_diag() {
        let mut ncm = CorigineNcm::with_backend(MockUdcBackend::new());
        bringup_mock_link_up(&mut ncm);

        // Simulate EXACT Linux 7.3.10 `cdc_ncm` TX layout when `ndp_to_end=N`:
        // - NTH16 @ 0..12
        // - NDP16 @ 12..152 (reserved max_ndp_size=140, wLength=16 or 140, zero-padded unused DPEs)
        // - 42-byte ARP request @ 152..194
        let arp_req = make_eth_frame(42, 0x55);
        for &ndp_wlen in &[16u16, 140u16] {
            let mut linux_ntb = [0u8; 196];
            linux_ntb[0..4].copy_from_slice(&NTH16_SIGNATURE.to_le_bytes());
            linux_ntb[4..6].copy_from_slice(&12u16.to_le_bytes());
            linux_ntb[6..8].copy_from_slice(&1u16.to_le_bytes());
            linux_ntb[8..10].copy_from_slice(&194u16.to_le_bytes());
            linux_ntb[10..12].copy_from_slice(&12u16.to_le_bytes());
            linux_ntb[12..16].copy_from_slice(&NDP16_SIGNATURE_NO_CRC.to_le_bytes());
            linux_ntb[16..18].copy_from_slice(&ndp_wlen.to_le_bytes());
            linux_ntb[18..20].copy_from_slice(&0u16.to_le_bytes());
            linux_ntb[20..22].copy_from_slice(&152u16.to_le_bytes());
            linux_ntb[22..24].copy_from_slice(&42u16.to_le_bytes());
            linux_ntb[152..194].copy_from_slice(&arp_req);

            // Include +1 trailing zero byte (Linux ZLP avoidance) -> total 195 B
            assert!(ncm.backend_mut().host_send_ntb(&linux_ntb[..195]).is_some());
            let mut out = [0u8; 256];
            let got = ncm.recv_frame(&mut out).expect("must accept Linux ndp_to_end=N NTB16");
            assert_eq!(&out[..got], arp_req.as_slice());
        }

        // Send one 42 B reply so TX head snapshot & tx_completes are populated too
        ncm.send_frame(&arp_req).unwrap();
        let tx_wire = ncm.backend_mut().host_recv_ntb().unwrap();
        ncm.poll_pending_events();
        assert_eq!(ncm.diag.tx_completes, 1);

        // Query Vendor EP0 Diag wValue=0 (64 B live telemetry)
        let act0 = send_setup(
            &mut ncm,
            SetupPacket {
                bm_request_type: 0xC0,
                b_request: VENDOR_REQ_BAO_DIAG,
                w_value: 0,
                w_index: 0,
                w_length: 64,
            },
        );
        if let Ep0Action::Send { data, .. } = act0 {
            assert_eq!(data.len(), 64);
            assert_eq!(&data[0..4], &VENDOR_DIAG_MAGIC);
            assert_eq!(u32::from_le_bytes(data[4..8].try_into().unwrap()), 2); // rx_ntbs_ok
            assert_eq!(u32::from_le_bytes(data[8..12].try_into().unwrap()), 0); // rx_ntbs_malformed
            assert_eq!(u32::from_le_bytes(data[12..16].try_into().unwrap()), 2); // rx_frames
            assert_eq!(u32::from_le_bytes(data[16..20].try_into().unwrap()), 1); // tx_ntbs
            assert_eq!(u32::from_le_bytes(data[20..24].try_into().unwrap()), 1); // tx_completes
            assert_eq!(u32::from_le_bytes(data[28..32].try_into().unwrap()), 195); // last_rx_actual_len
            assert_eq!(data[0x24], 0); // last_parse_err == Ok
            assert_eq!(data[0x25], CompletionCode::ShortPacket as u8);
            assert_eq!(u16::from_le_bytes(data[0x36..0x38].try_into().unwrap()), tx_wire.len() as u16);
        } else {
            panic!("expected 64 B vendor diag page 0");
        }

        // Non-zero wValue pages stall cleanly (only diag page 0 is supported)
        for bad_wval in [1u16, 2, 3, 9] {
            assert_eq!(
                send_setup(
                    &mut ncm,
                    SetupPacket {
                        bm_request_type: 0xC0,
                        b_request: VENDOR_REQ_BAO_DIAG,
                        w_value: bad_wval,
                        w_index: 0,
                        w_length: 64,
                    },
                ),
                Ep0Action::Stall(true)
            );
        }
    }

    // -----------------------------------------------------------------------
    // 8. REV-1 USB-02 (`XferError` Slot Recovery & `ready_rx_fifo` Overflow)
    //    & USB-03 (Strict Per-EP TRB Alignment/Bounds + Release Slot Bounds)
    // -----------------------------------------------------------------------

    #[test]
    fn usb02_xfer_error_recovers_rx_tx_intr_slots_and_guards_rx_fifo_overflow() {
        let mut ncm = CorigineNcm::with_backend(MockUdcBackend::new());
        bringup_mock_link_up(&mut ncm);
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);

        // 1. Inject 8 consecutive transient RX XferErrors across all 4 RX slots twice!
        //    Without slot recovery, 4 errors would permanently wedge bao0 RX.
        let rx_pei = pei_of(NCM_DATA_EP_NUM, DIR_OUT) as u8;
        for i in 0..8usize {
            let slot = i % NCM_RX_SLOTS;
            ncm.backend_mut().rx_armed[slot] = false;
            ncm.backend_mut().push_event(BackendEvent::XferError {
                pei: rx_pei,
                comp_code: CompletionCode::UsbTransactionError as u8,
                slot: Some(slot as u8),
            });
            ncm.poll_pending_events();
            // Slot must immediately be freed and re-armed!
            assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
        }
        assert_eq!(ncm.diag.xfer_errors, 8);
        assert_eq!(ncm.diag.last_err_pei, rx_pei);
        assert_eq!(
            ncm.diag.last_err_comp,
            CompletionCode::UsbTransactionError as u8
        );

        // 2. Fill all 6 TX slots -> TxFull, then fail all 6 with transient TX XferErrors!
        //    All 6 must release cleanly (`tx_inflight_slots == 0`) so TX never wedges.
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let f = make_eth_frame(64, 0x33);
        for _ in 0..NCM_TX_SLOTS {
            ncm.send_frame(&f).unwrap();
            assert!(ncm.flush_tx());
        }
        assert_eq!(ncm.tx_inflight_slots() as usize, NCM_TX_SLOTS);
        assert_eq!(ncm.send_frame(&f), Err(NetError::TxFull));

        let tx_pei = pei_of(NCM_DATA_EP_NUM, DIR_IN) as u8;
        for slot in 0..NCM_TX_SLOTS {
            let _ = ncm.backend_mut().tx_submitted.pop_front();
            ncm.backend_mut().push_event(BackendEvent::XferError {
                pei: tx_pei,
                comp_code: CompletionCode::UsbTransactionError as u8,
                slot: Some(slot as u8),
            });
            ncm.poll_pending_events();
            assert_eq!(ncm.tx_inflight_slots() as usize, NCM_TX_SLOTS - 1 - slot);
        }
        assert_eq!(ncm.tx_inflight_slots(), 0);
        // Normal TX works immediately after 4 consecutive TX errors!
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ImmediateWhenIdle);
        ncm.send_frame(&f).unwrap();
        assert_eq!(ncm.tx_inflight_slots(), 1);
        let wire = ncm.backend_mut().host_recv_ntb().unwrap();
        assert_eq!(ParsedNtb16::parse(&wire).unwrap().len(), 1);
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots(), 0);

        // 3. `ready_rx_fifo` overflow guard: fill all 4 RX slots to Ready, then inject an
        //    unexpected extra BulkOutComplete on slot 0 -> must NOT leak slot 0; frees & re-arms!
        let mut ntb = [0u8; 256];
        let nlen = pack_ntb16(&[f.as_slice()], 1, NTB16_MAX_SIZE, 512, &mut ntb).unwrap();
        for _ in 0..NCM_RX_SLOTS {
            assert!(ncm.backend_mut().host_send_ntb(&ntb[..nlen]).is_some());
            ncm.poll_pending_events();
        }
        assert_eq!(ncm.rx_ready_slots(), NCM_RX_SLOTS);
        assert_eq!(ncm.backend().rx_armed, [false; NCM_RX_SLOTS]);

        // Inject anomalous duplicate completion when slot 0 is Ready (not Armed):
        // F-06 guard must ignore it so the unread Ready slot is NEVER overwritten or re-armed early!
        ncm.backend_mut().push_event(BackendEvent::BulkOutComplete {
            slot: 0,
            actual_len: nlen,
            residual: (NCM_NTB_SLOT_BYTES - nlen) as u32,
            comp_code: CompletionCode::ShortPacket as u8,
        });
        ncm.poll_pending_events();
        assert!(!ncm.backend().rx_armed[0]);
        assert_eq!(ncm.rx_ready_slots(), NCM_RX_SLOTS);

        // Drain all 4 queued frames cleanly without panic and verify all 4 slots re-arm
        let mut out = [0u8; 256];
        for _ in 0..NCM_RX_SLOTS {
            let got = ncm.recv_frame(&mut out);
            assert!(got.is_some());
        }
        assert!(ncm.recv_frame(&mut out).is_none());
        assert_eq!(ncm.rx_ready_slots(), 0);
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
    }

    #[test]
    fn usb03_trb_pointer_strict_ep_ring_and_alignment_validation() {
        let base = DEFAULT_UDC_IFRAM_BASE;

        // Valid EP0 Transfer Ring TRBs (PEI 0 & 1 -> OFF_EP0_TR, 16 TRBs = 256 B)
        assert!(trb_pointer_in_ep_ring(base + OFF_EP0_TR, base, 0));
        assert!(trb_pointer_in_ep_ring(base + OFF_EP0_TR + 15 * 16, base, 1));
        // Past end of EP0 ring (lands in PEI 2 ring) must be REJECTED for PEI 0!
        assert!(!trb_pointer_in_ep_ring(base + OFF_EP0_TR + 16 * 16, base, 0));

        // Valid non-EP0 TRBs strictly inside their OWN ring (PEI 2..9)
        for pei in 2..PEI_COUNT {
            let ring_start = base + OFF_EP_TR + (pei - 2) * crate::layout::UDC_EP_TR_RING_BYTES;
            let ring_last = ring_start + (crate::layout::UDC_EP_TR_TRBS - 1) * 16;
            assert!(trb_pointer_in_ep_ring(ring_start, base, pei));
            assert!(trb_pointer_in_ep_ring(ring_last, base, pei));
            // Misaligned (+1, +4, +8, +12) -> REJECTED!
            for mis in [1usize, 4, 8, 12] {
                assert!(!trb_pointer_in_ep_ring(ring_start + mis, base, pei));
            }
            // Cross-endpoint TRB pointer (adjacent PEI's ring) -> REJECTED!
            let other_pei = if pei + 1 < PEI_COUNT { pei + 1 } else { 2 };
            assert!(!trb_pointer_in_ep_ring(ring_start, base, other_pei));
        }

        // Untrusted RX/TX NTB payload buffers MUST be REJECTED for ALL PEIs!
        for pei in 0..PEI_COUNT {
            assert!(!trb_pointer_in_ep_ring(base + OFF_RX_NTB_RING, base, pei));
            assert!(!trb_pointer_in_ep_ring(base + OFF_TX_NTB_RING, base, pei));
            assert!(!trb_pointer_in_ep_ring(base + OFF_ERST, base, pei));
            assert!(!trb_pointer_in_ep_ring(base + OFF_EVENT_RING, base, pei));
            assert!(!trb_pointer_in_ep_ring(base + OFF_EPCX, base, pei));
            assert!(!trb_pointer_in_ep_ring(base + OFF_EP0_BUF, base, pei));
            assert!(!trb_pointer_in_ep_ring(base + OFF_EP1_INTR_BUF, base, pei));
        }

        // Invalid PEI / invalid IFRAM1 base -> REJECTED!
        assert!(!trb_pointer_in_ep_ring(base + OFF_EP_TR, base, PEI_COUNT));
        assert!(!trb_pointer_in_ep_ring(0x6100_0000 + OFF_EP0_TR, 0x6100_0000, 0));
        assert!(!trb_pointer_in_ep_ring(HW_IFRAM0_MEM + OFF_EP0_TR, HW_IFRAM0_MEM, 0));
    }

    #[test]
    fn high05_hw_slot_accessors_guard_pre_bringup_and_oob_without_panic() {
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        let mut buf = [0u8; 64];
        let mut builder = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);

        // Pre-bringup (slot 0) and OOB (slot == NCM_RX_SLOTS / NCM_TX_SLOTS) must return false / Err cleanly!
        assert!(!hw.rx_slot_read(0, 0, &mut buf));
        assert!(!hw.rx_slot_read(NCM_RX_SLOTS, 0, &mut buf));
        assert_eq!(hw.rx_slot_parse(0, 64), Err(NtbError::BufferTooSmall));
        assert_eq!(
            hw.rx_slot_parse(NCM_RX_SLOTS, 64),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_push_frame(0, &mut builder, &[0u8; 64]),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_push_frame(NCM_TX_SLOTS, &mut builder, &[0u8; 64]),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_finish(0, &mut builder, 0, 512),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_finish(NCM_TX_SLOTS, &mut builder, 0, 512),
            Err(NtbError::BufferTooSmall)
        );
    }

    #[test]
    fn xaud05_dma_volatile_copy_roundtrip() {
        let mut dma_buf = [0u8; 71];
        let src: Vec<u8> = (0..71u8).map(|i| i.wrapping_mul(37).wrapping_add(5)).collect();
        unsafe {
            crate::regs::dma_write_bytes(dma_buf.as_mut_ptr(), &src);
        }
        crate::regs::dma_fence();
        let mut dst = [0u8; 71];
        unsafe {
            crate::regs::dma_read_bytes(dma_buf.as_ptr(), &mut dst);
        }
        assert_eq!(&dst[..], &src[..]);

        // Also test unaligned offset (+1)
        let mut dst_unaligned = [0u8; 63];
        unsafe {
            crate::regs::dma_write_bytes(dma_buf.as_mut_ptr().add(1), &src[..63]);
            crate::regs::dma_read_bytes(dma_buf.as_ptr().add(1), &mut dst_unaligned);
        }
        assert_eq!(&dst_unaligned[..], &src[..63]);
    }

    // -----------------------------------------------------------------------
    // 7. End-to-End `bao_traits::NetDevice` RX/TX Ring & Backpressure Test
    // -----------------------------------------------------------------------

    fn bringup_mock_link_up(ncm: &mut CorigineNcm<MockUdcBackend>) {
        ncm.backend_mut().push_event(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.poll_pending_events();
        send_setup(
            ncm,
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
        );
        send_setup(
            ncm,
            SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
        );
        // Drain notifications
        let _ = ncm.backend_mut().host_recv_intr();
        let _ = ncm.backend_mut().host_recv_intr();
        ncm.poll_pending_events();
        assert!(ncm.is_link_up());
    }

    #[test]
    fn netdevice_end_to_end_multi_frame_rx_tx_and_backpressure() {
        let mut ncm = CorigineNcm::with_backend(MockUdcBackend::new());
        assert_eq!(ncm.mtu(), 1500);
        assert_eq!(ncm.mac_addr(), DEFAULT_DEVICE_MAC);

        // Before link up -> LinkDown
        let f_test = make_eth_frame(64, 1);
        assert_eq!(ncm.send_frame(&f_test), Err(NetError::LinkDown));

        bringup_mock_link_up(&mut ncm);

        // Invalid frame sizes -> FrameTooLarge
        assert_eq!(ncm.send_frame(&[0u8; 13]), Err(NetError::FrameTooLarge));
        assert_eq!(ncm.send_frame(&[0u8; 1515]), Err(NetError::FrameTooLarge));

        // --- TX Test A: ExplicitFlush packs 10 × 1514 B MTU frames into ONE 16 KiB NTB16 ---
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let mtu_frames10: Vec<Vec<u8>> = (0..10).map(|i| make_eth_frame(1514, i as u8 + 10)).collect();
        for f in &mtu_frames10 {
            ncm.send_frame(f).unwrap();
        }
        assert!(ncm.flush_tx());
        let wire_ntb = ncm.backend_mut().host_recv_ntb().unwrap();
        assert_eq!(wire_ntb.len(), 15224);
        let parsed = ParsedNtb16::parse(&wire_ntb).unwrap();
        assert_eq!(parsed.len(), 10);
        for (i, f) in mtu_frames10.iter().enumerate() {
            assert_eq!(parsed.frame(&wire_ntb, i).unwrap(), f.as_slice());
        }
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots(), 0);
        let mtu_frames = &mtu_frames10[..5];

        // --- TX Test B: ImmediateWhenIdle sends frame 0 immediately & auto-coalesces 32 ACKs ---
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ImmediateWhenIdle);
        let ack0 = make_eth_frame(64, 0xA0);
        ncm.send_frame(&ack0).unwrap();
        assert_eq!(ncm.tx_inflight_slots(), 1); // Frame 0 fired immediately (0 latency)!

        // While TRB 0 is in flight, push 32 ACKs -> they auto-coalesce into ONE packed NTB16!
        let acks: Vec<Vec<u8>> = (0..32).map(|i| make_eth_frame(64, i as u8 + 1)).collect();
        for a in &acks {
            ncm.send_frame(a).unwrap();
        }
        // 32nd ACK hit max_datagrams=32 so slot 1 auto-flushed immediately!
        assert_eq!(ncm.tx_inflight_slots(), 2);

        let wire0 = ncm.backend_mut().host_recv_ntb().unwrap();
        let p0 = ParsedNtb16::parse(&wire0).unwrap();
        assert_eq!(p0.len(), 1);
        assert_eq!(p0.frame(&wire0, 0).unwrap(), ack0.as_slice());

        let wire1 = ncm.backend_mut().host_recv_ntb().unwrap();
        let p1 = ParsedNtb16::parse(&wire1).unwrap();
        assert_eq!(p1.len(), 32);
        for (i, a) in acks.iter().enumerate() {
            assert_eq!(p1.frame(&wire1, i).unwrap(), a.as_slice());
        }
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots(), 0);

        // --- TX Test C: TxFull backpressure when all 6 × 8 KiB TX slots are in flight ---
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        for slot in 0..NCM_TX_SLOTS {
            let f = make_eth_frame(1514, slot as u8);
            ncm.send_frame(&f).unwrap();
            assert!(ncm.flush_tx());
        }
        assert_eq!(ncm.tx_inflight_slots() as usize, NCM_TX_SLOTS);
        assert!(!ncm.tx_ready());
        assert_eq!(ncm.send_frame(&f_test), Err(NetError::TxFull));
        // Complete 1 TX TRB -> slot frees immediately!
        let _ = ncm.backend_mut().host_recv_ntb().unwrap();
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots() as usize, NCM_TX_SLOTS - 1);
        assert!(ncm.tx_ready());
        assert!(ncm.send_frame(&f_test).is_ok());

        // --- RX Test: 5×1514 B 8 KiB NTB16 + malformed NTB + 32×64 B NTB16 ---
        let mut rx_ntb1 = [0u8; NTB16_RX_MAX_SIZE];
        let rx_refs1: Vec<&[u8]> = mtu_frames.iter().map(|v| v.as_slice()).collect();
        let rx_len1 = pack_ntb16(&rx_refs1, 100, NTB16_RX_MAX_SIZE, 512, &mut rx_ntb1).unwrap();

        let mut rx_ntb2 = [0u8; NTB16_RX_MAX_SIZE];
        let rx_refs2: Vec<&[u8]> = acks.iter().map(|v| v.as_slice()).collect();
        let rx_len2 = pack_ntb16(&rx_refs2, 101, NTB16_RX_MAX_SIZE, 512, &mut rx_ntb2).unwrap();

        assert!(ncm.backend_mut().host_send_ntb(&rx_ntb1[..rx_len1]).is_some());
        assert!(ncm.backend_mut().host_send_ntb(b"BAD_NTB_GARBAGE_PAYLOAD").is_some());
        assert!(ncm.backend_mut().host_send_ntb(&rx_ntb2[..rx_len2]).is_some());

        let mut rx_out = [0u8; 1600];
        for expected in mtu_frames {
            let n = ncm.recv_frame(&mut rx_out).expect("expected MTU frame");
            assert_eq!(&rx_out[..n], expected.as_slice());
        }
        for expected in &acks {
            let n = ncm.recv_frame(&mut rx_out).expect("expected ACK frame");
            assert_eq!(&rx_out[..n], expected.as_slice());
        }
        assert_eq!(ncm.recv_frame(&mut rx_out), None);
        assert_eq!(ncm.diag.rx_ntbs_ok, 2);
        assert_eq!(ncm.diag.rx_ntbs_malformed, 1);
        assert_eq!(ncm.diag.rx_frames, 37);
        // All 4 RX slots must be freshly re-armed after draining!
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
    }

    #[test]
    fn tx_ready_tracks_all_4_16kib_tx_slots_and_recovers_on_completion() {
        let mut ncm = CorigineNcm::with_backend(MockUdcBackend::new());

        // Link down -> tx_ready() must be false without mutating state
        assert!(!ncm.tx_ready());
        assert!(!NetDevice::tx_ready(&ncm));

        bringup_mock_link_up(&mut ncm);
        assert!(ncm.tx_ready());
        assert!(NetDevice::tx_ready(&ncm));

        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let mtu = make_eth_frame(ETH_MAX_FRAME_LEN, 0x42);

        // Fill first 3 of 4 TX slots to InFlight -> 1 free slot remains -> still tx_ready()
        for _ in 0..(NCM_TX_SLOTS - 1) {
            assert!(ncm.tx_ready());
            ncm.send_frame(&mtu).unwrap();
            assert!(ncm.flush_tx());
        }
        assert_eq!(ncm.tx_inflight_slots(), 3);
        assert!(ncm.tx_ready());

        // Pack 9 × 1,514 B MTU frames into the 4th (last) 16 KiB TX slot:
        // a 10th 1,514 B frame still fits in this building slot -> tx_ready() remains true!
        for i in 0..9u8 {
            let f = make_eth_frame(ETH_MAX_FRAME_LEN, i + 1);
            ncm.send_frame(&f).unwrap();
            assert!(
                ncm.tx_ready(),
                "building 16 KiB slot with {} MTU frames must still fit 1 more MTU frame",
                i + 1
            );
        }

        // Pack 10th 1,514 B MTU frame into the 4th slot:
        // now 3 slots are InFlight and the 4th Building slot cannot fit an 11th 1,514 B frame!
        ncm.send_frame(&mtu).unwrap();
        assert!(
            !ncm.tx_ready(),
            "tx_ready() must be false when 3 slots are inflight and 4th building slot cannot fit a max frame"
        );
        assert!(!NetDevice::tx_ready(&ncm));

        // Flush 4th slot -> all 4 TX slots InFlight -> tx_ready() remains false and send_frame returns TxFull
        assert!(ncm.flush_tx());
        assert_eq!(ncm.tx_inflight_slots(), 4);
        assert!(!ncm.tx_ready());
        assert!(!NetDevice::tx_ready(&ncm));
        assert_eq!(ncm.send_frame(&mtu), Err(NetError::TxFull));

        // Complete 1 TX slot -> tx_ready() immediately transitions back to true!
        let completed = ncm.backend_mut().host_recv_ntb().unwrap();
        assert_eq!(ParsedNtb16::parse(&completed).unwrap().len(), 1);
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots(), 3);
        assert!(ncm.tx_ready());
        assert!(NetDevice::tx_ready(&ncm));
        assert!(ncm.send_frame(&mtu).is_ok());
    }

    #[test]
    fn set_ntb_input_size_16384_and_8192_dynamic_tx_coalescing() {
        let mut ncm = CorigineNcm::with_backend(MockUdcBackend::new());
        bringup_mock_link_up(&mut ncm);
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);

        // Helper: negotiate SET_NTB_INPUT_SIZE(sz) via EP0
        let negotiate = |ncm: &mut CorigineNcm<MockUdcBackend>, sz: u32| {
            assert_eq!(
                send_setup(
                    ncm,
                    SetupPacket {
                        bm_request_type: 0x21,
                        b_request: CDC_REQ_SET_NTB_INPUT_SIZE,
                        w_value: 0,
                        w_index: 0,
                        w_length: 4,
                    },
                ),
                Ep0Action::Receive(4)
            );
            let mut d4 = [0u8; 8];
            d4[0..4].copy_from_slice(&sz.to_le_bytes());
            ncm.backend_mut()
                .push_event(BackendEvent::Ep0OutDataComplete {
                    data: d4,
                    len: 4,
                    setup_tag: 1,
                });
            ncm.poll_pending_events();
        };

        // 1. Host negotiates 8192 B: pushing 6 × 1,514 B auto-flushes a 5-frame 7,624 B NTB
        //    and stages the 6th frame in the next slot!
        negotiate(&mut ncm, 8192);
        assert_eq!(ncm.ntb_in_max_size(), 8192);
        let frames6: Vec<Vec<u8>> = (0..6).map(|i| make_eth_frame(1514, i as u8 + 1)).collect();
        for f in &frames6 {
            ncm.send_frame(f).unwrap();
        }
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert!(ncm.flush_tx());
        assert_eq!(ncm.tx_inflight_slots(), 2);

        let ntb_a = ncm.backend_mut().host_recv_ntb().unwrap();
        assert_eq!(ntb_a.len(), 7624);
        assert_eq!(ParsedNtb16::parse(&ntb_a).unwrap().len(), 5);
        let ntb_b = ncm.backend_mut().host_recv_ntb().unwrap();
        assert_eq!(ParsedNtb16::parse(&ntb_b).unwrap().len(), 1);
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots(), 0);

        // 2. Host negotiates 16384 B: pushing 11 × 1,514 B auto-flushes a 10-frame 15,224 B NTB
        //    and stages the 11th frame in the next slot!
        negotiate(&mut ncm, 16384);
        assert_eq!(ncm.ntb_in_max_size(), 16384);
        let frames11: Vec<Vec<u8>> = (0..11).map(|i| make_eth_frame(1514, i as u8 + 20)).collect();
        for f in &frames11 {
            ncm.send_frame(f).unwrap();
        }
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert!(ncm.flush_tx());
        assert_eq!(ncm.tx_inflight_slots(), 2);

        let ntb_c = ncm.backend_mut().host_recv_ntb().unwrap();
        assert_eq!(ntb_c.len(), 15224);
        let parsed_c = ParsedNtb16::parse(&ntb_c).unwrap();
        assert_eq!(parsed_c.len(), 10);
        for (i, expected) in frames11[..10].iter().enumerate() {
            assert_eq!(parsed_c.frame(&ntb_c, i).unwrap(), expected.as_slice());
        }
        let ntb_d = ncm.backend_mut().host_recv_ntb().unwrap();
        let parsed_d = ParsedNtb16::parse(&ntb_d).unwrap();
        assert_eq!(parsed_d.len(), 1);
        assert_eq!(parsed_d.frame(&ntb_d, 0).unwrap(), frames11[10].as_slice());
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots(), 0);
    }

    #[test]
    fn composite_cdc_acm_log_lifecycle_dtr_line_coding_and_rx_discard() {
        let mut ncm = CorigineNcm::with_backend(MockUdcBackend::new());
        bringup_mock_link_up(&mut ncm);

        // ACM endpoints EP3 IN, EP4 OUT, EP4 IN are enabled by SET_CONFIGURATION(1),
        // and EP4 OUT discard buffer is armed automatically.
        assert!(ncm.backend().ep_is_enabled(ACM_NOTIF_EP_NUM, DIR_IN));
        assert!(ncm.backend().ep_is_enabled(ACM_DATA_EP_NUM, DIR_OUT));
        assert!(ncm.backend().ep_is_enabled(ACM_DATA_EP_NUM, DIR_IN));
        assert_eq!(ncm.backend().acm_rx_armed, Some(512));
        assert!(!ncm.acm_dtr());
        assert!(!ncm.acm_tx_busy());

        // Standard GET_INTERFACE / SET_INTERFACE on ACM IF 2 & IF 3
        for iface in [ACM_COMM_IF_NUM as u16, ACM_DATA_IF_NUM as u16] {
            assert_eq!(
                send_setup(
                    &mut ncm,
                    SetupPacket {
                        bm_request_type: 0x81,
                        b_request: USB_REQ_GET_INTERFACE,
                        w_value: 0,
                        w_index: iface,
                        w_length: 1,
                    },
                ),
                Ep0Action::Send {
                    data: vec![0],
                    req_len: 1
                }
            );
            assert_eq!(
                send_setup(
                    &mut ncm,
                    SetupPacket {
                        bm_request_type: 0x01,
                        b_request: USB_REQ_SET_INTERFACE,
                        w_value: 0,
                        w_index: iface,
                        w_length: 0,
                    },
                ),
                Ep0Action::Ack
            );
            assert!(matches!(
                send_setup(
                    &mut ncm,
                    SetupPacket {
                        bm_request_type: 0x01,
                        b_request: USB_REQ_SET_INTERFACE,
                        w_value: 1,
                        w_index: iface,
                        w_length: 0,
                    },
                ),
                Ep0Action::Stall(false)
            ));
        }

        // GET_LINE_CODING returns default 115200 8N1
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0xA1,
                    b_request: CDC_REQ_GET_LINE_CODING,
                    w_value: 0,
                    w_index: ACM_COMM_IF_NUM as u16,
                    w_length: 7,
                },
            ),
            Ep0Action::Send {
                data: DEFAULT_ACM_LINE_CODING.to_vec(),
                req_len: 7,
            }
        );

        // SET_LINE_CODING updates line coding (1,000,000 baud 8N1)
        let new_coding: [u8; 7] = [0x40, 0x42, 0x0F, 0x00, 0x00, 0x00, 0x08];
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_LINE_CODING,
                    w_value: 0,
                    w_index: ACM_COMM_IF_NUM as u16,
                    w_length: 7,
                },
            ),
            Ep0Action::Receive(7)
        );
        let mut data8 = [0u8; 8];
        data8[..7].copy_from_slice(&new_coding);
        // Stale setup_tag (0 != 1) must be ignored
        ncm.backend_mut().push_event(BackendEvent::Ep0OutDataComplete {
            data: data8,
            len: 7,
            setup_tag: 0,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.acm_line_coding(), DEFAULT_ACM_LINE_CODING);
        // Matching setup_tag (1) applies the new line coding
        ncm.backend_mut().push_event(BackendEvent::Ep0OutDataComplete {
            data: data8,
            len: 7,
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.acm_line_coding(), new_coding);
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0xA1,
                    b_request: CDC_REQ_GET_LINE_CODING,
                    w_value: 0,
                    w_index: ACM_COMM_IF_NUM as u16,
                    w_length: 7,
                },
            ),
            Ep0Action::Send {
                data: new_coding.to_vec(),
                req_len: 7,
            }
        );

        // Before DTR is asserted, acm_write_log returns 0 (never blocks or submits)
        assert_eq!(ncm.acm_write_log(b"boot log line\r\n"), 0);
        assert!(!ncm.acm_tx_busy());

        // Host asserts DTR (SET_CONTROL_LINE_STATE wValue=0x0001)
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_CONTROL_LINE_STATE,
                    w_value: 0x0001,
                    w_index: ACM_COMM_IF_NUM as u16,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert!(ncm.acm_dtr());

        // Oversized write (>511 B) is capped to 511 B short packet at HS so host tty flushes immediately
        let big = vec![b'A'; 600];
        assert_eq!(ncm.acm_write_log(&big), 511);
        assert!(ncm.acm_tx_busy());
        // Second concurrent write while in-flight returns 0 (strictly non-blocking)
        assert_eq!(ncm.acm_write_log(b"second"), 0);

        let rx_on_host = ncm.backend_mut().host_recv_acm().unwrap();
        assert_eq!(rx_on_host.len(), 511);
        ncm.poll_pending_events();
        assert!(!ncm.acm_tx_busy());

        // Subsequent write succeeds cleanly
        assert_eq!(ncm.acm_write_log(b"ok\r\n"), 4);
        assert_eq!(ncm.backend_mut().host_recv_acm().unwrap(), b"ok\r\n");
        ncm.poll_pending_events();

        // Host writes garbage to EP4 OUT -> silently discarded and EP4 OUT re-arms automatically
        assert!(ncm.backend_mut().host_send_acm(b"reboot\r\n"));
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().acm_rx_armed, Some(512));
        assert!(!ncm.ep0_reboot_requested());

        // Host drops DTR -> acm_write_log stops submitting
        assert_eq!(
            send_setup(
                &mut ncm,
                SetupPacket {
                    bm_request_type: 0x21,
                    b_request: CDC_REQ_SET_CONTROL_LINE_STATE,
                    w_value: 0x0000,
                    w_index: ACM_COMM_IF_NUM as u16,
                    w_length: 0,
                },
            ),
            Ep0Action::Ack
        );
        assert!(!ncm.acm_dtr());
        assert_eq!(ncm.acm_write_log(b"after close"), 0);
    }
}
