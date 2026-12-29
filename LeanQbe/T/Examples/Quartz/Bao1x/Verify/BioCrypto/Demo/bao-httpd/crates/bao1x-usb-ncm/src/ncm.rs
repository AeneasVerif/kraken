//! Native Baochip-1x Corigine USB 2.0 High-Speed `CDC-NCM 1.0` (`NTB16`) UDC Driver
//! directly implementing [`bao_traits::NetDevice`].
//!
//! Preserves 100% of verified Baochip-1x Corigine silicon errata workarounds:
//! 1. Dabao `PC13` (`EMS4000RSW`) hardware SE0 disconnect (200 ms) & release.
//! 2. 18-write undocumented PHY tuning table (`0x5020_20FC..0x5020_2110`).
//! 3. Double `SOFT_RESET` with 72-word (`288 B`) volatile dummy readback.
//! 4. Initial `CMD_SET_ADDR(0)` + `STATUS_STAGE(IN, set_addr=1)` EP0 primer.
//! 5. Mandatory `IFRAM1` (`0x5002_0000..0x5004_0000`) DMA placement + strict `udc_pointer_valid`.
//! 6. `EPCX[pei - 2]` indexing, `MAX_BURST = 15`, one-hot `1 << pei` commands.
//! 7. `TD_SIZE = 1`, `ISP = 0`, `DIR = 0` on Bulk/Intr `XferNormal` TRBs (`ISP = 1` on EP0 `DATA_STAGE`).
//! 8. Bounded `EPENABLE` wait after `ConfigEp`; `EPRUNNING` check + `StopEp` + full EPCX zeroize
//!    + W1-disable on `ep_disable` (**NEVER `RESET_EP`**!).
//! 9. Unconditional `EVENTCONFIG |= SETUP` re-arm after every `PORT_STATUS` event.
//! 10. `USBSTS.EINT` + cycle-bit event polling workaround for `IRQARRAY1` IRQ-propagation wedge,
//!     plus 4-pass outer ERDP race drain.
//! 11. Single-TRB `NTB16` Bulk transfers (`4 × 8 KiB` RX + `4 × 16 KiB` TX = `96 KiB` in `IFRAM1`),
//!     bypassing the stock `512 B` clamp while keeping `EP3`/`EP4` free for optional `CDC-ACM`.

use core::mem::size_of;

use bao_traits::{NetDevice, NetError};

use crate::descriptors::{
    ACM_COMM_IF_NUM, ACM_DATA_EP_NUM, ACM_DATA_IF_NUM, ACM_INT_MPS, ACM_NOTIF_EP_NUM,
    CDC_REQ_GET_LINE_CODING, CDC_REQ_GET_NTB_FORMAT, CDC_REQ_GET_NTB_INPUT_SIZE,
    CDC_REQ_GET_NTB_PARAMETERS, CDC_REQ_SET_CONTROL_LINE_STATE, CDC_REQ_SET_ETHERNET_PACKET_FILTER,
    CDC_REQ_SET_LINE_CODING, CDC_REQ_SET_NTB_FORMAT, CDC_REQ_SET_NTB_INPUT_SIZE, CONFIG_DESC_FS,
    CONFIG_DESC_HS, DEFAULT_ACM_LINE_CODING, DEFAULT_DEVICE_MAC, DEFAULT_HOST_MAC,
    DEFAULT_MANUFACTURER, DEFAULT_PRODUCT, DEFAULT_SERIAL, DEVICE_DESCRIPTOR,
    DEVICE_QUALIFIER_DESCRIPTOR, FS_INT_INTERVAL, HS_INT_INTERVAL, NCM_COMM_IF_NUM,
    NCM_DATA_EP_NUM, NCM_DATA_IF_NUM, NCM_INT_MPS, NCM_NOTIF_EP_NUM, NtbParameters,
    OTHER_SPEED_DESC_FS, OTHER_SPEED_DESC_HS, STR_IDX_LANGID, STR_IDX_MAC_ADDRESS,
    STR_IDX_MANUFACTURER, STR_IDX_PRODUCT, STR_IDX_SERIAL, SetupPacket, USB_DT_BOS, USB_DT_CONFIG,
    USB_DT_DEVICE, USB_DT_DEVICE_QUALIFIER, USB_DT_OTHER_SPEED_CONFIG, USB_DT_STRING,
    USB_RECIP_DEVICE, USB_RECIP_ENDPOINT, USB_RECIP_INTERFACE, USB_REQ_CLEAR_FEATURE,
    USB_REQ_GET_CONFIGURATION, USB_REQ_GET_DESCRIPTOR, USB_REQ_GET_INTERFACE, USB_REQ_GET_STATUS,
    USB_REQ_SET_ADDRESS, USB_REQ_SET_CONFIGURATION, USB_REQ_SET_FEATURE, USB_REQ_SET_INTERFACE,
    USB_REQ_SET_ISOCH_DELAY, USB_REQ_SET_SEL, USB_TYPE_CLASS, USB_TYPE_STANDARD, USB_TYPE_VENDOR,
    VENDOR_DIAG_MAGIC, VENDOR_REQ_BAO_DIAG, build_network_connection_notif,
    build_speed_change_notif, encode_mac_string_descriptor, encode_string_descriptor,
    mac_pair_from_uuid,
};
use crate::layout::{
    ACM_RX_BUF_BYTES, ACM_TX_BUF_BYTES, DEFAULT_UDC_IFRAM_BASE, NCM_INTR_SLOT_BYTES,
    NCM_INTR_SLOTS, NCM_RX_SLOT_BYTES, NCM_RX_SLOTS, NCM_TX_SLOT_BYTES, NCM_TX_SLOTS,
    OFF_ACM_RX_BUF, OFF_ACM_TX_BUF, OFF_EP0_BUF, OFF_EP0_TR, OFF_EP1_INTR_BUF, OFF_EP_TR, OFF_EPCX,
    OFF_ERST, OFF_EVENT_RING, OFF_RX_NTB_RING, OFF_TX_NTB_RING, UDC_EP0_BUF_BYTES,
    UDC_EP0_TR_BYTES, UDC_EP0_TR_TRBS, UDC_EP_TR_RING_BYTES, UDC_EP_TR_TRBS, UDC_EVENT_RING_TRBS,
    UDC_IFRAM_LEN,
};
use crate::ntb16::{
    ETH_MAX_FRAME_LEN, ETH_MIN_FRAME_LEN, NTB16_MAX_DATAGRAMS, NTB16_MAX_SIZE, NTB16_MIN_SIZE,
    Ntb16Builder, NtbError, ParsedNtb16,
};
use crate::regs::{
    CMDCTRL_ACTIVE, CMDCTRL_STATUS_MASK, CMDCTRL_STATUS_SHIFT, CMDCTRL_TYPE_SHIFT,
    CMDPARA0_INIT_EP0_DCS, CMDPARA0_UPDATE_EP0_MPS_SHIFT, CORIGINE_DEV_BASE, CORIGINE_UICR_BASE,
    CORIGINE_USB_BASE, DEVCONFIG_MAX_SPEED_FS, DEVCONFIG_MAX_SPEED_HS,
    DEVCONFIG_USB3_DISABLE_DEFAULT, DOORBELL_TARGET_MASK, ERDPLO_DQ_PTR_MASK, ERDPLO_EHB,
    EVENTCONFIG_CEC, EVENTCONFIG_CSC, EVENTCONFIG_INACTIVE_PLC, EVENTCONFIG_PEC, EVENTCONFIG_PLC,
    EVENTCONFIG_PPC, EVENTCONFIG_PRC, EVENTCONFIG_SETUP, EVENTCONFIG_USB2_RESUME_NO_PLC,
    EVENTCONFIG_USB3_RESUME_NO_PLC, IMAN_IE, IMAN_IP, PHY_MAGIC_TABLE, PORTSC_CCS, PORTSC_CSC,
    PORTSC_PP, PORTSC_PPC, PORTSC_PR, PORTSC_PRC, REG_CMDCTRL, REG_CMDPARA0, REG_CMDPARA1,
    REG_DCBAPHI, REG_DCBAPLO, REG_DEVCONFIG, REG_DOORBELL, REG_EPENABLE, REG_EPRUNNING,
    REG_ERDPHI, REG_ERDPLO, REG_ERSTBAHI, REG_ERSTBALO, REG_ERSTSZ, REG_EVENTCONFIG, REG_IMAN,
    REG_IMOD, REG_PORTSC, REG_U2PORTPMSC, REG_U3PORTPMSC, REG_USBCMD, REG_USBSTS,
    RESET_DUMMY_READ_WORDS, USBCMD_FORCE_TERMINATION, USBCMD_INT_ENABLE, USBCMD_RUN_STOP,
    USBCMD_SOFT_RESET, USBCMD_SYS_ERR_ENABLE, USBSTS_CTL_HALTED, USBSTS_EINT, USBSTS_SYSTEM_ERR,
    dma_fence, dma_read_bytes, dma_write_bytes, reg_read, reg_write,
};
use crate::se0::{
    dabao_se0_assert, dabao_se0_release, irqarray1_ack_usb, irqarray1_disable_usb,
    irqarray1_enable_usb,
};
use crate::trb::{
    CmdType, CompletionCode, DIR_IN, DIR_OUT, EpContext, EpType, ErstEntry, EventTrb,
    NON_EP0_PEI_COUNT, PEI_COUNT, PortSpeed, TRB_DW2_LEN_MASK, TRB_DW3_CYCLE, TRB_DW3_DIR,
    TRB_DW3_SETUP_TAG_SHIFT, TransferTrb, TrbType, UsbDeviceState, is_in_ifram1, pei_of,
    udc_pointer_valid,
};

/// Bounded poll iterations for controller commands / resets (~50-100 ms at 350 MHz uncached MMIO).
const POLL_SPIN_LIMIT: u32 = 1_000_000;

/// Errors returned by Corigine UDC hardware operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdcError {
    /// Provided `ifram_base` is misaligned (< 64 B) or outside IFRAM1 (`0x5002_0000..0x5004_0000`).
    InvalidIframRegion,
    /// `USBCMD.SOFT_RESET` did not clear within bounded timeout.
    SoftResetTimeout,
    /// `CMDCTRL.ACTIVE` timed out or returned non-zero status.
    CommandFailed(u8),
    /// `EPENABLE` bit did not assert after `ConfigEp`.
    EpEnableTimeout,
    /// `EPRUNNING` bit did not clear after `StopEp` during `ep_disable()` or `ep_unhalt()`.
    EpStopTimeout,
    /// `ep_enable()` was called on an endpoint that is already enabled.
    EpAlreadyEnabled,
}

/// TX NTB16 aggregation flush policy for [`CorigineNcm`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TxCoalesceMode {
    /// Zero-latency default: if no Bulk IN TRB is in flight, transmit immediately;
    /// while a Bulk IN TRB is in flight, automatically coalesce subsequent `send_frame()` calls
    /// into the next `8 KiB` `NTB16` slot and transmit as soon as the slot fills or the bus frees!
    ImmediateWhenIdle,
    /// Always pack into the active TX `NTB16` slot until it fills or the caller invokes
    /// [`CorigineNcm::flush_tx`] (e.g., once at the end of every `smoltcp::iface.poll()` tick).
    ExplicitFlush,
}

/// Events emitted by the low-level UDC backend into the CDC-NCM protocol engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BackendEvent {
    BusReset { speed: PortSpeed },
    CableConnect { speed: PortSpeed },
    Disconnect,
    Setup { setup: SetupPacket, setup_tag: u8 },
    Ep0OutDataComplete { data: [u8; 8], len: u8, setup_tag: u8 },
    Ep0Error,
    IntrInComplete { slot: u8 },
    BulkOutComplete {
        slot: u8,
        actual_len: usize,
        residual: u32,
        comp_code: u8,
    },
    BulkInComplete { slot: u8, actual_len: usize },
    AcmTxComplete { actual_len: usize },
    AcmRxComplete { actual_len: usize },
    XferError {
        pei: u8,
        comp_code: u8,
        slot: Option<u8>,
    },
}

/// Live hardware & CDC-NCM diagnostic telemetry.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct NcmDiag {
    pub irq_calls: u32,
    pub poll_recoveries: u32,
    pub bus_resets: u32,
    pub setup_packets: u32,
    pub ep0_errors: u32,
    pub ep0_stalls: u32,
    pub system_errors: u32,
    pub ptr_check_failures: u32,
    pub rx_ntbs_ok: u32,
    pub rx_ntbs_malformed: u32,
    pub rx_frames: u64,
    pub rx_bytes: u64,
    pub rx_frame_too_large: u32,
    pub rx_nak_backpressure: u32,
    pub tx_ntbs: u32,
    pub tx_completes: u32,
    pub tx_frames: u64,
    pub tx_bytes: u64,
    pub tx_full_drops: u32,
    pub intr_notifs_sent: u32,
    pub last_rx_actual_len: u32,
    pub last_rx_residual: u32,
    pub last_rx_comp_code: u8,
    pub last_parse_err: u8,
    pub last_tx_len: u16,
    pub xfer_errors: u32,
    pub last_err_pei: u8,
    pub last_err_comp: u8,
}

/// Low-level UDC hardware abstraction allowing zero-cost monomorphization on
/// Baochip-1x silicon ([`CorigineHwBackend`]) and deterministic full-stack host unit tests.
pub trait UdcBackend {
    fn is_initialized(&self) -> bool;
    fn ep0_set_address(&mut self, addr: u8, setup_tag: u8);
    /// Checked `SET_ADDRESS` returning `true` iff hardware command and EP0 status TRB enqueue
    /// succeeded (`Helium #99 MED-2`). Default delegates to [`Self::ep0_set_address`] for mocks.
    fn ep0_set_address_checked(&mut self, addr: u8, setup_tag: u8) -> bool {
        self.ep0_set_address(addr, setup_tag);
        true
    }
    fn ep0_send(&mut self, data: &[u8], req_len: usize, setup_tag: u8);
    fn ep0_ack_no_data(&mut self, setup_tag: u8);
    /// Checked zero-length EP0 Status Stage ACK returning `true` iff the EP0 status TRB
    /// was enqueued (`Helium #112 LOW-03`). Default delegates to [`Self::ep0_ack_no_data`].
    fn ep0_ack_no_data_checked(&mut self, setup_tag: u8) -> bool {
        self.ep0_ack_no_data(setup_tag);
        true
    }
    fn ep0_receive_bounded(&mut self, len: usize, setup_tag: u8) -> bool;
    fn ep0_stall(&mut self, dir_out: bool, setup_tag: u8);

    fn ep_enable(
        &mut self,
        ep_num: u8,
        dir: bool,
        mps: u16,
        ep_type: EpType,
        interval: u8,
    ) -> Result<(), UdcError>;
    fn ep_disable(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError>;
    fn ep_halt(&mut self, ep_num: u8, dir: bool, setup_tag: u8) -> Result<(), UdcError>;
    fn ep_unhalt(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError>;
    fn ep_is_halted(&self, ep_num: u8, dir: bool) -> bool;
    fn ep_is_enabled(&self, ep_num: u8, dir: bool) -> bool;

    /// Queue an Interrupt IN notification (`<= 16 B`) on `EP1 IN` (`PEI 2`).
    fn submit_intr_in(&mut self, slot: usize, data: &[u8]) -> bool;

    /// Arm RX `NTB16` slot `slot` (`0..4`) for up to `len` (`8192 B`) on `EP2 OUT` (`PEI 5`).
    fn submit_bulk_out(&mut self, slot: usize, len: usize) -> bool;

    /// Submit TX `NTB16` slot `slot` (`0..4`) with `len` (`<= 16384 B`) bytes on `EP2 IN` (`PEI 4`).
    fn submit_bulk_in(&mut self, slot: usize, len: usize) -> bool;

    /// Submit a non-blocking Bulk IN log packet (`1..=ACM_TX_BUF_BYTES`) on `EP4 IN` (`PEI 8`).
    fn submit_acm_tx(&mut self, _data: &[u8]) -> bool {
        false
    }

    /// Arm Bulk OUT discard buffer (`1..=ACM_RX_BUF_BYTES`) on `EP4 OUT` (`PEI 9`).
    fn submit_acm_rx(&mut self, _len: usize) -> bool {
        false
    }

    /// Volatile read of `dst.len()` bytes starting at `offset` from an idle/completed RX slot.
    fn rx_slot_read(&self, slot: usize, offset: usize, dst: &mut [u8]) -> bool;
    /// Parse an idle/completed RX `NTB16` slot directly from volatile DMA memory without
    /// constructing `&[u8]` over live/uncached DMA memory on hardware backends.
    fn rx_slot_parse(&self, slot: usize, actual_len: usize) -> Result<ParsedNtb16, NtbError>;
    /// Parse an idle/completed RX `NTB16` slot in-place into `out`, avoiding stack zeroing and
    /// `136 B` struct copy on hot RX completions (`Neon #39 Rank 6`).
    #[inline]
    fn rx_slot_parse_into(
        &self,
        slot: usize,
        actual_len: usize,
        out: &mut ParsedNtb16,
    ) -> Result<(), NtbError> {
        out.clear();
        *out = self.rx_slot_parse(slot, actual_len)?;
        Ok(())
    }
    /// Append one Ethernet frame into an idle TX `NTB16` slot without constructing `&mut [u8]`
    /// over uncached DMA memory on hardware backends.
    fn tx_slot_push_frame(
        &mut self,
        slot: usize,
        builder: &mut Ntb16Builder,
        frame: &[u8],
    ) -> Result<(), NtbError>;
    /// Optional zero-copy direct-to-DMA TCP frame push into an idle TX `NTB16` slot.
    /// Returns `Ok(true)` if pushed directly, `Ok(false)` if unsupported by this backend,
    /// or `Err(NtbError)` on full/invalid/fault.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn tx_slot_push_tcp_direct(
        &mut self,
        _slot: usize,
        _builder: &mut Ntb16Builder,
        _frame_len: usize,
        _hdr_words: &[u32],
        _tcp_partial_sum: u32,
        _p1: &[u8],
        _p2: &[u8],
    ) -> Result<bool, NtbError> {
        Ok(false)
    }
    /// Finalize an idle TX `NTB16` slot without constructing `&mut [u8]` over uncached DMA
    /// memory on hardware backends.
    fn tx_slot_finish(
        &mut self,
        slot: usize,
        builder: &mut Ntb16Builder,
        seq: u16,
        mps: usize,
    ) -> Result<usize, NtbError>;

    /// Check if events are pending (clears `USBSTS.EINT` / `IMAN.IP` if so).
    fn begin_event_drain(&mut self, from_irq: bool) -> bool;
    /// Pop the next hardware event TRB from the Event Ring, if its cycle bit matches `CCS`.
    fn pop_event(&mut self) -> Option<BackendEvent>;
    /// Commit `ERDP` to advance the hardware Event Ring dequeue pointer (called every
    /// `UDC_EVENT_RING_TRBS / 2` events and on bounded drain exit to prevent Event Ring overflow).
    fn commit_erdp(&mut self) {}
    /// Returns `true` if the backend exhausted its single-drain raw Event TRB budget (`128`).
    fn drain_budget_exhausted(&self) -> bool {
        false
    }
    /// Commit `ERDP` and return `true` if another event raced in (for 4-pass drain loop).
    fn commit_erdp_and_check_more(&mut self) -> bool;
    /// Finish IRQ / poll drain (acknowledges `IRQARRAY1` when IRQ mode is active).
    fn finish_event_drain(&mut self);

    /// Read live `(EPENABLE, EPRUNNING)` hardware register bitmasks for EP0 diagnostics.
    fn hw_ep_regs(&self) -> (u32, u32) {
        (0, 0)
    }
}

// ---------------------------------------------------------------------------
// Real Baochip-1x Silicon Backend (`CorigineHwBackend`)
// ---------------------------------------------------------------------------

/// Verify that a hardware-reported `TransferTrb` pointer (`evt.dw0`) is:
/// 1. 16-byte aligned (`(trb_addr & 0xF) == 0`),
/// 2. Inside a valid `IFRAM1` UDC region, and
/// 3. Strictly inside **that specific endpoint's own Transfer Ring** (`OFF_EP0_TR` for
///    `PEI <= 1`, or `OFF_EP_TR + (pei - 2) * UDC_EP_TR_RING_BYTES` for `2 <= pei < PEI_COUNT`),
///    NEVER inside untrusted RX/TX payload buffers or another endpoint's ring!
#[inline]
pub const fn trb_pointer_in_ep_ring(trb_addr: usize, ifram_base: usize, pei: usize) -> bool {
    if (trb_addr & (core::mem::align_of::<TransferTrb>() - 1)) != 0 {
        return false;
    }
    if (ifram_base & 0x3F) != 0 || !is_in_ifram1(ifram_base, UDC_IFRAM_LEN) {
        return false;
    }
    let (ring_off, ring_len) = if pei <= 1 {
        (OFF_EP0_TR, UDC_EP0_TR_BYTES)
    } else if pei < PEI_COUNT {
        (
            OFF_EP_TR + (pei - 2) * UDC_EP_TR_RING_BYTES,
            UDC_EP_TR_RING_BYTES,
        )
    } else {
        return false;
    };
    let Some(ring_base) = ifram_base.checked_add(ring_off) else {
        return false;
    };
    let Some(ring_end) = ring_base.checked_add(ring_len) else {
        return false;
    };
    let Some(trb_end) = trb_addr.checked_add(size_of::<TransferTrb>()) else {
        return false;
    };
    trb_addr >= ring_base && trb_end <= ring_end
}

#[derive(Debug, Clone, Copy)]
struct EpRingState {
    base_addr: usize,
    trb_count: usize,
    enq_idx: usize,
    pcs: bool,
    enabled: bool,
    halted: bool,
    disable_failed: bool,
}

impl EpRingState {
    const fn empty() -> Self {
        Self {
            base_addr: 0,
            trb_count: 0,
            enq_idx: 0,
            pcs: true,
            enabled: false,
            halted: false,
            disable_failed: false,
        }
    }

    #[inline(always)]
    const fn enq_ptr(&self) -> usize {
        self.base_addr + self.enq_idx * size_of::<TransferTrb>()
    }

    /// Cold 1/63 Link TRB wrap path (kept in `.text` so `advance_enq`'s 62/63 fast path stays
    /// 3 instructions inside `.sram_hot`).
    #[cold]
    #[inline(never)]
    unsafe fn advance_enq_wrap(&mut self) {
        let link_ptr =
            (self.base_addr + (self.trb_count - 1) * size_of::<TransferTrb>()) as *mut TransferTrb;
        // SAFETY: `link_ptr` is the 16-byte-aligned Link TRB at the end of this ring in IFRAM1.
        // Uses `addr_of_mut!` to avoid creating `&mut TransferTrb` to DMA-shared memory.
        let dw3_ptr = unsafe { core::ptr::addr_of_mut!((*link_ptr).dw3) };
        let mut dw3 = unsafe { core::ptr::read_volatile(dw3_ptr) } & !TRB_DW3_CYCLE;
        if self.pcs {
            dw3 |= TRB_DW3_CYCLE;
        }
        unsafe {
            core::ptr::write_volatile(dw3_ptr, dw3);
        }
        dma_fence();
        self.pcs = !self.pcs;
        self.enq_idx = 0;
    }

    #[inline(always)]
    unsafe fn advance_enq(&mut self) {
        debug_assert!(self.base_addr != 0 && self.trb_count >= 2);
        if self.base_addr == 0 || self.trb_count < 2 {
            return;
        }
        let next = self.enq_idx + 1;
        if next >= self.trb_count - 1 {
            unsafe { self.advance_enq_wrap() };
        } else {
            self.enq_idx = next;
        }
    }
}

/// Fast volatile copy from uncached `IFRAM1` DMA memory into cached CPU SRAM.
/// Handles arbitrary `src` alignment by peeling at most 0..3 leading bytes before executing
/// 4× unrolled 32-bit `lw` volatile loads (cutting uncached AHB transactions by 4× vs byte loops).
///
/// # Safety
/// `src` must be valid for reads of `dst.len()` bytes inside completed DMA memory.
#[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
#[inline(never)]
unsafe fn fast_dma_read_bytes(src: *const u8, dst: &mut [u8]) {
    let len = dst.len();
    let mut i = 0usize;
    let dst_ptr = dst.as_mut_ptr();

    // Peel 0..3 leading bytes so `src.add(i)` is 4-byte aligned.
    let mis = (src as usize) & 3;
    if mis != 0 {
        let lead = (4 - mis).min(len);
        while i < lead {
            unsafe {
                *dst_ptr.add(i) = core::ptr::read_volatile(src.add(i));
            }
            i += 1;
        }
    }

    if ((dst_ptr as usize).wrapping_add(i) & 3) == 0 {
        // Fast path: both uncached IFRAM1 source and cached SRAM destination are 4B-aligned.
        // Batch 4 volatile word loads before 4 cached SRAM stores (16 B/iter, zero byte overhead).
        while i + 16 <= len {
            unsafe {
                let s = src.add(i) as *const u32;
                let d = dst_ptr.add(i) as *mut u32;
                let w0 = core::ptr::read_volatile(s);
                let w1 = core::ptr::read_volatile(s.add(1));
                let w2 = core::ptr::read_volatile(s.add(2));
                let w3 = core::ptr::read_volatile(s.add(3));
                *d = w0;
                *d.add(1) = w1;
                *d.add(2) = w2;
                *d.add(3) = w3;
            }
            i += 16;
        }
        while i + 4 <= len {
            unsafe {
                *(dst_ptr.add(i) as *mut u32) = core::ptr::read_volatile(src.add(i) as *const u32);
            }
            i += 4;
        }
    } else {
        // Aligned 32-bit volatile loads from IFRAM1, unaligned stores to cached SRAM.
        while i + 16 <= len {
            unsafe {
                let s = src.add(i) as *const u32;
                let w0 = core::ptr::read_volatile(s).to_ne_bytes();
                let w1 = core::ptr::read_volatile(s.add(1)).to_ne_bytes();
                let w2 = core::ptr::read_volatile(s.add(2)).to_ne_bytes();
                let w3 = core::ptr::read_volatile(s.add(3)).to_ne_bytes();
                core::ptr::copy_nonoverlapping(w0.as_ptr(), dst_ptr.add(i), 4);
                core::ptr::copy_nonoverlapping(w1.as_ptr(), dst_ptr.add(i + 4), 4);
                core::ptr::copy_nonoverlapping(w2.as_ptr(), dst_ptr.add(i + 8), 4);
                core::ptr::copy_nonoverlapping(w3.as_ptr(), dst_ptr.add(i + 12), 4);
            }
            i += 16;
        }
        while i + 4 <= len {
            unsafe {
                let w = core::ptr::read_volatile(src.add(i) as *const u32).to_ne_bytes();
                core::ptr::copy_nonoverlapping(w.as_ptr(), dst_ptr.add(i), 4);
            }
            i += 4;
        }
    }

    while i < len {
        unsafe {
            *dst_ptr.add(i) = core::ptr::read_volatile(src.add(i));
        }
        i += 1;
    }
}

/// Real Baochip-1x Corigine USB 2.0 HS UDC (`0x5020_2000`) + `IFRAM1` DMA hardware backend.
pub struct CorigineHwBackend {
    ifram_base: usize,
    initialized: bool,
    irq_enabled: bool,
    event_dq_idx: usize,
    event_ccs: bool,
    /// Raw Event TRBs consumed since the last `REG_ERDPLO` commit (`Helium #49 NCM-R2-02`).
    event_trbs_since_erdp: usize,
    /// Raw Event TRBs consumed across the current `drain_backend_events()` call (`Helium #49 NCM-R2-03`).
    event_trbs_in_drain: usize,
    /// Periodic idle poll counter to sample `USBSTS.SYSTEM_ERR` without reading `REG_USBSTS`
    /// on every single idle poll when `irq_enabled == false`.
    idle_err_check_ctr: u8,
    /// Software EP0 Transfer Ring dequeue index (`0..UDC_EP0_TR_TRBS - 1`), advanced from
    /// completed EP0 `EventTransfer` TRB pointers so aborted/coalesced stale `setup_tag` TRBs
    /// reclaim automatically and can never wedge EP0.
    ep0_dq_idx: usize,
    ep_rings: [EpRingState; PEI_COUNT],
    /// Tracks which RX NTB16 slots are currently armed for hardware DMA (blocks aliasing borrows).
    rx_dma_owned: [bool; NCM_RX_SLOTS],
    /// Tracks which TX NTB16 slots are currently in-flight for hardware DMA (blocks aliasing borrows).
    tx_dma_owned: [bool; NCM_TX_SLOTS],
    /// Tracks which EP1 IN interrupt slots are currently in-flight for hardware DMA.
    intr_dma_owned: [bool; NCM_INTR_SLOTS],
    /// Exact TRB physical address armed for each RX slot (verified on completion to reject stale TRBs).
    rx_slot_trb: [usize; NCM_RX_SLOTS],
    /// Exact TRB physical address in-flight for each TX slot (verified on completion to reject stale TRBs).
    tx_slot_trb: [usize; NCM_TX_SLOTS],
    /// Exact TRB physical address in-flight for each EP1 IN interrupt slot.
    intr_slot_trb: [usize; NCM_INTR_SLOTS],
    /// Tracks whether `EP4 IN` (`PEI 8`) CDC-ACM Bulk TX buffer is currently in-flight.
    acm_tx_dma_owned: bool,
    /// Tracks whether `EP4 OUT` (`PEI 9`) CDC-ACM Bulk RX discard buffer is currently armed.
    acm_rx_dma_owned: bool,
    /// Exact TRB physical address in-flight on `EP4 IN` (`PEI 8`).
    acm_tx_trb: usize,
    /// Exact TRB physical address armed on `EP4 OUT` (`PEI 9`).
    acm_rx_trb: usize,
    pub system_errors: u32,
    pub ptr_check_failures: u32,
}

impl CorigineHwBackend {
    /// Construct a new hardware backend anchored at a 64-byte-aligned address in `IFRAM1`.
    ///
    /// # Safety
    /// Caller must guarantee exclusive ownership of Corigine UDC (`0x5020_2000`),
    /// `IRQARRAY1` (`0xE000_5000`), Dabao `PC13`, and `[ifram_base .. ifram_base + UDC_IFRAM_LEN)`.
    pub unsafe fn new(ifram_base: usize) -> Result<Self, UdcError> {
        if (ifram_base & 0x3F) != 0 || !is_in_ifram1(ifram_base, UDC_IFRAM_LEN) {
            return Err(UdcError::InvalidIframRegion);
        }
        Ok(Self {
            ifram_base,
            initialized: false,
            irq_enabled: false,
            event_dq_idx: 0,
            event_ccs: true,
            event_trbs_since_erdp: 0,
            event_trbs_in_drain: 0,
            idle_err_check_ctr: 0,
            ep0_dq_idx: 0,
            ep_rings: [EpRingState::empty(); PEI_COUNT],
            rx_dma_owned: [false; NCM_RX_SLOTS],
            tx_dma_owned: [false; NCM_TX_SLOTS],
            intr_dma_owned: [false; NCM_INTR_SLOTS],
            rx_slot_trb: [0; NCM_RX_SLOTS],
            tx_slot_trb: [0; NCM_TX_SLOTS],
            intr_slot_trb: [0; NCM_INTR_SLOTS],
            acm_tx_dma_owned: false,
            acm_rx_dma_owned: false,
            acm_tx_trb: 0,
            acm_rx_trb: 0,
            system_errors: 0,
            ptr_check_failures: 0,
        })
    }

    #[inline]
    pub const fn ifram_base(&self) -> usize {
        self.ifram_base
    }

    #[inline]
    pub const fn ep0_dq_idx(&self) -> usize {
        self.ep0_dq_idx
    }

    #[inline]
    pub const fn ep0_inflight_trbs(&self) -> u8 {
        let usable = UDC_EP0_TR_TRBS - 1;
        let enq = self.ep_rings[0].enq_idx % usable;
        let dq = self.ep0_dq_idx % usable;
        ((enq + usable - dq) % usable) as u8
    }

    /// Guard EP0 Transfer Ring capacity (`< UDC_EP0_TR_TRBS - 1`, preserving at least one
    /// empty sentinel slot ahead of `enq_idx` so EP0 TRBs can never overwrite live TRBs).
    #[inline]
    const fn ep0_has_capacity(&self, needed: usize) -> bool {
        (self.ep0_inflight_trbs() as usize).saturating_add(needed) < UDC_EP0_TR_TRBS - 1
    }

    /// Validate a completed EP0 `TransferTrb` pointer and advance `ep0_dq_idx` past `done_idx`,
    /// automatically reclaiming any preceding host-aborted or coalesced stale `setup_tag` TRBs.
    #[inline]
    fn advance_ep0_dq_for_trb(&mut self, trb_addr: usize, pei: usize) -> bool {
        if !self.check_trb_ptr(trb_addr, pei) {
            return false;
        }
        let ring_base = self.ifram_base + OFF_EP0_TR;
        let usable = UDC_EP0_TR_TRBS - 1;
        let done_idx = (trb_addr - ring_base) / size_of::<TransferTrb>();
        if done_idx < usable {
            let dq = self.ep0_dq_idx % usable;
            let inflight = self.ep0_inflight_trbs() as usize;
            let dist = (done_idx + usable - dq) % usable;
            if dist < inflight {
                self.ep0_dq_idx = (done_idx + 1) % usable;
            }
        }
        true
    }

    #[inline(always)]
    fn dev_read(&self, off: usize) -> u32 {
        unsafe { reg_read(CORIGINE_DEV_BASE + off) }
    }

    #[inline(always)]
    fn dev_write(&self, off: usize, val: u32) {
        unsafe { reg_write(CORIGINE_DEV_BASE + off, val) }
    }

    #[inline(always)]
    fn uicr_write(&self, off: usize, val: u32) {
        unsafe { reg_write(CORIGINE_UICR_BASE + off, val) }
    }

    #[inline(always)]
    fn knock_doorbell(&self, pei: u32) {
        dma_fence();
        self.knock_doorbell_after_fence(pei);
    }

    /// Ring `REG_DOORBELL` when a `dma_fence()` has ALREADY just executed after the final TRB
    /// write (e.g., immediately after `TransferTrb::write_bulk_normal_ptr` + `advance_enq`,
    /// both of which end with `dma_fence()` on any DMA write), preserving strict ordering
    /// before and after the doorbell write without emitting duplicate back-to-back fences.
    #[inline(always)]
    fn knock_doorbell_after_fence(&self, pei: u32) {
        #[cfg(target_arch = "riscv32")]
        self.dev_write(REG_DOORBELL, pei & DOORBELL_TARGET_MASK);
        #[cfg(not(target_arch = "riscv32"))]
        let _ = (REG_DOORBELL, pei & DOORBELL_TARGET_MASK);
        dma_fence();
    }

    #[inline(always)]
    fn check_ptr(&mut self, addr: usize, len: usize) -> bool {
        if udc_pointer_valid(addr, len, self.ifram_base, UDC_IFRAM_LEN) {
            true
        } else {
            self.ptr_check_failures = self.ptr_check_failures.wrapping_add(1);
            false
        }
    }

    #[inline]
    fn check_trb_ptr(&mut self, trb_addr: usize, pei: usize) -> bool {
        if trb_pointer_in_ep_ring(trb_addr, self.ifram_base, pei) {
            true
        } else {
            self.ptr_check_failures = self.ptr_check_failures.wrapping_add(1);
            false
        }
    }

    #[inline]
    fn decode_slot_for_pei(&self, pei: usize, buf_addr: usize) -> Option<u8> {
        if pei == pei_of(NCM_DATA_EP_NUM, DIR_OUT) {
            let base = self.ifram_base + OFF_RX_NTB_RING;
            if buf_addr >= base && (buf_addr - base) % NCM_RX_SLOT_BYTES == 0 {
                let slot = (buf_addr - base) / NCM_RX_SLOT_BYTES;
                if slot < NCM_RX_SLOTS {
                    return Some(slot as u8);
                }
            }
        } else if pei == pei_of(NCM_DATA_EP_NUM, DIR_IN) {
            let base = self.ifram_base + OFF_TX_NTB_RING;
            if buf_addr >= base && (buf_addr - base) % NCM_TX_SLOT_BYTES == 0 {
                let slot = (buf_addr - base) / NCM_TX_SLOT_BYTES;
                if slot < NCM_TX_SLOTS {
                    return Some(slot as u8);
                }
            }
        } else if pei == pei_of(NCM_NOTIF_EP_NUM, DIR_IN) {
            let base = self.ifram_base + OFF_EP1_INTR_BUF;
            if buf_addr >= base && (buf_addr - base) % NCM_INTR_SLOT_BYTES == 0 {
                let slot = (buf_addr - base) / NCM_INTR_SLOT_BYTES;
                if slot < NCM_INTR_SLOTS {
                    return Some(slot as u8);
                }
            }
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_IN) {
            if buf_addr == self.ifram_base + OFF_ACM_TX_BUF {
                return Some(0);
            }
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_OUT)
            && buf_addr == self.ifram_base + OFF_ACM_RX_BUF
        {
            return Some(0);
        }
        None
    }

    fn issue_command(&self, cmd: CmdType, p0: u32, p1: u32) -> Result<(), UdcError> {
        let mut spins = 0u32;
        while (self.dev_read(REG_CMDCTRL) & CMDCTRL_ACTIVE) != 0 {
            spins += 1;
            if spins >= POLL_SPIN_LIMIT {
                return Err(UdcError::CommandFailed(0xFF));
            }
        }

        self.dev_write(REG_CMDPARA0, p0);
        self.dev_write(REG_CMDPARA1, p1);
        dma_fence();
        self.dev_write(
            REG_CMDCTRL,
            CMDCTRL_ACTIVE | ((cmd as u32) << CMDCTRL_TYPE_SHIFT),
        );
        dma_fence();

        spins = 0;
        while (self.dev_read(REG_CMDCTRL) & CMDCTRL_ACTIVE) != 0 {
            spins += 1;
            if spins >= POLL_SPIN_LIMIT {
                return Err(UdcError::CommandFailed(0xFF));
            }
        }

        let status = ((self.dev_read(REG_CMDCTRL) & CMDCTRL_STATUS_MASK) >> CMDCTRL_STATUS_SHIFT)
            as u8;
        if status != 0 {
            return Err(UdcError::CommandFailed(status));
        }
        Ok(())
    }

    fn zero_ifram_region(&self) {
        let words = UDC_IFRAM_LEN / size_of::<u32>();
        let ptr = self.ifram_base as *mut u32;
        for i in 0..words {
            unsafe {
                core::ptr::write_volatile(ptr.add(i), 0);
            }
        }
        dma_fence();
    }

    fn soft_reset_pulse(&self, base_cmd: u32) -> Result<(), UdcError> {
        self.dev_write(REG_USBCMD, base_cmd | USBCMD_SOFT_RESET);
        dma_fence();
        let mut spins = 0u32;
        while (self.dev_read(REG_USBCMD) & USBCMD_SOFT_RESET) != 0 {
            spins += 1;
            if spins >= POLL_SPIN_LIMIT {
                return Err(UdcError::SoftResetTimeout);
            }
        }
        Ok(())
    }

    fn init_ep0(&mut self) -> Result<(), UdcError> {
        let ring_addr = self.ifram_base + OFF_EP0_TR;
        let ring_base = ring_addr as *mut TransferTrb;
        // SAFETY: `ring_base` points to `UDC_EP0_TR_TRBS` 16-byte-aligned TRB slots in IFRAM1.
        unsafe {
            for i in 0..UDC_EP0_TR_TRBS {
                TransferTrb::zeroize_ptr(ring_base.add(i));
            }
            TransferTrb::write_link_ptr(
                ring_base.add(UDC_EP0_TR_TRBS - 1),
                ring_addr as u32,
                true,
                false,
            );
        }

        self.ep_rings[0] = EpRingState {
            base_addr: ring_addr,
            trb_count: UDC_EP0_TR_TRBS,
            enq_idx: 0,
            pcs: true,
            enabled: true,
            halted: false,
            disable_failed: false,
        };
        self.ep0_dq_idx = 0;

        let p0 = ((ring_addr as u32) & 0xFFFF_FFF0) | CMDPARA0_INIT_EP0_DCS;
        self.issue_command(CmdType::InitEp0, p0, 0)
    }

    #[cold]
    #[inline(never)]
    fn handle_port_status_event(&mut self) -> Option<BackendEvent> {
        let portsc = self.dev_read(REG_PORTSC);
        // Clear W1C port change bits by writing PORTSC back verbatim
        self.dev_write(REG_PORTSC, portsc);
        dma_fence();

        let reset_done = (portsc & PORTSC_PRC) != 0 && (portsc & PORTSC_PR) == 0;
        let cable_connect = (portsc & PORTSC_CSC) != 0
            && (portsc & PORTSC_PPC) != 0
            && (portsc & PORTSC_PP) != 0
            && (portsc & PORTSC_CCS) != 0;
        let cable_disconnect = (portsc & PORTSC_CSC) != 0 && (portsc & PORTSC_CCS) == 0;
        let speed = PortSpeed::from_portsc(portsc);

        if reset_done || cable_connect {
            let _ = self.issue_command(
                CmdType::UpdateEp0Mps,
                64u32 << CMDPARA0_UPDATE_EP0_MPS_SHIFT,
                0,
            );
        }

        // Mandatory erratum workaround: unconditionally re-arm SETUP reporting!
        let evtcfg = self.dev_read(REG_EVENTCONFIG);
        self.dev_write(REG_EVENTCONFIG, evtcfg | EVENTCONFIG_SETUP);
        dma_fence();

        // NOTE (F-01): Do NOT clear `rx_dma_owned`/`tx_dma_owned` here!
        // `BusReset` and `Disconnect` dispatch `disable_all_non_ep0()` -> `ep_disable()`,
        // which confirms `(EPRUNNING & one_hot) == 0` before releasing DMA ownership.
        if reset_done {
            self.ep0_dq_idx = self.ep_rings[0].enq_idx % (UDC_EP0_TR_TRBS - 1);
            Some(BackendEvent::BusReset { speed })
        } else if cable_disconnect {
            self.ep0_dq_idx = self.ep_rings[0].enq_idx % (UDC_EP0_TR_TRBS - 1);
            Some(BackendEvent::Disconnect)
        } else if cable_connect {
            Some(BackendEvent::CableConnect { speed })
        } else {
            None
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_setup_pkt_event(evt_ptr: *const EventTrb, dw3: u32) -> BackendEvent {
        let dw0 = unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*evt_ptr).dw0)) };
        let dw1 = unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*evt_ptr).dw1)) };
        let evt = EventTrb {
            dw0,
            dw1,
            dw2: 0,
            dw3,
        };
        let setup = SetupPacket::from_bytes(evt.raw_setup_bytes());
        BackendEvent::Setup {
            setup,
            setup_tag: evt.setup_tag(),
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_ep0_transfer_event(
        &mut self,
        dw0: u32,
        residual: usize,
        comp: CompletionCode,
        pei: usize,
    ) -> Option<BackendEvent> {
        let trb_addr = dw0 as usize;
        let trb_valid = self.advance_ep0_dq_for_trb(trb_addr, pei);
        if !matches!(comp, CompletionCode::Success | CompletionCode::ShortPacket) {
            return Some(BackendEvent::Ep0Error);
        }
        if trb_valid {
            // SAFETY: `trb_addr` is verified 16-byte aligned and strictly inside
            // EP0's Transfer Ring (`OFF_EP0_TR`) within validated IFRAM1.
            let src = unsafe { core::ptr::read_volatile(trb_addr as *const TransferTrb) };
            if src.trb_type() == TrbType::DataStage && (src.dw3 & TRB_DW3_DIR) != 0 {
                let req_len = src.transfer_len() as usize;
                let actual = req_len.saturating_sub(residual).min(8);
                let setup_tag = ((src.dw3 >> TRB_DW3_SETUP_TAG_SHIFT) & 0x03) as u8;
                let mut data = [0u8; 8];
                dma_fence();
                let ep0_buf = self.ep0_buf_addr() as *const u8;
                // SAFETY: EP0 OUT DataStage completed; `actual <= 8 <= UDC_EP0_BUF_BYTES`.
                unsafe {
                    dma_read_bytes(ep0_buf, &mut data[..actual]);
                }
                return Some(BackendEvent::Ep0OutDataComplete {
                    data,
                    len: actual as u8,
                    setup_tag,
                });
            }
        }
        None
    }

    /// Returns `true` when `trb_addr` matches a currently DMA-owned slot TRB for `pei`
    /// (`Helium #46 MED-NCM-01` — blocks stale pre-`StopEp` `Halted` events from falsely
    /// latching `ep_rings[pei].halted = true`).
    #[inline]
    fn has_active_slot_trb(&self, pei: usize, trb_addr: usize) -> bool {
        if trb_addr == 0 {
            return false;
        }
        if pei == pei_of(NCM_DATA_EP_NUM, DIR_OUT) {
            for i in 0..NCM_RX_SLOTS {
                if self.rx_dma_owned[i] && self.rx_slot_trb[i] == trb_addr {
                    return true;
                }
            }
        } else if pei == pei_of(NCM_DATA_EP_NUM, DIR_IN) {
            for i in 0..NCM_TX_SLOTS {
                if self.tx_dma_owned[i] && self.tx_slot_trb[i] == trb_addr {
                    return true;
                }
            }
        } else if pei == pei_of(NCM_NOTIF_EP_NUM, DIR_IN) {
            for i in 0..NCM_INTR_SLOTS {
                if self.intr_dma_owned[i] && self.intr_slot_trb[i] == trb_addr {
                    return true;
                }
            }
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_IN) {
            return self.acm_tx_dma_owned && self.acm_tx_trb == trb_addr;
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_OUT) {
            return self.acm_rx_dma_owned && self.acm_rx_trb == trb_addr;
        }
        false
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    #[inline]
    fn flush_erdp(&mut self) {
        let dq_addr =
            self.ifram_base + OFF_EVENT_RING + self.event_dq_idx * size_of::<EventTrb>();
        self.uicr_write(REG_ERDPHI, 0);
        self.uicr_write(
            REG_ERDPLO,
            ((dq_addr as u32) & ERDPLO_DQ_PTR_MASK) | ERDPLO_EHB,
        );
        dma_fence();
        self.event_trbs_since_erdp = 0;
    }

    #[cold]
    #[inline(never)]
    fn handle_non_ep0_xfer_error(
        &mut self,
        pei: usize,
        trb_addr: usize,
        trb_valid: bool,
        comp_raw: u8,
    ) -> Option<BackendEvent> {
        let comp = CompletionCode::from_raw(comp_raw as u32);
        // Helium #34 MED-1 + Helium #46 MED-NCM-01: Classify completion codes before releasing
        // DMA ownership!
        // - `Halted` / `HaltedLengthInvalid`: gate halt latching on `trb_valid`, enabled EP,
        //   and matching active slot TRB so stale pre-`StopEp` events cannot falsely halt the
        //   endpoint; keep `*_dma_owned` intact until host clears halt via `ep_unhalt()`.
        // - `Stopped` / `StoppedLengthInvalid` / `DisabledError` / `Invalid` / `Unknown`:
        //   fail closed — keep `*_dma_owned` intact and emit `slot: None`.
        match comp {
            CompletionCode::Halted | CompletionCode::HaltedLengthInvalid => {
                if trb_valid
                    && pei < PEI_COUNT
                    && self.ep_rings[pei].enabled
                    && self.has_active_slot_trb(pei, trb_addr)
                {
                    self.ep_rings[pei].halted = true;
                    return Some(BackendEvent::XferError {
                        pei: pei as u8,
                        comp_code: comp_raw,
                        slot: None,
                    });
                }
                return None;
            }
            CompletionCode::Stopped
            | CompletionCode::StoppedLengthInvalid
            | CompletionCode::DisabledError
            | CompletionCode::Invalid
            | CompletionCode::Unknown => {
                // Helium #41 LOW-06: Unknown/invalid completion codes fail closed — preserve
                // `*_dma_owned` and emit `slot: None` so CPU can never alias live hardware DMA.
                return Some(BackendEvent::XferError {
                    pei: pei as u8,
                    comp_code: comp_raw,
                    slot: None,
                });
            }
            _ => {}
        }

        let raw_slot = if trb_valid {
            // SAFETY: `trb_addr` is verified 16-byte aligned and strictly inside
            // this endpoint's own Transfer Ring (`OFF_EP_TR + (pei - 2) * ring`).
            let trb_ptr = trb_addr as *const TransferTrb;
            let dplo = unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*trb_ptr).dplo)) };
            self.decode_slot_for_pei(pei, dplo as usize)
        } else {
            None
        };
        let mut verified_slot = None;
        if let Some(s) = raw_slot {
            let idx = s as usize;
            if pei == pei_of(NCM_DATA_EP_NUM, DIR_OUT)
                && idx < NCM_RX_SLOTS
                && self.rx_dma_owned[idx]
                && self.rx_slot_trb[idx] == trb_addr
            {
                self.rx_dma_owned[idx] = false;
                self.rx_slot_trb[idx] = 0;
                verified_slot = Some(s);
            } else if pei == pei_of(NCM_DATA_EP_NUM, DIR_IN)
                && idx < NCM_TX_SLOTS
                && self.tx_dma_owned[idx]
                && self.tx_slot_trb[idx] == trb_addr
            {
                self.tx_dma_owned[idx] = false;
                self.tx_slot_trb[idx] = 0;
                verified_slot = Some(s);
            } else if pei == pei_of(NCM_NOTIF_EP_NUM, DIR_IN)
                && idx < NCM_INTR_SLOTS
                && self.intr_dma_owned[idx]
                && self.intr_slot_trb[idx] == trb_addr
            {
                self.intr_dma_owned[idx] = false;
                self.intr_slot_trb[idx] = 0;
                verified_slot = Some(s);
            } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_IN)
                && idx == 0
                && self.acm_tx_dma_owned
                && self.acm_tx_trb == trb_addr
            {
                self.acm_tx_dma_owned = false;
                self.acm_tx_trb = 0;
                verified_slot = Some(0);
            } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_OUT)
                && idx == 0
                && self.acm_rx_dma_owned
                && self.acm_rx_trb == trb_addr
            {
                self.acm_rx_dma_owned = false;
                self.acm_rx_trb = 0;
                verified_slot = Some(0);
            }
        }
        Some(BackendEvent::XferError {
            pei: pei as u8,
            comp_code: comp_raw,
            slot: verified_slot,
        })
    }

    #[inline]
    fn ep0_buf_addr(&self) -> usize {
        self.ifram_base + OFF_EP0_BUF
    }

    #[inline]
    fn epcx_ptr(&self, pei: usize) -> *mut EpContext {
        assert!((2..PEI_COUNT).contains(&pei), "EPCX PEI out of range");
        (self.ifram_base + OFF_EPCX + (pei - 2) * size_of::<EpContext>()) as *mut EpContext
    }

    #[inline(always)]
    fn peek_event_ready(&self) -> bool {
        if !self.initialized {
            return false;
        }
        let ptr = (self.ifram_base
            + OFF_EVENT_RING
            + self.event_dq_idx * size_of::<EventTrb>()) as *const EventTrb;
        // SAFETY: `ptr` is 16-byte aligned inside our validated IFRAM1 Event Ring;
        // `addr_of!` avoids creating an intermediate reference to DMA memory.
        let dw3 = unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*ptr).dw3)) };
        ((dw3 & 1) != 0) == self.event_ccs
    }

    /// Execute the full silicon-verified Corigine USB 2.0 HS bring-up sequence:
    /// - Quiesce any active `boot1` controller state
    /// - Assert Dabao `PC13` (`EMS4000RSW`) SE0 LOW for 200 ms, then release
    /// - Apply 18-write PHY magic table -> Phase-1 `SOFT_RESET` -> 72-word dummy read
    /// - Phase-2 `SOFT_RESET` -> `DEVCONFIG` (HS/FS) -> `DCBAP` / `ERST` / `EventRing` / `INIT_EP0`
    /// - Start controller + issue initial `SET_ADDR(0)` + `STATUS_STAGE(IN, set_addr=1)` primer
    pub fn bringup(
        &mut self,
        max_speed: PortSpeed,
        enable_irq: bool,
        delay_ms: &mut impl FnMut(u32),
    ) -> Result<(), UdcError> {
        self.initialized = false;
        self.irq_enabled = enable_irq;
        unsafe { irqarray1_disable_usb() };
        self.ep_rings = [EpRingState::empty(); PEI_COUNT];

        // Quiesce controller if previously running (e.g. from boot1 or reinit)
        let cmd_quiesce = self.dev_read(REG_USBCMD)
            & !(USBCMD_INT_ENABLE | USBCMD_RUN_STOP | USBCMD_FORCE_TERMINATION);
        self.dev_write(REG_USBCMD, cmd_quiesce);
        dma_fence();
        let mut spins = 0u32;
        while (self.dev_read(REG_USBSTS) & USBSTS_CTL_HALTED) == 0 && spins < POLL_SPIN_LIMIT / 10 {
            spins += 1;
        }
        self.dev_write(REG_USBSTS, USBSTS_EINT | USBSTS_SYSTEM_ERR);
        self.uicr_write(REG_IMAN, IMAN_IP);
        dma_fence();

        // Mandatory Dabao PC13 hardware SE0 disconnect (200 ms) so host drops boot1 enumeration.
        // Helium #34 LOW-3: Disconnect bus + execute verified SOFT_RESET pulses strictly BEFORE
        // zeroing IFRAM1 DMA memory so a still-running prior controller can never DMA into zeroed RAM.
        unsafe { dabao_se0_assert() };
        delay_ms(200);
        unsafe { dabao_se0_release() };

        // --- Phase 1: 18-write PHY magic table + SOFT_RESET + 72-word dummy readback ---
        for &(offset, val) in &PHY_MAGIC_TABLE {
            unsafe { reg_write(CORIGINE_USB_BASE + offset, val) };
        }
        dma_fence();

        self.soft_reset_pulse(cmd_quiesce)?;

        let mut _sink = 0u32;
        for i in 0..RESET_DUMMY_READ_WORDS {
            _sink = _sink.wrapping_add(unsafe { reg_read(CORIGINE_USB_BASE + i * 4) });
        }
        core::hint::black_box(_sink);

        // --- Phase 2: second SOFT_RESET preserves PHY tuning while clearing UDC state ---
        self.soft_reset_pulse(cmd_quiesce)?;

        // Zero entire IFRAM1 DMA working set now that SE0 + both SOFT_RESET pulses completed.
        self.zero_ifram_region();

        // Configure max speed (default HS 480 Mbps: 0x80 | 0x03)
        let speed_bits = match max_speed {
            PortSpeed::FullSpeed => DEVCONFIG_MAX_SPEED_FS,
            _ => DEVCONFIG_MAX_SPEED_HS,
        };
        self.dev_write(REG_DEVCONFIG, DEVCONFIG_USB3_DISABLE_DEFAULT | speed_bits);

        let evt_cfg = EVENTCONFIG_CSC
            | EVENTCONFIG_PEC
            | EVENTCONFIG_PPC
            | EVENTCONFIG_PRC
            | EVENTCONFIG_PLC
            | EVENTCONFIG_CEC
            | EVENTCONFIG_INACTIVE_PLC
            | EVENTCONFIG_USB3_RESUME_NO_PLC
            | EVENTCONFIG_USB2_RESUME_NO_PLC
            | EVENTCONFIG_SETUP;
        self.dev_write(REG_EVENTCONFIG, evt_cfg);
        dma_fence();

        // Program ERST & Event Ring in IFRAM1
        let erst_addr = self.ifram_base + OFF_ERST;
        let evt_ring_addr = self.ifram_base + OFF_EVENT_RING;
        // SAFETY: `erst_addr` is 16-byte aligned inside our validated IFRAM1 DMA window.
        unsafe {
            ErstEntry::write_ptr(
                erst_addr as *mut ErstEntry,
                evt_ring_addr as u32,
                UDC_EVENT_RING_TRBS as u32,
            );
        }

        self.event_dq_idx = 0;
        self.event_ccs = true;
        self.event_trbs_since_erdp = 0;
        self.event_trbs_in_drain = 0;

        self.uicr_write(REG_ERSTSZ, 1);
        self.uicr_write(REG_ERSTBALO, erst_addr as u32);
        self.uicr_write(REG_ERSTBAHI, 0);
        self.uicr_write(REG_ERDPHI, 0);
        self.uicr_write(
            REG_ERDPLO,
            ((evt_ring_addr as u32) & ERDPLO_DQ_PTR_MASK) | ERDPLO_EHB,
        );
        self.uicr_write(REG_IMAN, IMAN_IE | IMAN_IP);
        self.uicr_write(REG_IMOD, 0);
        dma_fence();

        // Program DCBAP (64-byte aligned EPCX array)
        let epcx_addr = self.ifram_base + OFF_EPCX;
        self.dev_write(REG_DCBAPLO, (epcx_addr as u32) & 0xFFFF_FFC0);
        self.dev_write(REG_DCBAPHI, 0);
        dma_fence();

        // Initialize EP0 transfer ring (16 TRBs, last slot = LINK) + INIT_EP0
        self.init_ep0()?;

        // Disable USB3 U1/U2 and USB2 LPM
        self.dev_write(REG_U3PORTPMSC, 0);
        self.dev_write(REG_U2PORTPMSC, 0);
        dma_fence();

        // Start UDC controller
        let run_cmd = self.dev_read(REG_USBCMD)
            | USBCMD_SYS_ERR_ENABLE
            | USBCMD_INT_ENABLE
            | USBCMD_RUN_STOP;
        self.dev_write(REG_USBCMD, run_cmd);
        self.uicr_write(REG_IMAN, IMAN_IE);
        dma_fence();

        self.initialized = true;
        self.rx_dma_owned = [false; NCM_RX_SLOTS];
        self.tx_dma_owned = [false; NCM_TX_SLOTS];
        self.intr_dma_owned = [false; NCM_INTR_SLOTS];
        self.rx_slot_trb = [0; NCM_RX_SLOTS];
        self.tx_slot_trb = [0; NCM_TX_SLOTS];
        self.intr_slot_trb = [0; NCM_INTR_SLOTS];
        self.acm_tx_dma_owned = false;
        self.acm_rx_dma_owned = false;
        self.acm_tx_trb = 0;
        self.acm_rx_trb = 0;

        // Mandatory initial SET_ADDR(0) + STATUS_STAGE(IN, set_addr=1) primer
        if !self.ep0_set_address(0, 0) {
            self.initialized = false;
            return Err(UdcError::CommandFailed(0xFF));
        }

        if enable_irq {
            unsafe { irqarray1_enable_usb() };
        }
        Ok(())
    }

    /// Cleanly halt UDC, assert Dabao `PC13` SE0 LOW for 150 ms (left asserted),
    /// soft-reset controller, and zero all IFRAM1 DMA structures before rebooting to `boot1`.
    pub fn teardown_for_reboot(&mut self, delay_ms: &mut impl FnMut(u32)) {
        self.initialized = false;
        self.irq_enabled = false;
        self.event_trbs_since_erdp = 0;
        self.event_trbs_in_drain = 0;
        self.ep0_dq_idx = 0;
        self.ep_rings = [EpRingState::empty(); PEI_COUNT];
        self.rx_dma_owned = [false; NCM_RX_SLOTS];
        self.tx_dma_owned = [false; NCM_TX_SLOTS];
        self.intr_dma_owned = [false; NCM_INTR_SLOTS];
        self.rx_slot_trb = [0; NCM_RX_SLOTS];
        self.tx_slot_trb = [0; NCM_TX_SLOTS];
        self.intr_slot_trb = [0; NCM_INTR_SLOTS];
        self.acm_tx_dma_owned = false;
        self.acm_rx_dma_owned = false;
        self.acm_tx_trb = 0;
        self.acm_rx_trb = 0;

        #[cfg(target_arch = "riscv32")]
        {
            unsafe { irqarray1_disable_usb() };
            self.uicr_write(REG_IMAN, 0);

            let cmd = self.dev_read(REG_USBCMD)
                & !(USBCMD_INT_ENABLE | USBCMD_RUN_STOP | USBCMD_FORCE_TERMINATION);
            self.dev_write(REG_USBCMD, cmd);
            self.dev_write(REG_EVENTCONFIG, 0);
            dma_fence();

            let mut spins = 0u32;
            while (self.dev_read(REG_USBSTS) & USBSTS_CTL_HALTED) == 0
                && spins < POLL_SPIN_LIMIT / 10
            {
                spins += 1;
            }

            unsafe { dabao_se0_assert() };
            delay_ms(150);

            let _ = self.soft_reset_pulse(cmd);
            self.zero_ifram_region();
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            delay_ms(150);
        }
    }
    /// Unified compact `.sram_hot` Bulk OUT (`dir_in = false`) / Bulk IN (`dir_in = true`)
    /// `NTB16` TRB submission helper (`Elegance #5 R6`), eliminating duplicate `.sram_hot` code
    /// and preventing `submit_bulk_out` from inlining into `.text`.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    #[inline(never)]
    fn submit_slot_trb(&mut self, dir_in: bool, slot: usize, len: usize) -> bool {
        let (pei, max_slots, slot_bytes, ring_off) = if dir_in {
            (
                pei_of(NCM_DATA_EP_NUM, DIR_IN),
                NCM_TX_SLOTS,
                NCM_TX_SLOT_BYTES,
                OFF_TX_NTB_RING,
            )
        } else {
            (
                pei_of(NCM_DATA_EP_NUM, DIR_OUT),
                NCM_RX_SLOTS,
                NCM_RX_SLOT_BYTES,
                OFF_RX_NTB_RING,
            )
        };
        if !self.initialized
            || slot >= max_slots
            || len == 0
            || len > slot_bytes
            || !self.ep_rings[pei].enabled
            || self.ep_rings[pei].halted
            || self.ep_rings[pei].disable_failed
        {
            return false;
        }
        let already_owned = if dir_in {
            self.tx_dma_owned[slot]
        } else {
            self.rx_dma_owned[slot]
        };
        if already_owned {
            return false;
        }
        let buf_addr = self.ifram_base + ring_off + slot * slot_bytes;
        if !self.check_ptr(buf_addr, len) {
            return false;
        }
        let trb_addr = self.ep_rings[pei].enq_ptr();
        if dir_in {
            self.tx_slot_trb[slot] = trb_addr;
            self.tx_dma_owned[slot] = true;
        } else {
            self.rx_slot_trb[slot] = trb_addr;
            self.rx_dma_owned[slot] = true;
        }
        let ep = &mut self.ep_rings[pei];
        // Enforced errata: single NTB16 TRB, TD_SIZE=1, ISP=0, DIR=0, CHAIN=0, IOC=1, AZP=0.
        // Fence ordering (`Neon #39 Rank 9`): `write_bulk_normal_ptr` emits `dma_fence()`
        // strictly BEFORE writing TRB `dw3` (ordering all prior NTB16 payload/header stores and
        // `dplo`/`dphi`/`dw2` before publishing the `CYCLE` bit) AND emits `dma_fence()` AFTER
        // `dw3`; if `advance_enq()` wraps onto the Link TRB, `advance_enq_wrap()` also ends with
        // `dma_fence()`. `knock_doorbell_after_fence()` therefore writes `REG_DOORBELL` after a
        // guaranteed fence and follows it with a trailing `dma_fence()`.
        // SAFETY: `trb_addr` is a 16-byte-aligned idle TRB slot inside IFRAM1.
        unsafe {
            TransferTrb::write_bulk_normal_ptr(
                trb_addr as *mut TransferTrb,
                buf_addr as u32,
                len as u32,
                ep.pcs,
                true,
                false,
                false,
            );
            ep.advance_enq();
        }
        self.knock_doorbell_after_fence(pei as u32);
        true
    }

    /// Enqueue an EP0 Control Status Stage TRB and ring doorbell 0.
    ///
    /// Caller must have verified `self.initialized`, `self.ep_rings[0].enabled`, and ring capacity.
    fn ep0_push_status(&mut self, dir: bool, setup_tag: u8, set_addr: bool, stall: bool) {
        let ep0 = &mut self.ep_rings[0];
        // SAFETY: `ep0.enq_ptr()` is a 16-byte-aligned idle slot in the EP0 TRB ring in IFRAM1.
        unsafe {
            TransferTrb::write_control_status_ptr(
                ep0.enq_ptr() as *mut TransferTrb,
                dir,
                setup_tag,
                set_addr,
                stall,
                ep0.pcs,
            );
            ep0.advance_enq();
        }
        self.knock_doorbell(0);
    }

    /// Unified non-hot TRB submission helper for EP1 Interrupt IN and CDC-ACM Bulk IN/OUT.
    fn submit_simple_ep_trb(
        &mut self,
        pei: usize,
        buf_addr: usize,
        len: usize,
        max_len: usize,
        tx_data: Option<&[u8]>,
    ) -> Option<usize> {
        if !self.initialized
            || len == 0
            || len > max_len
            || !self.ep_rings[pei].enabled
            || self.ep_rings[pei].halted
            || self.ep_rings[pei].disable_failed
            || !self.check_ptr(buf_addr, len)
        {
            return None;
        }
        if let Some(data) = tx_data {
            // SAFETY: `buf_addr` is validated inside IFRAM1 for `data.len() == len` bytes.
            unsafe {
                dma_write_bytes(buf_addr as *mut u8, data);
            }
            dma_fence();
        }
        let ep = &mut self.ep_rings[pei];
        let trb_addr = ep.enq_ptr();
        // SAFETY: `trb_addr` is a 16-byte-aligned idle TRB slot inside IFRAM1.
        unsafe {
            TransferTrb::write_bulk_normal_ptr(
                trb_addr as *mut TransferTrb,
                buf_addr as u32,
                len as u32,
                ep.pcs,
                true,
                false,
                false,
            );
            ep.advance_enq();
        }
        self.knock_doorbell(pei as u32);
        Some(trb_addr)
    }

    /// Issue `CmdType::SetAddr` and enqueue the EP0 Status Stage TRB, returning `true` ONLY when
    /// the controller is initialized, EP0 has ring capacity, AND `issue_command` succeeds
    /// (`Helium #99 MED-2`).
    pub fn ep0_set_address(&mut self, addr: u8, setup_tag: u8) -> bool {
        if !self.initialized || !self.ep_rings[0].enabled || !self.ep0_has_capacity(1) {
            return false;
        }
        if self.issue_command(CmdType::SetAddr, addr as u32, 0).is_err() {
            return false;
        }
        self.ep0_push_status(DIR_IN, setup_tag, true, false);
        true
    }

    /// Returns `true` iff `ConfigEp` command finished (`CMDCTRL.ACTIVE == 0`) AND hardware
    /// confirms endpoint `one_hot` is neither enabled nor running (`Helium #105 MED-2`).
    #[inline]
    const fn config_ep_cleanup_quiescent(
        cmdctrl: u32,
        epenable: u32,
        eprunning: u32,
        one_hot: u32,
    ) -> bool {
        (cmdctrl & CMDCTRL_ACTIVE) == 0
            && (epenable & one_hot) == 0
            && (eprunning & one_hot) == 0
    }
}

impl UdcBackend for CorigineHwBackend {
    #[inline]
    fn is_initialized(&self) -> bool {
        self.initialized
    }

    fn ep0_set_address(&mut self, addr: u8, setup_tag: u8) {
        let _ = CorigineHwBackend::ep0_set_address(self, addr, setup_tag);
    }

    fn ep0_set_address_checked(&mut self, addr: u8, setup_tag: u8) -> bool {
        CorigineHwBackend::ep0_set_address(self, addr, setup_tag)
    }

    fn ep0_send(&mut self, data: &[u8], req_len: usize, setup_tag: u8) {
        if !self.initialized || !self.ep_rings[0].enabled {
            return;
        }
        let len = data.len().min(req_len).min(UDC_EP0_BUF_BYTES);
        if len == 0 {
            // Helium #34 LOW-4: Per USB 2.0 §8.5.3, a control transfer with no Data stage
            // (`wLength == 0` or empty payload) must emit `StatusStage(DIR_IN)`.
            self.ep0_ack_no_data(setup_tag);
            return;
        }
        if !self.ep0_has_capacity(2) {
            if self.ep0_has_capacity(1) {
                self.ep0_stall(DIR_IN, setup_tag);
            }
            return;
        }
        let buf_addr = self.ep0_buf_addr();
        // SAFETY: EP0 buffer is idle during SETUP handling and resides inside validated IFRAM1.
        unsafe {
            dma_write_bytes(buf_addr as *mut u8, &data[..len]);
        }
        dma_fence();
        // Append ZLP if device response is shorter than requested AND an exact multiple of EP0 MPS (64 B)
        let append_zlp = len < req_len && (len % 64) == 0;
        let ep0 = &mut self.ep_rings[0];
        // Mandatory erratum: ISP = 1 on EP0 DataStage!
        // SAFETY: `ep0.enq_ptr()` is a 16-byte-aligned idle slot in the EP0 TRB ring in IFRAM1.
        unsafe {
            TransferTrb::write_control_data_ptr(
                ep0.enq_ptr() as *mut TransferTrb,
                buf_addr as u32,
                len as u32,
                DIR_IN,
                setup_tag,
                ep0.pcs,
                true,
                append_zlp,
            );
            ep0.advance_enq();
        }
        self.ep0_push_status(DIR_OUT, setup_tag, false, false);
    }

    fn ep0_ack_no_data(&mut self, setup_tag: u8) {
        let _ = self.ep0_ack_no_data_checked(setup_tag);
    }

    fn ep0_ack_no_data_checked(&mut self, setup_tag: u8) -> bool {
        if !self.initialized || !self.ep_rings[0].enabled || !self.ep0_has_capacity(1) {
            return false;
        }
        self.ep0_push_status(DIR_IN, setup_tag, false, false);
        true
    }

    fn ep0_receive_bounded(&mut self, len: usize, setup_tag: u8) -> bool {
        let needed = if len > 0 { 2 } else { 1 };
        if !self.initialized
            || !self.ep_rings[0].enabled
            || len > UDC_EP0_BUF_BYTES
            || !self.ep0_has_capacity(needed)
        {
            return false;
        }
        let buf_addr = self.ep0_buf_addr() as u32;
        if len > 0 {
            let ep0 = &mut self.ep_rings[0];
            // SAFETY: `ep0.enq_ptr()` is a 16-byte-aligned idle slot in the EP0 TRB ring in IFRAM1.
            unsafe {
                TransferTrb::write_control_data_ptr(
                    ep0.enq_ptr() as *mut TransferTrb,
                    buf_addr,
                    len as u32,
                    DIR_OUT,
                    setup_tag,
                    ep0.pcs,
                    true,
                    false,
                );
                ep0.advance_enq();
            }
        }
        // NOTE: set_addr MUST be false (avoids xous-core driver.rs:1928 bug!)
        self.ep0_push_status(DIR_IN, setup_tag, false, false);
        true
    }

    fn ep0_stall(&mut self, dir_out: bool, setup_tag: u8) {
        if !self.initialized || !self.ep_rings[0].enabled || !self.ep0_has_capacity(1) {
            return;
        }
        self.ep0_push_status(dir_out, setup_tag, false, true);
    }

    fn ep_enable(
        &mut self,
        ep_num: u8,
        dir: bool,
        mps: u16,
        ep_type: EpType,
        interval: u8,
    ) -> Result<(), UdcError> {
        if !self.initialized {
            return Err(UdcError::CommandFailed(0xFD));
        }
        let pei = pei_of(ep_num, dir);
        if !(2..PEI_COUNT).contains(&pei) {
            return Err(UdcError::CommandFailed(0xFE));
        }
        // Helium #105 MED-2: Fail closed if a prior disable/enable left this endpoint indeterminate
        // or if hardware still reports EPENABLE or EPRUNNING active for `pei`.
        if self.ep_rings[pei].disable_failed {
            return Err(UdcError::EpStopTimeout);
        }
        if self.ep_rings[pei].enabled {
            return Err(UdcError::EpAlreadyEnabled);
        }
        let one_hot = 1u32 << pei;
        if (self.dev_read(REG_EPENABLE) & one_hot) != 0
            || (self.dev_read(REG_EPRUNNING) & one_hot) != 0
        {
            self.ep_rings[pei].enabled = true;
            self.ep_rings[pei].disable_failed = true;
            return Err(UdcError::EpAlreadyEnabled);
        }

        let ring_addr = self.ifram_base + OFF_EP_TR + (pei - 2) * UDC_EP_TR_RING_BYTES;
        if !self.check_ptr(ring_addr, UDC_EP_TR_RING_BYTES) {
            return Err(UdcError::InvalidIframRegion);
        }

        let ring_base = ring_addr as *mut TransferTrb;
        // SAFETY: `ring_base` points to `UDC_EP_TR_TRBS` 16-byte-aligned TRB slots in IFRAM1.
        unsafe {
            for i in 0..UDC_EP_TR_TRBS {
                TransferTrb::zeroize_ptr(ring_base.add(i));
            }
            TransferTrb::write_link_ptr(
                ring_base.add(UDC_EP_TR_TRBS - 1),
                ring_addr as u32,
                true,
                false,
            );
        }

        // Leave `enabled = false` until BOTH `ConfigEp` succeeds AND `EPENABLE` asserts!
        self.ep_rings[pei] = EpRingState {
            base_addr: ring_addr,
            trb_count: UDC_EP_TR_TRBS,
            enq_idx: 0,
            pcs: true,
            enabled: false,
            halted: false,
            disable_failed: false,
        };

        // EPCX[pei - 2] with mandatory MAX_BURST = 15
        // SAFETY: `epcx_ptr(pei)` is a 16-byte-aligned EPCX slot inside validated IFRAM1.
        unsafe {
            EpContext::write_config_ptr(
                self.epcx_ptr(pei),
                ep_num,
                ep_type,
                mps,
                interval,
                ring_addr as u32,
                true,
            );
        }

        if let Err(err) = self.issue_command(CmdType::ConfigEp, one_hot, 0) {
            if Self::config_ep_cleanup_quiescent(
                self.dev_read(REG_CMDCTRL),
                self.dev_read(REG_EPENABLE),
                self.dev_read(REG_EPRUNNING),
                one_hot,
            ) {
                // SAFETY: Confirmed `CMDCTRL.ACTIVE == 0` and endpoint is neither enabled nor
                // running; EPCX slot is quiescent (`Helium #105 MED-2`).
                unsafe { EpContext::zeroize_ptr(self.epcx_ptr(pei)) };
                self.ep_rings[pei].enabled = false;
            } else {
                // Helium #105 MED-2: Command still active or EP enabled/running — hardware may
                // still read EPCX/ring! Leave `enabled = true` and latch `disable_failed = true`.
                self.ep_rings[pei].enabled = true;
                self.ep_rings[pei].disable_failed = true;
            }
            return Err(err);
        }

        // Mandatory bounded poll for EPENABLE bit before returning to EP0 status stage
        let mut spins = 0u32;
        while (self.dev_read(REG_EPENABLE) & one_hot) == 0 {
            spins += 1;
            if spins >= POLL_SPIN_LIMIT {
                if Self::config_ep_cleanup_quiescent(
                    self.dev_read(REG_CMDCTRL),
                    self.dev_read(REG_EPENABLE),
                    self.dev_read(REG_EPRUNNING),
                    one_hot,
                ) {
                    // SAFETY: Confirmed `CMDCTRL.ACTIVE == 0` and endpoint is neither enabled nor
                    // running; EPCX slot is quiescent (`Helium #105 MED-2`).
                    unsafe { EpContext::zeroize_ptr(self.epcx_ptr(pei)) };
                    self.ep_rings[pei].enabled = false;
                } else {
                    // Helium #105 MED-2: Command still active or EP enabled/running — keep
                    // `enabled = true` and latch `disable_failed = true`!
                    self.ep_rings[pei].enabled = true;
                    self.ep_rings[pei].disable_failed = true;
                }
                return Err(UdcError::EpEnableTimeout);
            }
        }
        self.ep_rings[pei].enabled = true;
        Ok(())
    }

    /// Cleanly close a non-EP0 endpoint: check `EPRUNNING` -> `StopEp` -> confirm `EPRUNNING == 0`
    /// -> zero entire EPCX entry -> W1-to-disable `EPENABLE` -> release DMA ownership.
    /// **NEVER issues `RESET_EP`!** If hardware fails to stop, returns `Err` WITHOUT clearing
    /// `EPCX`, `enabled`, or `*_dma_owned` so CPU can never alias live hardware DMA.
    fn ep_disable(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError> {
        let pei = pei_of(ep_num, dir);
        if !self.initialized || !(2..PEI_COUNT).contains(&pei) || !self.ep_rings[pei].enabled {
            return Ok(());
        }
        let one_hot = 1u32 << pei;
        if (self.dev_read(REG_EPRUNNING) & one_hot) != 0 {
            let cmd_res = self.issue_command(CmdType::StopEp, one_hot, 0);
            let mut spins = 0u32;
            while (self.dev_read(REG_EPRUNNING) & one_hot) != 0 {
                spins += 1;
                if spins >= POLL_SPIN_LIMIT {
                    self.ep_rings[pei].disable_failed = true;
                    return Err(cmd_res.err().unwrap_or(UdcError::EpStopTimeout));
                }
            }
        }
        if (self.dev_read(REG_EPRUNNING) & one_hot) != 0 {
            self.ep_rings[pei].disable_failed = true;
            return Err(UdcError::EpStopTimeout);
        }
        // Confirmed `(EPRUNNING & one_hot) == 0`: hardware DMA on this endpoint is quiescent.
        // SAFETY: `epcx_ptr(pei)` is a 16-byte-aligned EPCX slot inside validated IFRAM1.
        unsafe { EpContext::zeroize_ptr(self.epcx_ptr(pei)) };
        // EPENABLE is write-1-to-disable on this Corigine UDC
        self.dev_write(REG_EPENABLE, one_hot);
        dma_fence();

        self.ep_rings[pei].enabled = false;
        self.ep_rings[pei].halted = false;
        self.ep_rings[pei].disable_failed = false;
        self.ep_rings[pei].enq_idx = 0;
        self.ep_rings[pei].pcs = true;
        if pei == pei_of(NCM_DATA_EP_NUM, DIR_OUT) {
            self.rx_dma_owned = [false; NCM_RX_SLOTS];
            self.rx_slot_trb = [0; NCM_RX_SLOTS];
        } else if pei == pei_of(NCM_DATA_EP_NUM, DIR_IN) {
            self.tx_dma_owned = [false; NCM_TX_SLOTS];
            self.tx_slot_trb = [0; NCM_TX_SLOTS];
        } else if pei == pei_of(NCM_NOTIF_EP_NUM, DIR_IN) {
            self.intr_dma_owned = [false; NCM_INTR_SLOTS];
            self.intr_slot_trb = [0; NCM_INTR_SLOTS];
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_IN) {
            self.acm_tx_dma_owned = false;
            self.acm_tx_trb = 0;
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_OUT) {
            self.acm_rx_dma_owned = false;
            self.acm_rx_trb = 0;
        }
        Ok(())
    }

    fn ep_halt(&mut self, ep_num: u8, dir: bool, setup_tag: u8) -> Result<(), UdcError> {
        if !self.initialized {
            return Err(UdcError::CommandFailed(0xFD));
        }
        if ep_num == 0 {
            self.ep0_stall(dir, setup_tag);
            return Ok(());
        }
        let pei = pei_of(ep_num, dir);
        if !(2..PEI_COUNT).contains(&pei) || !self.ep_rings[pei].enabled {
            return Err(UdcError::CommandFailed(0xFE));
        }
        // Helium #41 LOW-01: Refuse to issue SetHalt on an endpoint whose prior ep_disable failed.
        if self.ep_rings[pei].disable_failed {
            return Err(UdcError::EpStopTimeout);
        }
        let one_hot = 1u32 << pei;
        self.issue_command(CmdType::SetHalt, one_hot, 0)?;
        let mut spins = 0u32;
        while (self.dev_read(REG_EPRUNNING) & one_hot) != 0 {
            spins += 1;
            if spins >= POLL_SPIN_LIMIT {
                return Err(UdcError::EpStopTimeout);
            }
        }
        self.ep_rings[pei].halted = true;
        Ok(())
    }

    fn ep_unhalt(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError> {
        let pei = pei_of(ep_num, dir);
        if !self.initialized || !(2..PEI_COUNT).contains(&pei) || !self.ep_rings[pei].enabled {
            return Ok(());
        }
        if self.ep_rings[pei].disable_failed {
            return Err(UdcError::EpStopTimeout);
        }
        let one_hot = 1u32 << pei;
        // Confirm endpoint DMA is quiescent (`EPRUNNING == 0`) before advancing `dq_ptr`
        // and reclaiming skipped DMA slot ownership (handles `CLEAR_FEATURE(HALT)` on both
        // halted and non-halted endpoints per USB 2.0 §9.4.5).
        if (self.dev_read(REG_EPRUNNING) & one_hot) != 0 {
            let cmd_res = self.issue_command(CmdType::StopEp, one_hot, 0);
            let mut spins = 0u32;
            while (self.dev_read(REG_EPRUNNING) & one_hot) != 0 {
                spins += 1;
                if spins >= POLL_SPIN_LIMIT {
                    return Err(cmd_res.err().unwrap_or(UdcError::EpStopTimeout));
                }
            }
        }
        if (self.dev_read(REG_EPRUNNING) & one_hot) != 0 {
            return Err(UdcError::EpStopTimeout);
        }

        // While confirmed stopped (`EPRUNNING == 0`) & halted: write EPCX DQ pointer ->
        // SetTrDqPtr -> ResetSeqNum -> ClearHalt. Only AFTER all hardware commands succeed
        // may we release skipped DMA ownership and clear `halted = false`.
        let dq_ptr = self.ep_rings[pei].enq_ptr() as u32;
        let dcs = self.ep_rings[pei].pcs;
        // SAFETY: `epcx_ptr(pei)` is a 16-byte-aligned EPCX slot inside validated IFRAM1.
        unsafe { EpContext::write_dq_ptr(self.epcx_ptr(pei), dq_ptr, dcs) };
        self.issue_command(CmdType::SetTrDqPtr, one_hot, 0)?;
        self.issue_command(CmdType::ResetSeqNum, one_hot, 0)?;
        self.issue_command(CmdType::ClearHalt, one_hot, 0)?;

        // Reclaim all skipped TRB DMA slots for this endpoint (they will not emit completions
        // now that hardware's dequeue pointer is confirmed at `enq_ptr`).
        if pei == pei_of(NCM_DATA_EP_NUM, DIR_OUT) {
            self.rx_dma_owned = [false; NCM_RX_SLOTS];
            self.rx_slot_trb = [0; NCM_RX_SLOTS];
        } else if pei == pei_of(NCM_DATA_EP_NUM, DIR_IN) {
            self.tx_dma_owned = [false; NCM_TX_SLOTS];
            self.tx_slot_trb = [0; NCM_TX_SLOTS];
        } else if pei == pei_of(NCM_NOTIF_EP_NUM, DIR_IN) {
            self.intr_dma_owned = [false; NCM_INTR_SLOTS];
            self.intr_slot_trb = [0; NCM_INTR_SLOTS];
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_IN) {
            self.acm_tx_dma_owned = false;
            self.acm_tx_trb = 0;
        } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_OUT) {
            self.acm_rx_dma_owned = false;
            self.acm_rx_trb = 0;
        }
        self.ep_rings[pei].halted = false;
        // NOTE: Do NOT knock `DOORBELL` here — `dq_ptr == enq_ptr`, so 0 TRBs are queued!
        // Doorbell is rung only when a real TRB is submitted (e.g., when `CorigineNcm` re-arms RX).
        Ok(())
    }

    #[inline(always)]
    fn ep_is_halted(&self, ep_num: u8, dir: bool) -> bool {
        let pei = pei_of(ep_num, dir);
        pei < PEI_COUNT && self.ep_rings[pei].halted
    }

    #[inline(always)]
    fn ep_is_enabled(&self, ep_num: u8, dir: bool) -> bool {
        let pei = pei_of(ep_num, dir);
        pei < PEI_COUNT && self.ep_rings[pei].enabled
    }

    fn submit_intr_in(&mut self, slot: usize, data: &[u8]) -> bool {
        if slot >= NCM_INTR_SLOTS || self.intr_dma_owned[slot] {
            return false;
        }
        let pei = pei_of(NCM_NOTIF_EP_NUM, DIR_IN);
        let buf_addr = self.ifram_base + OFF_EP1_INTR_BUF + slot * NCM_INTR_SLOT_BYTES;
        let Some(trb_addr) =
            self.submit_simple_ep_trb(pei, buf_addr, data.len(), NCM_INTR_SLOT_BYTES, Some(data))
        else {
            return false;
        };
        self.intr_slot_trb[slot] = trb_addr;
        self.intr_dma_owned[slot] = true;
        true
    }

    #[inline(always)]
    fn submit_bulk_out(&mut self, slot: usize, len: usize) -> bool {
        self.submit_slot_trb(false, slot, len)
    }

    #[inline(always)]
    fn submit_bulk_in(&mut self, slot: usize, len: usize) -> bool {
        self.submit_slot_trb(true, slot, len)
    }

    fn submit_acm_tx(&mut self, data: &[u8]) -> bool {
        if self.acm_tx_dma_owned {
            return false;
        }
        let pei = pei_of(ACM_DATA_EP_NUM, DIR_IN);
        let buf_addr = self.ifram_base + OFF_ACM_TX_BUF;
        let Some(trb_addr) =
            self.submit_simple_ep_trb(pei, buf_addr, data.len(), ACM_TX_BUF_BYTES, Some(data))
        else {
            return false;
        };
        self.acm_tx_trb = trb_addr;
        self.acm_tx_dma_owned = true;
        true
    }

    fn submit_acm_rx(&mut self, len: usize) -> bool {
        if self.acm_rx_dma_owned {
            return false;
        }
        let pei = pei_of(ACM_DATA_EP_NUM, DIR_OUT);
        let buf_addr = self.ifram_base + OFF_ACM_RX_BUF;
        let Some(trb_addr) =
            self.submit_simple_ep_trb(pei, buf_addr, len, ACM_RX_BUF_BYTES, None)
        else {
            return false;
        };
        self.acm_rx_trb = trb_addr;
        self.acm_rx_dma_owned = true;
        true
    }

    #[inline]
    fn rx_slot_read(&self, slot: usize, offset: usize, dst: &mut [u8]) -> bool {
        if !self.initialized || slot >= NCM_RX_SLOTS || self.rx_dma_owned[slot] {
            return false;
        }
        let Some(end) = offset.checked_add(dst.len()) else {
            return false;
        };
        if end > NCM_RX_SLOT_BYTES {
            return false;
        }
        dma_fence();
        let addr = self.ifram_base + OFF_RX_NTB_RING + slot * NCM_RX_SLOT_BYTES + offset;
        // SAFETY: `self.initialized`, `slot < NCM_RX_SLOTS`, `!rx_dma_owned[slot]`,
        // `offset + dst.len() <= NCM_RX_SLOT_BYTES`, and volatile 32-bit word copy avoids
        // aliasing Rust references over uncached IFRAM1 DMA memory.
        unsafe {
            fast_dma_read_bytes(addr as *const u8, dst);
        }
        true
    }

    #[inline]
    fn rx_slot_parse(&self, slot: usize, actual_len: usize) -> Result<ParsedNtb16, NtbError> {
        let mut out = ParsedNtb16::empty();
        self.rx_slot_parse_into(slot, actual_len, &mut out)?;
        Ok(out)
    }

    #[inline(always)]
    fn rx_slot_parse_into(
        &self,
        slot: usize,
        actual_len: usize,
        out: &mut ParsedNtb16,
    ) -> Result<(), NtbError> {
        out.clear();
        if !self.initialized || slot >= NCM_RX_SLOTS || self.rx_dma_owned[slot] {
            return Err(NtbError::BufferTooSmall);
        }
        dma_fence();
        let addr = self.ifram_base + OFF_RX_NTB_RING + slot * NCM_RX_SLOT_BYTES;
        let len = actual_len.min(NCM_RX_SLOT_BYTES);
        // SAFETY: `self.initialized`, `slot < NCM_RX_SLOTS`, `!rx_dma_owned[slot]`,
        // `addr` is 4B-aligned (`ifram_base` is 64B-aligned, `OFF_RX_NTB_RING` & `NCM_RX_SLOT_BYTES` are 4B-aligned).
        unsafe { ParsedNtb16::parse_into_ptr_aligned(out, addr as *const u8, len) }
    }

    #[inline]
    fn tx_slot_push_frame(
        &mut self,
        slot: usize,
        builder: &mut Ntb16Builder,
        frame: &[u8],
    ) -> Result<(), NtbError> {
        if !self.initialized || slot >= NCM_TX_SLOTS || self.tx_dma_owned[slot] {
            return Err(NtbError::BufferTooSmall);
        }
        // `Building` slots are exclusively CPU-owned until TRB submission; `submit_slot_trb`
        // executes `dma_fence()` strictly before publishing TRB `dw3` and ringing the doorbell.
        let addr = self.ifram_base + OFF_TX_NTB_RING + slot * NCM_TX_SLOT_BYTES;
        // SAFETY: `self.initialized`, `slot < NCM_TX_SLOTS`, `!tx_dma_owned[slot]`,
        // `addr` is 4B-aligned (`ifram_base` is 64B-aligned, `OFF_TX_NTB_RING` & `NCM_TX_SLOT_BYTES` are 4B-aligned).
        unsafe { builder.push_frame_ptr_aligned(addr as *mut u8, NCM_TX_SLOT_BYTES, frame) }
    }

    #[inline(always)]
    fn tx_slot_push_tcp_direct(
        &mut self,
        slot: usize,
        builder: &mut Ntb16Builder,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<bool, NtbError> {
        if !self.initialized || slot >= NCM_TX_SLOTS || self.tx_dma_owned[slot] {
            return Err(NtbError::BufferTooSmall);
        }
        // `Building` slots are exclusively CPU-owned until TRB submission; `submit_slot_trb`
        // executes `dma_fence()` strictly before publishing TRB `dw3` and ringing the doorbell.
        let addr = self.ifram_base + OFF_TX_NTB_RING + slot * NCM_TX_SLOT_BYTES;
        // SAFETY: `self.initialized`, `slot < NCM_TX_SLOTS`, `!tx_dma_owned[slot]`,
        // `addr` is 4B-aligned (`ifram_base` is 64B-aligned, `OFF_TX_NTB_RING` & `NCM_TX_SLOT_BYTES` are 4B-aligned).
        unsafe {
            builder.push_tcp_direct_ptr_aligned(
                addr as *mut u8,
                NCM_TX_SLOT_BYTES,
                frame_len,
                hdr_words,
                tcp_partial_sum,
                p1,
                p2,
            )?;
        }
        Ok(true)
    }

    #[inline(always)]
    fn tx_slot_finish(
        &mut self,
        slot: usize,
        builder: &mut Ntb16Builder,
        seq: u16,
        mps: usize,
    ) -> Result<usize, NtbError> {
        if !self.initialized || slot >= NCM_TX_SLOTS || self.tx_dma_owned[slot] {
            return Err(NtbError::BufferTooSmall);
        }
        // `Building` slots are exclusively CPU-owned until TRB submission; `submit_slot_trb`
        // executes `dma_fence()` strictly before publishing TRB `dw3` and ringing the doorbell.
        let addr = self.ifram_base + OFF_TX_NTB_RING + slot * NCM_TX_SLOT_BYTES;
        // SAFETY: `self.initialized`, `slot < NCM_TX_SLOTS`, `!tx_dma_owned[slot]`,
        // `addr` is 4B-aligned (`ifram_base` is 64B-aligned, `OFF_TX_NTB_RING` & `NCM_TX_SLOT_BYTES` are 4B-aligned).
        unsafe { builder.finish_ptr_aligned(addr as *mut u8, NCM_TX_SLOT_BYTES, seq, mps) }
    }

    fn begin_event_drain(&mut self, from_irq: bool) -> bool {
        if !self.initialized {
            return false;
        }
        // Fast idle poll path (pure polling mode, `!from_irq && !self.irq_enabled`):
        // Check the Event Ring cycle bit in IFRAM1 FIRST (1 `lw` = ~25 cycles) and skip
        // uncached `REG_USBSTS` MMIO reads (~30 cycles) on 63/64 idle polls while still
        // sampling `USBSTS.SYSTEM_ERR` every 64th poll.
        if !from_irq && !self.irq_enabled && !self.peek_event_ready() {
            self.idle_err_check_ctr = self.idle_err_check_ctr.wrapping_add(1);
            if (self.idle_err_check_ctr & 0x3F) != 0 {
                return false;
            }
        }
        let status = self.dev_read(REG_USBSTS);
        if (status & USBSTS_SYSTEM_ERR) != 0 {
            self.system_errors = self.system_errors.wrapping_add(1);
            self.dev_write(REG_USBSTS, USBSTS_SYSTEM_ERR);
            dma_fence();
            // Do NOT return early: still check `EINT` / `peek_event_ready()` so co-pending events are never dropped!
        }
        if !from_irq && (status & USBSTS_EINT) == 0 && !self.peek_event_ready() {
            return false;
        }
        if (status & USBSTS_EINT) != 0 {
            self.dev_write(REG_USBSTS, USBSTS_EINT);
        }
        // IMAN only defines writable bits [1:0] (`IE | IP`); direct write avoids an extra MMIO read.
        self.uicr_write(REG_IMAN, IMAN_IP | IMAN_IE);
        dma_fence();
        self.event_trbs_in_drain = 0;
        true
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    #[inline(never)]
    fn pop_event(&mut self) -> Option<BackendEvent> {
        const MAX_RAW_TRBS_PER_DRAIN: usize = UDC_EVENT_RING_TRBS * 2;
        const ERDP_FLUSH_STRIDE: usize = UDC_EVENT_RING_TRBS / 2;

        if !self.initialized {
            return None;
        }
        // Helium #46 MED-NCM-02 + Helium #49 NCM-R2-02/03: Enforce a single 128 raw-TRB budget
        // across the entire drain call and commit `ERDP` every 32 raw Event TRBs (skipped or
        // emitted) and on exit whenever `event_trbs_since_erdp > 0`.
        while self.event_trbs_in_drain < MAX_RAW_TRBS_PER_DRAIN {
            let evt_addr =
                self.ifram_base + OFF_EVENT_RING + self.event_dq_idx * size_of::<EventTrb>();
            if !self.check_ptr(evt_addr, size_of::<EventTrb>()) {
                if self.event_trbs_since_erdp > 0 {
                    self.flush_erdp();
                }
                return None;
            }
            // Check `dw3` cycle bit FIRST before fencing or reading `dw0..dw2` from uncached IFRAM1
            // (saves 3 uncached IFRAM1 reads + 1 `dma_fence()` on every drain-loop exit!).
            let evt_ptr = evt_addr as *const EventTrb;
            let dw3 = unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*evt_ptr).dw3)) };
            if ((dw3 & 1) != 0) != self.event_ccs {
                if self.event_trbs_since_erdp > 0 {
                    self.flush_erdp();
                }
                return None;
            }
            dma_fence();

            self.event_dq_idx += 1;
            if self.event_dq_idx >= UDC_EVENT_RING_TRBS {
                self.event_dq_idx = 0;
                self.event_ccs = !self.event_ccs;
            }
            self.event_trbs_in_drain += 1;
            self.event_trbs_since_erdp += 1;

            let trb_type = TrbType::from_raw((dw3 >> 10) & 0x3F);
            let out = match trb_type {
                TrbType::EventPortStatusChange => self.handle_port_status_event(),
                TrbType::SetupPkt => Some(Self::handle_setup_pkt_event(evt_ptr, dw3)),
                TrbType::EventTransfer => {
                    // Only `dw0` (TRB ptr) and `dw2` (status/residual) are needed; skip `dw1`!
                    let dw0 =
                        unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*evt_ptr).dw0)) };
                    let dw2 =
                        unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*evt_ptr).dw2)) };
                    let pei = ((dw3 >> 16) & 0x1F) as usize;
                    let comp_raw = ((dw2 >> 24) & 0xFF) as u8;
                    let comp = CompletionCode::from_raw(comp_raw as u32);
                    let residual = (dw2 & TRB_DW2_LEN_MASK) as usize;

                    if pei <= 1 {
                        self.handle_ep0_transfer_event(dw0, residual, comp, pei)
                    } else if pei < PEI_COUNT {
                        let trb_addr = dw0 as usize;
                        let trb_valid = self.check_trb_ptr(trb_addr, pei);
                        if !matches!(comp, CompletionCode::Success | CompletionCode::ShortPacket) {
                            self.handle_non_ep0_xfer_error(pei, trb_addr, trb_valid, comp_raw)
                        } else if trb_valid {
                            // SAFETY: `trb_addr` is verified 16-byte aligned and strictly inside
                            // this endpoint's own Transfer Ring (`OFF_EP_TR + (pei - 2) * ring`).
                            // Read ONLY `dplo` and `dw2` (skip unused `dphi` & `dw3` -> saves 2 IFRAM1 reads!).
                            let trb_ptr = trb_addr as *const TransferTrb;
                            let buf_addr = unsafe {
                                core::ptr::read_volatile(core::ptr::addr_of!((*trb_ptr).dplo))
                            } as usize;
                            let trb_dw2 = unsafe {
                                core::ptr::read_volatile(core::ptr::addr_of!((*trb_ptr).dw2))
                            };
                            let req_len = (trb_dw2 & TRB_DW2_LEN_MASK) as usize;
                            let actual_len = req_len.saturating_sub(residual);

                            let mut parsed_evt = None;
                            if let Some(slot) = self.decode_slot_for_pei(pei, buf_addr) {
                                let idx = slot as usize;
                                if pei == pei_of(NCM_DATA_EP_NUM, DIR_OUT) {
                                    if idx < NCM_RX_SLOTS
                                        && self.rx_dma_owned[idx]
                                        && self.rx_slot_trb[idx] == trb_addr
                                    {
                                        self.rx_dma_owned[idx] = false;
                                        self.rx_slot_trb[idx] = 0;
                                        dma_fence();
                                        parsed_evt = Some(BackendEvent::BulkOutComplete {
                                            slot,
                                            actual_len,
                                            residual: residual as u32,
                                            comp_code: comp_raw,
                                        });
                                    }
                                } else if pei == pei_of(NCM_DATA_EP_NUM, DIR_IN) {
                                    if idx < NCM_TX_SLOTS
                                        && self.tx_dma_owned[idx]
                                        && self.tx_slot_trb[idx] == trb_addr
                                    {
                                        self.tx_dma_owned[idx] = false;
                                        self.tx_slot_trb[idx] = 0;
                                        parsed_evt = Some(BackendEvent::BulkInComplete {
                                            slot,
                                            actual_len,
                                        });
                                    }
                                } else if pei == pei_of(NCM_NOTIF_EP_NUM, DIR_IN)
                                    && idx < NCM_INTR_SLOTS
                                    && self.intr_dma_owned[idx]
                                    && self.intr_slot_trb[idx] == trb_addr
                                {
                                    self.intr_dma_owned[idx] = false;
                                    self.intr_slot_trb[idx] = 0;
                                    parsed_evt = Some(BackendEvent::IntrInComplete { slot });
                                } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_IN)
                                    && idx == 0
                                    && self.acm_tx_dma_owned
                                    && self.acm_tx_trb == trb_addr
                                {
                                    self.acm_tx_dma_owned = false;
                                    self.acm_tx_trb = 0;
                                    parsed_evt = Some(BackendEvent::AcmTxComplete { actual_len });
                                } else if pei == pei_of(ACM_DATA_EP_NUM, DIR_OUT)
                                    && idx == 0
                                    && self.acm_rx_dma_owned
                                    && self.acm_rx_trb == trb_addr
                                {
                                    self.acm_rx_dma_owned = false;
                                    self.acm_rx_trb = 0;
                                    parsed_evt = Some(BackendEvent::AcmRxComplete { actual_len });
                                }
                            }
                            parsed_evt
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                TrbType::EventCmdCompletion | TrbType::EventMfindexWrap | _ => None,
            };

            if self.event_trbs_since_erdp >= ERDP_FLUSH_STRIDE {
                self.flush_erdp();
            }
            if out.is_some() {
                return out;
            }
        }
        if self.event_trbs_since_erdp > 0 {
            self.flush_erdp();
        }
        None
    }

    fn commit_erdp(&mut self) {
        if self.initialized && self.event_trbs_since_erdp > 0 {
            self.flush_erdp();
        }
    }

    #[inline(always)]
    fn drain_budget_exhausted(&self) -> bool {
        self.event_trbs_in_drain >= UDC_EVENT_RING_TRBS * 2
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    fn commit_erdp_and_check_more(&mut self) -> bool {
        if !self.initialized {
            return false;
        }
        self.flush_erdp();

        if !self.peek_event_ready() {
            return false;
        }
        // Helium #51 LOW-02: When the per-drain budget is already exhausted, keep `USBSTS_EINT`
        // and `IMAN_IP` asserted so remaining Event TRBs trigger immediate follow-up service.
        if !self.drain_budget_exhausted() {
            if (self.dev_read(REG_USBSTS) & USBSTS_EINT) != 0 {
                self.dev_write(REG_USBSTS, USBSTS_EINT);
            }
            self.uicr_write(REG_IMAN, IMAN_IP | IMAN_IE);
            dma_fence();
        }
        true
    }

    fn finish_event_drain(&mut self) {
        if self.initialized && self.irq_enabled {
            unsafe { irqarray1_ack_usb() };
        }
    }

    fn hw_ep_regs(&self) -> (u32, u32) {
        if !self.initialized {
            return (0, 0);
        }
        (self.dev_read(REG_EPENABLE), self.dev_read(REG_EPRUNNING))
    }
}

// ---------------------------------------------------------------------------
// CDC-NCM 1.0 Protocol Engine & 4×8 KiB RX/TX Ring State Machine
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ep0PendingOut {
    None,
    SetNtbInputSize { expected_len: u8, setup_tag: u8 },
    SetLineCoding { setup_tag: u8 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RxSlotState {
    Free,
    Armed,
    Ready { next_idx: u8 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TxSlotState {
    Free,
    Building,
    InFlight,
}

/// Complete USB 2.0 High-Speed `CDC-NCM 1.0` (`NTB16`) driver for Baochip-1x Corigine UDC,
/// directly implementing [`bao_traits::NetDevice`].
pub struct CorigineNcm<B: UdcBackend = CorigineHwBackend> {
    backend: B,

    state: UsbDeviceState,
    speed: PortSpeed,
    data_if_alt: u8,
    link_up: bool,
    ep0_pending_out: Ep0PendingOut,

    /// Negotiated NTB16 TX parameters (`GET/SET_NTB_INPUT_SIZE`).
    ntb_in_max_size: u32,
    ntb_in_max_datagrams: u16,
    /// Stored host Ethernet packet filter bitmap (`SET_ETHERNET_PACKET_FILTER`).
    eth_packet_filter: u16,

    /// Baochip L2 MAC (`NetDevice::mac_addr()`) and distinct host `bao0` MAC (`iMACAddress`).
    device_mac: [u8; 6],
    host_mac: [u8; 6],

    /// Optional custom ASCII USB serial string (up to 32 chars).
    serial_buf: [u8; 32],
    serial_len: u8,

    /// 4 × 8 KiB RX `NTB16` ring slot states + pre-allocated in-place parse metadata + strict FIFO ready queue.
    rx_slots: [RxSlotState; NCM_RX_SLOTS],
    rx_parsed: [ParsedNtb16; NCM_RX_SLOTS],
    ready_rx_fifo: [u8; NCM_RX_SLOTS],
    ready_rx_head: usize,
    ready_rx_len: usize,
    rx_armed_count: u8,
    /// Deferred RX arm flag (`Helium #46 MED-NCM-01`): set by `enable_data_endpoints()` /
    /// `reclaim_unhalted_ep()` and executed only after `drain_backend_events()` finishes
    /// draining all pre-`StopEp` stale events from the Event Ring.
    pending_rx_arm: bool,
    /// Deferred TX flush flag (`Helium #49 NCM-R2-04`): set by `reclaim_unhalted_ep()` for
    /// EP2 IN and executed only after `drain_backend_events()` finishes draining stale events.
    pending_tx_flush: bool,

    /// 4 × 16 KiB TX `NTB16` ring slot states + zero-alloc `Ntb16Builder`.
    tx_slots: [TxSlotState; NCM_TX_SLOTS],
    tx_building_slot: Option<u8>,
    tx_inflight_count: u8,
    tx_builder: Ntb16Builder,
    tx_seq: u16,
    tx_coalesce: TxCoalesceMode,

    /// EP1 IN interrupt notification ring slot tracking.
    intr_in_use: [bool; NCM_INTR_SLOTS],
    intr_next_slot: usize,
    /// Composite CDC-ACM read-only serial log state (IF 2/3, EP3 IN / EP4 IN+OUT).
    acm_dtr: bool,
    acm_line_coding: [u8; 7],
    acm_tx_inflight: bool,
    acm_rx_armed: bool,
    pending_acm_rx_arm: bool,
    /// Latched when the local USB host issues an EP0 Vendor reboot control transfer
    /// (`bmRequestType = 0x40`, `bRequest = 0xB1`, `wValue = 0xBA01`, `wIndex = 0xB007`, `wLength = 0`).
    /// Physically unreachable from IP/UDP/TCP/WAN.
    ep0_reboot_requested: bool,

    /// Endpoints whose latest `ep_disable()` failed (`MED-R2-01` / `MED-R2-02`).
    /// While `true`, hardware may still own the endpoint's DMA ring — never wipe,
    /// re-arm, flush, or unhalt until a subsequent `ep_disable()` succeeds.
    ep_disable_failed: [bool; PEI_COUNT],
    /// Software mirror of hardware-reported `Halted` / `HaltedLengthInvalid` transfer errors
    /// (`Helium #34 MED-1`), cleared on successful `ep_unhalt()` / `ep_disable()` / `ep_enable()`.
    ep_halted: [bool; PEI_COUNT],

    /// Live diagnostic telemetry.
    pub diag: NcmDiag,
}

impl CorigineNcm<CorigineHwBackend> {
    /// Construct a new CDC-NCM driver anchored at the default `IFRAM1` base
    /// (`0x5002_0000..0x5003_B000`: `96 KiB` NTB16 rings + `12 KiB` UDC metadata).
    ///
    /// # Safety
    /// Caller must guarantee exclusive ownership of Corigine UDC (`0x5020_2000`),
    /// `IRQARRAY1` (`0xE000_5000`), Dabao `PC13`, and `0x5002_0000..0x5003_B000`.
    pub unsafe fn new_default_ifram1() -> Self {
        match unsafe { Self::new(DEFAULT_UDC_IFRAM_BASE) } {
            Ok(ncm) => ncm,
            Err(_) => unreachable!(),
        }
    }

    /// Construct a new CDC-NCM driver at an explicit 64-byte-aligned base inside `IFRAM1`.
    ///
    /// # Safety
    /// Same hardware exclusivity requirements as [`Self::new_default_ifram1`].
    pub unsafe fn new(ifram_base: usize) -> Result<Self, UdcError> {
        let backend = unsafe { CorigineHwBackend::new(ifram_base)? };
        Ok(Self::with_backend(backend))
    }

    #[inline]
    pub const fn ifram_base(&self) -> usize {
        self.backend.ifram_base()
    }

    #[inline]
    pub const fn ifram_len(&self) -> usize {
        UDC_IFRAM_LEN
    }

    /// Run full silicon-verified Corigine USB 2.0 HS bring-up (`PC13` SE0, 18 PHY writes,
    /// double `SOFT_RESET` + 72-word readback, `SET_ADDR(0)` primer).
    pub fn bringup(
        &mut self,
        max_speed: PortSpeed,
        enable_irq: bool,
        delay_ms: &mut impl FnMut(u32),
    ) -> Result<(), UdcError> {
        self.reset_protocol_state(UsbDeviceState::Detached);
        self.backend.bringup(max_speed, enable_irq, delay_ms)?;
        self.state = UsbDeviceState::Powered;
        Ok(())
    }

    /// Cleanly halt UDC, assert `PC13` SE0 LOW (150 ms), soft-reset, and zero `IFRAM1`
    /// before rebooting into `boot1`.
    pub fn teardown_for_reboot(&mut self, delay_ms: &mut impl FnMut(u32)) {
        self.reset_protocol_state(UsbDeviceState::Detached);
        self.backend.teardown_for_reboot(delay_ms);
    }

    /// Primary `IRQARRAY1` interrupt service handler.
    pub fn handle_irq(&mut self) {
        self.diag.irq_calls = self.diag.irq_calls.wrapping_add(1);
        self.drain_backend_events(true);
        self.sync_hw_diag();
    }

    fn sync_hw_diag(&mut self) {
        self.diag.system_errors = self.backend.system_errors;
        self.diag.ptr_check_failures = self.backend.ptr_check_failures;
    }
}

impl<B: UdcBackend> CorigineNcm<B> {
    /// Construct a `CorigineNcm` instance around any [`UdcBackend`] implementation.
    pub fn with_backend(backend: B) -> Self {
        let mut serial_buf = [0u8; 32];
        let def = DEFAULT_SERIAL.as_bytes();
        serial_buf[..def.len()].copy_from_slice(def);

        Self {
            backend,
            state: UsbDeviceState::Detached,
            speed: PortSpeed::Invalid,
            data_if_alt: 0,
            link_up: false,
            ep0_pending_out: Ep0PendingOut::None,
            ntb_in_max_size: NTB16_MAX_SIZE as u32,
            ntb_in_max_datagrams: NTB16_MAX_DATAGRAMS as u16,
            eth_packet_filter: 0,
            device_mac: DEFAULT_DEVICE_MAC,
            host_mac: DEFAULT_HOST_MAC,
            serial_buf,
            serial_len: def.len() as u8,
            rx_slots: [RxSlotState::Free; NCM_RX_SLOTS],
            rx_parsed: [ParsedNtb16::empty(); NCM_RX_SLOTS],
            ready_rx_fifo: [0; NCM_RX_SLOTS],
            ready_rx_head: 0,
            ready_rx_len: 0,
            rx_armed_count: 0,
            pending_rx_arm: false,
            pending_tx_flush: false,
            tx_slots: [TxSlotState::Free; NCM_TX_SLOTS],
            tx_building_slot: None,
            tx_inflight_count: 0,
            tx_builder: Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS),
            tx_seq: 0,
            tx_coalesce: TxCoalesceMode::ImmediateWhenIdle,
            intr_in_use: [false; NCM_INTR_SLOTS],
            intr_next_slot: 0,
            acm_dtr: false,
            acm_line_coding: DEFAULT_ACM_LINE_CODING,
            acm_tx_inflight: false,
            acm_rx_armed: false,
            pending_acm_rx_arm: false,
            ep0_reboot_requested: false,
            ep_disable_failed: [false; PEI_COUNT],
            ep_halted: [false; PEI_COUNT],
            diag: NcmDiag::default(),
        }
    }

    #[inline]
    pub fn backend(&self) -> &B {
        &self.backend
    }

    #[inline]
    pub fn backend_mut(&mut self) -> &mut B {
        &mut self.backend
    }

    /// Returns `true` once the local USB host has issued the EP0 Vendor reboot-to-boot1
    /// control transfer (`0x40 / 0xB1 / 0xBA01 / 0xB007 / wLength=0`).
    #[inline]
    pub const fn ep0_reboot_requested(&self) -> bool {
        self.ep0_reboot_requested
    }

    /// Set distinct `(device_mac, host_mac)` addresses (`device_mac` is returned by
    /// `NetDevice::mac_addr()`; `host_mac` is advertised in USB string descriptor #4 `iMACAddress`).
    pub fn set_mac_addrs(&mut self, device_mac: [u8; 6], host_mac: [u8; 6]) {
        self.device_mac = device_mac;
        self.host_mac = host_mac;
    }

    /// Derive both `device_mac` and `host_mac` deterministically from Baochip RRAM UUID bytes.
    pub fn set_mac_from_uuid(&mut self, uuid: &[u8]) {
        let (dev, host) = mac_pair_from_uuid(uuid);
        self.device_mac = dev;
        self.host_mac = host;
    }

    /// Configure a custom ASCII USB serial string (up to 32 chars).
    pub fn set_serial_str(&mut self, serial: &str) {
        let bytes = serial.as_bytes();
        let n = bytes.len().min(self.serial_buf.len());
        self.serial_buf[..n].copy_from_slice(&bytes[..n]);
        self.serial_len = n as u8;
    }

    /// Configure TX NTB16 aggregation policy (`ImmediateWhenIdle` vs `ExplicitFlush`).
    pub fn set_tx_coalesce_mode(&mut self, mode: TxCoalesceMode) {
        self.tx_coalesce = mode;
    }

    #[inline]
    pub const fn device_state(&self) -> UsbDeviceState {
        self.state
    }

    #[inline]
    pub const fn speed(&self) -> PortSpeed {
        self.speed
    }

    #[inline]
    pub const fn is_configured(&self) -> bool {
        matches!(self.state, UsbDeviceState::Configured)
    }

    #[inline]
    pub const fn data_if_alt(&self) -> u8 {
        self.data_if_alt
    }

    #[inline]
    pub const fn is_link_up(&self) -> bool {
        self.is_configured() && self.data_if_alt == 1 && self.link_up
    }

    #[inline]
    pub const fn ntb_in_max_size(&self) -> u32 {
        self.ntb_in_max_size
    }

    #[inline]
    pub const fn ntb_in_max_datagrams(&self) -> u16 {
        self.ntb_in_max_datagrams
    }

    #[inline]
    pub const fn eth_packet_filter(&self) -> u16 {
        self.eth_packet_filter
    }

    #[inline]
    pub const fn host_mac_addr(&self) -> [u8; 6] {
        self.host_mac
    }

    #[inline]
    pub const fn tx_inflight_slots(&self) -> u8 {
        self.tx_inflight_count
    }

    #[inline]
    pub const fn rx_ready_slots(&self) -> usize {
        self.ready_rx_len
    }

    /// Returns `true` when the USB host has asserted DTR on the composite CDC-ACM log interface.
    #[inline]
    pub const fn acm_dtr(&self) -> bool {
        self.is_configured() && self.acm_dtr
    }

    /// Returns `true` while an `EP4 IN` CDC-ACM Bulk IN log transfer is currently in flight.
    #[inline]
    pub const fn acm_tx_busy(&self) -> bool {
        self.acm_tx_inflight
    }

    /// Current 7-byte CDC-ACM line coding (`dwDTERate`, `bCharFormat`, `bParityType`, `bDataBits`).
    #[inline]
    pub const fn acm_line_coding(&self) -> [u8; 7] {
        self.acm_line_coding
    }

    /// Non-blocking write of log bytes over composite USB `CDC-ACM` (`EP4 IN`).
    ///
    /// Caps each submission to `min(bulk_mps, ACM_TX_BUF_BYTES) - 1` (`511 B` HS / `63 B` FS)
    /// so every packet is a USB short packet that flushes immediately to the host tty without ZLP.
    /// Returns the number of bytes accepted (`0` if unconfigured, DTR low, busy, or halted).
    pub fn acm_write_log(&mut self, data: &[u8]) -> usize {
        if data.is_empty()
            || !self.acm_dtr()
            || self.acm_tx_inflight
            || !self.ep_is_usable(ACM_DATA_EP_NUM, DIR_IN)
        {
            return 0;
        }
        let max_pkt = (self.speed.bulk_mps() as usize)
            .min(ACM_TX_BUF_BYTES)
            .saturating_sub(1)
            .max(1);
        let n = data.len().min(max_pkt);
        if self.backend.submit_acm_tx(&data[..n]) {
            self.acm_tx_inflight = true;
            n
        } else {
            0
        }
    }

    #[inline]
    fn arm_acm_rx(&mut self) {
        if self.pending_acm_rx_arm
            || !self.is_configured()
            || self.acm_rx_armed
            || !self.ep_is_usable(ACM_DATA_EP_NUM, DIR_OUT)
        {
            return;
        }
        let len = (self.speed.bulk_mps() as usize).clamp(64, ACM_RX_BUF_BYTES);
        if self.backend.submit_acm_rx(len) {
            self.acm_rx_armed = true;
        }
    }

    #[inline]
    fn ep_is_halted_any(&self, ep_num: u8, dir: bool) -> bool {
        let pei = pei_of(ep_num, dir);
        (pei < PEI_COUNT && self.ep_halted[pei]) || self.backend.ep_is_halted(ep_num, dir)
    }

    /// Returns `true` when endpoint `(ep_num, dir)` is enabled, not halted, and has not
    /// failed a prior `ep_disable()` (`MED-R2-02` / `Helium #34 MED-1`).
    #[inline]
    fn ep_is_usable(&self, ep_num: u8, dir: bool) -> bool {
        let pei = pei_of(ep_num, dir);
        pei < PEI_COUNT
            && !self.ep_disable_failed[pei]
            && !self.ep_halted[pei]
            && self.backend.ep_is_enabled(ep_num, dir)
            && !self.backend.ep_is_halted(ep_num, dir)
    }

    /// Returns `true` when the link is up and the TX ring has capacity for at least one
    /// full-MTU (`1,514 B`) Ethernet frame without hitting [`NetError::TxFull`] (O(1)).
    #[inline]
    pub fn tx_ready(&self) -> bool {
        if !self.is_link_up()
            || self.pending_tx_flush
            || !self.ep_is_usable(NCM_DATA_EP_NUM, DIR_IN)
        {
            return false;
        }
        let building = self.tx_building_slot.is_some();
        if building && self.tx_builder.can_fit_max_frame() {
            return true;
        }
        (self.tx_inflight_count as usize) + usize::from(building) < NCM_TX_SLOTS
    }

    /// Mandatory main-loop poll recovering from the Corigine `USBSTS.EINT && !IMAN.IP`
    /// IRQ-propagation wedge, draining events, and re-arming any freed RX slots.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    pub fn poll_pending_events(&mut self) {
        if !self.backend.is_initialized() {
            return;
        }
        if self.drain_backend_events(false) {
            self.diag.poll_recoveries = self.diag.poll_recoveries.wrapping_add(1);
        }
        if self.is_link_up()
            && !self.pending_rx_arm
            && self.ep_is_usable(NCM_DATA_EP_NUM, DIR_OUT)
            && (self.ready_rx_len == NCM_RX_SLOTS
                || (self.rx_armed_count as usize) + self.ready_rx_len < NCM_RX_SLOTS)
        {
            self.arm_free_rx_slots();
        }
    }

    #[inline]
    fn run_deferred_arms(&mut self) {
        if self.pending_rx_arm {
            self.pending_rx_arm = false;
            if self.is_link_up() && self.ep_is_usable(NCM_DATA_EP_NUM, DIR_OUT) {
                self.arm_free_rx_slots();
            }
        }
        if self.pending_tx_flush {
            self.pending_tx_flush = false;
            if self.tx_coalesce == TxCoalesceMode::ImmediateWhenIdle
                && self.tx_building_slot.is_some()
                && self.is_link_up()
                && self.ep_is_usable(NCM_DATA_EP_NUM, DIR_IN)
            {
                let _ = self.flush_tx();
            }
        }
        if self.pending_acm_rx_arm {
            self.pending_acm_rx_arm = false;
            self.arm_acm_rx();
        }
    }

    fn drain_backend_events(&mut self, from_irq: bool) -> bool {
        const MAX_EVENTS_PER_DRAIN: usize = UDC_EVENT_RING_TRBS * 2;
        const ERDP_FLUSH_STRIDE: usize = UDC_EVENT_RING_TRBS / 2;

        if !self.backend.begin_event_drain(from_irq) {
            // Helium #49 NCM-R2-01: If an earlier capped drain left deferred arms pending and
            // the Event Ring is now empty, flush them instead of deadlocking until another event!
            self.run_deferred_arms();
            if from_irq {
                self.backend.finish_event_drain();
            }
            return false;
        }
        let mut total_processed = 0usize;
        let mut since_erdp_flush = 0usize;
        let mut more_events = false;

        // 4-pass outer ERDP-race drain loop (`dcd_corigine_udc.c:920`), bounded to
        // `<= UDC_EVENT_RING_TRBS * 2` (128) total raw/emitted events per call
        // (`Helium #46 MED-NCM-02` + `Helium #49 NCM-R2-01..03`), committing `ERDP` every
        // `UDC_EVENT_RING_TRBS / 2` (32) events and on exit.
        for _ in 0..4 {
            while total_processed < MAX_EVENTS_PER_DRAIN && !self.backend.drain_budget_exhausted() {
                let Some(evt) = self.backend.pop_event() else {
                    break;
                };
                self.dispatch_backend_event(evt);
                total_processed += 1;
                since_erdp_flush += 1;
                if since_erdp_flush >= ERDP_FLUSH_STRIDE {
                    self.backend.commit_erdp();
                    since_erdp_flush = 0;
                }
            }
            since_erdp_flush = 0;
            more_events = self.backend.commit_erdp_and_check_more();
            if total_processed >= MAX_EVENTS_PER_DRAIN
                || self.backend.drain_budget_exhausted()
                || !more_events
            {
                break;
            }
        }

        // Helium #46 MED-NCM-01 + Helium #49 NCM-R2-01/04: Execute deferred RX arm & TX flush
        // ONLY after the Event Ring finishes draining all pre-`StopEp` stale events.
        if !more_events {
            self.run_deferred_arms();
        }

        self.backend.finish_event_drain();
        true
    }

    /// Finalize and submit any queued TX frames in the active `NTB16` staging slot onto `EP2 IN`.
    /// Returns `true` if an `NTB16` TRB was submitted.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    pub fn flush_tx(&mut self) -> bool {
        // Helium #51 LOW-01: Defer TX submission while `pending_tx_flush` awaits completion
        // of Event Ring draining after `ep_unhalt()`.
        if self.pending_tx_flush {
            return false;
        }
        let Some(slot) = self.tx_building_slot else {
            return false;
        };
        let pei_in = pei_of(NCM_DATA_EP_NUM, DIR_IN);
        if !self.is_link_up()
            || !self.backend.ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN)
            || self.ep_disable_failed[pei_in]
            || self.tx_builder.is_empty()
        {
            self.tx_slots[slot as usize] = TxSlotState::Free;
            self.tx_building_slot = None;
            return false;
        }
        if self.ep_is_halted_any(NCM_DATA_EP_NUM, DIR_IN) {
            // MED-R2-02 / Helium #34 MED-1: Never flush/submit to a halted Bulk IN endpoint;
            // keep staged slot intact until host clears HALT via `CLEAR_FEATURE(ENDPOINT_HALT)`.
            return false;
        }

        let mps = self.speed.bulk_mps() as usize;
        let seq = self.tx_seq;
        let frame_count = self.tx_builder.frame_count();
        let res = self
            .backend
            .tx_slot_finish(slot as usize, &mut self.tx_builder, seq, mps);
        self.tx_building_slot = None;

        match res {
            Ok(total_len) => {
                if self.backend.submit_bulk_in(slot as usize, total_len) {
                    self.tx_slots[slot as usize] = TxSlotState::InFlight;
                    self.tx_inflight_count += 1;
                    self.tx_seq = self.tx_seq.wrapping_add(1);
                    self.diag.tx_ntbs = self.diag.tx_ntbs.wrapping_add(1);
                    self.diag.tx_frames = self.diag.tx_frames.wrapping_add(frame_count as u64);
                    self.diag.tx_bytes = self.diag.tx_bytes.wrapping_add(total_len as u64);
                    self.diag.last_tx_len = total_len.min(u16::MAX as usize) as u16;
                    true
                } else {
                    self.tx_slots[slot as usize] = TxSlotState::Free;
                    false
                }
            }
            Err(_) => {
                self.tx_slots[slot as usize] = TxSlotState::Free;
                false
            }
        }
    }

    // -----------------------------------------------------------------------
    // Internal State Management & Endpoint Control
    // -----------------------------------------------------------------------

    fn reset_rx_ring(&mut self) {
        self.rx_slots = [RxSlotState::Free; NCM_RX_SLOTS];
        self.ready_rx_fifo = [0; NCM_RX_SLOTS];
        self.ready_rx_head = 0;
        self.ready_rx_len = 0;
        self.rx_armed_count = 0;
    }

    fn reset_tx_ring(&mut self) {
        self.tx_slots = [TxSlotState::Free; NCM_TX_SLOTS];
        self.tx_building_slot = None;
        self.tx_inflight_count = 0;
        self.pending_tx_flush = false;
        self.tx_builder.reset(
            self.ntb_in_max_size as usize,
            self.ntb_in_max_datagrams as usize,
        );
        self.tx_seq = 0;
    }

    fn reset_data_rings(&mut self) {
        self.reset_rx_ring();
        self.reset_tx_ring();
    }

    #[cold]
    #[inline(never)]
    fn reset_protocol_control_state(&mut self, next_state: UsbDeviceState) {
        self.state = next_state;
        self.data_if_alt = 0;
        self.link_up = false;
        self.pending_rx_arm = false;
        self.pending_tx_flush = false;
        self.ep0_pending_out = Ep0PendingOut::None;
        self.ntb_in_max_size = NTB16_MAX_SIZE as u32;
        self.ntb_in_max_datagrams = NTB16_MAX_DATAGRAMS as u16;
        self.eth_packet_filter = 0;
        self.acm_dtr = false;
        self.acm_line_coding = DEFAULT_ACM_LINE_CODING;
        self.pending_acm_rx_arm = false;
    }

    /// Full software reset used ONLY alongside full hardware reset (`bringup` / `teardown_for_reboot`).
    #[cold]
    #[inline(never)]
    fn reset_protocol_state(&mut self, next_state: UsbDeviceState) {
        self.reset_protocol_control_state(next_state);
        self.ep_disable_failed = [false; PEI_COUNT];
        self.ep_halted = [false; PEI_COUNT];
        self.intr_in_use = [false; NCM_INTR_SLOTS];
        self.intr_next_slot = 0;
        self.acm_tx_inflight = false;
        self.acm_rx_armed = false;
        self.reset_data_rings();
    }

    fn disable_ep_tracked(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError> {
        let pei = pei_of(ep_num, dir);
        let res = self.backend.ep_disable(ep_num, dir);
        if pei < PEI_COUNT {
            self.ep_disable_failed[pei] = res.is_err();
            if res.is_ok() {
                self.ep_halted[pei] = false;
            }
        }
        res
    }

    #[cold]
    #[inline(never)]
    fn disable_all_non_ep0(&mut self) -> Result<(), UdcError> {
        let mut first_err = Ok(());
        let mut intr_in_ok = true;
        let mut data_in_ok = true;
        let mut data_out_ok = true;
        let mut acm_in_ok = true;
        let mut acm_out_ok = true;
        for ep in 1..(1 + (NON_EP0_PEI_COUNT / 2) as u8) {
            if let Err(e) = self.disable_ep_tracked(ep, DIR_IN) {
                if first_err.is_ok() {
                    first_err = Err(e);
                }
                if ep == NCM_NOTIF_EP_NUM {
                    intr_in_ok = false;
                } else if ep == NCM_DATA_EP_NUM {
                    data_in_ok = false;
                } else if ep == ACM_DATA_EP_NUM {
                    acm_in_ok = false;
                }
            }
            if let Err(e) = self.disable_ep_tracked(ep, DIR_OUT) {
                if first_err.is_ok() {
                    first_err = Err(e);
                }
                if ep == NCM_DATA_EP_NUM {
                    data_out_ok = false;
                } else if ep == ACM_DATA_EP_NUM {
                    acm_out_ok = false;
                }
            }
        }
        self.data_if_alt = 0;
        self.link_up = false;
        self.pending_rx_arm = false;
        self.pending_tx_flush = false;
        self.pending_acm_rx_arm = false;
        self.acm_dtr = false;
        if intr_in_ok {
            self.intr_in_use = [false; NCM_INTR_SLOTS];
            self.intr_next_slot = 0;
        }
        if data_in_ok {
            self.reset_tx_ring();
        }
        if data_out_ok {
            self.reset_rx_ring();
        }
        if acm_in_ok {
            self.acm_tx_inflight = false;
        }
        if acm_out_ok {
            self.acm_rx_armed = false;
        }
        first_err
    }

    #[cold]
    #[inline(never)]
    fn disable_data_endpoints(&mut self) -> Result<(), UdcError> {
        // Cleanly disables EP2 IN/OUT without RESET_EP!
        let r_in = self.disable_ep_tracked(NCM_DATA_EP_NUM, DIR_IN);
        let r_out = self.disable_ep_tracked(NCM_DATA_EP_NUM, DIR_OUT);
        self.data_if_alt = 0;
        self.link_up = false;
        self.pending_rx_arm = false;
        self.pending_tx_flush = false;
        if r_in.is_ok() {
            self.reset_tx_ring();
        }
        if r_out.is_ok() {
            self.reset_rx_ring();
        }
        r_in.and(r_out)
    }

    #[cold]
    #[inline(never)]
    fn enable_data_endpoints(&mut self) -> Result<(), UdcError> {
        self.disable_data_endpoints()?;

        let bulk_mps = self.speed.bulk_mps();
        if let Err(err) = self
            .backend
            .ep_enable(NCM_DATA_EP_NUM, DIR_OUT, bulk_mps, EpType::BulkOut, 0)
        {
            let _ = self.disable_data_endpoints();
            return Err(err);
        }
        if let Err(err) = self
            .backend
            .ep_enable(NCM_DATA_EP_NUM, DIR_IN, bulk_mps, EpType::BulkIn, 0)
        {
            let _ = self.disable_data_endpoints();
            return Err(err);
        }

        self.data_if_alt = 1;
        self.link_up = true;
        self.ep_halted[pei_of(NCM_DATA_EP_NUM, DIR_OUT)] = false;
        self.ep_halted[pei_of(NCM_DATA_EP_NUM, DIR_IN)] = false;
        self.reset_data_rings();
        // Helium #46 MED-NCM-01: Defer RX arming until `drain_backend_events()` finishes
        // draining any stale pre-`StopEp` events left in the Event Ring.
        self.pending_rx_arm = true;

        // Notify Linux `cdc_ncm` that carrier is UP at negotiated link rate (480 Mbps at HS!)
        let link_notif = build_network_connection_notif(true);
        self.send_intr_notification(&link_notif);
        let bps = self.speed.link_bps();
        let speed_notif = build_speed_change_notif(bps, bps);
        self.send_intr_notification(&speed_notif);
        Ok(())
    }

    /// Reclaim skipped RX/TX/Intr slots after `ep_unhalt()` advances hardware `dq_ptr` to `enq_ptr`.
    #[cold]
    #[inline(never)]
    fn reclaim_unhalted_ep(&mut self, ep_num: u8, dir: bool) {
        let pei = pei_of(ep_num, dir);
        if pei >= PEI_COUNT || self.ep_disable_failed[pei] {
            return;
        }
        self.ep_halted[pei] = false;
        if ep_num == NCM_DATA_EP_NUM && dir == DIR_OUT {
            for slot in 0..NCM_RX_SLOTS {
                if matches!(self.rx_slots[slot], RxSlotState::Armed) {
                    self.rx_slots[slot] = RxSlotState::Free;
                }
            }
            self.rx_armed_count = 0;
            if self.is_link_up() {
                self.pending_rx_arm = true;
            }
        } else if ep_num == NCM_DATA_EP_NUM && dir == DIR_IN {
            for slot in 0..NCM_TX_SLOTS {
                if self.tx_slots[slot] == TxSlotState::InFlight {
                    self.tx_slots[slot] = TxSlotState::Free;
                }
            }
            self.tx_inflight_count = 0;
            if self.tx_coalesce == TxCoalesceMode::ImmediateWhenIdle
                && self.tx_building_slot.is_some()
                && self.is_link_up()
            {
                // Helium #49 NCM-R2-04: Defer TX flush until `drain_backend_events()` finishes
                // draining any stale pre-`StopEp` events left in the Event Ring.
                self.pending_tx_flush = true;
            }
        } else if ep_num == NCM_NOTIF_EP_NUM && dir == DIR_IN {
            self.intr_in_use = [false; NCM_INTR_SLOTS];
        } else if ep_num == ACM_DATA_EP_NUM && dir == DIR_IN {
            self.acm_tx_inflight = false;
        } else if ep_num == ACM_DATA_EP_NUM && dir == DIR_OUT {
            self.acm_rx_armed = false;
            if self.is_configured() {
                self.pending_acm_rx_arm = true;
            }
        }
    }

    fn send_intr_notification(&mut self, data: &[u8]) {
        if !self.ep_is_usable(NCM_NOTIF_EP_NUM, DIR_IN) {
            return;
        }
        for _ in 0..NCM_INTR_SLOTS {
            let slot = self.intr_next_slot;
            self.intr_next_slot = (slot + 1) % NCM_INTR_SLOTS;
            if !self.intr_in_use[slot] {
                if self.backend.submit_intr_in(slot, data) {
                    self.intr_in_use[slot] = true;
                    self.diag.intr_notifs_sent = self.diag.intr_notifs_sent.wrapping_add(1);
                }
                return;
            }
        }
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    fn arm_free_rx_slots(&mut self) {
        // Helium #49 NCM-R2-05: Never arm RX slots synchronously while `pending_rx_arm` is
        // deferring arming until pre-`StopEp` stale events finish draining.
        if self.pending_rx_arm || !self.is_link_up() || !self.ep_is_usable(NCM_DATA_EP_NUM, DIR_OUT)
        {
            return;
        }
        let mut any_armed = false;
        for slot in 0..NCM_RX_SLOTS {
            if matches!(self.rx_slots[slot], RxSlotState::Free) {
                if self.backend.submit_bulk_out(slot, NCM_RX_SLOT_BYTES) {
                    self.rx_slots[slot] = RxSlotState::Armed;
                    self.rx_armed_count += 1;
                    any_armed = true;
                }
            } else if matches!(self.rx_slots[slot], RxSlotState::Armed) {
                any_armed = true;
            }
        }
        if !any_armed && self.ready_rx_len == NCM_RX_SLOTS {
            self.diag.rx_nak_backpressure = self.diag.rx_nak_backpressure.wrapping_add(1);
        }
    }

    #[inline(always)]
    fn find_free_tx_slot(&self) -> Option<u8> {
        for (i, st) in self.tx_slots.iter().enumerate() {
            if *st == TxSlotState::Free {
                return Some(i as u8);
            }
        }
        None
    }

    // -----------------------------------------------------------------------
    // Backend Event & EP0 Request Dispatch
    // -----------------------------------------------------------------------

    #[cold]
    #[inline(never)]
    fn handle_bus_reset(&mut self, speed: PortSpeed) {
        self.diag.bus_resets = self.diag.bus_resets.wrapping_add(1);
        self.speed = speed;
        // MED-R2-01: Reset control/protocol metadata first, then let `disable_all_non_ep0()`
        // reset ONLY the rings of endpoints whose `ep_disable()` succeeded — preserving any
        // failed EP's active/armed ring state so live hardware DMA is never aliased or corrupted.
        self.reset_protocol_control_state(UsbDeviceState::Default);
        let _ = self.disable_all_non_ep0();
    }

    #[cold]
    #[inline(never)]
    fn handle_disconnect(&mut self) {
        self.speed = PortSpeed::Invalid;
        // MED-R2-01: Preserve failed EP ring state if `ep_disable()` fails on disconnect.
        self.reset_protocol_control_state(UsbDeviceState::Powered);
        let _ = self.disable_all_non_ep0();
    }

    #[cold]
    #[inline(never)]
    fn handle_ep0_out_data(&mut self, data: [u8; 8], len: u8, setup_tag: u8) {
        if !self.is_configured() {
            self.ep0_pending_out = Ep0PendingOut::None;
            return;
        }
        match self.ep0_pending_out {
            Ep0PendingOut::None => {}
            Ep0PendingOut::SetNtbInputSize {
                expected_len,
                setup_tag: pending_tag,
            } => {
                if (setup_tag & 0x03) != pending_tag {
                    // Stale EP0 OUT completion from an older SETUP transaction — ignore!
                    return;
                }
                self.ep0_pending_out = Ep0PendingOut::None;
                if len >= 4 {
                    // Flush any partially built TX NTB16 sized under the old NTB input size
                    // before applying the newly negotiated limits.
                    let _ = self.flush_tx();
                    // If EP2 IN was halted so `flush_tx()` declined to submit, release the
                    // CPU-only staged slot cleanly before resetting `tx_builder`.
                    if let Some(slot) = self.tx_building_slot.take() {
                        self.tx_slots[slot as usize] = TxSlotState::Free;
                    }
                    let req_size = u32::from_le_bytes([data[0], data[1], data[2], data[3]]);
                    // `NEON27-NCM-01`: Round host-supplied NTB input size down to a 4-byte multiple
                    // before clamping to `[NTB16_MIN_SIZE, NTB16_MAX_SIZE]`.
                    self.ntb_in_max_size =
                        (req_size & !3).clamp(NTB16_MIN_SIZE as u32, NTB16_MAX_SIZE as u32);
                    if expected_len == 8 && len >= 8 {
                        let req_dgrams = u16::from_le_bytes([data[4], data[5]]);
                        self.ntb_in_max_datagrams = if req_dgrams == 0 {
                            NTB16_MAX_DATAGRAMS as u16
                        } else {
                            req_dgrams.clamp(1, NTB16_MAX_DATAGRAMS as u16)
                        };
                    }
                    self.tx_builder.reset(
                        self.ntb_in_max_size as usize,
                        self.ntb_in_max_datagrams as usize,
                    );
                }
            }
            Ep0PendingOut::SetLineCoding {
                setup_tag: pending_tag,
            } => {
                if (setup_tag & 0x03) != pending_tag {
                    return;
                }
                self.ep0_pending_out = Ep0PendingOut::None;
                if len >= 7 {
                    self.acm_line_coding.copy_from_slice(&data[..7]);
                }
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_xfer_error(&mut self, pei: u8, comp_code: u8, slot: Option<u8>) {
        self.diag.xfer_errors = self.diag.xfer_errors.wrapping_add(1);
        self.diag.last_err_pei = pei;
        self.diag.last_err_comp = comp_code;
        let pei_usize = pei as usize;
        // Helium #34 MED-1: Classify completion code before touching ring slot ownership!
        match CompletionCode::from_raw(comp_code as u32) {
            CompletionCode::Halted | CompletionCode::HaltedLengthInvalid => {
                // Helium #46 MED-NCM-01: Only latch protocol-layer `ep_halted` when the
                // endpoint is currently enabled and has an active slot (or backend already
                // confirmed an active-TRB halt), preventing stale pre-`StopEp` events from
                // falsely halting a freshly re-enabled endpoint.
                if pei_usize < PEI_COUNT {
                    let ep_num = (pei_usize / 2) as u8;
                    let dir = (pei_usize & 1) != 0;
                    let has_active_slot = if pei_usize == pei_of(NCM_DATA_EP_NUM, DIR_OUT) {
                        self.rx_armed_count > 0
                    } else if pei_usize == pei_of(NCM_DATA_EP_NUM, DIR_IN) {
                        self.tx_inflight_count > 0
                    } else if pei_usize == pei_of(NCM_NOTIF_EP_NUM, DIR_IN) {
                        self.intr_in_use.iter().any(|&u| u)
                    } else if pei_usize == pei_of(ACM_DATA_EP_NUM, DIR_IN) {
                        self.acm_tx_inflight
                    } else if pei_usize == pei_of(ACM_DATA_EP_NUM, DIR_OUT) {
                        self.acm_rx_armed
                    } else {
                        false
                    };
                    if self.backend.ep_is_enabled(ep_num, dir)
                        && (has_active_slot || self.backend.ep_is_halted(ep_num, dir))
                    {
                        self.ep_halted[pei_usize] = true;
                    }
                }
                return;
            }
            CompletionCode::Stopped
            | CompletionCode::StoppedLengthInvalid
            | CompletionCode::DisabledError
            | CompletionCode::Invalid
            | CompletionCode::Unknown => {
                // Helium #41 LOW-06: Fail closed on unknown/invalid completion codes!
                return;
            }
            _ => {}
        }
        if let Some(slot_u8) = slot {
            let idx = slot_u8 as usize;
            if pei_usize == pei_of(NCM_DATA_EP_NUM, DIR_OUT) {
                if idx < NCM_RX_SLOTS && matches!(self.rx_slots[idx], RxSlotState::Armed) {
                    self.rx_slots[idx] = RxSlotState::Free;
                    self.rx_armed_count = self.rx_armed_count.saturating_sub(1);
                    if self.is_link_up() {
                        self.arm_free_rx_slots();
                    }
                }
            } else if pei_usize == pei_of(NCM_DATA_EP_NUM, DIR_IN) {
                if idx < NCM_TX_SLOTS && self.tx_slots[idx] == TxSlotState::InFlight {
                    self.tx_slots[idx] = TxSlotState::Free;
                    self.tx_inflight_count = self.tx_inflight_count.saturating_sub(1);
                    if self.tx_coalesce == TxCoalesceMode::ImmediateWhenIdle
                        && self.tx_building_slot.is_some()
                    {
                        let _ = self.flush_tx();
                    }
                }
            } else if pei_usize == pei_of(NCM_NOTIF_EP_NUM, DIR_IN) && idx < NCM_INTR_SLOTS {
                self.intr_in_use[idx] = false;
            } else if pei_usize == pei_of(ACM_DATA_EP_NUM, DIR_IN) && idx == 0 {
                self.acm_tx_inflight = false;
            } else if pei_usize == pei_of(ACM_DATA_EP_NUM, DIR_OUT) && idx == 0 {
                self.acm_rx_armed = false;
                self.arm_acm_rx();
            }
        }
    }

    /// Parse a completed Bulk OUT `NTB16` slot and push it into `ready_rx_fifo`.
    /// Placed in `.sram_hot` and kept `#[inline(never)]` so `poll_pending_events()` stays
    /// compact (< 1.5 KiB) in I-cache during idle polls and TX completions while Bulk OUT
    /// completions execute with zero RRAM I-cache refill stalls!
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    #[inline(never)]
    fn handle_bulk_out_complete(
        &mut self,
        slot: u8,
        actual_len: usize,
        residual: u32,
        comp_code: u8,
    ) {
        let idx = slot as usize;
        if idx >= NCM_RX_SLOTS || !self.is_link_up() {
            return;
        }
        if !matches!(self.rx_slots[idx], RxSlotState::Armed) {
            return;
        }
        self.rx_armed_count = self.rx_armed_count.saturating_sub(1);
        self.diag.last_rx_actual_len = actual_len as u32;
        self.diag.last_rx_residual = residual;
        self.diag.last_rx_comp_code = comp_code;

        let parse_res =
            self.backend
                .rx_slot_parse_into(idx, actual_len, &mut self.rx_parsed[idx]);
        match parse_res {
            Ok(()) if !self.rx_parsed[idx].is_empty() => {
                self.diag.last_parse_err = 0;
                self.diag.rx_ntbs_ok = self.diag.rx_ntbs_ok.wrapping_add(1);
                if self.ready_rx_len < NCM_RX_SLOTS {
                    self.rx_slots[idx] = RxSlotState::Ready { next_idx: 0 };
                    let tail = (self.ready_rx_head + self.ready_rx_len) % NCM_RX_SLOTS;
                    self.ready_rx_fifo[tail] = slot;
                    self.ready_rx_len += 1;
                } else {
                    // Defensive guard: FIFO already full; free & re-arm instead of leaking slot!
                    self.rx_slots[idx] = RxSlotState::Free;
                }
            }
            Ok(()) => {
                self.diag.last_parse_err = NtbError::Empty.to_code();
                self.diag.rx_ntbs_malformed = self.diag.rx_ntbs_malformed.wrapping_add(1);
                self.rx_slots[idx] = RxSlotState::Free;
            }
            Err(err) => {
                self.diag.last_parse_err = err.to_code();
                self.diag.rx_ntbs_malformed = self.diag.rx_ntbs_malformed.wrapping_add(1);
                self.rx_slots[idx] = RxSlotState::Free;
            }
        }
        self.arm_free_rx_slots();
    }

    fn dispatch_backend_event(&mut self, evt: BackendEvent) {
        match evt {
            BackendEvent::BusReset { speed } => self.handle_bus_reset(speed),
            BackendEvent::CableConnect { speed } => {
                self.speed = speed;
            }
            BackendEvent::Disconnect => self.handle_disconnect(),
            BackendEvent::Setup { setup, setup_tag } => {
                self.diag.setup_packets = self.diag.setup_packets.wrapping_add(1);
                self.ep0_pending_out = Ep0PendingOut::None;
                self.handle_setup(setup, setup_tag);
            }
            BackendEvent::Ep0OutDataComplete {
                data,
                len,
                setup_tag,
            } => self.handle_ep0_out_data(data, len, setup_tag),
            BackendEvent::Ep0Error => {
                self.diag.ep0_errors = self.diag.ep0_errors.wrapping_add(1);
                self.ep0_pending_out = Ep0PendingOut::None;
            }
            BackendEvent::IntrInComplete { slot } => {
                if (slot as usize) < NCM_INTR_SLOTS {
                    self.intr_in_use[slot as usize] = false;
                }
            }
            BackendEvent::BulkOutComplete {
                slot,
                actual_len,
                residual,
                comp_code,
            } => self.handle_bulk_out_complete(slot, actual_len, residual, comp_code),
            BackendEvent::BulkInComplete { slot, .. } => {
                self.diag.tx_completes = self.diag.tx_completes.wrapping_add(1);
                let idx = slot as usize;
                if idx < NCM_TX_SLOTS && self.tx_slots[idx] == TxSlotState::InFlight {
                    self.tx_slots[idx] = TxSlotState::Free;
                    self.tx_inflight_count = self.tx_inflight_count.saturating_sub(1);
                    // Helium #51 LOW-01: Only flush coalesced frames when a genuine in-flight
                    // TX slot actually completed (never on stale/duplicate completions).
                    if self.tx_coalesce == TxCoalesceMode::ImmediateWhenIdle
                        && self.tx_building_slot.is_some()
                    {
                        let _ = self.flush_tx();
                    }
                }
            }
            BackendEvent::AcmTxComplete { .. } => {
                self.acm_tx_inflight = false;
            }
            BackendEvent::AcmRxComplete { .. } => {
                // Silently discard all host->device bytes on read-only log tty and re-arm.
                self.acm_rx_armed = false;
                self.arm_acm_rx();
            }
            BackendEvent::XferError {
                pei,
                comp_code,
                slot,
            } => self.handle_xfer_error(pei, comp_code, slot),
        }
    }

    #[cold]
    #[inline(never)]
    fn stall_ep0(&mut self, dir_out: bool, setup_tag: u8) {
        self.diag.ep0_stalls = self.diag.ep0_stalls.wrapping_add(1);
        self.backend.ep0_stall(dir_out, setup_tag);
    }

    #[cold]
    #[inline(never)]
    fn handle_setup(&mut self, setup: SetupPacket, setup_tag: u8) {
        match setup.request_type() {
            USB_TYPE_STANDARD => self.handle_standard_setup(setup, setup_tag),
            USB_TYPE_CLASS => self.handle_class_setup(setup, setup_tag),
            USB_TYPE_VENDOR => self.handle_vendor_setup(setup, setup_tag),
            _ => self.stall_ep0(setup.is_device_to_host(), setup_tag),
        }
    }

    /// Encode the 64-byte Vendor EP0 diagnostic page (`bmRequestType = 0xC0`, `bRequest = 0xBA`, `wValue = 0`).
    #[cold]
    #[inline(never)]
    pub fn encode_vendor_diag_page0(&self) -> [u8; 64] {
        let mut out = [0u8; 64];
        let (hw_epenable, hw_eprunning) = self.backend.hw_ep_regs();
        let flags: u8 = u8::from(self.is_configured())
            | (u8::from(self.is_link_up()) << 1)
            | (u8::from(self.data_if_alt == 1) << 2)
            | (u8::from(self.backend.ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN)) << 3)
            | (u8::from(self.backend.ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT)) << 4)
            | (u8::from(self.backend.ep_is_enabled(NCM_NOTIF_EP_NUM, DIR_IN)) << 5)
            | (((self.speed as u8) & 0x03) << 6);

        out[0x00..0x04].copy_from_slice(&VENDOR_DIAG_MAGIC);
        out[0x04..0x08].copy_from_slice(&self.diag.rx_ntbs_ok.to_le_bytes());
        out[0x08..0x0C].copy_from_slice(&self.diag.rx_ntbs_malformed.to_le_bytes());
        out[0x0C..0x10].copy_from_slice(&(self.diag.rx_frames as u32).to_le_bytes());
        out[0x10..0x14].copy_from_slice(&self.diag.tx_ntbs.to_le_bytes());
        out[0x14..0x18].copy_from_slice(&self.diag.tx_completes.to_le_bytes());
        out[0x18..0x1C].copy_from_slice(&(self.diag.tx_frames as u32).to_le_bytes());
        out[0x1C..0x20].copy_from_slice(&self.diag.last_rx_actual_len.to_le_bytes());
        out[0x20..0x24].copy_from_slice(&self.diag.last_rx_residual.to_le_bytes());
        out[0x24] = self.diag.last_parse_err;
        out[0x25] = self.diag.last_rx_comp_code;
        out[0x26] = self.tx_inflight_count;
        out[0x27] = flags;
        out[0x28..0x2C].copy_from_slice(&hw_epenable.to_le_bytes());
        out[0x2C..0x30].copy_from_slice(&hw_eprunning.to_le_bytes());
        out[0x30..0x34].copy_from_slice(&self.diag.xfer_errors.to_le_bytes());
        out[0x34] = self.diag.last_err_pei;
        out[0x35] = self.diag.last_err_comp;
        out[0x36..0x38].copy_from_slice(&self.diag.last_tx_len.to_le_bytes());
        out[0x38..0x3C].copy_from_slice(&self.diag.rx_nak_backpressure.to_le_bytes());
        let stall_drop =
            ((self.diag.ep0_stalls & 0xFFFF) << 16) | (self.diag.tx_full_drops & 0xFFFF);
        out[0x3C..0x40].copy_from_slice(&stall_drop.to_le_bytes());
        out
    }

    /// Handle Vendor EP0 requests:
    /// - Diagnostic read (`bmRequestType = 0xC0`, `bRequest = 0xBA`, `wIndex = 0`)
    /// - Local-USB-only graceful reboot to `boot1` (`bmRequestType = 0x40`, `bRequest = 0xB1`,
    ///   `wValue = 0xBA01`, `wIndex = 0xB007`, `wLength = 0`).
    #[cold]
    #[inline(never)]
    fn handle_vendor_setup(&mut self, setup: SetupPacket, setup_tag: u8) {
        const VENDOR_REQ_BAO_REBOOT_BOOT1: u8 = 0xB1;
        const VENDOR_REBOOT_WVALUE: u16 = 0xBA01;
        const VENDOR_REBOOT_WINDEX: u16 = 0xB007;

        if setup.bm_request_type == 0x40
            && setup.b_request == VENDOR_REQ_BAO_REBOOT_BOOT1
            && setup.w_value == VENDOR_REBOOT_WVALUE
            && setup.w_index == VENDOR_REBOOT_WINDEX
            && setup.w_length == 0
        {
            // Helium #112 LOW-03: latch reboot request ONLY when EP0 ACK TRB actually enqueues.
            if self.backend.ep0_ack_no_data_checked(setup_tag) {
                self.ep0_reboot_requested = true;
            }
            return;
        }
        // Helium #41 LOW-07: Reject non-zero `wIndex` on vendor diagnostic requests.
        if setup.bm_request_type != 0xC0
            || setup.b_request != VENDOR_REQ_BAO_DIAG
            || setup.w_index != 0
        {
            self.stall_ep0(setup.is_device_to_host(), setup_tag);
            return;
        }
        match setup.w_value {
            0 => {
                let page = self.encode_vendor_diag_page0();
                self.backend
                    .ep0_send(&page, setup.w_length as usize, setup_tag);
            }
            _ => self.stall_ep0(true, setup_tag),
        }
    }

    /// Strictly decode USB 2.0 endpoint `wIndex` (`u16`), rejecting non-zero reserved bits
    /// (`bits [15:8]` and `bits [6:4]` must be 0 per USB 2.0 §9.4 — `Helium #34 LOW-5`).
    #[inline]
    fn decode_ep_index(w_index: u16) -> Option<(u8, bool)> {
        if (w_index & !0x008F) != 0 {
            return None;
        }
        let ep_num = (w_index & 0x0F) as u8;
        let dir = if (w_index & 0x80) != 0 {
            DIR_IN
        } else {
            DIR_OUT
        };
        Some((ep_num, dir))
    }

    #[cold]
    #[inline(never)]
    fn handle_standard_setup(&mut self, setup: SetupPacket, setup_tag: u8) {
        const COMM_IF: u16 = NCM_COMM_IF_NUM as u16;
        const DATA_IF: u16 = NCM_DATA_IF_NUM as u16;
        const ACM_COMM_IF: u16 = ACM_COMM_IF_NUM as u16;
        const ACM_DATA_IF: u16 = ACM_DATA_IF_NUM as u16;
        match setup.b_request {
            USB_REQ_GET_STATUS => {
                // Helium #41 LOW-07: USB 2.0 §9.4.5 requires `wValue == 0` and `wLength == 2`.
                if !setup.is_device_to_host() || setup.w_value != 0 || setup.w_length != 2 {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                let mut status: u16 = 0;
                match setup.recipient() {
                    USB_RECIP_DEVICE => {
                        if setup.w_index != 0 {
                            self.stall_ep0(true, setup_tag);
                            return;
                        }
                        status = 0x0000; // bus-powered, no remote wakeup
                    }
                    USB_RECIP_INTERFACE => {
                        if !self.is_configured()
                            || (setup.w_index != COMM_IF
                                && setup.w_index != DATA_IF
                                && setup.w_index != ACM_COMM_IF
                                && setup.w_index != ACM_DATA_IF)
                        {
                            self.stall_ep0(true, setup_tag);
                            return;
                        }
                        status = 0x0000;
                    }
                    USB_RECIP_ENDPOINT => {
                        let Some((ep_num, dir)) = Self::decode_ep_index(setup.w_index) else {
                            self.stall_ep0(true, setup_tag);
                            return;
                        };
                        if ep_num != 0 {
                            if !self.is_configured() || !self.backend.ep_is_enabled(ep_num, dir) {
                                self.stall_ep0(true, setup_tag);
                                return;
                            }
                            if self.ep_is_halted_any(ep_num, dir) {
                                status = 0x0001;
                            }
                        }
                    }
                    _ => {
                        self.stall_ep0(true, setup_tag);
                        return;
                    }
                }
                self.backend
                    .ep0_send(&status.to_le_bytes(), setup.w_length as usize, setup_tag);
            }
            USB_REQ_CLEAR_FEATURE | USB_REQ_SET_FEATURE => {
                let is_set = setup.b_request == USB_REQ_SET_FEATURE;
                if setup.is_device_to_host() || setup.w_length != 0 {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                if setup.recipient() != USB_RECIP_ENDPOINT || setup.w_value != 0 {
                    self.stall_ep0(false, setup_tag);
                    return;
                }
                let Some((ep_num, dir)) = Self::decode_ep_index(setup.w_index) else {
                    self.stall_ep0(false, setup_tag);
                    return;
                };
                if ep_num != 0 {
                    // Helium #41 LOW-01: Refuse ENDPOINT_HALT on disable-failed EPs
                    // and stall EP0 if hardware `ep_halt()`/`ep_unhalt()` fails.
                    let pei = pei_of(ep_num, dir);
                    if !self.is_configured()
                        || !self.backend.ep_is_enabled(ep_num, dir)
                        || (pei < PEI_COUNT && self.ep_disable_failed[pei])
                    {
                        self.stall_ep0(false, setup_tag);
                        return;
                    }
                    let res = if is_set {
                        self.backend.ep_halt(ep_num, dir, setup_tag)
                    } else {
                        self.backend.ep_unhalt(ep_num, dir)
                    };
                    if res.is_err() {
                        self.stall_ep0(false, setup_tag);
                        return;
                    }
                    if is_set {
                        if pei < PEI_COUNT {
                            self.ep_halted[pei] = true;
                        }
                    } else {
                        self.reclaim_unhalted_ep(ep_num, dir);
                    }
                }
                self.backend.ep0_ack_no_data(setup_tag);
            }
            USB_REQ_SET_ADDRESS => {
                // Helium #99 MED-2: USB 2.0 §9.4.6 forbids SET_ADDRESS while Configured!
                if setup.is_device_to_host()
                    || setup.recipient() != USB_RECIP_DEVICE
                    || setup.w_index != 0
                    || setup.w_length != 0
                    || setup.w_value > 127
                    || self.is_configured()
                {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                let addr = setup.w_value as u8;
                if self.backend.ep0_set_address_checked(addr, setup_tag) {
                    self.state = if addr == 0 {
                        UsbDeviceState::Default
                    } else {
                        UsbDeviceState::Address
                    };
                } else {
                    self.stall_ep0(false, setup_tag);
                }
            }
            USB_REQ_GET_DESCRIPTOR => {
                if !setup.is_device_to_host() || setup.recipient() != USB_RECIP_DEVICE {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                self.handle_get_descriptor(
                    setup.w_value,
                    setup.w_index,
                    setup.w_length as usize,
                    setup_tag,
                );
            }
            USB_REQ_GET_CONFIGURATION => {
                if !setup.is_device_to_host()
                    || setup.recipient() != USB_RECIP_DEVICE
                    || setup.w_value != 0
                    || setup.w_index != 0
                {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                let cfg = [u8::from(self.is_configured())];
                self.backend
                    .ep0_send(&cfg, setup.w_length as usize, setup_tag);
            }
            USB_REQ_SET_CONFIGURATION => {
                // Helium #99 LOW-2: Reject SET_CONFIGURATION in Detached/Powered states and do
                // not promote Default -> Address on SET_CONFIGURATION(0) when not configured.
                if setup.is_device_to_host()
                    || setup.recipient() != USB_RECIP_DEVICE
                    || setup.w_index != 0
                    || setup.w_length != 0
                    || matches!(self.state, UsbDeviceState::Detached | UsbDeviceState::Powered)
                {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                match setup.w_value {
                    0 => {
                        let res = self.disable_all_non_ep0();
                        if self.is_configured() {
                            self.state = UsbDeviceState::Address;
                        }
                        if res.is_ok() {
                            self.backend.ep0_ack_no_data(setup_tag);
                        } else {
                            self.stall_ep0(false, setup_tag);
                        }
                    }
                    1 => {
                        if self.disable_all_non_ep0().is_err() {
                            self.state = UsbDeviceState::Address;
                            self.stall_ep0(false, setup_tag);
                            return;
                        }
                        self.ntb_in_max_size = NTB16_MAX_SIZE as u32;
                        self.ntb_in_max_datagrams = NTB16_MAX_DATAGRAMS as u16;
                        // Enable NCM EP1 IN (Interrupt) + composite CDC-ACM endpoints
                        // (EP3 IN Interrupt, EP4 OUT/IN Bulk). NCM Data IF 1 starts in Alt 0
                        // (0 Bulk endpoints until host issues SET_INTERFACE(1, 1))!
                        let int_iv = if matches!(self.speed, PortSpeed::FullSpeed) {
                            FS_INT_INTERVAL
                        } else {
                            HS_INT_INTERVAL
                        };
                        let bulk_mps = self.speed.bulk_mps();
                        let cfg_eps = [
                            (NCM_NOTIF_EP_NUM, DIR_IN, NCM_INT_MPS, EpType::IntrIn, int_iv),
                            (ACM_NOTIF_EP_NUM, DIR_IN, ACM_INT_MPS, EpType::IntrIn, int_iv),
                            (ACM_DATA_EP_NUM, DIR_OUT, bulk_mps, EpType::BulkOut, 0),
                            (ACM_DATA_EP_NUM, DIR_IN, bulk_mps, EpType::BulkIn, 0),
                        ];
                        for &(ep_num, dir, mps, ep_type, iv) in &cfg_eps {
                            if self.backend.ep_enable(ep_num, dir, mps, ep_type, iv).is_err() {
                                let _ = self.disable_all_non_ep0();
                                self.state = UsbDeviceState::Address;
                                self.stall_ep0(false, setup_tag);
                                return;
                            }
                        }
                        for &(ep_num, dir, _, _, _) in &cfg_eps {
                            self.ep_halted[pei_of(ep_num, dir)] = false;
                        }
                        self.acm_tx_inflight = false;
                        self.acm_rx_armed = false;
                        self.pending_acm_rx_arm = true;
                        self.state = UsbDeviceState::Configured;
                        self.backend.ep0_ack_no_data(setup_tag);
                    }
                    _ => self.stall_ep0(false, setup_tag),
                }
            }
            USB_REQ_GET_INTERFACE => {
                if !setup.is_device_to_host()
                    || setup.recipient() != USB_RECIP_INTERFACE
                    || setup.w_value != 0
                    || !self.is_configured()
                {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                let alt = match setup.w_index {
                    COMM_IF | ACM_COMM_IF | ACM_DATA_IF => 0u8,
                    DATA_IF => self.data_if_alt,
                    _ => {
                        self.stall_ep0(true, setup_tag);
                        return;
                    }
                };
                self.backend
                    .ep0_send(&[alt], setup.w_length as usize, setup_tag);
            }
            USB_REQ_SET_INTERFACE => {
                if setup.is_device_to_host()
                    || setup.recipient() != USB_RECIP_INTERFACE
                    || setup.w_length != 0
                    || !self.is_configured()
                {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                match (setup.w_index, setup.w_value) {
                    (COMM_IF, 0) | (ACM_COMM_IF, 0) | (ACM_DATA_IF, 0) => {
                        self.backend.ep0_ack_no_data(setup_tag);
                    }
                    (DATA_IF, 0) => {
                        if self.disable_data_endpoints().is_ok() {
                            self.backend.ep0_ack_no_data(setup_tag);
                        } else {
                            self.stall_ep0(false, setup_tag);
                        }
                    }
                    (DATA_IF, 1) => {
                        if self.enable_data_endpoints().is_ok() {
                            self.backend.ep0_ack_no_data(setup_tag);
                        } else {
                            self.stall_ep0(false, setup_tag);
                        }
                    }
                    _ => self.stall_ep0(false, setup_tag),
                }
            }
            USB_REQ_SET_ISOCH_DELAY => {
                if setup.is_device_to_host()
                    || setup.recipient() != USB_RECIP_DEVICE
                    || setup.w_index != 0
                    || setup.w_length != 0
                {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                self.backend.ep0_ack_no_data(setup_tag);
            }
            USB_REQ_SET_SEL => {
                self.stall_ep0(setup.is_device_to_host(), setup_tag);
            }
            _ => self.stall_ep0(setup.is_device_to_host(), setup_tag),
        }
    }

    #[cold]
    #[inline(never)]
    fn handle_get_descriptor(&mut self, w_value: u16, w_index: u16, req_len: usize, setup_tag: u8) {
        let desc_type = (w_value >> 8) as u8;
        let desc_idx = (w_value & 0xFF) as u8;
        let is_hs = !matches!(self.speed, PortSpeed::FullSpeed | PortSpeed::LowSpeed);

        // Helium #34 LOW-5: USB 2.0 §9.4.3 requires `wIndex == 0` for all non-string descriptors.
        if desc_type != USB_DT_STRING && w_index != 0 {
            self.stall_ep0(true, setup_tag);
            return;
        }

        match desc_type {
            USB_DT_DEVICE if desc_idx == 0 => {
                self.backend.ep0_send(&DEVICE_DESCRIPTOR, req_len, setup_tag);
            }
            USB_DT_DEVICE_QUALIFIER if desc_idx == 0 => {
                self.backend
                    .ep0_send(&DEVICE_QUALIFIER_DESCRIPTOR, req_len, setup_tag);
            }
            USB_DT_CONFIG if desc_idx == 0 => {
                let src = if is_hs { &CONFIG_DESC_HS } else { &CONFIG_DESC_FS };
                self.backend.ep0_send(src, req_len, setup_tag);
            }
            USB_DT_OTHER_SPEED_CONFIG if desc_idx == 0 => {
                let src = if is_hs {
                    &OTHER_SPEED_DESC_FS
                } else {
                    &OTHER_SPEED_DESC_HS
                };
                self.backend.ep0_send(src, req_len, setup_tag);
            }
            USB_DT_STRING => {
                let mut tmp = [0u8; 128];
                let total = match desc_idx {
                    STR_IDX_LANGID => {
                        tmp[..4].copy_from_slice(&[4, USB_DT_STRING, 0x09, 0x04]);
                        4
                    }
                    STR_IDX_MANUFACTURER => encode_string_descriptor(DEFAULT_MANUFACTURER, &mut tmp),
                    STR_IDX_PRODUCT => encode_string_descriptor(DEFAULT_PRODUCT, &mut tmp),
                    STR_IDX_SERIAL => {
                        let slen = self.serial_len as usize;
                        let s = core::str::from_utf8(&self.serial_buf[..slen])
                            .unwrap_or(DEFAULT_SERIAL);
                        encode_string_descriptor(s, &mut tmp)
                    }
                    STR_IDX_MAC_ADDRESS => encode_mac_string_descriptor(self.host_mac, &mut tmp),
                    _ => {
                        self.stall_ep0(true, setup_tag);
                        return;
                    }
                };
                self.backend.ep0_send(&tmp[..total], req_len, setup_tag);
            }
            USB_DT_BOS => {
                self.stall_ep0(true, setup_tag);
            }
            _ => {
                self.stall_ep0(true, setup_tag);
            }
        }
    }

    /// USB CDC-NCM 1.0 (IF 0) and CDC-ACM (IF 2) Class Control Requests.
    #[cold]
    #[inline(never)]
    fn handle_class_setup(&mut self, setup: SetupPacket, setup_tag: u8) {
        if !self.is_configured() || setup.recipient() != USB_RECIP_INTERFACE {
            self.stall_ep0(setup.is_device_to_host(), setup_tag);
            return;
        }

        if setup.w_index == ACM_COMM_IF_NUM as u16 {
            match setup.b_request {
                CDC_REQ_SET_LINE_CODING => {
                    if setup.is_device_to_host() || setup.w_value != 0 || setup.w_length != 7 {
                        self.stall_ep0(setup.is_device_to_host(), setup_tag);
                        return;
                    }
                    if self.backend.ep0_receive_bounded(7, setup_tag) {
                        self.ep0_pending_out = Ep0PendingOut::SetLineCoding {
                            setup_tag: setup_tag & 0x03,
                        };
                    } else {
                        self.stall_ep0(false, setup_tag);
                    }
                }
                CDC_REQ_GET_LINE_CODING => {
                    if !setup.is_device_to_host() || setup.w_value != 0 || setup.w_length == 0 {
                        self.stall_ep0(true, setup_tag);
                        return;
                    }
                    self.backend.ep0_send(
                        &self.acm_line_coding,
                        setup.w_length as usize,
                        setup_tag,
                    );
                }
                CDC_REQ_SET_CONTROL_LINE_STATE => {
                    if setup.is_device_to_host() || setup.w_length != 0 {
                        self.stall_ep0(setup.is_device_to_host(), setup_tag);
                        return;
                    }
                    self.acm_dtr = (setup.w_value & 0x0001) != 0;
                    self.backend.ep0_ack_no_data(setup_tag);
                }
                _ => {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                }
            }
            return;
        }

        if setup.w_index != NCM_COMM_IF_NUM as u16 {
            self.stall_ep0(setup.is_device_to_host(), setup_tag);
            return;
        }

        match setup.b_request {
            CDC_REQ_GET_NTB_PARAMETERS => {
                if !setup.is_device_to_host() || setup.w_value != 0 {
                    self.stall_ep0(true, setup_tag);
                    return;
                }
                let params = NtbParameters::BAO1X_DEFAULT.to_le_bytes();
                self.backend
                    .ep0_send(&params, setup.w_length as usize, setup_tag);
            }
            CDC_REQ_GET_NTB_FORMAT => {
                if !setup.is_device_to_host() || setup.w_value != 0 {
                    self.stall_ep0(true, setup_tag);
                    return;
                }
                // 0x0000 = NTB-16
                let fmt = 0u16.to_le_bytes();
                self.backend
                    .ep0_send(&fmt, setup.w_length as usize, setup_tag);
            }
            CDC_REQ_SET_NTB_FORMAT => {
                // Only NTB-16 (wValue == 0x0000) is supported; NTB-32 (0x0001) stalls cleanly.
                if setup.is_device_to_host() || setup.w_value != 0 || setup.w_length != 0 {
                    self.stall_ep0(false, setup_tag);
                    return;
                }
                self.backend.ep0_ack_no_data(setup_tag);
            }
            CDC_REQ_GET_NTB_INPUT_SIZE => {
                if !setup.is_device_to_host() || setup.w_value != 0 {
                    self.stall_ep0(true, setup_tag);
                    return;
                }
                let bytes = self.ntb_in_max_size.to_le_bytes();
                self.backend
                    .ep0_send(&bytes, setup.w_length as usize, setup_tag);
            }
            CDC_REQ_SET_NTB_INPUT_SIZE => {
                let len = setup.w_length as usize;
                // Accept both 4-byte standard form and 8-byte extended form
                if setup.is_device_to_host() || setup.w_value != 0 || (len != 4 && len != 8) {
                    self.stall_ep0(setup.is_device_to_host(), setup_tag);
                    return;
                }
                // Flush any in-progress TX NTB16 built under the previous input size.
                let _ = self.flush_tx();
                if self.backend.ep0_receive_bounded(len, setup_tag) {
                    self.ep0_pending_out = Ep0PendingOut::SetNtbInputSize {
                        expected_len: len as u8,
                        setup_tag: setup_tag & 0x03,
                    };
                } else {
                    self.stall_ep0(false, setup_tag);
                }
            }
            CDC_REQ_SET_ETHERNET_PACKET_FILTER => {
                if setup.is_device_to_host() || setup.w_length != 0 {
                    self.stall_ep0(false, setup_tag);
                    return;
                }
                self.eth_packet_filter = setup.w_value;
                self.backend.ep0_ack_no_data(setup_tag);
            }
            _ => {
                self.stall_ep0(setup.is_device_to_host(), setup_tag);
            }
        }
    }
    /// Common TX readiness, link, halt, `pending_tx_flush` (`Audit #66 LOW-01`), and frame
    /// length validation shared by `send_frame` and `send_tcp_frame_direct`.
    #[inline(always)]
    fn prepare_tx_send(&mut self, frame_len: usize) -> Result<(), NetError> {
        // Skip redundant Event Ring polls when link is up and either nothing is in flight or
        // `ExplicitFlush` still has ready TX capacity (e.g., packing a 5-frame bulk burst).
        // Audit #66 LOW-01: Also poll when `pending_tx_flush` is set so deferred post-unhalt
        // flush drains before we touch TX staging slots.
        if !self.is_link_up()
            || self.pending_tx_flush
            || (self.tx_inflight_count > 0
                && (self.tx_coalesce == TxCoalesceMode::ImmediateWhenIdle || !self.tx_ready()))
        {
            self.poll_pending_events();
        }

        if !self.is_link_up() {
            return Err(NetError::LinkDown);
        }
        let pei_in = pei_of(NCM_DATA_EP_NUM, DIR_IN);
        if !self.backend.ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN) || self.ep_disable_failed[pei_in] {
            return Err(NetError::LinkDown);
        }
        if self.ep_is_halted_any(NCM_DATA_EP_NUM, DIR_IN) {
            return Err(NetError::TxFull);
        }
        // Audit #66 LOW-01: If Event Ring draining hit its per-poll cap and left `pending_tx_flush`
        // set, fail closed with `TxFull` instead of falling through and allocating a second
        // `Building` slot while `tx_building_slot` cannot be flushed yet.
        if self.pending_tx_flush {
            self.diag.tx_full_drops = self.diag.tx_full_drops.wrapping_add(1);
            return Err(NetError::TxFull);
        }
        if !(ETH_MIN_FRAME_LEN..=ETH_MAX_FRAME_LEN).contains(&frame_len) {
            return Err(NetError::FrameTooLarge);
        }
        Ok(())
    }

    #[inline(always)]
    fn maybe_flush_after_push(&mut self) {
        if (self.tx_coalesce == TxCoalesceMode::ImmediateWhenIdle && self.tx_inflight_count == 0)
            || !self.tx_builder.can_fit_min_frame()
        {
            let _ = self.flush_tx();
        }
    }
}

// ---------------------------------------------------------------------------
// Direct `bao_traits::NetDevice` Implementation
// ---------------------------------------------------------------------------

impl<B: UdcBackend> NetDevice for CorigineNcm<B> {
    fn mtu(&self) -> usize {
        1500
    }

    fn mac_addr(&self) -> [u8; 6] {
        self.device_mac
    }

    #[inline]
    fn tx_ready(&self) -> bool {
        CorigineNcm::tx_ready(self)
    }

    #[inline]
    fn poll_hw_io(&mut self) {
        self.poll_pending_events();
        let _ = self.flush_tx();
    }

    fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
        // Only poll hardware Event Ring when our parsed RX FIFO is empty; while draining
        // multi-frame NTB16s (up to 5 MTU or 32 ACKs), avoid redundant MMIO/IFRAM1 polls!
        if self.ready_rx_len == 0 {
            self.poll_pending_events();
        }

        while self.ready_rx_len > 0 {
            let slot = self.ready_rx_fifo[self.ready_rx_head] as usize;
            let (frame_span, slot_done) = match self.rx_slots[slot] {
                RxSlotState::Ready { ref mut next_idx } => {
                    let parsed = &self.rx_parsed[slot];
                    let idx = *next_idx as usize;
                    let span = parsed.entry(idx);
                    if span.is_some() {
                        *next_idx += 1;
                    }
                    let done = (*next_idx as usize) >= parsed.len();
                    (span, done)
                }
                _ => (None, true),
            };

            let mut out_len = None;
            if let Some((off, len)) = frame_span {
                if len <= buf.len() {
                    if self.backend.rx_slot_read(slot, off, &mut buf[..len]) {
                        self.diag.rx_frames = self.diag.rx_frames.wrapping_add(1);
                        self.diag.rx_bytes = self.diag.rx_bytes.wrapping_add(len as u64);
                        out_len = Some(len);
                    }
                } else {
                    self.diag.rx_frame_too_large = self.diag.rx_frame_too_large.wrapping_add(1);
                }
            }

            if slot_done {
                self.rx_slots[slot] = RxSlotState::Free;
                self.ready_rx_head = (self.ready_rx_head + 1) % NCM_RX_SLOTS;
                self.ready_rx_len -= 1;
                self.arm_free_rx_slots();
            }

            if out_len.is_some() {
                return out_len;
            }
        }
        None
    }

    fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
        self.prepare_tx_send(frame.len())?;

        // Try appending into an already-open TX NTB16 staging slot first
        if let Some(slot) = self.tx_building_slot {
            match self
                .backend
                .tx_slot_push_frame(slot as usize, &mut self.tx_builder, frame)
            {
                Ok(()) => {
                    self.maybe_flush_after_push();
                    return Ok(());
                }
                Err(NtbError::Full) => {
                    // Flush full slot and acquire a fresh slot below.
                    // Audit #66 LOW-01: Never fall through and overwrite `tx_building_slot` if
                    // `flush_tx()` declined to clear it (would strand `slot` in `Building`).
                    let _ = self.flush_tx();
                    if self.tx_building_slot.is_some() {
                        self.diag.tx_full_drops = self.diag.tx_full_drops.wrapping_add(1);
                        return Err(NetError::TxFull);
                    }
                }
                Err(NtbError::InvalidFrameLen) => return Err(NetError::FrameTooLarge),
                Err(_) => return Err(NetError::HardwareFault),
            }
        }

        // Acquire a fresh Free TX slot
        let Some(slot) = self.find_free_tx_slot() else {
            self.diag.tx_full_drops = self.diag.tx_full_drops.wrapping_add(1);
            return Err(NetError::TxFull);
        };

        self.tx_builder.reset(
            self.ntb_in_max_size as usize,
            self.ntb_in_max_datagrams as usize,
        );
        match self
            .backend
            .tx_slot_push_frame(slot as usize, &mut self.tx_builder, frame)
        {
            Ok(()) => {
                self.tx_slots[slot as usize] = TxSlotState::Building;
                self.tx_building_slot = Some(slot);
                self.maybe_flush_after_push();
                Ok(())
            }
            Err(NtbError::InvalidFrameLen) => Err(NetError::FrameTooLarge),
            Err(_) => Err(NetError::HardwareFault),
        }
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    fn send_tcp_frame_direct(
        &mut self,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<bool, NetError> {
        self.prepare_tx_send(frame_len)?;

        // Try appending into an already-open TX NTB16 staging slot first
        if let Some(slot) = self.tx_building_slot {
            match self.backend.tx_slot_push_tcp_direct(
                slot as usize,
                &mut self.tx_builder,
                frame_len,
                hdr_words,
                tcp_partial_sum,
                p1,
                p2,
            ) {
                Ok(true) => {
                    self.maybe_flush_after_push();
                    return Ok(true);
                }
                Ok(false) => return Ok(false),
                Err(NtbError::Full) => {
                    // Flush full slot and acquire a fresh slot below.
                    // Audit #66 LOW-01: Never fall through and overwrite `tx_building_slot` if
                    // `flush_tx()` declined to clear it (would strand `slot` in `Building`).
                    let _ = self.flush_tx();
                    if self.tx_building_slot.is_some() {
                        self.diag.tx_full_drops = self.diag.tx_full_drops.wrapping_add(1);
                        return Err(NetError::TxFull);
                    }
                }
                Err(NtbError::InvalidFrameLen) => return Err(NetError::FrameTooLarge),
                Err(_) => return Err(NetError::HardwareFault),
            }
        }

        // Acquire a fresh Free TX slot
        let Some(slot) = self.find_free_tx_slot() else {
            self.diag.tx_full_drops = self.diag.tx_full_drops.wrapping_add(1);
            return Err(NetError::TxFull);
        };

        self.tx_builder.reset(
            self.ntb_in_max_size as usize,
            self.ntb_in_max_datagrams as usize,
        );
        match self.backend.tx_slot_push_tcp_direct(
            slot as usize,
            &mut self.tx_builder,
            frame_len,
            hdr_words,
            tcp_partial_sum,
            p1,
            p2,
        ) {
            Ok(true) => {
                self.tx_slots[slot as usize] = TxSlotState::Building;
                self.tx_building_slot = Some(slot);
                self.maybe_flush_after_push();
                Ok(true)
            }
            Ok(false) => Ok(false),
            Err(NtbError::InvalidFrameLen) => Err(NetError::FrameTooLarge),
            Err(_) => Err(NetError::HardwareFault),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_all_udc_calls_fail_cleanly(hw: &mut CorigineHwBackend) {
        assert!(!hw.is_initialized());
        assert!(!hw.ep0_set_address(1, 0));
        hw.ep0_send(&[1, 2, 3, 4], 4, 0);
        hw.ep0_ack_no_data(0);
        assert!(!hw.ep0_ack_no_data_checked(0));
        assert!(!hw.ep0_receive_bounded(8, 0));
        hw.ep0_stall(false, 0);
        assert_eq!(
            hw.ep_enable(NCM_DATA_EP_NUM, DIR_IN, 512, EpType::BulkIn, 0),
            Err(UdcError::CommandFailed(0xFD))
        );
        assert_eq!(hw.ep_disable(NCM_DATA_EP_NUM, DIR_IN), Ok(()));
        assert_eq!(hw.ep_halt(0, false, 0), Err(UdcError::CommandFailed(0xFD)));
        assert_eq!(
            hw.ep_halt(NCM_DATA_EP_NUM, DIR_IN, 0),
            Err(UdcError::CommandFailed(0xFD))
        );
        assert_eq!(hw.ep_unhalt(NCM_DATA_EP_NUM, DIR_IN), Ok(()));
        assert!(!hw.submit_intr_in(0, &[0u8; 8]));
        assert!(!hw.submit_bulk_out(0, NCM_RX_SLOT_BYTES));
        assert!(!hw.submit_bulk_in(0, 64));
        let mut tmp_rx = [0u8; 16];
        assert!(!hw.rx_slot_read(0, 0, &mut tmp_rx));
        assert_eq!(hw.rx_slot_parse(0, 64), Err(NtbError::BufferTooSmall));
        let mut builder = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
        assert_eq!(
            hw.tx_slot_push_frame(0, &mut builder, &[0u8; 64]),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_push_tcp_direct(0, &mut builder, 54, &[0u32; 14], 0, &[], &[]),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_finish(0, &mut builder, 0, 512),
            Err(NtbError::BufferTooSmall)
        );
        assert!(!hw.begin_event_drain(false));
        assert!(hw.pop_event().is_none());
        assert!(!hw.commit_erdp_and_check_more());
        hw.finish_event_drain();
        assert_eq!(hw.hw_ep_regs(), (0, 0));
    }

    #[test]
    fn corigine_hw_backend_pre_bringup_and_post_teardown_guard() {
        // 1. Pre-bringup: all safe UdcBackend calls must fail cleanly without NULL deref or underflow.
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        assert_all_udc_calls_fail_cleanly(&mut hw);

        // 2. Even if `initialized == true` while an endpoint ring is disabled (`base_addr == 0`,
        //    `trb_count == 0`), ep0_* and submit_* must still return cleanly without UB/underflow.
        hw.initialized = true;
        assert!(!hw.ep0_set_address(2, 1));
        hw.ep0_send(&[0xAA; 16], 16, 1);
        hw.ep0_ack_no_data(1);
        assert!(!hw.ep0_receive_bounded(4, 1));
        hw.ep0_stall(true, 1);
        assert_eq!(hw.ep_halt(0, true, 1), Ok(()));
        assert_eq!(
            hw.ep_halt(NCM_DATA_EP_NUM, DIR_IN, 1),
            Err(UdcError::CommandFailed(0xFE))
        );
        assert!(!hw.submit_intr_in(0, &[0u8; 8]));
        assert!(!hw.submit_bulk_out(0, NCM_RX_SLOT_BYTES));
        assert!(!hw.submit_bulk_in(0, 64));

        // 3. Simulate active post-bringup rings + DMA ownership, then teardown_for_reboot().
        hw.irq_enabled = true;
        hw.ep0_dq_idx = 13;
        for &pei in &[
            0usize,
            pei_of(NCM_NOTIF_EP_NUM, DIR_IN),
            pei_of(NCM_DATA_EP_NUM, DIR_IN),
            pei_of(NCM_DATA_EP_NUM, DIR_OUT),
        ] {
            hw.ep_rings[pei] = EpRingState {
                base_addr: DEFAULT_UDC_IFRAM_BASE + OFF_EP0_TR,
                trb_count: UDC_EP0_TR_TRBS,
                enq_idx: 3,
                pcs: false,
                enabled: true,
                halted: false,
                disable_failed: false,
            };
        }
        assert_eq!(hw.ep0_inflight_trbs(), 5); // (3 + 15 - 13) % 15 = 5
        hw.rx_dma_owned[0] = true;
        hw.tx_dma_owned[0] = true;
        hw.intr_dma_owned[0] = true;
        hw.rx_slot_trb[0] = DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR;
        hw.tx_slot_trb[0] = DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + 16;
        hw.intr_slot_trb[0] = DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + 32;

        // HIGH-05: OOB and DMA-owned slot accessors return false / Err cleanly without panicking!
        let mut rx_probe = [0u8; 16];
        let mut tx_builder = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
        assert!(!hw.rx_slot_read(0, 0, &mut rx_probe));
        assert!(!hw.rx_slot_read(NCM_RX_SLOTS, 0, &mut rx_probe));
        assert_eq!(hw.rx_slot_parse(0, 64), Err(NtbError::BufferTooSmall));
        assert_eq!(
            hw.rx_slot_parse(NCM_RX_SLOTS, 64),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_push_frame(0, &mut tx_builder, &[0u8; 64]),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_push_frame(NCM_TX_SLOTS, &mut tx_builder, &[0u8; 64]),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_finish(0, &mut tx_builder, 0, 512),
            Err(NtbError::BufferTooSmall)
        );
        assert_eq!(
            hw.tx_slot_finish(NCM_TX_SLOTS, &mut tx_builder, 0, 512),
            Err(NtbError::BufferTooSmall)
        );

        // F-04: calling ep_enable on an already-enabled endpoint returns EpAlreadyEnabled!
        assert_eq!(
            hw.ep_enable(NCM_DATA_EP_NUM, DIR_IN, 512, EpType::BulkIn, 0),
            Err(UdcError::EpAlreadyEnabled)
        );
        // F-12: submit_intr_in rejects a slot that is already DMA-owned!
        assert!(!hw.submit_intr_in(0, &[0u8; 8]));

        let mut waited_ms = 0u32;
        hw.teardown_for_reboot(&mut |ms| waited_ms += ms);
        assert_eq!(waited_ms, 150);
        assert!(!hw.irq_enabled);
        assert_eq!(hw.ep0_dq_idx(), 0);
        assert_eq!(hw.ep0_inflight_trbs(), 0);
        assert_eq!(hw.rx_dma_owned, [false; NCM_RX_SLOTS]);
        assert_eq!(hw.tx_dma_owned, [false; NCM_TX_SLOTS]);
        assert_eq!(hw.intr_dma_owned, [false; NCM_INTR_SLOTS]);
        assert_eq!(hw.rx_slot_trb, [0; NCM_RX_SLOTS]);
        assert_eq!(hw.tx_slot_trb, [0; NCM_TX_SLOTS]);
        assert_eq!(hw.intr_slot_trb, [0; NCM_INTR_SLOTS]);
        for ring in &hw.ep_rings {
            assert!(!ring.enabled);
            assert_eq!(ring.base_addr, 0);
            assert_eq!(ring.trb_count, 0);
        }

        // 4. Post-teardown: every safe UdcBackend call must again fail cleanly without panic/UB.
        assert_all_udc_calls_fail_cleanly(&mut hw);
    }

    #[test]
    fn f02_ep0_ring_saturation_refuses_wrap_over_live_trbs() {
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        hw.ep_rings[0] = EpRingState {
            base_addr: DEFAULT_UDC_IFRAM_BASE + OFF_EP0_TR,
            trb_count: UDC_EP0_TR_TRBS,
            enq_idx: UDC_EP0_TR_TRBS - 2, // 14 TRBs in flight when dq = 0
            pcs: true,
            enabled: true,
            halted: false,
            disable_failed: false,
        };
        hw.ep0_dq_idx = 0;
        // Max safe in-flight TRBs is `UDC_EP0_TR_TRBS - 2` (= 14, preserving 1 sentinel + 1 Link TRB).
        assert_eq!(hw.ep0_inflight_trbs(), (UDC_EP0_TR_TRBS - 2) as u8);
        assert!(!hw.ep0_has_capacity(1));
        assert!(!hw.ep0_has_capacity(2));
        // Saturated EP0 must cleanly refuse ALL enqueues without touching IFRAM1 or wrapping!
        assert!(!hw.ep0_set_address(7, 1));
        hw.ep0_send(&[1, 2, 3, 4], 4, 1);
        hw.ep0_ack_no_data(1);
        assert!(!hw.ep0_receive_bounded(8, 1));
        hw.ep0_stall(false, 1);
        assert_eq!(hw.ep0_inflight_trbs(), (UDC_EP0_TR_TRBS - 2) as u8);
        assert_eq!(hw.ep_rings[0].enq_idx, UDC_EP0_TR_TRBS - 2);

        // With 13 in-flight TRBs (`enq = 14, dq = 1`), 1-TRB calls fit (`13 + 1 < 15`)
        // while 2-TRB receive_bounded does not!
        hw.ep0_dq_idx = 1;
        assert_eq!(hw.ep0_inflight_trbs(), (UDC_EP0_TR_TRBS - 3) as u8);
        assert!(hw.ep0_has_capacity(1));
        assert!(!hw.ep0_has_capacity(2));
        assert!(!hw.ep0_receive_bounded(4, 2));
        assert_eq!(hw.ep0_inflight_trbs(), (UDC_EP0_TR_TRBS - 3) as u8);
    }

    #[test]
    fn high06_ep0_dq_idx_auto_reclaims_aborted_coalesced_and_wrapped_trbs() {
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        let ring_base = DEFAULT_UDC_IFRAM_BASE + OFF_EP0_TR;
        hw.initialized = true;
        hw.ep_rings[0] = EpRingState {
            base_addr: ring_base,
            trb_count: UDC_EP0_TR_TRBS,
            enq_idx: 10,
            pcs: true,
            enabled: true,
            halted: false,
            disable_failed: false,
        };
        hw.ep0_dq_idx = 0;
        assert_eq!(hw.ep0_inflight_trbs(), 10);

        // Host aborts/coalesces TRBs 0..=4 (stale setup_tag); only TRB 5 emits EventTransfer!
        let trb5 = ring_base + 5 * size_of::<TransferTrb>();
        assert_eq!(
            hw.handle_ep0_transfer_event(trb5 as u32, 0, CompletionCode::SetupTagMismatchError, 0),
            Some(BackendEvent::Ep0Error)
        );
        // Slots 0..=5 must ALL be reclaimed automatically (`ep0_dq_idx = 6`, `inflight = 4`)!
        assert_eq!(hw.ep0_dq_idx(), 6);
        assert_eq!(hw.ep0_inflight_trbs(), 4);

        // Duplicate/stale completion for already-reclaimed TRB 2 must NOT move ep0_dq_idx backward!
        let trb2 = ring_base + 2 * size_of::<TransferTrb>();
        assert!(hw.advance_ep0_dq_for_trb(trb2, 0));
        assert_eq!(hw.ep0_dq_idx(), 6);
        assert_eq!(hw.ep0_inflight_trbs(), 4);

        // Wrap around the Link TRB (enq wraps from 10 -> 3; live slots are 6..15, 0..3 -> 12 in flight)
        hw.ep_rings[0].enq_idx = 3;
        assert_eq!(hw.ep0_inflight_trbs(), 12);

        // Completion for TRB 14 (last usable TRB before Link TRB) wraps ep0_dq_idx to 0!
        let trb14 = ring_base + 14 * size_of::<TransferTrb>();
        assert!(hw.advance_ep0_dq_for_trb(trb14, 0));
        assert_eq!(hw.ep0_dq_idx(), 0);
        assert_eq!(hw.ep0_inflight_trbs(), 3);

        // Completion for TRB 2 drains ring completely (`ep0_dq_idx = 3 == enq_idx`, `inflight = 0`)!
        assert!(hw.advance_ep0_dq_for_trb(trb2, 0));
        assert_eq!(hw.ep0_dq_idx(), 3);
        assert_eq!(hw.ep0_inflight_trbs(), 0);

        // Link TRB (index 15) and invalid/out-of-ring TRB pointers must not corrupt ep0_dq_idx
        hw.ep_rings[0].enq_idx = 5;
        let link_trb = ring_base + (UDC_EP0_TR_TRBS - 1) * size_of::<TransferTrb>();
        assert!(hw.advance_ep0_dq_for_trb(link_trb, 0));
        assert_eq!(hw.ep0_dq_idx(), 3);
        assert!(!hw.advance_ep0_dq_for_trb(DEFAULT_UDC_IFRAM_BASE + OFF_RX_NTB_RING, 0));
        assert_eq!(hw.ep0_dq_idx(), 3);
    }

    /// Minimal deterministic mock backend inside `ncm::tests` with fault injection for
    /// F-01 / F-03 / F-04 / F-06 / F-07 / F-08 / F-10 verification.
    #[repr(C, align(4))]
    struct FaultMockBackend {
        rx_bufs: [[u8; NCM_RX_SLOT_BYTES]; NCM_RX_SLOTS],
        tx_bufs: [[u8; NCM_TX_SLOT_BYTES]; NCM_TX_SLOTS],
        rx_armed: [bool; NCM_RX_SLOTS],
        tx_inflight: [bool; NCM_TX_SLOTS],
        ep_enabled: [bool; PEI_COUNT],
        ep_halted: [bool; PEI_COUNT],
        fail_enable_pei: Option<usize>,
        fail_disable_pei: Option<usize>,
        fail_halt_pei: Option<usize>,
        fail_unhalt_pei: Option<usize>,
        fail_set_address: bool,
        fail_ep0_ack: bool,
        ep0_stalls: u32,
        ep0_acks: u32,
        ep0_receives: u32,
        finish_drain_calls: u32,
        bulk_out_submits: u32,
        bulk_in_submits: u32,
        intr_in_submits: u32,
        erdp_commits: u32,
        events: [Option<BackendEvent>; 256],
        ev_head: usize,
        ev_len: usize,
    }

    impl FaultMockBackend {
        fn new() -> Self {
            Self {
                rx_bufs: [[0u8; NCM_RX_SLOT_BYTES]; NCM_RX_SLOTS],
                tx_bufs: [[0u8; NCM_TX_SLOT_BYTES]; NCM_TX_SLOTS],
                rx_armed: [false; NCM_RX_SLOTS],
                tx_inflight: [false; NCM_TX_SLOTS],
                ep_enabled: [false; PEI_COUNT],
                ep_halted: [false; PEI_COUNT],
                fail_enable_pei: None,
                fail_disable_pei: None,
                fail_halt_pei: None,
                fail_unhalt_pei: None,
                fail_set_address: false,
                fail_ep0_ack: false,
                ep0_stalls: 0,
                ep0_acks: 0,
                ep0_receives: 0,
                finish_drain_calls: 0,
                bulk_out_submits: 0,
                bulk_in_submits: 0,
                intr_in_submits: 0,
                erdp_commits: 0,
                events: [None; 256],
                ev_head: 0,
                ev_len: 0,
            }
        }

        fn push(&mut self, evt: BackendEvent) {
            assert!(self.ev_len < self.events.len());
            let tail = (self.ev_head + self.ev_len) % self.events.len();
            self.events[tail] = Some(evt);
            self.ev_len += 1;
        }
    }

    impl UdcBackend for FaultMockBackend {
        fn is_initialized(&self) -> bool {
            true
        }
        fn ep0_set_address(&mut self, _addr: u8, _setup_tag: u8) {}
        fn ep0_set_address_checked(&mut self, _addr: u8, _setup_tag: u8) -> bool {
            !self.fail_set_address
        }
        fn ep0_send(&mut self, _data: &[u8], _req_len: usize, _setup_tag: u8) {}
        fn ep0_ack_no_data(&mut self, _setup_tag: u8) {
            self.ep0_acks += 1;
        }
        fn ep0_ack_no_data_checked(&mut self, _setup_tag: u8) -> bool {
            if self.fail_ep0_ack {
                return false;
            }
            self.ep0_acks += 1;
            true
        }
        fn ep0_receive_bounded(&mut self, len: usize, _setup_tag: u8) -> bool {
            self.ep0_receives += 1;
            len <= UDC_EP0_BUF_BYTES
        }
        fn ep0_stall(&mut self, _dir_out: bool, _setup_tag: u8) {
            self.ep0_stalls += 1;
        }
        fn ep_enable(
            &mut self,
            ep_num: u8,
            dir: bool,
            _mps: u16,
            _ep_type: EpType,
            _interval: u8,
        ) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            if self.ep_enabled[pei] {
                return Err(UdcError::EpAlreadyEnabled);
            }
            if self.fail_enable_pei == Some(pei) {
                return Err(UdcError::EpEnableTimeout);
            }
            self.ep_enabled[pei] = true;
            self.ep_halted[pei] = false;
            Ok(())
        }
        fn ep_disable(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            if !self.ep_enabled[pei] {
                return Ok(());
            }
            if self.fail_disable_pei == Some(pei) {
                return Err(UdcError::EpStopTimeout);
            }
            self.ep_enabled[pei] = false;
            self.ep_halted[pei] = false;
            if ep_num == NCM_DATA_EP_NUM && dir == DIR_OUT {
                self.rx_armed = [false; NCM_RX_SLOTS];
            } else if ep_num == NCM_DATA_EP_NUM && dir == DIR_IN {
                self.tx_inflight = [false; NCM_TX_SLOTS];
            }
            Ok(())
        }
        fn ep_halt(&mut self, ep_num: u8, dir: bool, _setup_tag: u8) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            if self.fail_halt_pei == Some(pei) {
                return Err(UdcError::EpStopTimeout);
            }
            self.ep_halted[pei] = true;
            Ok(())
        }
        fn ep_unhalt(&mut self, ep_num: u8, dir: bool) -> Result<(), UdcError> {
            let pei = pei_of(ep_num, dir);
            if self.fail_unhalt_pei == Some(pei) {
                return Err(UdcError::EpStopTimeout);
            }
            self.ep_halted[pei] = false;
            if ep_num == NCM_DATA_EP_NUM && dir == DIR_OUT {
                self.rx_armed = [false; NCM_RX_SLOTS];
            } else if ep_num == NCM_DATA_EP_NUM && dir == DIR_IN {
                self.tx_inflight = [false; NCM_TX_SLOTS];
            }
            Ok(())
        }
        fn ep_is_halted(&self, ep_num: u8, dir: bool) -> bool {
            self.ep_halted[pei_of(ep_num, dir)]
        }
        fn ep_is_enabled(&self, ep_num: u8, dir: bool) -> bool {
            self.ep_enabled[pei_of(ep_num, dir)]
        }
        fn submit_intr_in(&mut self, _slot: usize, _data: &[u8]) -> bool {
            self.intr_in_submits += 1;
            self.ep_is_enabled(NCM_NOTIF_EP_NUM, DIR_IN)
                && !self.ep_is_halted(NCM_NOTIF_EP_NUM, DIR_IN)
        }
        fn submit_bulk_out(&mut self, slot: usize, _len: usize) -> bool {
            self.bulk_out_submits += 1;
            if !self.ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT)
                || self.ep_is_halted(NCM_DATA_EP_NUM, DIR_OUT)
                || self.rx_armed[slot]
            {
                return false;
            }
            self.rx_armed[slot] = true;
            true
        }
        fn submit_bulk_in(&mut self, slot: usize, _len: usize) -> bool {
            self.bulk_in_submits += 1;
            if !self.ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN)
                || self.ep_is_halted(NCM_DATA_EP_NUM, DIR_IN)
                || self.tx_inflight[slot]
            {
                return false;
            }
            self.tx_inflight[slot] = true;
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
        fn tx_slot_push_tcp_direct(
            &mut self,
            slot: usize,
            builder: &mut Ntb16Builder,
            frame_len: usize,
            hdr_words: &[u32],
            tcp_partial_sum: u32,
            p1: &[u8],
            p2: &[u8],
        ) -> Result<bool, NtbError> {
            let Some(dst) = self.tx_bufs.get_mut(slot) else {
                return Err(NtbError::BufferTooSmall);
            };
            builder.push_tcp_direct(dst, frame_len, hdr_words, tcp_partial_sum, p1, p2)?;
            Ok(true)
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
            self.ev_len > 0
        }
        fn pop_event(&mut self) -> Option<BackendEvent> {
            if self.ev_len == 0 {
                return None;
            }
            let evt = self.events[self.ev_head].take();
            self.ev_head = (self.ev_head + 1) % self.events.len();
            self.ev_len -= 1;
            evt
        }
        fn commit_erdp(&mut self) {
            self.erdp_commits += 1;
        }
        fn commit_erdp_and_check_more(&mut self) -> bool {
            self.erdp_commits += 1;
            self.ev_len > 0
        }
        fn finish_event_drain(&mut self) {
            self.finish_drain_calls += 1;
        }
    }

    fn setup_ncm_link_up(ncm: &mut CorigineNcm<FaultMockBackend>) {
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_link_up());
    }

    #[test]
    fn f01_f04_ep_enable_and_disable_failures_roll_back_and_stall_ep0() {
        // 1. SET_CONFIGURATION(1) fails when EP1 IN enable fails -> stays Address & stalls EP0!
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.poll_pending_events();
        ncm.backend_mut().fail_enable_pei = Some(pei_of(NCM_NOTIF_EP_NUM, DIR_IN));
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(!ncm.is_configured());
        assert_eq!(ncm.device_state(), UsbDeviceState::Address);
        assert_eq!(ncm.backend().ep0_stalls, 1);

        // 2. Allow EP1 IN to succeed, then fail EP2 IN on SET_INTERFACE(1, 1) ->
        //    must disable EP2 OUT rollback, keep link_up=false / data_if_alt=0, and stall EP0!
        ncm.backend_mut().fail_enable_pei = Some(pei_of(NCM_DATA_EP_NUM, DIR_IN));
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 2,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
            setup_tag: 3,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_configured());
        assert!(!ncm.is_link_up());
        assert_eq!(ncm.data_if_alt(), 0);
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT));
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN));
        assert_eq!(ncm.backend().ep0_stalls, 2);

        // 3. F-01: Bring link up, then fail ep_disable on EP2 OUT during SET_INTERFACE(1, 0) ->
        //    must stall EP0 instead of falsely ACKing!
        ncm.backend_mut().fail_enable_pei = None;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
            setup_tag: 0,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_link_up());

        ncm.backend_mut().fail_disable_pei = Some(pei_of(NCM_DATA_EP_NUM, DIR_OUT));
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 0,
                w_index: 1,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(!ncm.is_link_up());
        assert_eq!(ncm.backend().ep0_stalls, 3);
        // Failed EP2 OUT remains enabled in backend so DMA ownership was NOT prematurely cleared!
        assert!(ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT));
    }

    #[test]
    fn f03_ep_unhalt_reclaims_skipped_rx_and_tx_slots_without_leaking() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);

        // Fill all 6 TX slots to in-flight -> TxFull
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let frame = [0xABu8; 64];
        for _ in 0..NCM_TX_SLOTS {
            ncm.send_frame(&frame).unwrap();
            assert!(ncm.flush_tx());
        }
        assert_eq!(ncm.tx_inflight_slots() as usize, NCM_TX_SLOTS);
        assert_eq!(ncm.send_frame(&frame), Err(NetError::TxFull));

        // Halt & Unhalt EP2 IN (0x82) -> all 6 skipped TX slots must be reclaimed cleanly!
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.tx_inflight_slots(), 0);
        // Can immediately send again!
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        assert_eq!(ncm.tx_inflight_slots(), 1);

        // Halt & Unhalt EP2 OUT (0x02) -> skipped RX slots must be reclaimed and re-armed!
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: NCM_DATA_EP_NUM as u16,
                w_length: 0,
            },
            setup_tag: 3,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);

        // If ep_unhalt fails (EPRUNNING timeout), EP0 must stall and NOT clear TX slots!
        ncm.backend_mut().fail_unhalt_pei = Some(pei_of(NCM_DATA_EP_NUM, DIR_IN));
        let stalls_before = ncm.backend().ep0_stalls;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 0,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);
        assert_eq!(ncm.tx_inflight_slots(), 1);
    }

    #[test]
    fn f06_f07_f08_f10_stale_completions_disconnect_and_diag_zeroize() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);

        // F-07: Start SET_NTB_INPUT_SIZE with setup_tag = 2, inject stale tag = 1 -> MUST ignore!
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x21,
                b_request: CDC_REQ_SET_NTB_INPUT_SIZE,
                w_value: 0,
                w_index: 0,
                w_length: 4,
            },
            setup_tag: 2,
        });
        let mut stale_d4 = [0u8; 8];
        stale_d4[0..4].copy_from_slice(&2048u32.to_le_bytes());
        ncm.backend_mut().push(BackendEvent::Ep0OutDataComplete {
            data: stale_d4,
            len: 4,
            setup_tag: 1, // mismatched!
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.ntb_in_max_size(), NTB16_MAX_SIZE as u32);

        // Matching setup_tag = 2 arrives afterward -> MUST still apply cleanly!
        let mut valid_d4 = [0u8; 8];
        valid_d4[0..4].copy_from_slice(&4096u32.to_le_bytes());
        ncm.backend_mut().push(BackendEvent::Ep0OutDataComplete {
            data: valid_d4,
            len: 4,
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.ntb_in_max_size(), 4096);

        // F-06: Spurious BulkOutComplete on a Free slot must be ignored!
        ncm.rx_slots[0] = RxSlotState::Free;
        ncm.rx_armed_count -= 1;
        ncm.backend_mut().rx_armed[0] = false;
        ncm.backend_mut().push(BackendEvent::BulkOutComplete {
            slot: 0,
            actual_len: 64,
            residual: 0,
            comp_code: CompletionCode::ShortPacket as u8,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.diag.rx_ntbs_ok, 0);
        assert_eq!(ncm.diag.rx_ntbs_malformed, 0);
        assert_eq!(ncm.rx_ready_slots(), 0);

        // Emit Disconnect (F-08)!
        ncm.backend_mut().push(BackendEvent::Disconnect);
        ncm.poll_pending_events();

        // F-08: Disconnect disables all non-EP0 EPs, drops link, transitions to Powered!
        assert_eq!(ncm.device_state(), UsbDeviceState::Powered);
        assert_eq!(ncm.speed(), PortSpeed::Invalid);
        assert!(!ncm.is_link_up());
        assert_eq!(ncm.data_if_alt(), 0);
        assert!(!ncm.backend().ep_is_enabled(NCM_NOTIF_EP_NUM, DIR_IN));
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN));
        assert!(!ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT));
    }

    #[test]
    fn fast_dma_read_bytes_all_alignments_and_lengths() {
        let mut src_buf = [0u8; 1600];
        for (i, b) in src_buf.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(73).wrapping_add(19);
        }
        let mut dst_buf = [0u8; 1600];
        for src_off in 0..4usize {
            for dst_off in 0..4usize {
                for &len in &[0usize, 1, 2, 3, 4, 5, 7, 15, 16, 17, 31, 63, 64, 65, 1514] {
                    dst_buf.fill(0xCC);
                    unsafe {
                        fast_dma_read_bytes(
                            src_buf.as_ptr().add(src_off),
                            &mut dst_buf[dst_off..dst_off + len],
                        );
                    }
                    assert_eq!(
                        &dst_buf[dst_off..dst_off + len],
                        &src_buf[src_off..src_off + len],
                        "mismatch for src_off={src_off} dst_off={dst_off} len={len}"
                    );
                    if dst_off > 0 {
                        assert_eq!(dst_buf[dst_off - 1], 0xCC);
                    }
                    assert_eq!(dst_buf[dst_off + len], 0xCC);
                }
            }
        }
    }

    #[test]
    fn ntb16_word_aligned_and_unaligned_src_dst_roundtrip() {
        let mut raw_frame = [0u8; 1520];
        for (i, b) in raw_frame.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(41).wrapping_add(7);
        }
        // Test both 4B-aligned and unaligned destination NTB buffers + all 4 source alignments!
        let mut ntb_storage = [0xAAu8; NTB16_MAX_SIZE + 4];
        for dst_mis in 0..4usize {
            for src_mis in 0..4usize {
                let ntb_buf = &mut ntb_storage[dst_mis..dst_mis + NTB16_MAX_SIZE];
                ntb_buf.fill(0x5A);
                let f1 = &raw_frame[src_mis..src_mis + 42];
                let f2 = &raw_frame[src_mis..src_mis + 54];
                let f3 = &raw_frame[src_mis..src_mis + 1514];
                let mut builder = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
                unsafe {
                    builder
                        .push_frame_ptr(ntb_buf.as_mut_ptr(), ntb_buf.len(), f1)
                        .unwrap();
                    builder
                        .push_frame_ptr(ntb_buf.as_mut_ptr(), ntb_buf.len(), f2)
                        .unwrap();
                    builder
                        .push_frame_ptr(ntb_buf.as_mut_ptr(), ntb_buf.len(), f3)
                        .unwrap();
                }
                let ndp_off = builder.next_ndp_offset();
                let total = unsafe {
                    builder
                        .finish_ptr(ntb_buf.as_mut_ptr(), ntb_buf.len(), 0xBEEF, 512)
                        .unwrap()
                };
                assert_eq!(
                    u16::from_le_bytes([ntb_buf[10], ntb_buf[11]]) as usize,
                    ndp_off
                );
                let parsed = unsafe { ParsedNtb16::parse_ptr(ntb_buf.as_ptr(), total).unwrap() };
                assert_eq!(parsed.sequence, 0xBEEF);
                assert_eq!(parsed.len(), 3);
                assert_eq!(parsed.frame(&ntb_buf[..total], 0).unwrap(), f1);
                assert_eq!(parsed.frame(&ntb_buf[..total], 1).unwrap(), f2);
                assert_eq!(parsed.frame(&ntb_buf[..total], 2).unwrap(), f3);
            }
        }
    }

    #[test]
    fn med02_empty_poll_skips_finish_event_drain_while_empty_irq_acks() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        assert_eq!(ncm.backend().finish_drain_calls, 0);

        // Idle poll (`from_irq == false`) with 0 events must NOT call `finish_event_drain()`!
        assert!(!ncm.drain_backend_events(false));
        assert_eq!(ncm.backend().finish_drain_calls, 0);
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().finish_drain_calls, 0);

        // Empty IRQ (`from_irq == true`) with 0 events MUST still call `finish_event_drain()`!
        assert!(!ncm.drain_backend_events(true));
        assert_eq!(ncm.backend().finish_drain_calls, 1);

        // Non-empty poll drains events and calls `finish_event_drain()` once.
        ncm.backend_mut().push(BackendEvent::CableConnect {
            speed: PortSpeed::HighSpeed,
        });
        assert!(ncm.drain_backend_events(false));
        assert_eq!(ncm.backend().finish_drain_calls, 2);
    }

    #[test]
    fn med04_partial_ep_disable_failure_preserves_failed_ep_ring_state() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);

        // Put 2 TX slots in-flight; all 4 RX slots are Armed; EP1 IN has 2 intr notifications in use
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let frame = [0xCDu8; 64];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        assert_eq!(ncm.tx_inflight_slots(), 2);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert!(ncm.intr_in_use.iter().any(|&u| u));

        // 1. Fail EP2 OUT disable during `disable_data_endpoints()`:
        //    TX ring (EP2 IN succeeded) MUST reset, while RX ring (EP2 OUT failed) MUST be preserved!
        ncm.backend_mut().fail_disable_pei = Some(pei_of(NCM_DATA_EP_NUM, DIR_OUT));
        assert_eq!(ncm.disable_data_endpoints(), Err(UdcError::EpStopTimeout));
        assert_eq!(ncm.tx_inflight_slots(), 0);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert!(ncm
            .rx_slots
            .iter()
            .all(|s| matches!(s, RxSlotState::Armed)));

        // 2. Fail EP1 IN disable during `disable_all_non_ep0()` (while allowing EP2 OUT to succeed):
        //    RX ring MUST now reset, while `intr_in_use` (EP1 IN failed) MUST be preserved!
        ncm.backend_mut().fail_disable_pei = Some(pei_of(NCM_NOTIF_EP_NUM, DIR_IN));
        assert_eq!(ncm.disable_all_non_ep0(), Err(UdcError::EpStopTimeout));
        assert_eq!(ncm.rx_armed_count, 0);
        assert!(ncm.rx_slots.iter().all(|s| matches!(s, RxSlotState::Free)));
        assert!(ncm.intr_in_use.iter().any(|&u| u));

        // 3. Clear fault -> `disable_all_non_ep0()` succeeds and resets `intr_in_use` cleanly!
        ncm.backend_mut().fail_disable_pei = None;
        assert_eq!(ncm.disable_all_non_ep0(), Ok(()));
        assert_eq!(ncm.intr_in_use, [false; NCM_INTR_SLOTS]);
    }

    #[test]
    fn low03_standard_h2d_validation_and_set_ntb_input_size_flushes_tx_building_slot() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);

        // 1. Host-to-device standard requests MUST stall if `is_device_to_host()` OR `w_length != 0`!
        let bad_setups = [
            // Wrong direction (D2H bit set = 0x80)
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 5,
                w_index: 0,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 0,
                w_index: 0,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x81,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 0,
                w_index: 1,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x82,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x82,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x82,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x82,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_SET_ISOCH_DELAY,
                w_value: 0,
                w_index: 0,
                w_length: 0,
            },
            // Non-zero w_length on H2D no-data standard requests
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 5,
                w_index: 0,
                w_length: 2,
            },
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 0,
                w_index: 0,
                w_length: 1,
            },
            SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 0,
                w_index: 1,
                w_length: 1,
            },
            SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x82,
                w_length: 4,
            },
            SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x82,
                w_length: 4,
            },
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ISOCH_DELAY,
                w_value: 0,
                w_index: 0,
                w_length: 2,
            },
        ];

        for setup in bad_setups {
            let stalls_before = ncm.backend().ep0_stalls;
            ncm.backend_mut().push(BackendEvent::Setup {
                setup,
                setup_tag: 1,
            });
            ncm.poll_pending_events();
            assert_eq!(
                ncm.backend().ep0_stalls,
                stalls_before + 1,
                "expected EP0 stall for malformed standard setup {:?}",
                setup
            );
            // Device state & link must remain untouched!
            assert!(ncm.is_link_up());
            assert!(ncm.is_configured());
        }

        // 2. `SET_NTB_INPUT_SIZE` must flush any open `tx_building_slot` before applying new size!
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let frame = [0x5Au8; 100];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.tx_building_slot.is_some());
        assert_eq!(ncm.tx_inflight_slots(), 0);

        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x21,
                b_request: CDC_REQ_SET_NTB_INPUT_SIZE,
                w_value: 0,
                w_index: 0,
                w_length: 4,
            },
            setup_tag: 3,
        });
        ncm.poll_pending_events();
        assert!(ncm.tx_building_slot.is_none());
        assert_eq!(ncm.tx_inflight_slots(), 1);

        // Even if another frame is staged before Ep0OutDataComplete, applying the new size flushes it too!
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.tx_building_slot.is_some());
        let mut d4 = [0u8; 8];
        d4[0..4].copy_from_slice(&2048u32.to_le_bytes());
        ncm.backend_mut().push(BackendEvent::Ep0OutDataComplete {
            data: d4,
            len: 4,
            setup_tag: 3,
        });
        ncm.poll_pending_events();
        assert!(ncm.tx_building_slot.is_none());
        assert_eq!(ncm.tx_inflight_slots(), 2);
        assert_eq!(ncm.ntb_in_max_size(), 2048);
    }

    #[test]
    fn med_r2_01_bus_reset_and_disconnect_preserve_failed_ep_disable_ring_state() {
        // 1. BusReset when EP2 OUT disable fails: must preserve RX Armed ring state while
        //    resetting succeeded EP2 IN (TX) and EP1 IN (Intr) rings and protocol control state!
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let frame = [0xABu8; 64];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        assert_eq!(ncm.tx_inflight_slots(), 2);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert!(ncm.intr_in_use.iter().any(|&u| u));

        ncm.backend_mut().fail_disable_pei = Some(pei_of(NCM_DATA_EP_NUM, DIR_OUT));
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.poll_pending_events();

        assert_eq!(ncm.device_state(), UsbDeviceState::Default);
        assert!(!ncm.is_link_up());
        assert_eq!(ncm.data_if_alt(), 0);
        // Succeeded endpoints reset cleanly:
        assert_eq!(ncm.tx_inflight_slots(), 0);
        assert!(ncm.tx_slots.iter().all(|s| *s == TxSlotState::Free));
        assert_eq!(ncm.intr_in_use, [false; NCM_INTR_SLOTS]);
        // Failed EP2 OUT preserves active/armed ring state + backend DMA ownership!
        assert!(ncm.ep_disable_failed[pei_of(NCM_DATA_EP_NUM, DIR_OUT)]);
        assert!(ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_OUT));
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert!(ncm
            .rx_slots
            .iter()
            .all(|s| matches!(s, RxSlotState::Armed)));

        // Recovery once hardware fault clears and host re-enumerates:
        ncm.backend_mut().fail_disable_pei = None;
        setup_ncm_link_up(&mut ncm);
        assert!(!ncm.ep_disable_failed[pei_of(NCM_DATA_EP_NUM, DIR_OUT)]);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);

        // 2. Disconnect when EP2 IN disable fails: must preserve TX InFlight ring state while
        //    resetting succeeded EP2 OUT (RX) and EP1 IN (Intr) rings!
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        assert_eq!(ncm.tx_inflight_slots(), 2);

        ncm.backend_mut().fail_disable_pei = Some(pei_of(NCM_DATA_EP_NUM, DIR_IN));
        ncm.backend_mut().push(BackendEvent::Disconnect);
        ncm.poll_pending_events();

        assert_eq!(ncm.device_state(), UsbDeviceState::Powered);
        assert!(!ncm.is_link_up());
        assert_eq!(ncm.data_if_alt(), 0);
        // Succeeded RX & Intr rings reset cleanly:
        assert_eq!(ncm.rx_armed_count, 0);
        assert!(ncm.rx_slots.iter().all(|s| matches!(s, RxSlotState::Free)));
        assert_eq!(ncm.intr_in_use, [false; NCM_INTR_SLOTS]);
        // Failed EP2 IN preserves InFlight ring state + backend DMA ownership!
        assert!(ncm.ep_disable_failed[pei_of(NCM_DATA_EP_NUM, DIR_IN)]);
        assert!(ncm.backend().ep_is_enabled(NCM_DATA_EP_NUM, DIR_IN));
        assert_eq!(ncm.tx_inflight_slots(), 2);
        assert_eq!(ncm.tx_slots[0], TxSlotState::InFlight);
        assert_eq!(ncm.tx_slots[1], TxSlotState::InFlight);
        assert!(ncm.backend().tx_inflight[0]);
        assert!(ncm.backend().tx_inflight[1]);
    }

    #[test]
    fn med_r2_02_never_rearm_or_flush_halted_or_disable_failed_endpoints() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);

        // Stage one frame in TX building slot BEFORE halting EP2 IN
        let frame = [0xEFu8; 64];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.tx_building_slot.is_some());

        // 1. Halt EP2 IN (0x82) and EP2 OUT (0x02) via standard SET_FEATURE(ENDPOINT_HALT)
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: NCM_DATA_EP_NUM as u16,
                w_length: 0,
            },
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert!(ncm.backend().ep_is_halted(NCM_DATA_EP_NUM, DIR_IN));
        assert!(ncm.backend().ep_is_halted(NCM_DATA_EP_NUM, DIR_OUT));
        assert!(!ncm.tx_ready());

        // While halted: flush_tx, send_frame, XferError, and poll_pending_events MUST NOT
        // submit any Bulk IN or Bulk OUT TRBs!
        let tx_submits_before = ncm.backend().bulk_in_submits;
        let rx_submits_before = ncm.backend().bulk_out_submits;

        assert!(!ncm.flush_tx());
        assert!(ncm.tx_building_slot.is_some()); // preserved for post-unhalt flush!
        assert_eq!(ncm.send_frame(&frame), Err(NetError::TxFull));
        assert_eq!(ncm.backend().bulk_in_submits, tx_submits_before);

        // Trigger transient UsbTransactionError on Armed RX slot 0 while halted ->
        // frees slot 0, MUST NOT re-arm Bulk OUT while halted!
        ncm.backend_mut().rx_armed[0] = false;
        ncm.backend_mut().push(BackendEvent::XferError {
            pei: pei_of(NCM_DATA_EP_NUM, DIR_OUT) as u8,
            comp_code: CompletionCode::UsbTransactionError as u8,
            slot: Some(0),
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().bulk_out_submits, rx_submits_before);
        assert!(matches!(ncm.rx_slots[0], RxSlotState::Free));
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS - 1);

        // Unhalt both endpoints -> RX re-arms all 4 slots and TX flushes cleanly!
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ImmediateWhenIdle);
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 3,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: NCM_DATA_EP_NUM as u16,
                w_length: 0,
            },
            setup_tag: 0,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert!(ncm.tx_building_slot.is_none());

        // 2. Disable-failed state: CLEAR_FEATURE(HALT) must stall and never reclaim/re-arm,
        //    and CorigineHwBackend must reject submit_* on halted or disable_failed rings!
        ncm.backend_mut().fail_disable_pei = Some(pei_of(NCM_DATA_EP_NUM, DIR_OUT));
        assert_eq!(ncm.disable_data_endpoints(), Err(UdcError::EpStopTimeout));
        assert!(ncm.ep_disable_failed[pei_of(NCM_DATA_EP_NUM, DIR_OUT)]);
        let rx_submits_after_fail = ncm.backend().bulk_out_submits;
        let stalls_before = ncm.backend().ep0_stalls;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: NCM_DATA_EP_NUM as u16,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);
        assert_eq!(ncm.backend().bulk_out_submits, rx_submits_after_fail);

        // 3. Hardware backend defense-in-depth: halted / disable_failed rings refuse submits!
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        for &pei in &[
            pei_of(NCM_NOTIF_EP_NUM, DIR_IN),
            pei_of(NCM_DATA_EP_NUM, DIR_IN),
            pei_of(NCM_DATA_EP_NUM, DIR_OUT),
        ] {
            hw.ep_rings[pei] = EpRingState {
                base_addr: DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + (pei - 2) * UDC_EP_TR_RING_BYTES,
                trb_count: UDC_EP_TR_TRBS,
                enq_idx: 0,
                pcs: true,
                enabled: true,
                halted: true,
                disable_failed: false,
            };
        }
        assert!(!hw.submit_intr_in(0, &[0u8; 8]));
        assert!(!hw.submit_bulk_out(0, NCM_RX_SLOT_BYTES));
        assert!(!hw.submit_bulk_in(0, 64));

        for &pei in &[
            pei_of(NCM_NOTIF_EP_NUM, DIR_IN),
            pei_of(NCM_DATA_EP_NUM, DIR_IN),
            pei_of(NCM_DATA_EP_NUM, DIR_OUT),
        ] {
            hw.ep_rings[pei].halted = false;
            hw.ep_rings[pei].disable_failed = true;
        }
        assert!(!hw.submit_intr_in(0, &[0u8; 8]));
        assert!(!hw.submit_bulk_out(0, NCM_RX_SLOT_BYTES));
        assert!(!hw.submit_bulk_in(0, 64));
        assert_eq!(
            hw.ep_unhalt(NCM_DATA_EP_NUM, DIR_OUT),
            Err(UdcError::EpStopTimeout)
        );
        assert_eq!(
            hw.ep_halt(NCM_DATA_EP_NUM, DIR_OUT, 0),
            Err(UdcError::EpStopTimeout)
        );
    }

    #[test]
    fn helium34_med1_xfer_error_classification_halted_stopped_disabled() {
        // 1. Hardware backend: `Halted` / `HaltedLengthInvalid` set `ep_rings[pei].halted = true`,
        //    keep `*_dma_owned` / `*_slot_trb` intact, emit `slot: None`, and block submits!
        //    `Stopped` / `StoppedLengthInvalid` / `DisabledError` keep `*_dma_owned` intact and
        //    emit `slot: None` without altering `halted`.
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        let rx_pei = pei_of(NCM_DATA_EP_NUM, DIR_OUT);
        let tx_pei = pei_of(NCM_DATA_EP_NUM, DIR_IN);
        let intr_pei = pei_of(NCM_NOTIF_EP_NUM, DIR_IN);
        for &pei in &[rx_pei, tx_pei, intr_pei] {
            hw.ep_rings[pei] = EpRingState {
                base_addr: DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + (pei - 2) * UDC_EP_TR_RING_BYTES,
                trb_count: UDC_EP_TR_TRBS,
                enq_idx: 0,
                pcs: true,
                enabled: true,
                halted: false,
                disable_failed: false,
            };
        }
        hw.rx_dma_owned[0] = true;
        hw.rx_slot_trb[0] = hw.ep_rings[rx_pei].base_addr;
        hw.tx_dma_owned[0] = true;
        hw.tx_slot_trb[0] = hw.ep_rings[tx_pei].base_addr;
        hw.intr_dma_owned[0] = true;
        hw.intr_slot_trb[0] = hw.ep_rings[intr_pei].base_addr;

        // Stopped / StoppedLengthInvalid / DisabledError: do NOT release DMA ownership or emit slot!
        for comp in [
            CompletionCode::Stopped,
            CompletionCode::StoppedLengthInvalid,
            CompletionCode::DisabledError,
        ] {
            let evt = hw.handle_non_ep0_xfer_error(rx_pei, hw.rx_slot_trb[0], true, comp as u8);
            assert_eq!(
                evt,
                Some(BackendEvent::XferError {
                    pei: rx_pei as u8,
                    comp_code: comp as u8,
                    slot: None,
                })
            );
            assert!(hw.rx_dma_owned[0]);
            assert_ne!(hw.rx_slot_trb[0], 0);
            assert!(!hw.ep_rings[rx_pei].halted);
        }

        // Halted / HaltedLengthInvalid with valid active TRB: mark `halted = true`, keep DMA owned, emit `slot: None`!
        let evt_rx = hw.handle_non_ep0_xfer_error(
            rx_pei,
            hw.rx_slot_trb[0],
            true,
            CompletionCode::Halted as u8,
        );
        assert_eq!(
            evt_rx,
            Some(BackendEvent::XferError {
                pei: rx_pei as u8,
                comp_code: CompletionCode::Halted as u8,
                slot: None,
            })
        );
        assert!(hw.ep_rings[rx_pei].halted);
        assert!(hw.rx_dma_owned[0]);
        assert!(!hw.submit_bulk_out(1, NCM_RX_SLOT_BYTES));

        let evt_tx = hw.handle_non_ep0_xfer_error(
            tx_pei,
            hw.tx_slot_trb[0],
            true,
            CompletionCode::HaltedLengthInvalid as u8,
        );
        assert_eq!(
            evt_tx,
            Some(BackendEvent::XferError {
                pei: tx_pei as u8,
                comp_code: CompletionCode::HaltedLengthInvalid as u8,
                slot: None,
            })
        );
        assert!(hw.ep_rings[tx_pei].halted);
        assert!(hw.tx_dma_owned[0]);
        assert!(!hw.submit_bulk_in(1, 64));

        let evt_intr = hw.handle_non_ep0_xfer_error(
            intr_pei,
            hw.intr_slot_trb[0],
            true,
            CompletionCode::Halted as u8,
        );
        assert_eq!(
            evt_intr,
            Some(BackendEvent::XferError {
                pei: intr_pei as u8,
                comp_code: CompletionCode::Halted as u8,
                slot: None,
            })
        );
        assert!(hw.ep_rings[intr_pei].halted);
        assert!(hw.intr_dma_owned[0]);
        assert!(!hw.submit_intr_in(1, &[0u8; 8]));

        // 2. Protocol engine defense-in-depth: `Stopped`/`DisabledError`/`Halted` must NEVER
        //    release slots or re-arm/flush, even if a backend passes `slot: Some(...)`!
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let frame = [0x99u8; 64];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        ncm.send_frame(&frame).unwrap(); // staged in tx_building_slot
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert!(ncm.tx_building_slot.is_some());

        let rx_submits = ncm.backend().bulk_out_submits;
        let tx_submits = ncm.backend().bulk_in_submits;

        for comp in [
            CompletionCode::Stopped,
            CompletionCode::StoppedLengthInvalid,
            CompletionCode::DisabledError,
        ] {
            ncm.backend_mut().push(BackendEvent::XferError {
                pei: rx_pei as u8,
                comp_code: comp as u8,
                slot: Some(0),
            });
            ncm.backend_mut().push(BackendEvent::XferError {
                pei: tx_pei as u8,
                comp_code: comp as u8,
                slot: Some(0),
            });
        }
        ncm.poll_pending_events();
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert!(matches!(ncm.rx_slots[0], RxSlotState::Armed));
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert_eq!(ncm.tx_slots[0], TxSlotState::InFlight);
        assert_eq!(ncm.backend().bulk_out_submits, rx_submits);
        assert_eq!(ncm.backend().bulk_in_submits, tx_submits);

        // Hardware-initiated Halted / HaltedLengthInvalid sets `ncm.ep_halted` and blocks flush/rearm
        ncm.backend_mut().push(BackendEvent::XferError {
            pei: rx_pei as u8,
            comp_code: CompletionCode::Halted as u8,
            slot: Some(0),
        });
        ncm.backend_mut().push(BackendEvent::XferError {
            pei: tx_pei as u8,
            comp_code: CompletionCode::HaltedLengthInvalid as u8,
            slot: Some(0),
        });
        ncm.poll_pending_events();
        assert!(ncm.ep_halted[rx_pei]);
        assert!(ncm.ep_halted[tx_pei]);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert!(!ncm.tx_ready());
        assert!(!ncm.flush_tx());
        assert_eq!(ncm.send_frame(&frame), Err(NetError::TxFull));
        assert_eq!(ncm.backend().bulk_out_submits, rx_submits);
        assert_eq!(ncm.backend().bulk_in_submits, tx_submits);

        // CLEAR_FEATURE(HALT) clears `ncm.ep_halted`, reclaims skipped slots, and resumes!
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(!ncm.ep_halted[tx_pei]);
        assert!(ncm.tx_ready());
        assert!(ncm.flush_tx());
    }

    #[test]
    fn helium34_low4_ep0_send_zero_len_emits_status_in() {
        #[repr(C, align(16))]
        struct AlignedEp0Ring([TransferTrb; UDC_EP0_TR_TRBS]);

        let mut ring = AlignedEp0Ring([TransferTrb {
            dplo: 0,
            dphi: 0,
            dw2: 0,
            dw3: 0,
        }; UDC_EP0_TR_TRBS]);

        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        hw.ep_rings[0] = EpRingState {
            base_addr: ring.0.as_mut_ptr() as usize,
            trb_count: UDC_EP0_TR_TRBS,
            enq_idx: 0,
            pcs: true,
            enabled: true,
            halted: false,
            disable_failed: false,
        };
        hw.ep0_dq_idx = 0;

        // 1. D2H request with `wLength == 0` -> must emit single `StatusStage(DIR_IN)`!
        hw.ep0_send(&[0x11, 0x22, 0x33, 0x44], 0, 2);
        assert_eq!(hw.ep_rings[0].enq_idx, 1);
        let trb0 = ring.0[0];
        assert_eq!(trb0.trb_type(), TrbType::StatusStage);
        assert_eq!(trb0.dw3 & TRB_DW3_DIR, 0, "wLength==0 must use DIR_IN (0)");
        assert_eq!(((trb0.dw3 >> TRB_DW3_SETUP_TAG_SHIFT) & 0x03) as u8, 2);

        // 2. Empty payload `&[]` with non-zero `req_len` -> also `StatusStage(DIR_IN)`!
        hw.ep0_send(&[], 16, 3);
        assert_eq!(hw.ep_rings[0].enq_idx, 2);
        let trb1 = ring.0[1];
        assert_eq!(trb1.trb_type(), TrbType::StatusStage);
        assert_eq!(trb1.dw3 & TRB_DW3_DIR, 0, "empty send must use DIR_IN (0)");
        assert_eq!(((trb1.dw3 >> TRB_DW3_SETUP_TAG_SHIFT) & 0x03) as u8, 3);
    }

    #[test]
    fn helium34_low5_strict_u16_setup_validation_and_ep_state_checks() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.poll_pending_events();

        // 1. Before configuration: SET_ADDRESS > 127, non-zero w_index, and non-EP0 status/feature
        //    requests must ALL stall cleanly!
        let unconfigured_bad = [
            // SET_ADDRESS with w_value > 127 (128 and upper byte set 0x0105)
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 128,
                w_index: 0,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 0x0105,
                w_index: 0,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 5,
                w_index: 1,
                w_length: 0,
            },
            // SET_CONFIGURATION with non-zero upper byte (0x0101) or w_index != 0
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 0x0101,
                w_index: 0,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
            // Non-string GET_DESCRIPTOR with w_index != 0
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_DESCRIPTOR,
                w_value: (USB_DT_DEVICE as u16) << 8,
                w_index: 0x0409,
                w_length: 18,
            },
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_DESCRIPTOR,
                w_value: (USB_DT_CONFIG as u16) << 8,
                w_index: 1,
                w_length: 9,
            },
            // Non-EP0 GET_STATUS / SET_FEATURE / CLEAR_FEATURE before configured
            SetupPacket {
                bm_request_type: 0x82,
                b_request: USB_REQ_GET_STATUS,
                w_value: 0,
                w_index: 0x81,
                w_length: 2,
            },
            SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x81,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x81,
                w_length: 0,
            },
        ];
        for setup in unconfigured_bad {
            let stalls_before = ncm.backend().ep0_stalls;
            ncm.backend_mut().push(BackendEvent::Setup {
                setup,
                setup_tag: 1,
            });
            ncm.poll_pending_events();
            assert_eq!(
                ncm.backend().ep0_stalls,
                stalls_before + 1,
                "expected stall for unconfigured bad setup {:?}",
                setup
            );
        }
        assert_eq!(ncm.device_state(), UsbDeviceState::Default);

        // 2. Configure device (Alt 0: EP1 IN enabled, EP2 IN/OUT disabled):
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_configured());

        // Disabled EP2 IN (0x82) and reserved upper/middle bits must stall!
        let alt0_bad = [
            // EP2 IN is not enabled in Alt 0
            SetupPacket {
                bm_request_type: 0x82,
                b_request: USB_REQ_GET_STATUS,
                w_value: 0,
                w_index: 0x82,
                w_length: 2,
            },
            SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x82,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x82,
                w_length: 0,
            },
            // Reserved upper/middle bits in w_index for enabled EP1 IN (0x81)
            SetupPacket {
                bm_request_type: 0x82,
                b_request: USB_REQ_GET_STATUS,
                w_value: 0,
                w_index: 0x0181,
                w_length: 2,
            },
            SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x0091,
                w_length: 0,
            },
            // Non-zero upper byte in SET_INTERFACE / GET_INTERFACE / class w_index
            SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 0x0101,
                w_index: 1,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 0x0101,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x81,
                b_request: USB_REQ_GET_INTERFACE,
                w_value: 0,
                w_index: 0x0101,
                w_length: 1,
            },
            SetupPacket {
                bm_request_type: 0xA1,
                b_request: CDC_REQ_GET_NTB_PARAMETERS,
                w_value: 0,
                w_index: 0x0100,
                w_length: 28,
            },
        ];
        for setup in alt0_bad {
            let stalls_before = ncm.backend().ep0_stalls;
            ncm.backend_mut().push(BackendEvent::Setup {
                setup,
                setup_tag: 2,
            });
            ncm.poll_pending_events();
            assert_eq!(
                ncm.backend().ep0_stalls,
                stalls_before + 1,
                "expected stall for Alt-0 / reserved-bits setup {:?}",
                setup
            );
        }

        // Valid enabled EP1 IN (0x81) SET_FEATURE / CLEAR_FEATURE succeeds!
        let acks_before = ncm.backend().ep0_acks;
        let stalls_before = ncm.backend().ep0_stalls;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x81,
                w_length: 0,
            },
            setup_tag: 3,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x81,
                w_length: 0,
            },
            setup_tag: 0,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ep0_stalls, stalls_before);
        assert_eq!(ncm.backend().ep0_acks, acks_before + 2);
    }

    #[test]
    fn helium41_low01_ep_halt_checks_disable_failed_and_stalls_on_err() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        let tx_pei = pei_of(NCM_DATA_EP_NUM, DIR_IN);
        let rx_pei = pei_of(NCM_DATA_EP_NUM, DIR_OUT);

        // 1. Hardware `ep_halt()` error -> EP0 MUST stall and NOT mark endpoint halted!
        ncm.backend_mut().fail_halt_pei = Some(tx_pei);
        let stalls_before = ncm.backend().ep0_stalls;
        let acks_before = ncm.backend().ep0_acks;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);
        assert_eq!(ncm.backend().ep0_acks, acks_before);
        assert!(!ncm.ep_halted[tx_pei]);
        assert!(!ncm.backend().ep_is_halted(NCM_DATA_EP_NUM, DIR_IN));

        // 2. `ep_disable_failed` blocks SET_FEATURE(ENDPOINT_HALT) before reaching backend!
        ncm.backend_mut().fail_halt_pei = None;
        ncm.backend_mut().fail_disable_pei = Some(rx_pei);
        assert_eq!(ncm.disable_data_endpoints(), Err(UdcError::EpStopTimeout));
        assert!(ncm.ep_disable_failed[rx_pei]);
        let stalls_before = ncm.backend().ep0_stalls;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: NCM_DATA_EP_NUM as u16,
                w_length: 0,
            },
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);
        assert!(!ncm.ep_halted[rx_pei]);
        assert!(!ncm.backend().ep_is_halted(NCM_DATA_EP_NUM, DIR_OUT));

        // 3. Hardware backend `ep_halt()` rejects `disable_failed` fail-closed with EpStopTimeout.
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        hw.ep_rings[tx_pei] = EpRingState {
            base_addr: DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + (tx_pei - 2) * UDC_EP_TR_RING_BYTES,
            trb_count: UDC_EP_TR_TRBS,
            enq_idx: 0,
            pcs: true,
            enabled: true,
            halted: false,
            disable_failed: true,
        };
        assert_eq!(
            hw.ep_halt(NCM_DATA_EP_NUM, DIR_IN, 0),
            Err(UdcError::EpStopTimeout)
        );
        assert!(!hw.ep_rings[tx_pei].halted);
    }

    #[test]
    fn helium41_low06_invalid_and_unknown_xfer_error_fail_closed() {
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        let rx_pei = pei_of(NCM_DATA_EP_NUM, DIR_OUT);
        let tx_pei = pei_of(NCM_DATA_EP_NUM, DIR_IN);
        let intr_pei = pei_of(NCM_NOTIF_EP_NUM, DIR_IN);
        for &pei in &[rx_pei, tx_pei, intr_pei] {
            hw.ep_rings[pei] = EpRingState {
                base_addr: DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + (pei - 2) * UDC_EP_TR_RING_BYTES,
                trb_count: UDC_EP_TR_TRBS,
                enq_idx: 0,
                pcs: true,
                enabled: true,
                halted: false,
                disable_failed: false,
            };
        }
        hw.rx_dma_owned[0] = true;
        hw.rx_slot_trb[0] = hw.ep_rings[rx_pei].base_addr;
        hw.tx_dma_owned[0] = true;
        hw.tx_slot_trb[0] = hw.ep_rings[tx_pei].base_addr;
        hw.intr_dma_owned[0] = true;
        hw.intr_slot_trb[0] = hw.ep_rings[intr_pei].base_addr;

        // Invalid (0), Unknown (255), and unmapped raw code (99) MUST fail closed!
        for raw_comp in [
            CompletionCode::Invalid as u8,
            CompletionCode::Unknown as u8,
            99u8,
        ] {
            let evt_rx = hw.handle_non_ep0_xfer_error(rx_pei, hw.rx_slot_trb[0], false, raw_comp);
            assert_eq!(
                evt_rx,
                Some(BackendEvent::XferError {
                    pei: rx_pei as u8,
                    comp_code: raw_comp,
                    slot: None,
                })
            );
            assert!(hw.rx_dma_owned[0]);
            assert_ne!(hw.rx_slot_trb[0], 0);

            let evt_tx = hw.handle_non_ep0_xfer_error(tx_pei, hw.tx_slot_trb[0], false, raw_comp);
            assert_eq!(
                evt_tx,
                Some(BackendEvent::XferError {
                    pei: tx_pei as u8,
                    comp_code: raw_comp,
                    slot: None,
                })
            );
            assert!(hw.tx_dma_owned[0]);
            assert_ne!(hw.tx_slot_trb[0], 0);

            let evt_intr =
                hw.handle_non_ep0_xfer_error(intr_pei, hw.intr_slot_trb[0], false, raw_comp);
            assert_eq!(
                evt_intr,
                Some(BackendEvent::XferError {
                    pei: intr_pei as u8,
                    comp_code: raw_comp,
                    slot: None,
                })
            );
            assert!(hw.intr_dma_owned[0]);
            assert_ne!(hw.intr_slot_trb[0], 0);
        }

        // Protocol layer defense-in-depth: even if backend passed `slot: Some(0)`,
        // `Invalid` / `Unknown` / unmapped codes MUST NOT release or re-arm any slot!
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let frame = [0x44u8; 64];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.flush_tx());
        let rx_submits = ncm.backend().bulk_out_submits;
        let tx_submits = ncm.backend().bulk_in_submits;

        for raw_comp in [
            CompletionCode::Invalid as u8,
            CompletionCode::Unknown as u8,
            99u8,
        ] {
            ncm.backend_mut().push(BackendEvent::XferError {
                pei: rx_pei as u8,
                comp_code: raw_comp,
                slot: Some(0),
            });
            ncm.backend_mut().push(BackendEvent::XferError {
                pei: tx_pei as u8,
                comp_code: raw_comp,
                slot: Some(0),
            });
        }
        ncm.poll_pending_events();
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert!(matches!(ncm.rx_slots[0], RxSlotState::Armed));
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert_eq!(ncm.tx_slots[0], TxSlotState::InFlight);
        assert_eq!(ncm.backend().bulk_out_submits, rx_submits);
        assert_eq!(ncm.backend().bulk_in_submits, tx_submits);
    }

    #[test]
    fn helium41_low07_vendor_windex_nonzero_and_get_status_wlength_ne_2_stall() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);

        let bad_setups = [
            // Vendor diag with non-zero w_index -> stall!
            SetupPacket {
                bm_request_type: 0xC0,
                b_request: VENDOR_REQ_BAO_DIAG,
                w_value: 0,
                w_index: 1,
                w_length: 64,
            },
            SetupPacket {
                bm_request_type: 0xC0,
                b_request: VENDOR_REQ_BAO_DIAG,
                w_value: 1,
                w_index: 0x0100,
                w_length: 64,
            },
            // GET_STATUS with w_length != 2 (device, interface, endpoint) -> stall!
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_STATUS,
                w_value: 0,
                w_index: 0,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x80,
                b_request: USB_REQ_GET_STATUS,
                w_value: 0,
                w_index: 0,
                w_length: 1,
            },
            SetupPacket {
                bm_request_type: 0x81,
                b_request: USB_REQ_GET_STATUS,
                w_value: 0,
                w_index: 0,
                w_length: 4,
            },
            SetupPacket {
                bm_request_type: 0x82,
                b_request: USB_REQ_GET_STATUS,
                w_value: 0,
                w_index: 0x82,
                w_length: 3,
            },
        ];

        for setup in bad_setups {
            let stalls_before = ncm.backend().ep0_stalls;
            ncm.backend_mut().push(BackendEvent::Setup {
                setup,
                setup_tag: 1,
            });
            ncm.poll_pending_events();
            assert_eq!(
                ncm.backend().ep0_stalls,
                stalls_before + 1,
                "expected EP0 stall for LOW-07 setup {:?}",
                setup
            );
        }

        // Valid GET_STATUS with w_length == 2 succeeds without stalling!
        let stalls_before = ncm.backend().ep0_stalls;
        for (bm, idx) in [(0x80u8, 0u16), (0x81, 0), (0x82, 0x82)] {
            ncm.backend_mut().push(BackendEvent::Setup {
                setup: SetupPacket {
                    bm_request_type: bm,
                    b_request: USB_REQ_GET_STATUS,
                    w_value: 0,
                    w_index: idx,
                    w_length: 2,
                },
                setup_tag: 2,
            });
        }
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ep0_stalls, stalls_before);
    }

    #[test]
    fn helium46_med_ncm_01_gated_halted_and_deferred_pending_rx_arm() {
        let rx_pei = pei_of(NCM_DATA_EP_NUM, DIR_OUT);
        let tx_pei = pei_of(NCM_DATA_EP_NUM, DIR_IN);

        // 1. Hardware backend: stale Halted / HaltedLengthInvalid MUST NOT latch `halted`
        //    when `trb_valid == false`, endpoint is disabled, or TRB doesn't match an active slot!
        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        let rx_trb = DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + (rx_pei - 2) * UDC_EP_TR_RING_BYTES;
        let tx_trb = DEFAULT_UDC_IFRAM_BASE + OFF_EP_TR + (tx_pei - 2) * UDC_EP_TR_RING_BYTES;
        hw.ep_rings[rx_pei] = EpRingState {
            base_addr: rx_trb,
            trb_count: UDC_EP_TR_TRBS,
            enq_idx: 0,
            pcs: true,
            enabled: false,
            halted: false,
            disable_failed: false,
        };
        hw.ep_rings[tx_pei] = EpRingState {
            base_addr: tx_trb,
            trb_count: UDC_EP_TR_TRBS,
            enq_idx: 0,
            pcs: true,
            enabled: true,
            halted: false,
            disable_failed: false,
        };
        hw.rx_dma_owned[0] = true;
        hw.rx_slot_trb[0] = rx_trb;
        hw.tx_dma_owned[0] = true;
        hw.tx_slot_trb[0] = tx_trb;

        // 1a. Disabled EP -> ignored (`None`, `halted` stays false)
        assert_eq!(
            hw.handle_non_ep0_xfer_error(rx_pei, rx_trb, true, CompletionCode::Halted as u8),
            None
        );
        assert!(!hw.ep_rings[rx_pei].halted);

        // 1b. Invalid TRB pointer (`trb_valid == false`) -> ignored
        hw.ep_rings[rx_pei].enabled = true;
        assert_eq!(
            hw.handle_non_ep0_xfer_error(rx_pei, rx_trb, false, CompletionCode::Halted as u8),
            None
        );
        assert!(!hw.ep_rings[rx_pei].halted);

        // 1c. Enabled EP + valid ring TRB pointer that does NOT match active slot TRB -> ignored
        assert_eq!(
            hw.handle_non_ep0_xfer_error(
                tx_pei,
                tx_trb + size_of::<TransferTrb>(),
                true,
                CompletionCode::HaltedLengthInvalid as u8
            ),
            None
        );
        assert!(!hw.ep_rings[tx_pei].halted);

        // 1d. Valid + enabled + matching active slot TRB -> latches `halted = true` & emits event!
        assert_eq!(
            hw.handle_non_ep0_xfer_error(
                tx_pei,
                tx_trb,
                true,
                CompletionCode::HaltedLengthInvalid as u8
            ),
            Some(BackendEvent::XferError {
                pei: tx_pei as u8,
                comp_code: CompletionCode::HaltedLengthInvalid as u8,
                slot: None,
            })
        );
        assert!(hw.ep_rings[tx_pei].halted);

        // 2. Protocol layer: `SET_INTERFACE(1, 1)` defers RX arming via `pending_rx_arm` so a
        //    stale pre-`StopEp` `Halted` event trailing in the same Event Ring drain batch does
        //    NOT falsely halt EP2 OUT, and RX arms cleanly once draining completes!
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
            setup_tag: 2,
        });
        // Stale pre-StopEp Halted event trailing immediately after SET_INTERFACE(1, 1):
        ncm.backend_mut().push(BackendEvent::XferError {
            pei: rx_pei as u8,
            comp_code: CompletionCode::Halted as u8,
            slot: None,
        });
        ncm.poll_pending_events();

        assert!(ncm.is_link_up());
        assert!(!ncm.ep_halted[rx_pei]);
        assert!(!ncm.pending_rx_arm);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
    }

    #[test]
    fn helium46_med_ncm_02_bounded_event_drain_128_and_erdp_stride_32() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        // Configure device first so SET_INTERFACE(1, 1) sets `pending_rx_arm = true`.
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_configured());
        ncm.backend_mut().erdp_commits = 0;

        // Queue 160 events (> MAX_EVENTS_PER_DRAIN = UDC_EVENT_RING_TRBS * 2 = 128):
        // event #0 enables data endpoints (setting `pending_rx_arm = true`),
        // events #1..159 are CableConnect events simulating a saturated Event Ring.
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
            setup_tag: 2,
        });
        for _ in 0..159 {
            ncm.backend_mut().push(BackendEvent::CableConnect {
                speed: PortSpeed::HighSpeed,
            });
        }
        assert_eq!(ncm.backend().ev_len, 160);

        // First drain MUST stop at exactly 128 events (32 left), commit ERDP every 32 events
        // (4 stride commits + 1 exit `commit_erdp_and_check_more`), and keep `pending_rx_arm`
        // deferred while ring isn't empty!
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ev_len, 32);
        assert_eq!(ncm.backend().erdp_commits, 5);
        assert!(ncm.pending_rx_arm);
        assert_eq!(ncm.rx_armed_count, 0);
        assert_eq!(ncm.backend().rx_armed, [false; NCM_RX_SLOTS]);

        // Second drain consumes the remaining 32 events (committing at stride 32 + exit check)
        // and executes the deferred `pending_rx_arm` cleanly!
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ev_len, 0);
        assert!(ncm.backend().erdp_commits >= 7);
        assert!(!ncm.pending_rx_arm);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);
    }

    #[test]
    fn helium49_ncm_r2_exact_128_events_and_deferred_rx_tx_no_deadlock() {
        let tx_pei = pei_of(NCM_DATA_EP_NUM, DIR_IN);

        // 1. NCM-R2-01: EXACTLY 128 events (`SET_INTERFACE(1, 1)` + 127 events) MUST NOT deadlock
        //    `pending_rx_arm` — `commit_erdp_and_check_more()` sees empty ring and arms RX immediately!
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_configured());
        ncm.backend_mut().erdp_commits = 0;

        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x01,
                b_request: USB_REQ_SET_INTERFACE,
                w_value: 1,
                w_index: 1,
                w_length: 0,
            },
            setup_tag: 2,
        });
        for _ in 0..127 {
            ncm.backend_mut().push(BackendEvent::CableConnect {
                speed: PortSpeed::HighSpeed,
            });
        }
        assert_eq!(ncm.backend().ev_len, 128);

        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ev_len, 0);
        assert_eq!(ncm.backend().erdp_commits, 5);
        assert!(ncm.is_link_up());
        assert!(!ncm.pending_rx_arm);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);

        // 2. NCM-R2-01 + NCM-R2-05: `arm_free_rx_slots()` refuses synchronous arming while
        //    `pending_rx_arm == true`, and an empty `poll_pending_events()` (`begin_event_drain == false`)
        //    still flushes `pending_rx_arm` so it can never wedge!
        ncm.reset_rx_ring();
        ncm.backend_mut().rx_armed = [false; NCM_RX_SLOTS];
        ncm.pending_rx_arm = true;
        ncm.arm_free_rx_slots();
        assert_eq!(ncm.rx_armed_count, 0);
        assert_eq!(ncm.backend().rx_armed, [false; NCM_RX_SLOTS]);
        assert_eq!(ncm.backend().ev_len, 0);
        ncm.poll_pending_events();
        assert!(!ncm.pending_rx_arm);
        assert_eq!(ncm.rx_armed_count as usize, NCM_RX_SLOTS);
        assert_eq!(ncm.backend().rx_armed, [true; NCM_RX_SLOTS]);

        // 3. NCM-R2-04: `reclaim_unhalted_ep` for EP2 IN defers `flush_tx()` via `pending_tx_flush`
        //    so a stale pre-`StopEp` `Halted` event in the same drain batch cannot falsely re-halt EP2 IN,
        //    and the staged TX NTB flushes cleanly once the Event Ring finishes draining!
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);
        let frame = [0x7Au8; 64];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.tx_building_slot.is_some());
        assert_eq!(ncm.tx_inflight_slots(), 0);

        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_SET_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(ncm.ep_halted[tx_pei]);

        ncm.set_tx_coalesce_mode(TxCoalesceMode::ImmediateWhenIdle);
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x02,
                b_request: USB_REQ_CLEAR_FEATURE,
                w_value: 0,
                w_index: 0x80 | (NCM_DATA_EP_NUM as u16),
                w_length: 0,
            },
            setup_tag: 2,
        });
        // Stale pre-StopEp Halted event trailing immediately after CLEAR_FEATURE(HALT):
        ncm.backend_mut().push(BackendEvent::XferError {
            pei: tx_pei as u8,
            comp_code: CompletionCode::Halted as u8,
            slot: None,
        });
        ncm.poll_pending_events();
        assert!(!ncm.ep_halted[tx_pei]);
        assert!(!ncm.pending_tx_flush);
        assert!(ncm.tx_building_slot.is_none());
        assert_eq!(ncm.tx_inflight_slots(), 1);
    }

    #[test]
    fn helium51_low01_flush_tx_respects_pending_tx_flush_and_ignores_stale_bulk_in() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        ncm.state = UsbDeviceState::Configured;
        ncm.speed = PortSpeed::HighSpeed;
        ncm.enable_data_endpoints().unwrap();
        ncm.pending_rx_arm = false;
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);

        // Stage a TX NTB in a building slot.
        let frame = [0x55u8; 64];
        ncm.send_frame(&frame).unwrap();
        assert!(ncm.tx_building_slot.is_some());
        assert_eq!(ncm.tx_inflight_slots(), 0);

        // 1. While `pending_tx_flush` is set, direct `flush_tx()` MUST defer and return `false`.
        ncm.pending_tx_flush = true;
        assert!(!ncm.flush_tx());
        assert!(ncm.tx_building_slot.is_some());
        assert_eq!(ncm.tx_inflight_slots(), 0);
        ncm.pending_tx_flush = false;

        // 2. Stale `BulkInComplete` for a `Free` slot MUST NOT spuriously trigger `flush_tx()`.
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ImmediateWhenIdle);
        let free_slot = ncm.find_free_tx_slot().unwrap();
        ncm.dispatch_backend_event(BackendEvent::BulkInComplete {
            slot: free_slot,
            actual_len: 64,
        });
        assert!(ncm.tx_building_slot.is_some());
        assert_eq!(ncm.tx_inflight_slots(), 0);

        // 3. Direct `flush_tx()` now succeeds normally.
        assert!(ncm.flush_tx());
        assert!(ncm.tx_building_slot.is_none());
        assert_eq!(ncm.tx_inflight_slots(), 1);
    }

    #[test]
    fn audit66_low01_send_frame_pending_tx_flush_and_ntb_full_zero_slot_leak() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        ncm.state = UsbDeviceState::Configured;
        ncm.speed = PortSpeed::HighSpeed;
        ncm.enable_data_endpoints().unwrap();
        ncm.pending_rx_arm = false;
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);

        // Fill the single active TX building slot until another MTU frame hits `NtbError::Full`,
        // leaving `tx_building_slot == Some(orig_slot)` open (still room for a min frame so
        // `send_frame` does not auto-flush it yet).
        let big_frame = [0xA5u8; 1500];
        let mut pushed = 0usize;
        while ncm.tx_building_slot.is_none() || ncm.tx_builder.can_fit_max_frame() {
            ncm.send_frame(&big_frame).unwrap();
            pushed += 1;
            assert!(pushed <= 16);
        }
        let orig_slot = ncm.tx_building_slot.expect("building slot open");
        assert_eq!(
            ncm.tx_slots
                .iter()
                .filter(|&&s| s == TxSlotState::Building)
                .count(),
            1
        );

        // 1. Simulate `pending_tx_flush == true` combined with a saturated Event Ring (> 128
        //    events so `send_frame()`'s `poll_pending_events()` hits the 128-event drain cap and
        //    leaves `pending_tx_flush == true`) + another `big_frame` that would hit `NtbError::Full`.
        ncm.pending_tx_flush = true;
        for _ in 0..160 {
            ncm.backend_mut().push(BackendEvent::CableConnect {
                speed: PortSpeed::HighSpeed,
            });
        }
        assert!(!ncm.tx_ready());
        assert_eq!(ncm.send_frame(&big_frame), Err(NetError::TxFull));
        assert!(ncm.pending_tx_flush);
        assert_eq!(ncm.tx_building_slot, Some(orig_slot));
        assert_eq!(
            ncm.tx_slots
                .iter()
                .filter(|&&s| s == TxSlotState::Building)
                .count(),
            1,
            "Audit #66 LOW-01: must NEVER leak a second Building slot while pending_tx_flush is set"
        );
        assert_eq!(ncm.tx_inflight_slots(), 0);

        // 2. Next `send_frame()` drains the remaining 32 events, clears `pending_tx_flush`,
        //    hits `NtbError::Full` on `orig_slot`, flushes `orig_slot` cleanly to `InFlight`,
        //    and opens exactly ONE fresh `Building` slot — zero leaked slots!
        ncm.send_frame(&big_frame).unwrap();
        assert!(!ncm.pending_tx_flush);
        assert_eq!(ncm.tx_inflight_slots(), 1);
        assert_eq!(ncm.tx_slots[orig_slot as usize], TxSlotState::InFlight);
        let new_slot = ncm.tx_building_slot.expect("fresh building slot");
        assert_ne!(new_slot, orig_slot);
        assert_eq!(
            ncm.tx_slots
                .iter()
                .filter(|&&s| s == TxSlotState::Building)
                .count(),
            1,
            "Audit #66 LOW-01: exactly one Building slot after clean flush + rollover"
        );

        // 3. Also verify the `Err(NtbError::Full)` guard directly when `flush_tx()` refuses
        //    to clear `tx_building_slot` (e.g., backend halts EP2 IN right as NTB fills).
        while ncm.tx_builder.can_fit_max_frame() {
            ncm.send_frame(&big_frame).unwrap();
        }
        let slot_before_halt = ncm.tx_building_slot.expect("building slot open");
        // Set `pending_tx_flush = true` with 0 queued events, then verify `send_frame()` polls
        // and clears `pending_tx_flush` cleanly instead of wedging, AND never strands a slot!
        ncm.pending_tx_flush = true;
        ncm.send_frame(&big_frame).unwrap();
        assert!(!ncm.pending_tx_flush);
        assert_eq!(ncm.tx_slots[slot_before_halt as usize], TxSlotState::InFlight);
        assert_eq!(
            ncm.tx_slots
                .iter()
                .filter(|&&s| s == TxSlotState::Building)
                .count(),
            1
        );
    }

    #[test]
    fn helium99_med2_low2_and_helium105_med2_setup_and_config_ep_guards() {
        // 1. Helium #99 MED-2: SET_ADDRESS rejected when Configured, and failed backend command
        //    leaves `self.state` unchanged and stalls EP0!
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        // Before BusReset (Detached): SET_CONFIGURATION must stall (`Helium #99 LOW-2`).
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.device_state(), UsbDeviceState::Detached);
        assert_eq!(ncm.backend().ep0_stalls, 1);

        // BusReset -> Default; SET_CONFIGURATION(0) stays Default (does NOT forge Address).
        ncm.backend_mut().push(BackendEvent::BusReset {
            speed: PortSpeed::HighSpeed,
        });
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 0,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.device_state(), UsbDeviceState::Default);

        // Unconfigured CDC-NCM class setup requests MUST stall (`Helium #99 LOW-2`)!
        let stalls_before = ncm.backend().ep0_stalls;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0xA1,
                b_request: CDC_REQ_GET_NTB_PARAMETERS,
                w_value: 0,
                w_index: 0,
                w_length: 28,
            },
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);

        // Failed `ep0_set_address_checked` leaves state = Default and stalls EP0!
        ncm.backend_mut().fail_set_address = true;
        let stalls_before = ncm.backend().ep0_stalls;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 7,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.device_state(), UsbDeviceState::Default);
        assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);

        // Succeeding `ep0_set_address_checked` advances Default -> Address.
        ncm.backend_mut().fail_set_address = false;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 7,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 3,
        });
        ncm.poll_pending_events();
        assert_eq!(ncm.device_state(), UsbDeviceState::Address);

        // Configure device -> SET_ADDRESS while Configured MUST stall & stay Configured!
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_CONFIGURATION,
                w_value: 1,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 0,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_configured());
        let stalls_before = ncm.backend().ep0_stalls;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: SetupPacket {
                bm_request_type: 0x00,
                b_request: USB_REQ_SET_ADDRESS,
                w_value: 9,
                w_index: 0,
                w_length: 0,
            },
            setup_tag: 1,
        });
        ncm.poll_pending_events();
        assert!(ncm.is_configured());
        assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);

        // 2. Helium #105 MED-2: `config_ep_cleanup_quiescent` requires CMDCTRL.ACTIVE == 0 AND
        //    EPENABLE == 0 AND EPRUNNING == 0, and `ep_enable` rejects `disable_failed`!
        let tx_pei = pei_of(NCM_DATA_EP_NUM, DIR_IN);
        let one_hot = 1u32 << tx_pei;
        assert!(CorigineHwBackend::config_ep_cleanup_quiescent(0, 0, 0, one_hot));
        assert!(!CorigineHwBackend::config_ep_cleanup_quiescent(
            CMDCTRL_ACTIVE,
            0,
            0,
            one_hot
        ));
        assert!(!CorigineHwBackend::config_ep_cleanup_quiescent(
            0, one_hot, 0, one_hot
        ));
        assert!(!CorigineHwBackend::config_ep_cleanup_quiescent(
            0, 0, one_hot, one_hot
        ));

        let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
        hw.initialized = true;
        hw.ep_rings[tx_pei].disable_failed = true;
        assert_eq!(
            hw.ep_enable(NCM_DATA_EP_NUM, DIR_IN, 512, EpType::BulkIn, 0),
            Err(UdcError::EpStopTimeout)
        );
    }

    #[test]
    fn helium112_low03_vendor_reboot_positive_and_negative_cases() {
        const VENDOR_REQ_BAO_REBOOT_BOOT1: u8 = 0xB1;
        const VENDOR_REBOOT_WVALUE: u16 = 0xBA01;
        const VENDOR_REBOOT_WINDEX: u16 = 0xB007;

        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        assert!(!ncm.ep0_reboot_requested());

        // Negative cases: wrong bmRequestType, wValue, wIndex, or non-zero wLength MUST stall
        // and MUST NOT latch `ep0_reboot_requested`!
        let bad_setups = [
            SetupPacket {
                bm_request_type: 0xC0, // IN instead of OUT
                b_request: VENDOR_REQ_BAO_REBOOT_BOOT1,
                w_value: VENDOR_REBOOT_WVALUE,
                w_index: VENDOR_REBOOT_WINDEX,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x40,
                b_request: VENDOR_REQ_BAO_REBOOT_BOOT1,
                w_value: VENDOR_REBOOT_WVALUE ^ 1,
                w_index: VENDOR_REBOOT_WINDEX,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x40,
                b_request: VENDOR_REQ_BAO_REBOOT_BOOT1,
                w_value: VENDOR_REBOOT_WVALUE,
                w_index: VENDOR_REBOOT_WINDEX ^ 1,
                w_length: 0,
            },
            SetupPacket {
                bm_request_type: 0x40,
                b_request: VENDOR_REQ_BAO_REBOOT_BOOT1,
                w_value: VENDOR_REBOOT_WVALUE,
                w_index: VENDOR_REBOOT_WINDEX,
                w_length: 1,
            },
        ];
        for setup in bad_setups {
            let stalls_before = ncm.backend().ep0_stalls;
            ncm.backend_mut()
                .push(BackendEvent::Setup { setup, setup_tag: 1 });
            ncm.poll_pending_events();
            assert!(!ncm.ep0_reboot_requested());
            assert_eq!(ncm.backend().ep0_stalls, stalls_before + 1);
        }

        // Helium #112 LOW-03 negative case: valid reboot request when EP0 ACK TRB enqueue fails
        // MUST NOT latch `ep0_reboot_requested`!
        let valid_reboot = SetupPacket {
            bm_request_type: 0x40,
            b_request: VENDOR_REQ_BAO_REBOOT_BOOT1,
            w_value: VENDOR_REBOOT_WVALUE,
            w_index: VENDOR_REBOOT_WINDEX,
            w_length: 0,
        };
        ncm.backend_mut().fail_ep0_ack = true;
        let acks_before = ncm.backend().ep0_acks;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: valid_reboot,
            setup_tag: 2,
        });
        ncm.poll_pending_events();
        assert!(!ncm.ep0_reboot_requested());
        assert_eq!(ncm.backend().ep0_acks, acks_before);

        // Positive case: valid reboot request when EP0 ACK TRB enqueues MUST latch reboot + ACK!
        ncm.backend_mut().fail_ep0_ack = false;
        ncm.backend_mut().push(BackendEvent::Setup {
            setup: valid_reboot,
            setup_tag: 3,
        });
        ncm.poll_pending_events();
        assert!(ncm.ep0_reboot_requested());
        assert_eq!(ncm.backend().ep0_acks, acks_before + 1);
    }

    #[test]
    fn wave17b_send_tcp_frame_direct_coalesce_full_retry_and_pending_tx_flush() {
        let mut ncm = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm);
        ncm.set_tx_coalesce_mode(TxCoalesceMode::ExplicitFlush);

        // Minimal valid 14-word header (54 B bare TCP ACK) + 1514 B MTU frame words.
        let hdr54 = [0x1122_3344u32; 14];
        assert_eq!(ncm.send_tcp_frame_direct(54, &hdr54, 0x1234, &[], &[]), Ok(true));
        assert_eq!(ncm.tx_builder.frame_count(), 1);
        assert!(ncm.tx_building_slot.is_some());

        // Pack 12 full 1514 B frames (>16 KiB NTB) to trigger NtbError::Full flush-and-retry into a fresh slot!
        let payload = [0xABu8; 1458];
        let mut submitted_before = ncm.backend().bulk_in_submits;
        for _ in 0..12 {
            assert_eq!(
                ncm.send_tcp_frame_direct(1514, &hdr54, 0x5678, &payload[..729], &payload[729..]),
                Ok(true)
            );
        }
        // At least 1 full NTB16 was automatically flushed on NtbError::Full!
        assert!(ncm.backend().bulk_in_submits > submitted_before);
        submitted_before = ncm.backend().bulk_in_submits;
        assert!(ncm.flush_tx());
        assert_eq!(ncm.backend().bulk_in_submits, submitted_before + 1);

        // Audit #66 LOW-01: `pending_tx_flush` guard applies identically to `send_tcp_frame_direct`!
        let mut ncm2 = CorigineNcm::with_backend(FaultMockBackend::new());
        setup_ncm_link_up(&mut ncm2);
        ncm2.pending_tx_flush = true;
        // Inject 130 dummy events so `poll_pending_events()` hits the 128-event cap and leaves
        // `pending_tx_flush` set -> `send_tcp_frame_direct` MUST fail closed with `TxFull`!
        for _ in 0..130 {
            ncm2.backend_mut().push(BackendEvent::Ep0Error);
        }
        assert_eq!(
            ncm2.send_tcp_frame_direct(54, &hdr54, 0, &[], &[]),
            Err(NetError::TxFull)
        );
        assert!(ncm2.pending_tx_flush);
    }
}
