//! Corigine USB 2.0 HS UDC Transfer Request Blocks (TRBs), Event TRBs,
//! Endpoint Contexts (`EpContext`), ERST entries, and strict IFRAM pointer guards.
//!
//! Bit positions are verified against `baochip-1x/docs/src/ch05-00-usb.md`,
//! `xous-core/libs/bao1x-hal/src/usb/driver.rs`, and `dabao-sdk/.../udc_regs.h`.

use crate::regs::{
    HW_IFRAM1_END, HW_IFRAM1_MEM, PORTSC_SPEED_MASK, PORTSC_SPEED_SHIFT, dma_fence,
};

/// Corigine direction convention (REVERSED relative to USB host perspective!):
/// - USB IN  (Device -> Host) == Corigine Outbound / SEND (`false` / `0`, even PEI)
/// - USB OUT (Host -> Device) == Corigine Inbound  / RECV (`true`  / `1`, odd  PEI)
pub const DIR_IN: bool = false;
pub const DIR_OUT: bool = true;

/// Number of hardware USB endpoints (`EP0..EP4` -> 10 PEIs `0..9`).
pub const MAX_EP_COUNT: usize = 5;
/// Number of Physical Endpoint Indices (`EP0..EP4` × IN/OUT = 10 PEIs).
pub const PEI_COUNT: usize = MAX_EP_COUNT * 2;
/// Number of non-EP0 PEIs (`PEI 2..9` = 8 entries in `EPCX`).
pub const NON_EP0_PEI_COUNT: usize = PEI_COUNT - 2;

/// Mandatory Corigine per-EP `MAX_BURST` value (`dw1[15:8] = 15`).
/// Leaving `max_burst = 0` causes silent bulk IN/OUT scheduler stalls!
pub const CRG_MAX_BURST: u32 = 15;

/// Mandatory Corigine `TD_SIZE` value (`dw2[21:18] = 1`) for bulk/intr `XferNormal` TRBs.
/// Omitting `TD_SIZE = 1` stalls Bulk OUT doorbells on silicon!
pub const CRG_BULK_TD_SIZE: u32 = 1;

/// Default interrupter target (only Interrupter 0 exists in hardware).
pub const CRG_INT_TARGET: u32 = 0;

/// Compute Corigine Physical Endpoint Index (`PEI = ep_num * 2 + dir`).
#[inline(always)]
pub const fn pei_of(ep_num: u8, dir: bool) -> usize {
    (ep_num as usize) * 2 + if dir { 1 } else { 0 }
}

/// Corigine command types for `CMDCTRL.TYPE` (`bits [7:4]`).
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmdType {
    InitEp0 = 0,
    UpdateEp0Mps = 1,
    SetAddr = 2,
    SendDevNotification = 3,
    ConfigEp = 4,
    SetHalt = 5,
    ClearHalt = 6,
    ResetSeqNum = 7,
    StopEp = 8,
    SetTrDqPtr = 9,
}

/// Corigine `EPCX.dw1[5:3]` Endpoint Type encoding (`ch05-00-usb.md`):
/// - Outbound (USB IN, even PEI):  `2 = Bulk`, `3 = Interrupt`
/// - Inbound  (USB OUT, odd PEI):  `6 = Bulk`, `7 = Interrupt`
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EpType {
    Invalid = 0,
    IsochIn = 1, // USB IN (Corigine Outbound)
    BulkIn = 2,  // USB IN (Corigine Outbound)
    IntrIn = 3,  // USB IN (Corigine Outbound)
    Invalid2 = 4,
    IsochOut = 5, // USB OUT (Corigine Inbound)
    BulkOut = 6,  // USB OUT (Corigine Inbound)
    IntrOut = 7,  // USB OUT (Corigine Inbound)
}

/// Corigine TRB Type (`dw3[15:10]`).
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrbType {
    Reserved = 0,
    XferNormal = 1,
    DataStage = 3,
    StatusStage = 4,
    DataIsoch = 5,
    Link = 6,
    EventTransfer = 32,
    EventCmdCompletion = 33,
    EventPortStatusChange = 34,
    EventMfindexWrap = 39,
    SetupPkt = 40,
}

impl TrbType {
    #[inline]
    pub const fn from_raw(v: u32) -> Self {
        match v {
            1 => Self::XferNormal,
            3 => Self::DataStage,
            4 => Self::StatusStage,
            5 => Self::DataIsoch,
            6 => Self::Link,
            32 => Self::EventTransfer,
            33 => Self::EventCmdCompletion,
            34 => Self::EventPortStatusChange,
            39 => Self::EventMfindexWrap,
            40 => Self::SetupPkt,
            _ => Self::Reserved,
        }
    }
}

/// Event TRB completion code (`dw2[31:24]`).
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompletionCode {
    Invalid = 0,
    Success = 1,
    UsbTransactionError = 4,
    ShortPacket = 13,
    EventRingFullError = 21,
    MissedServiceError = 23,
    Stopped = 26,
    StoppedLengthInvalid = 27,
    ProtocolStallError = 192,
    SetupTagMismatchError = 193,
    Halted = 194,
    HaltedLengthInvalid = 195,
    DisabledError = 196,
    Unknown = 255,
}

impl CompletionCode {
    #[inline]
    pub const fn from_raw(v: u32) -> Self {
        match v {
            0 => Self::Invalid,
            1 => Self::Success,
            4 => Self::UsbTransactionError,
            13 => Self::ShortPacket,
            21 => Self::EventRingFullError,
            23 => Self::MissedServiceError,
            26 => Self::Stopped,
            27 => Self::StoppedLengthInvalid,
            192 => Self::ProtocolStallError,
            193 => Self::SetupTagMismatchError,
            194 => Self::Halted,
            195 => Self::HaltedLengthInvalid,
            196 => Self::DisabledError,
            _ => Self::Unknown,
        }
    }
}

/// USB port speed decoded from `PORTSC[13:10]`.
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PortSpeed {
    Invalid = 0,
    FullSpeed = 1,
    LowSpeed = 2,
    HighSpeed = 3,
}

impl PortSpeed {
    #[inline]
    pub const fn from_portsc(portsc: u32) -> Self {
        match (portsc & PORTSC_SPEED_MASK) >> PORTSC_SPEED_SHIFT {
            1 => Self::FullSpeed,
            2 => Self::LowSpeed,
            3 => Self::HighSpeed,
            _ => Self::Invalid,
        }
    }

    #[inline]
    pub const fn bulk_mps(self) -> u16 {
        match self {
            Self::FullSpeed | Self::LowSpeed => 64,
            Self::HighSpeed | Self::Invalid => 512,
        }
    }

    #[inline]
    pub const fn link_bps(self) -> u32 {
        match self {
            Self::FullSpeed | Self::LowSpeed => 12_000_000,
            Self::HighSpeed | Self::Invalid => 480_000_000,
        }
    }
}

/// Decoded USB device state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UsbDeviceState {
    Detached,
    Powered,
    Default,
    Address,
    Configured,
}

/// 16-byte Transfer Request Block (Normal, DataStage, StatusStage, Link).
#[repr(C, align(16))]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TransferTrb {
    pub dplo: u32,
    pub dphi: u32,
    pub dw2: u32,
    pub dw3: u32,
}

// Transfer TRB dw3 bit masks
pub const TRB_DW3_CYCLE: u32 = 1 << 0;
pub const TRB_DW3_LINK_TOGGLE_CYCLE: u32 = 1 << 1;
pub const TRB_DW3_ISP: u32 = 1 << 2;
pub const TRB_DW3_CHAIN: u32 = 1 << 4;
pub const TRB_DW3_IOC: u32 = 1 << 5;
pub const TRB_DW3_APPEND_ZLP: u32 = 1 << 7;
pub const TRB_DW3_TYPE_SHIFT: u32 = 10;
pub const TRB_DW3_TYPE_MASK: u32 = 0x3F << TRB_DW3_TYPE_SHIFT;
pub const TRB_DW3_DIR: u32 = 1 << 16;
pub const TRB_DW3_SETUP_TAG_SHIFT: u32 = 17;
pub const TRB_DW3_STATUS_STALL: u32 = 1 << 19;
pub const TRB_DW3_STATUS_SET_ADDR: u32 = 1 << 20;

// Transfer TRB dw2 bit masks
pub const TRB_DW2_LEN_MASK: u32 = 0x1_FFFF; // [16:0] up to 131,071 B (matches EventTrb::residual_len)
pub const TRB_DW2_TD_SIZE_SHIFT: u32 = 18;
pub const TRB_DW2_TD_SIZE_MASK: u32 = 0x0F << TRB_DW2_TD_SIZE_SHIFT;
pub const TRB_DW2_INTR_TARGET_SHIFT: u32 = 22;

impl TransferTrb {
    #[inline]
    pub const fn trb_type(&self) -> TrbType {
        TrbType::from_raw((self.dw3 & TRB_DW3_TYPE_MASK) >> TRB_DW3_TYPE_SHIFT)
    }

    #[inline]
    pub const fn transfer_len(&self) -> u32 {
        self.dw2 & TRB_DW2_LEN_MASK
    }

    /// Commit a 16-byte TRB via volatile writes with the mandatory `dma_fence()` before `dw3`
    /// (which contains the ownership `CYCLE` bit) and after `dw3`.
    #[inline]
    unsafe fn write_words_ptr(ptr: *mut Self, dplo: u32, dw2: u32, dw3: u32) {
        unsafe {
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dplo), dplo);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dphi), 0);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw2), dw2);
            dma_fence();
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw3), dw3);
        }
        dma_fence();
    }

    /// Volatile-zero a 16-byte TRB via raw pointer (never creates `&mut` to DMA memory).
    ///
    /// Clears `dw3` (ownership `CYCLE` bit & TRB type) FIRST with a `dma_fence()` BEFORE
    /// zeroing `dplo`/`dphi`/`dw2` (`NEON27-USB-01`), so a concurrent hardware DMA read
    /// cannot observe a zeroed payload under a live `CYCLE` bit.
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to a TRB slot inside IFRAM1.
    #[inline]
    pub unsafe fn zeroize_ptr(ptr: *mut Self) {
        unsafe {
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw3), 0);
            dma_fence();
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dplo), 0);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dphi), 0);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw2), 0);
        }
        dma_fence();
    }

    /// Build a Link TRB pointing to `ring_base` (16-byte aligned) via raw DMA pointer.
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to a TRB slot inside IFRAM1.
    #[inline]
    pub unsafe fn write_link_ptr(ptr: *mut Self, ring_base: u32, toggle_cycle: bool, cycle: bool) {
        let mut dw3 = ((TrbType::Link as u32) << TRB_DW3_TYPE_SHIFT)
            | if toggle_cycle {
                TRB_DW3_LINK_TOGGLE_CYCLE
            } else {
                0
            };
        if cycle {
            dw3 |= TRB_DW3_CYCLE;
        }
        unsafe { Self::write_words_ptr(ptr, ring_base & 0xFFFF_FFF0, 0, dw3) }
    }

    /// Build an EP0 Control `DATA_STAGE` TRB via raw DMA pointer.
    ///
    /// **Silicon Erratum**: `ISP = 1` is **REQUIRED** on EP0 Data Stage TRBs;
    /// omitting `ISP` stalls EP0 on short descriptor reads (`PROTOCOL_STALL 192`).
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to an idle TRB slot inside IFRAM1.
    #[inline]
    pub unsafe fn write_control_data_ptr(
        ptr: *mut Self,
        dma_addr: u32,
        len: u32,
        dir: bool,
        setup_tag: u8,
        pcs: bool,
        ioc: bool,
        append_zlp: bool,
    ) {
        debug_assert!(len <= TRB_DW2_LEN_MASK);
        let dw2 = (len & TRB_DW2_LEN_MASK) | (CRG_INT_TARGET << TRB_DW2_INTR_TARGET_SHIFT);
        let mut dw3 = ((TrbType::DataStage as u32) << TRB_DW3_TYPE_SHIFT)
            | TRB_DW3_ISP
            | (((setup_tag as u32) & 0x03) << TRB_DW3_SETUP_TAG_SHIFT);
        if ioc {
            dw3 |= TRB_DW3_IOC;
        }
        if append_zlp {
            dw3 |= TRB_DW3_APPEND_ZLP;
        }
        if dir == DIR_OUT {
            dw3 |= TRB_DW3_DIR;
        }
        if pcs {
            dw3 |= TRB_DW3_CYCLE;
        }
        unsafe { Self::write_words_ptr(ptr, dma_addr, dw2, dw3) }
    }

    /// Build an EP0 Control `STATUS_STAGE` TRB via raw DMA pointer.
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to an idle TRB slot inside IFRAM1.
    #[inline]
    pub unsafe fn write_control_status_ptr(
        ptr: *mut Self,
        dir: bool,
        setup_tag: u8,
        set_addr: bool,
        stall: bool,
        pcs: bool,
    ) {
        let dw2 = CRG_INT_TARGET << TRB_DW2_INTR_TARGET_SHIFT;
        let mut dw3 = ((TrbType::StatusStage as u32) << TRB_DW3_TYPE_SHIFT)
            | TRB_DW3_IOC
            | (((setup_tag as u32) & 0x03) << TRB_DW3_SETUP_TAG_SHIFT);
        if dir == DIR_OUT {
            dw3 |= TRB_DW3_DIR;
        }
        if set_addr {
            dw3 |= TRB_DW3_STATUS_SET_ADDR;
        }
        if stall {
            dw3 |= TRB_DW3_STATUS_STALL;
        }
        if pcs {
            dw3 |= TRB_DW3_CYCLE;
        }
        unsafe { Self::write_words_ptr(ptr, 0, dw2, dw3) }
    }

    /// Build a Bulk / Interrupt `XferNormal` TRB via raw DMA pointer.
    ///
    /// **Verified Silicon Errata Enforced**:
    /// - `TD_SIZE = 1` (`dw2[21:18]`, prevents Bulk OUT doorbell stall)
    /// - `ISP = 0` (`dw3[2] = 0`, prevents Bulk OUT end-of-cycle scheduler wedge)
    /// - `DIR = 0` (`dw3[16] = 0`, direction is taken from `EPCX`, never `XferNormal`)
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to an idle TRB slot inside IFRAM1.
    #[inline]
    pub unsafe fn write_bulk_normal_ptr(
        ptr: *mut Self,
        dma_addr: u32,
        len: u32,
        pcs: bool,
        ioc: bool,
        chain: bool,
        append_zlp: bool,
    ) {
        debug_assert!(len <= TRB_DW2_LEN_MASK);
        let dw2 = (len & TRB_DW2_LEN_MASK)
            | ((CRG_BULK_TD_SIZE << TRB_DW2_TD_SIZE_SHIFT) & TRB_DW2_TD_SIZE_MASK)
            | (CRG_INT_TARGET << TRB_DW2_INTR_TARGET_SHIFT);
        let mut dw3 = (TrbType::XferNormal as u32) << TRB_DW3_TYPE_SHIFT;
        if pcs {
            dw3 |= TRB_DW3_CYCLE;
        }
        if ioc {
            dw3 |= TRB_DW3_IOC;
        }
        if chain {
            dw3 |= TRB_DW3_CHAIN;
        }
        if append_zlp {
            dw3 |= TRB_DW3_APPEND_ZLP;
        }
        // ISP = 0 and DIR = 0 strictly enforced!
        unsafe { Self::write_words_ptr(ptr, dma_addr, dw2, dw3) }
    }
}

/// 16-byte Event TRB written by hardware into the Event Ring.
#[repr(C, align(16))]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EventTrb {
    pub dw0: u32,
    pub dw1: u32,
    pub dw2: u32,
    pub dw3: u32,
}

impl EventTrb {
    /// Volatile read of an Event TRB (reads `dw3` cycle bit before payload words).
    ///
    /// # Safety
    /// `ptr` must point to a valid, 16-byte aligned `EventTrb` in IFRAM1.
    #[inline]
    pub unsafe fn read_volatile(ptr: *const Self) -> Self {
        // SAFETY: Caller guarantees `ptr` is valid and 16-byte aligned in IFRAM1.
        // Uses `addr_of!` to avoid creating intermediate Rust references to DMA memory.
        unsafe {
            let dw3 = core::ptr::read_volatile(core::ptr::addr_of!((*ptr).dw3));
            dma_fence();
            let dw0 = core::ptr::read_volatile(core::ptr::addr_of!((*ptr).dw0));
            let dw1 = core::ptr::read_volatile(core::ptr::addr_of!((*ptr).dw1));
            let dw2 = core::ptr::read_volatile(core::ptr::addr_of!((*ptr).dw2));
            Self { dw0, dw1, dw2, dw3 }
        }
    }

    #[inline]
    pub const fn cycle_bit(&self) -> bool {
        (self.dw3 & 1) != 0
    }

    #[inline]
    pub const fn trb_type(&self) -> TrbType {
        TrbType::from_raw((self.dw3 >> 10) & 0x3F)
    }

    #[inline]
    pub const fn endpoint_id(&self) -> u8 {
        ((self.dw3 >> 16) & 0x1F) as u8
    }

    #[inline]
    pub const fn setup_tag(&self) -> u8 {
        ((self.dw3 >> 21) & 0x03) as u8
    }

    #[inline]
    pub const fn completion_code(&self) -> CompletionCode {
        CompletionCode::from_raw((self.dw2 >> 24) & 0xFF)
    }

    /// Residual bytes remaining (17 bits, `dw2[16:0]`, up to 131,071 B).
    #[inline]
    pub const fn residual_len(&self) -> u32 {
        self.dw2 & TRB_DW2_LEN_MASK
    }

    #[inline]
    pub const fn raw_setup_bytes(&self) -> [u8; 8] {
        let a = self.dw0.to_le_bytes();
        let b = self.dw1.to_le_bytes();
        [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
    }
}

/// 16-byte Endpoint Context (`EPCX`) entry in IFRAM1.
/// Indexed by `pei - 2` (`PEI 2..9` -> `epcx[0..7]`).
#[repr(C, align(16))]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EpContext {
    pub dw0: u32,
    pub dw1: u32,
    pub dw2: u32,
    pub dw3: u32,
}

impl EpContext {
    #[inline]
    unsafe fn write_words_ptr(ptr: *mut Self, dw0: u32, dw1: u32, dw2: u32, dw3: u32) {
        unsafe {
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw0), dw0);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw1), dw1);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw2), dw2);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw3), dw3);
        }
        dma_fence();
    }

    /// Program an endpoint context with mandatory `MAX_BURST = 15` via raw DMA pointer.
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to an `EPCX` slot inside IFRAM1.
    #[inline]
    pub unsafe fn write_config_ptr(
        ptr: *mut Self,
        ep_num: u8,
        ep_type: EpType,
        max_packet_size: u16,
        interval: u8,
        tr_ring_addr: u32,
        dcs: bool,
    ) {
        let dw0 = (((ep_num as u32) & 0x0F) << 3) | ((interval as u32) << 16);
        let dw1 = (((ep_type as u32) & 0x07) << 3)
            | ((CRG_MAX_BURST & 0xFF) << 8)
            | (((max_packet_size as u32) & 0x7FF) << 16);
        let dw2 = (tr_ring_addr & 0xFFFF_FFF0) | u32::from(dcs);
        unsafe { Self::write_words_ptr(ptr, dw0, dw1, dw2, 0) }
    }

    /// Update the Transfer Ring Dequeue Pointer (`dw2`/`dw3`) via raw DMA pointer.
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to an `EPCX` slot inside IFRAM1.
    #[inline]
    pub unsafe fn write_dq_ptr(ptr: *mut Self, dq_ptr: u32, dcs: bool) {
        unsafe {
            core::ptr::write_volatile(
                core::ptr::addr_of_mut!((*ptr).dw2),
                (dq_ptr & 0xFFFF_FFF0) | u32::from(dcs),
            );
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw3), 0);
        }
        dma_fence();
    }

    /// Zero the entire 16-byte EPCX entry via raw DMA pointer (mandatory on `ep_disable`).
    ///
    /// Clears `dw1` (`EP_TYPE` / `MAX_BURST` / `MPS`) FIRST with a `dma_fence()` BEFORE
    /// zeroing `dw2`/`dw0`/`dw3` (`NEON27-INFO-02`).
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to an `EPCX` slot inside IFRAM1.
    #[inline]
    pub unsafe fn zeroize_ptr(ptr: *mut Self) {
        unsafe {
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw1), 0);
            dma_fence();
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw2), 0);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw0), 0);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).dw3), 0);
        }
        dma_fence();
    }
}

/// 16-byte Event Ring Segment Table (ERST) entry.
#[repr(C, align(16))]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ErstEntry {
    pub seg_addr_lo: u32,
    pub seg_addr_hi: u32,
    pub seg_size: u32,
    pub rsvd: u32,
}

impl ErstEntry {
    /// Program an ERST entry via raw DMA pointer (never creates `&mut` to DMA memory).
    ///
    /// # Safety
    /// `ptr` must be valid, 16-byte aligned, and point to the ERST slot inside IFRAM1.
    #[inline]
    pub unsafe fn write_ptr(ptr: *mut Self, event_ring_addr: u32, trb_count: u32) {
        unsafe {
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).seg_addr_lo), event_ring_addr);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).seg_addr_hi), 0);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).seg_size), trb_count);
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*ptr).rsvd), 0);
        }
        dma_fence();
    }
}

#[inline]
const fn range_within(addr: usize, len: usize, base: usize, end: usize) -> bool {
    match addr.checked_add(len) {
        Some(range_end) => addr >= base && range_end <= end,
        None => false,
    }
}

/// Verify a hardware DMA pointer resides strictly inside IFRAM1 (`0x5002_0000..0x5004_0000`).
///
/// Corigine UDC DMA cannot access Main SRAM (`0x6100_0000`).
#[inline]
pub const fn is_in_ifram1(addr: usize, len: usize) -> bool {
    range_within(addr, len, HW_IFRAM1_MEM, HW_IFRAM1_END)
}

/// Strict pointer check verifying both hardware IFRAM1 placement and active UDC region bounds.
#[inline]
pub const fn udc_pointer_valid(
    ptr: usize,
    len: usize,
    region_base: usize,
    region_len: usize,
) -> bool {
    let Some(region_end) = region_base.checked_add(region_len) else {
        return false;
    };
    if region_base < HW_IFRAM1_MEM || region_end > HW_IFRAM1_END {
        return false;
    }
    range_within(ptr, len, region_base, region_end)
}

// Compile-time struct size & alignment verification
const _: () = assert!(core::mem::size_of::<TransferTrb>() == 16);
const _: () = assert!(core::mem::size_of::<EventTrb>() == 16);
const _: () = assert!(core::mem::size_of::<EpContext>() == 16);
const _: () = assert!(core::mem::size_of::<ErstEntry>() == 16);
