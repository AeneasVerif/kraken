//! Compile-time verified `IFRAM1` (`0x5002_0000..0x5004_0000`) DMA Memory Map
//! for native Corigine USB 2.0 High-Speed `CDC-NCM` (`NTB16`).
//!
//! Default placement starts at `0x5002_0000` (`IFRAM1` base):
//! - `0x5002_0000..0x5002_8000` (`32 KiB`): `4 × 8 KiB` RX `NTB16` Ring (`EP2 OUT`, `PEI 5`)
//! - `0x5002_8000..0x5003_8000` (`64 KiB`): `4 × 16 KiB` TX `NTB16` Ring (`EP2 IN`, `PEI 4`)
//!   -> Exact **`96 KiB`** `NTB16` data ring block!
//! - `0x5003_8000..0x5003_B000` (`12 KiB`): UDC DMA metadata (`ERST`, `EventRing`, `EPCX`,
//!   `EP0 TR`, `EP1..EP4 TRs`, `EP0 Buf`, `EP1 Intr Buf`, `EP4 ACM TX/RX Bufs`)
//! - `0x5003_B000..0x5004_0000` (`20 KiB`): FREE `IFRAM1` (plus `124 KiB` of `IFRAM0`!) for
//!   BIO-BDMA crypto rings and UDMA `SPIM1`/`SPIM2` buffers.

use core::mem::size_of;

use crate::regs::{HW_IFRAM1_END, HW_IFRAM1_LEN, HW_IFRAM1_MEM};
use crate::trb::{EventTrb, NON_EP0_PEI_COUNT, TRB_DW2_LEN_MASK, TransferTrb};

/// Number of `8 KiB` RX `NTB16` DMA ring slots (`EP2 OUT`, `PEI 5`).
pub const NCM_RX_SLOTS: usize = 4;
/// Number of `16 KiB` TX `NTB16` DMA ring slots (`EP2 IN`, `PEI 4`).
pub const NCM_TX_SLOTS: usize = 4;
/// Size of each RX `NTB16` DMA buffer slot (`8 KiB` = `8,192 B`, `dwNtbOutMaxSize`).
pub const NCM_RX_SLOT_BYTES: usize = 8192;
/// Size of each TX `NTB16` DMA buffer slot (`16 KiB` = `16,384 B`, `dwNtbInMaxSize`).
pub const NCM_TX_SLOT_BYTES: usize = 16384;
/// Legacy alias for the RX `NTB16` DMA slot size (`8,192 B`).
pub const NCM_NTB_SLOT_BYTES: usize = NCM_RX_SLOT_BYTES;

/// Total RX `NTB16` ring bytes (`4 × 8 KiB = 32 KiB`).
pub const NCM_RX_RING_BYTES: usize = NCM_RX_SLOTS * NCM_RX_SLOT_BYTES;
/// Total TX `NTB16` ring bytes (`4 × 16 KiB = 64 KiB`).
pub const NCM_TX_RING_BYTES: usize = NCM_TX_SLOTS * NCM_TX_SLOT_BYTES;
/// Combined RX + TX `NTB16` ring bytes (`96 KiB`).
pub const NCM_DATA_RINGS_BYTES: usize = NCM_RX_RING_BYTES + NCM_TX_RING_BYTES;

/// ERST allocation: 256 B (64-byte aligned, holds 1× 16-byte `ErstEntry`).
pub const UDC_ERST_BYTES: usize = 0x100;

/// Event Ring TRB count: 64 TRBs × 16 B = 1,024 B.
pub const UDC_EVENT_RING_TRBS: usize = 64;
pub const UDC_EVENT_RING_BYTES: usize = UDC_EVENT_RING_TRBS * size_of::<EventTrb>();

/// EPCX table: 512 B (64-byte aligned; holds `PEI 2..9` at `epcx[pei - 2]`).
pub const UDC_EPCX_BYTES: usize = 0x200;

/// EP0 Transfer Ring: 16 TRBs × 16 B = 256 B (15 usable + 1 LINK TRB).
pub const UDC_EP0_TR_TRBS: usize = 16;
pub const UDC_EP0_TR_BYTES: usize = UDC_EP0_TR_TRBS * size_of::<TransferTrb>();

/// Per-PEI Transfer Ring for non-EP0 endpoints: 64 TRBs × 16 B = 1,024 B (63 usable + 1 LINK TRB).
pub const UDC_EP_TR_TRBS: usize = 64;
pub const UDC_EP_TR_RING_BYTES: usize = UDC_EP_TR_TRBS * size_of::<TransferTrb>();
pub const UDC_EP_TR_TOTAL_BYTES: usize = NON_EP0_PEI_COUNT * UDC_EP_TR_RING_BYTES;

/// EP0 control data staging buffer: 256 B (multiple of 64 B EP0 MPS; fits 160 B composite config + strings).
pub const UDC_EP0_BUF_BYTES: usize = 0x100;

/// EP1 IN Interrupt notification staging ring: 4 slots × 16 B = 64 B (fits `NETWORK_CONNECTION`
/// + `CONNECTION_SPEED_CHANGE` back-to-back without overwrite!).
pub const NCM_INTR_SLOTS: usize = 4;
pub const NCM_INTR_SLOT_BYTES: usize = 16;
pub const UDC_EP1_INTR_BUF_BYTES: usize = 0x100;

/// EP4 IN CDC-ACM Bulk TX log staging buffer: 512 B (1× HS Bulk MPS, fits inside existing 108 KiB IFRAM1).
pub const ACM_TX_BUF_BYTES: usize = 0x200;
/// EP4 OUT CDC-ACM Bulk RX discard buffer: 512 B (1× HS Bulk MPS, silently absorbs host tty writes).
pub const ACM_RX_BUF_BYTES: usize = 0x200;

// ---------------------------------------------------------------------------
// Exact Byte Offsets Within the UDC IFRAM1 Region
// ---------------------------------------------------------------------------

const fn align_up(v: usize, align: usize) -> usize {
    (v + (align - 1)) & !(align - 1)
}

/// `0x0_0000..0x0_8000`: 4 × 8 KiB RX NTB16 ring (`32 KiB`).
pub const OFF_RX_NTB_RING: usize = 0x0_0000;
/// `0x0_8000..0x1_8000`: 4 × 16 KiB TX NTB16 ring (`64 KiB`).
pub const OFF_TX_NTB_RING: usize = OFF_RX_NTB_RING + NCM_RX_RING_BYTES;

/// `0x1_8000..0x1_B000`: 12 KiB UDC DMA control & ring metadata.
pub const OFF_ERST: usize = OFF_TX_NTB_RING + NCM_TX_RING_BYTES;
pub const OFF_EVENT_RING: usize = OFF_ERST + UDC_ERST_BYTES;
pub const OFF_EPCX: usize = OFF_EVENT_RING + UDC_EVENT_RING_BYTES;
pub const OFF_EP0_TR: usize = OFF_EPCX + UDC_EPCX_BYTES;
pub const OFF_EP_TR: usize = OFF_EP0_TR + UDC_EP0_TR_BYTES;
pub const OFF_EP0_BUF: usize = OFF_EP_TR + UDC_EP_TR_TOTAL_BYTES;
pub const OFF_EP1_INTR_BUF: usize = OFF_EP0_BUF + UDC_EP0_BUF_BYTES;
pub const OFF_ACM_TX_BUF: usize = OFF_EP1_INTR_BUF + UDC_EP1_INTR_BUF_BYTES;
pub const OFF_ACM_RX_BUF: usize = OFF_ACM_TX_BUF + ACM_TX_BUF_BYTES;

pub const UDC_USED_BYTES: usize = OFF_ACM_RX_BUF + ACM_RX_BUF_BYTES;

/// Total IFRAM1 region rounded up to 4 KiB pages (`27` pages = `108 KiB`: `96 KiB` NTB16 + `12 KiB` meta).
pub const UDC_IFRAM_PAGES: usize = align_up(UDC_USED_BYTES, 0x1000) / 0x1000;
pub const UDC_IFRAM_LEN: usize = UDC_IFRAM_PAGES * 0x1000;

/// Default physical base address at the base of `IFRAM1` (`0x5002_0000..0x5003_B000`).
pub const DEFAULT_UDC_IFRAM_BASE: usize = HW_IFRAM1_MEM;

/// Remaining free `IFRAM1` bytes above the default UDC region (`20 KiB`).
pub const FREE_IFRAM1_BYTES: usize = HW_IFRAM1_LEN - UDC_IFRAM_LEN;

// ---------------------------------------------------------------------------
// Compile-Time Alignment, TRB Capacity, & Bounds Proofs
// ---------------------------------------------------------------------------

const _: () = assert!(NCM_RX_RING_BYTES == 32_768);
const _: () = assert!(NCM_TX_RING_BYTES == 65_536);
const _: () = assert!(NCM_DATA_RINGS_BYTES == 98_304);
const _: () = assert!(NCM_RX_SLOT_BYTES as u32 <= TRB_DW2_LEN_MASK);
const _: () = assert!(NCM_TX_SLOT_BYTES as u32 <= TRB_DW2_LEN_MASK);
const _: () = assert!(NCM_RX_SLOT_BYTES <= 0x1_FFFF); // fits Event TRB 17-bit residual!
const _: () = assert!(NCM_TX_SLOT_BYTES <= 0x1_FFFF); // fits Event TRB 17-bit residual!
const _: () = assert!(NCM_TX_SLOT_BYTES <= u16::MAX as usize); // fits NTH16 wBlockLength!
const _: () = assert!(OFF_RX_NTB_RING % 0x1000 == 0);
const _: () = assert!(OFF_TX_NTB_RING % 0x1000 == 0);
const _: () = assert!(OFF_ERST == 0x1_8000);
const _: () = assert!(OFF_ERST % 64 == 0);
const _: () = assert!(OFF_EVENT_RING % 64 == 0);
const _: () = assert!(OFF_EPCX % 64 == 0);
const _: () = assert!(OFF_EP0_TR % 64 == 0);
const _: () = assert!(OFF_EP_TR % 64 == 0);
const _: () = assert!(OFF_EP0_BUF % 64 == 0);
const _: () = assert!(OFF_EP1_INTR_BUF % 64 == 0);
const _: () = assert!(OFF_ACM_TX_BUF % 64 == 0);
const _: () = assert!(OFF_ACM_RX_BUF % 64 == 0);
const _: () = assert!(ACM_TX_BUF_BYTES == 512);
const _: () = assert!(ACM_RX_BUF_BYTES == 512);
const _: () = assert!(NCM_INTR_SLOTS * NCM_INTR_SLOT_BYTES <= UDC_EP1_INTR_BUF_BYTES);
const _: () = assert!(UDC_USED_BYTES <= UDC_IFRAM_LEN);
const _: () = assert!(UDC_IFRAM_LEN == 108 * 1024);
const _: () = assert!(DEFAULT_UDC_IFRAM_BASE + UDC_IFRAM_LEN <= HW_IFRAM1_END);
const _: () = assert!(UDC_EP0_BUF_BYTES % 64 == 0);
const _: () = assert!(NCM_RX_SLOTS < UDC_EP_TR_TRBS - 1);
const _: () = assert!(NCM_TX_SLOTS < UDC_EP_TR_TRBS - 1);
const _: () = assert!(NCM_INTR_SLOTS < UDC_EP_TR_TRBS - 1);
