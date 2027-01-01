//! Zero-allocation, zero-panic USB CDC-NCM 1.0 `NTB16` Aggregator & Parser.
//!
//! Wire format (USB CDC-NCM 1.0 §3.2 & §3.3):
//! ```text
//! Offset 0x0000: NTH16 (12 bytes)
//!   +0x00: dwSignature   = 0x484D434E ("NCMH")
//!   +0x04: wHeaderLength = 12
//!   +0x06: wSequence     = u16 sequence number
//!   +0x08: wBlockLength  = total NTB byte length (<= 16384 TX / <= 8192 RX)
//!   +0x0A: wNdpIndex     = byte offset of first NDP16 (4-byte aligned)
//!
//! Datagram Payload Area (starting at offset 12, each frame 4-byte aligned):
//!   Frame 0 | pad | Frame 1 | pad | ... | Frame N-1 | pad
//!
//! Tail-Placed NDP16 (at 4-byte aligned `wNdpIndex`):
//!   +0x00: dwSignature   = 0x304D434E ("NCM0", no per-datagram CRC)
//!   +0x04: wLength       = 8 + 4 * (N + 1)
//!   +0x06: wNextNdpIndex = 0x0000
//!   +0x08..: N × (wDatagramIndex: u16, wDatagramLength: u16) + (0x0000, 0x0000)
//! ```
//!
//! Capacity in one `16 KiB` (`16,384 B`) `IFRAM1` TX TRB buffer (`8 KiB` RX):
//! - Up to **10 × 1,514 B** full-MTU Ethernet frames (`15,224 B`, 0.55% overhead; `5 × 1,514 B` in `8 KiB`)
//! - Up to **32 × 64 B** TCP ACK frames (`2,200 B`, capped deterministically by `max_datagrams = 32`)
//! - Automatic **ZLP elimination**: if `wBlockLength % usb_mps == 0 && wBlockLength < max_ntb_size`,
//!   appends 4 zero bytes (`wBlockLength += 4`) so the final bulk packet is a 4-byte short packet!

/// `NTH16` signature `"NCMH"` (little-endian `0x484D_434E`).
pub const NTH16_SIGNATURE: u32 = 0x484D_434E;
/// `NDP16` signature `"NCM0"` without per-datagram CRC (little-endian `0x304D_434E`).
pub const NDP16_SIGNATURE_NO_CRC: u32 = 0x304D_434E;
/// `NDP16` signature `"NCM1"` with CRC (not advertised / rejected when CRC mode is OFF).
pub const NDP16_SIGNATURE_CRC: u32 = 0x314D_434E;

/// Fixed `NTH16` header size (`12 B`).
pub const NTH16_LEN: usize = 12;
/// Fixed `NDP16` header prefix (`8 B`: signature + `wLength` + `wNextNdpIndex`).
pub const NDP16_HEADER_LEN: usize = 8;
/// Size of one `(wDatagramIndex, wDatagramLength)` entry (`4 B`).
pub const NDP16_ENTRY_LEN: usize = 4;
/// Minimum valid `NDP16` length (`16 B`: 8 B header + 1 entry + 1 null terminator).
pub const NDP16_MIN_LEN: usize = 16;

/// Maximum `NTB16` block size in Baochip-1x `IFRAM1` (`16,384 B` TX `dwNtbInMaxSize`).
pub const NTB16_MAX_SIZE: usize = 16384;
/// Maximum RX `NTB16` block size in Baochip-1x `IFRAM1` (`8,192 B` RX `dwNtbOutMaxSize`).
pub const NTB16_RX_MAX_SIZE: usize = 8192;
/// Minimum legal `dwNtbInMaxSize` per USB NCM 1.0 §6.2.7 (`2,048 B`).
pub const NTB16_MIN_SIZE: usize = 2048;
/// Datagram payload alignment divisor (`wNdpInDivisor = wNdpOutDivisor = 4`).
pub const NDP16_DIVISOR: usize = 4;
/// `NDP16` table offset alignment (`wNdpInAlignment = wNdpOutAlignment = 4`).
pub const NDP16_ALIGNMENT: usize = 4;
/// Deterministic cap on datagrams per `NTB16` (`wNtbOutMaxDatagrams = 32`).
pub const NTB16_MAX_DATAGRAMS: usize = 32;
/// Maximum chained `NDP16` headers walked per received `NTB16` (anti-DoS cap).
pub const NTB16_MAX_NDPS: usize = 8;

/// Minimum Ethernet L2 frame size (6 B dst + 6 B src + 2 B ethertype = 14 B).
pub const ETH_MIN_FRAME_LEN: usize = 14;
/// Maximum standard Ethernet L2 frame size without FCS (`1,514 B`).
pub const ETH_MAX_FRAME_LEN: usize = 1514;

/// Errors returned by `NTB16` builder or parser.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NtbError {
    /// Destination/source buffer is too small for header or block.
    BufferTooSmall,
    /// `NTB16` slot cannot fit another datagram or reached `max_datagrams`.
    Full,
    /// Attempted to finalize an empty `NTB16` with 0 datagrams.
    Empty,
    /// Frame length is outside `[14, 1514]`.
    InvalidFrameLen,
    /// `NTH16` signature != `"NCMH"` or `wHeaderLength != 12`.
    InvalidNthHeader,
    /// `wBlockLength` is `< 12` or exceeds received USB transfer length.
    InvalidBlockLength,
    /// `wNdpIndex` or `wNextNdpIndex` is unaligned, `< 12`, or out of bounds.
    InvalidNdpOffset,
    /// `NDP16` signature != `"NCM0"` or `wLength` invalid / unaligned / OOB.
    InvalidNdpHeader,
    /// `NDP16` lacks a `(0, 0)` terminator or contains a half-zero entry.
    MalformedNdpEntry,
    /// Chained `NDP16` loop, excessive chain length, or overlapping `NDP16` regions.
    NdpCycleOrOverlap,
    /// Datagram pointer/length is out of bounds or overflows `wBlockLength`.
    DatagramOutOfBounds,
    /// Datagram overlaps `NTH16`, an `NDP16`, or another datagram.
    DatagramOverlap,
    /// Exceeded `NTB16_MAX_DATAGRAMS` (`32`).
    TooManyDatagrams,
}

impl NtbError {
    /// Compact non-zero error code (`1..=13`) for Vendor EP0 diagnostic reporting (`0` = `Ok`).
    pub const fn to_code(self) -> u8 {
        match self {
            Self::BufferTooSmall => 1,
            Self::Full => 2,
            Self::Empty => 3,
            Self::InvalidFrameLen => 4,
            Self::InvalidNthHeader => 5,
            Self::InvalidBlockLength => 6,
            Self::InvalidNdpOffset => 7,
            Self::InvalidNdpHeader => 8,
            Self::MalformedNdpEntry => 9,
            Self::NdpCycleOrOverlap => 10,
            Self::DatagramOutOfBounds => 11,
            Self::DatagramOverlap => 12,
            Self::TooManyDatagrams => 13,
        }
    }
}

#[inline(always)]
const fn align_up4(v: usize) -> usize {
    (v + 3) & !3
}

#[inline(always)]
const fn rfc1071_fold16(sum: u32) -> u16 {
    let s = (sum & 0xffff) + (sum >> 16);
    ((s & 0xffff) + (s >> 16)) as u16
}

#[inline(always)]
const fn ranges_overlap(a_start: usize, a_end: usize, b_start: usize, b_end: usize) -> bool {
    a_start < b_end && b_start < a_end
}

/// Fast volatile 32-bit word read from raw DMA pointer `src` when `ALIGNED` is `true`
/// (emits a single `lw` against uncached `IFRAM1` on RV32IMAC with zero runtime alignment
/// branch in `.sram_hot.dp`), or 4 volatile byte loads when `ALIGNED` is `false` (cold `.text` path).
/// Never constructs a Rust `&[u8]` over DMA memory.
///
/// # Safety
/// `src` must be valid for volatile reads of `len` bytes. When `ALIGNED == true`, both `src`
/// and `off` must be 4-byte aligned.
#[inline(always)]
unsafe fn read_u32_le_ptr<const ALIGNED: bool>(
    src: *const u8,
    len: usize,
    off: usize,
) -> Option<u32> {
    let end = off.checked_add(4)?;
    if end > len {
        return None;
    }
    if ALIGNED {
        debug_assert!(((src as usize) & 3) == 0 && (off & 3) == 0);
        // SAFETY: `src` is 4-byte aligned, `off` is 4-byte aligned, and `off + 4 <= len`.
        let w = unsafe { core::ptr::read_volatile(src.add(off) as *const u32) };
        Some(u32::from_le(w))
    } else {
        // SAFETY: `off + 4 <= len`.
        unsafe {
            let b0 = core::ptr::read_volatile(src.add(off));
            let b1 = core::ptr::read_volatile(src.add(off + 1));
            let b2 = core::ptr::read_volatile(src.add(off + 2));
            let b3 = core::ptr::read_volatile(src.add(off + 3));
            Some(u32::from_le_bytes([b0, b1, b2, b3]))
        }
    }
}

/// Single 32-bit aligned volatile store to `base + off` (emits a single `sw` to uncached
/// `IFRAM1` on RV32IMAC instead of 4× `sb`).
///
/// # Safety
/// `base` must be 4-byte aligned, `off` must be 4-byte aligned, and `off + 4` must be
/// within the valid writable allocation of `base`.
#[inline(always)]
unsafe fn write_u32_le_aligned(base: *mut u8, off: usize, val: u32) {
    unsafe {
        core::ptr::write_volatile(base.add(off) as *mut u32, val.to_le());
    }
}

/// Write a little-endian `u32` via one aligned volatile `sw` (`ALIGNED == true`) or 4 volatile
/// byte stores (`ALIGNED == false`).
#[inline(always)]
unsafe fn write_u32_le_ptr<const ALIGNED: bool>(base: *mut u8, off: usize, val: u32) {
    if ALIGNED {
        unsafe { write_u32_le_aligned(base, off, val) };
    } else {
        unsafe { write_bytes_volatile(base, off, &val.to_le_bytes()) };
    }
}

/// Pack `count` (`1..=3`) bytes at `p` into a little-endian `u32` (upper bytes zero).
///
/// # Safety
/// `p` must be valid for reads of `count` bytes, with `1 <= count <= 3`.
#[inline(always)]
unsafe fn pack_le_1_to_3(p: *const u8, count: usize) -> u32 {
    debug_assert!((1..=3).contains(&count));
    let mut w = unsafe { *p } as u32;
    if count > 1 {
        w |= (unsafe { *p.add(1) } as u32) << 8;
    }
    if count > 2 {
        w |= (unsafe { *p.add(2) } as u32) << 16;
    }
    w
}

/// Store 4 little-endian 32-bit words via aligned volatile `sw` and fold into `(lo, hi)`.
///
/// # Safety
/// `dwp` must be 4-byte aligned and valid for 4 volatile `u32` writes.
#[inline(always)]
unsafe fn store_fold4(dwp: *mut u32, w: [u32; 4], lo: &mut u32, hi: &mut u32) {
    unsafe {
        core::ptr::write_volatile(dwp, w[0]);
        core::ptr::write_volatile(dwp.add(1), w[1]);
        core::ptr::write_volatile(dwp.add(2), w[2]);
        core::ptr::write_volatile(dwp.add(3), w[3]);
    }
    let (s0, c0) = lo.overflowing_add(w[0]);
    let (s1, c1) = s0.overflowing_add(w[1]);
    let (s2, c2) = s1.overflowing_add(w[2]);
    let (s3, c3) = s2.overflowing_add(w[3]);
    *lo = s3;
    *hi = hi
        .wrapping_add(c0 as u32)
        .wrapping_add(c1 as u32)
        .wrapping_add(c2 as u32)
        .wrapping_add(c3 as u32);
}

/// Store 1 little-endian 32-bit word via aligned volatile `sw` and fold into `(lo, hi)`.
///
/// # Safety
/// `dwp` must be 4-byte aligned and valid for 1 volatile `u32` write.
#[inline(always)]
unsafe fn store_fold1(dwp: *mut u32, w: u32, lo: &mut u32, hi: &mut u32) {
    unsafe { core::ptr::write_volatile(dwp, w.to_le()) };
    let (s, c) = lo.overflowing_add(w);
    *lo = s;
    *hi = hi.wrapping_add(c as u32);
}

/// Volatile byte-wise store for unaligned test buffers (never constructs `&mut [u8]`).
///
/// # Safety
/// `base + off .. base + off + bytes.len()` must be valid for volatile writes.
#[inline]
unsafe fn write_bytes_volatile(base: *mut u8, off: usize, bytes: &[u8]) {
    for (i, &b) in bytes.iter().enumerate() {
        unsafe {
            core::ptr::write_volatile(base.add(off + i), b);
        }
    }
}

/// Volatile zero-fill for unaligned test buffers (never constructs `&mut [u8]`).
///
/// # Safety
/// `base + off .. base + off + count` must be valid for volatile writes.
#[inline]
unsafe fn zero_bytes_volatile(base: *mut u8, off: usize, count: usize) {
    for i in 0..count {
        unsafe {
            core::ptr::write_volatile(base.add(off + i), 0);
        }
    }
}

/// Copy `frame` into 4-byte-aligned `dst_base[data_off..data_off + frame.len()]` and zero-fill
/// the 0..3 B alignment pad up to `align_up4(data_off + frame.len())` using exclusively 32-bit
/// aligned volatile stores (always true for `IFRAM1` TX slots), without constructing `&mut [u8]`
/// over DMA memory.
///
/// # Safety
/// `dst_base` must be 4-byte aligned and valid for volatile writes of `dst_len` bytes, with
/// `align_up4(data_off + frame.len()) <= dst_len` and `(data_off & 3) == 0`.
#[inline(always)]
unsafe fn copy_frame_u32_aligned_padded_ptr(
    dst_base: *mut u8,
    dst_len: usize,
    data_off: usize,
    frame: &[u8],
) {
    let flen = frame.len();
    let new_cursor = data_off + flen;
    let padded_end = align_up4(new_cursor);
    debug_assert!(((dst_base as usize) & 3) == 0 && (data_off & 3) == 0 && padded_end <= dst_len);

    let dst = unsafe { dst_base.add(data_off) };
    let src = frame.as_ptr();
    let mut i = 0usize;

    if ((src as usize) & 3) == 0 {
        // Fast path: both cached SRAM source and uncached IFRAM1 destination are 4B-aligned.
        // Batch 4 cached word loads before 4 uncached volatile stores (16 B/iter, zero byte overhead).
        while i + 16 <= flen {
            unsafe {
                let s = src.add(i) as *const u32;
                let d = dst.add(i) as *mut u32;
                let w0 = *s;
                let w1 = *s.add(1);
                let w2 = *s.add(2);
                let w3 = *s.add(3);
                core::ptr::write_volatile(d, w0);
                core::ptr::write_volatile(d.add(1), w1);
                core::ptr::write_volatile(d.add(2), w2);
                core::ptr::write_volatile(d.add(3), w3);
            }
            i += 16;
        }
        while i + 4 <= flen {
            unsafe {
                let w = *(src.add(i) as *const u32);
                core::ptr::write_volatile(dst.add(i) as *mut u32, w);
            }
            i += 4;
        }
    } else {
        // Unaligned cached SRAM source -> 4×-unrolled packed 32-bit stores to IFRAM1 (zero bounds checks).
        while i + 16 <= flen {
            unsafe {
                let p = src.add(i);
                let w0 = u32::from_le_bytes([*p, *p.add(1), *p.add(2), *p.add(3)]);
                let w1 = u32::from_le_bytes([*p.add(4), *p.add(5), *p.add(6), *p.add(7)]);
                let w2 = u32::from_le_bytes([*p.add(8), *p.add(9), *p.add(10), *p.add(11)]);
                let w3 = u32::from_le_bytes([*p.add(12), *p.add(13), *p.add(14), *p.add(15)]);
                let d = dst.add(i) as *mut u32;
                core::ptr::write_volatile(d, w0.to_le());
                core::ptr::write_volatile(d.add(1), w1.to_le());
                core::ptr::write_volatile(d.add(2), w2.to_le());
                core::ptr::write_volatile(d.add(3), w3.to_le());
            }
            i += 16;
        }
        while i + 4 <= flen {
            unsafe {
                let p = src.add(i);
                let w = u32::from_le_bytes([*p, *p.add(1), *p.add(2), *p.add(3)]);
                core::ptr::write_volatile(dst.add(i) as *mut u32, w.to_le());
            }
            i += 4;
        }
    }

    // Combine 1..3 remaining tail bytes with trailing zero-pad into ONE aligned 32-bit store!
    let rem = flen - i;
    if rem != 0 {
        unsafe {
            let w = pack_le_1_to_3(src.add(i), rem);
            core::ptr::write_volatile(dst.add(i) as *mut u32, w.to_le());
        }
    }
}

/// Cold byte-wise volatile copy fallback for unaligned buffers (lives in `.text`, not `.sram_hot.dp`).
///
/// # Safety
/// `dst_base` must be valid for volatile writes of `dst_len` bytes, with
/// `align_up4(data_off + frame.len()) <= dst_len`.
#[cold]
#[inline(never)]
unsafe fn copy_frame_unaligned_padded_ptr(
    dst_base: *mut u8,
    dst_len: usize,
    data_off: usize,
    frame: &[u8],
) {
    let new_cursor = data_off + frame.len();
    let padded_end = align_up4(new_cursor);
    debug_assert!(padded_end <= dst_len);
    unsafe {
        write_bytes_volatile(dst_base, data_off, frame);
        if padded_end > new_cursor {
            zero_bytes_volatile(dst_base, new_cursor, padded_end - new_cursor);
        }
    }
}

// ---------------------------------------------------------------------------
// Zero-Alloc NTB16 Builder (packs directly into an 8 KiB IFRAM1 TX slot)
// ---------------------------------------------------------------------------

/// Stateful zero-allocation `NTB16` aggregator writing frames directly into a caller-owned
/// `IFRAM1` TX slot buffer and placing a compact tail `NDP16` on [`Self::finish`].
#[derive(Debug, Clone)]
pub struct Ntb16Builder {
    max_ntb_size: usize,
    max_datagrams: usize,
    cursor: usize,
    count: usize,
    entries: [(u16, u16); NTB16_MAX_DATAGRAMS],
}

impl Default for Ntb16Builder {
    fn default() -> Self {
        Self::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS)
    }
}

impl Ntb16Builder {
    /// Create a new builder targeting `max_ntb_size` (clamped to `[2048, 16384]`) and
    /// `max_datagrams` (clamped to `[1, 32]`).
    pub const fn new(max_ntb_size: usize, max_datagrams: usize) -> Self {
        let clamped_size = if max_ntb_size < NTB16_MIN_SIZE {
            NTB16_MIN_SIZE
        } else if max_ntb_size > NTB16_MAX_SIZE {
            NTB16_MAX_SIZE
        } else {
            max_ntb_size
        };
        let clamped_dgrams = if max_datagrams == 0 {
            1
        } else if max_datagrams > NTB16_MAX_DATAGRAMS {
            NTB16_MAX_DATAGRAMS
        } else {
            max_datagrams
        };
        Self {
            max_ntb_size: clamped_size,
            max_datagrams: clamped_dgrams,
            cursor: NTH16_LEN,
            count: 0,
            entries: [(0, 0); NTB16_MAX_DATAGRAMS],
        }
    }

    /// Reset builder state for a fresh `NTB16` block.
    #[inline(always)]
    pub fn reset(&mut self, max_ntb_size: usize, max_datagrams: usize) {
        self.max_ntb_size = max_ntb_size.clamp(NTB16_MIN_SIZE, NTB16_MAX_SIZE);
        self.max_datagrams = max_datagrams.clamp(1, NTB16_MAX_DATAGRAMS);
        self.cursor = NTH16_LEN;
        self.count = 0;
    }

    #[inline]
    pub const fn frame_count(&self) -> usize {
        self.count
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// 4-byte-aligned offset where the tail `NDP16` will be placed if [`Self::finish`] is called now.
    #[inline]
    pub const fn next_ndp_offset(&self) -> usize {
        align_up4(self.cursor)
    }

    /// Minimum bytes required if a frame of `frame_len` bytes were appended now.
    #[inline(always)]
    pub const fn projected_len_with(&self, frame_len: usize) -> usize {
        let data_off = align_up4(self.cursor);
        let new_cursor = data_off + frame_len;
        let ndp_off = align_up4(new_cursor);
        let ndp_len = NDP16_HEADER_LEN + NDP16_ENTRY_LEN * (self.count + 2);
        ndp_off + ndp_len
    }

    /// Returns `true` if at least one minimum-sized Ethernet frame (14 B) can still fit.
    #[inline(always)]
    pub const fn can_fit_min_frame(&self) -> bool {
        self.count < self.max_datagrams
            && self.projected_len_with(ETH_MIN_FRAME_LEN) <= self.max_ntb_size
    }

    /// Returns `true` if at least one maximum-sized Ethernet frame (1,514 B) can still fit.
    #[inline(always)]
    pub const fn can_fit_max_frame(&self) -> bool {
        self.count < self.max_datagrams
            && self.projected_len_with(ETH_MAX_FRAME_LEN) <= self.max_ntb_size
    }

    #[inline(always)]
    fn reserve_frame_slot(
        &self,
        dst_len: usize,
        flen: usize,
    ) -> Result<(usize, usize), NtbError> {
        if !(ETH_MIN_FRAME_LEN..=ETH_MAX_FRAME_LEN).contains(&flen) {
            return Err(NtbError::InvalidFrameLen);
        }
        if self.count >= self.max_datagrams {
            return Err(NtbError::Full);
        }

        let effective_cap = self.max_ntb_size.min(dst_len);
        let data_off = align_up4(self.cursor);
        let new_cursor = data_off.checked_add(flen).ok_or(NtbError::Full)?;
        let ndp_off = align_up4(new_cursor);
        let ndp_len = NDP16_HEADER_LEN + NDP16_ENTRY_LEN * (self.count + 2);
        let total = ndp_off.checked_add(ndp_len).ok_or(NtbError::Full)?;

        if total > effective_cap {
            return Err(NtbError::Full);
        }
        Ok((data_off, new_cursor))
    }

    /// Append one raw L2 Ethernet frame directly into **4-byte-aligned** raw DMA memory
    /// `[dst .. dst + dst_len)` via 32-bit volatile stores (kept in `.text` for cold
    /// ARP/ICMP/ACME frames; TCP/TLS hot path uses [`Self::push_tcp_direct_ptr_aligned`]).
    ///
    /// # Safety
    /// `dst` must be 4-byte aligned, valid for volatile writes of `dst_len` bytes, and not
    /// actively accessed by DMA.
    #[inline(never)]
    pub unsafe fn push_frame_ptr_aligned(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        frame: &[u8],
    ) -> Result<(), NtbError> {
        debug_assert!(((dst as usize) & 3) == 0);
        let (data_off, new_cursor) = self.reserve_frame_slot(dst_len, frame.len())?;
        // Copy frame payload + zero-pad trailing 0..3 B up to `align_up4(new_cursor)` using
        // exclusively 32-bit aligned volatile stores.
        unsafe {
            copy_frame_u32_aligned_padded_ptr(dst, dst_len, data_off, frame);
        }
        self.entries[self.count] = (data_off as u16, frame.len() as u16);
        self.cursor = new_cursor;
        self.count += 1;
        Ok(())
    }

    /// Cold unaligned fallback for [`Self::push_frame_ptr`] (kept in `.text`, out of `.sram_hot.dp`).
    #[cold]
    #[inline(never)]
    unsafe fn push_frame_ptr_unaligned(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        frame: &[u8],
    ) -> Result<(), NtbError> {
        let (data_off, new_cursor) = self.reserve_frame_slot(dst_len, frame.len())?;
        unsafe {
            copy_frame_unaligned_padded_ptr(dst, dst_len, data_off, frame);
        }
        self.entries[self.count] = (data_off as u16, frame.len() as u16);
        self.cursor = new_cursor;
        self.count += 1;
        Ok(())
    }

    /// Append one raw L2 Ethernet frame directly into raw DMA memory `[dst .. dst + dst_len)`
    /// via volatile stores without constructing a Rust `&mut [u8]` over DMA memory.
    ///
    /// # Safety
    /// `dst` must be valid for volatile writes of `dst_len` bytes and not actively accessed by DMA.
    #[inline]
    pub unsafe fn push_frame_ptr(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        frame: &[u8],
    ) -> Result<(), NtbError> {
        if ((dst as usize) & 3) == 0 {
            unsafe { self.push_frame_ptr_aligned(dst, dst_len, frame) }
        } else {
            unsafe { self.push_frame_ptr_unaligned(dst, dst_len, frame) }
        }
    }

    /// Append one raw L2 Ethernet frame directly into `buf` (an `8 KiB` `IFRAM1` slot).
    ///
    /// Returns `Err(NtbError::Full)` without modifying `self` or `buf` if the frame
    /// does not fit.
    pub fn push_frame(&mut self, buf: &mut [u8], frame: &[u8]) -> Result<(), NtbError> {
        // SAFETY: `buf` is exclusively borrowed for `buf.len()` writable bytes.
        unsafe { self.push_frame_ptr(buf.as_mut_ptr(), buf.len(), frame) }
    }

    /// Append one IPv4/TCP Ethernet frame directly into **4-byte-aligned** raw DMA memory
    /// `[dst .. dst + dst_len)` from pre-packed 32-bit little-endian wire header words
    /// `hdr_words` (`14` words for 20 B TCP header, `15` words for 24 B SYN-ACK with MSS)
    /// plus up to two remaining payload slices `(p1, p2)` starting at byte `hdr_words.len() * 4`.
    ///
    /// Streams `(p1, p2)` from cached SRAM directly into uncached `IFRAM1` via 4×-unrolled
    /// aligned `lw` (or 4×-unrolled aligned `lw` shift-merge when misaligned, bridging any
    /// 1..3 B `p1` tail + `p2` head into one word and zero-padding the final 1..3 B word),
    /// accumulates the RFC 1071 ones'-complement payload sum in registers, folds with
    /// `tcp_partial_sum`, and emits ONE aligned volatile `sw` at `data_off + 48` for word 12.
    ///
    /// # Safety
    /// `dst` must be 4-byte aligned, valid for volatile writes of `dst_len` bytes, and not
    /// actively accessed by DMA.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub unsafe fn push_tcp_direct_ptr_aligned(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<(), NtbError> {
        debug_assert!(((dst as usize) & 3) == 0);
        // Strictly validate `hdr_words.len()` vs `frame_len` vs `p1.len() + p2.len()` BEFORE
        // `reserve_frame_slot()` so invalid inputs never mutate `self` or DMA memory.
        let hw_len = hdr_words.len();
        if hw_len != 14 && hw_len != 15 {
            return Err(NtbError::InvalidFrameLen);
        }
        let hdr_bytes = hw_len << 2; // 56 or 60
        let base_hdr_bytes = hdr_bytes - 2; // 54 or 58
        let rem_len = p1
            .len()
            .checked_add(p2.len())
            .ok_or(NtbError::InvalidFrameLen)?;
        if rem_len == 0 {
            if frame_len < base_hdr_bytes || frame_len > hdr_bytes {
                return Err(NtbError::InvalidFrameLen);
            }
        } else if hdr_bytes.checked_add(rem_len) != Some(frame_len) {
            return Err(NtbError::InvalidFrameLen);
        }

        let (data_off, new_cursor) = self.reserve_frame_slot(dst_len, frame_len)?;
        debug_assert!((data_off & 3) == 0 && align_up4(new_cursor) <= dst_len);

        // Write `hdr_words[0..12]` via aligned 32-bit volatile stores (word 12 at +48 is
        // deferred until the final TCP checksum is folded, then written in ONE volatile `sw`).
        let mut i = 0usize;
        while i < 12 {
            // SAFETY: `dst` & `data_off` are 4B-aligned; `data_off + 48 < align_up4(new_cursor) <= dst_len`.
            unsafe {
                write_u32_le_aligned(dst, data_off + (i << 2), hdr_words[i]);
            }
            i += 1;
        }
        // Write word 13 (and word 14 for 15-word SYN-ACK header), zero-masking any trailing
        // NTB16 alignment pad bytes in the final header word when `rem_len == 0`.
        let mut last_w = hdr_words[hw_len - 1];
        if rem_len == 0 {
            let pad = hdr_bytes - frame_len;
            if pad == 2 {
                last_w &= 0x0000_FFFF;
            } else if pad == 1 {
                last_w &= 0x00FF_FFFF;
            }
        }
        if hw_len == 15 {
            // SAFETY: `data_off + 60 <= align_up4(new_cursor) <= dst_len`.
            unsafe {
                write_u32_le_aligned(dst, data_off + 52, hdr_words[13]);
                write_u32_le_aligned(dst, data_off + 56, last_w);
            }
        } else {
            // SAFETY: `data_off + 56 <= align_up4(new_cursor) <= dst_len`.
            unsafe {
                write_u32_le_aligned(dst, data_off + 52, last_w);
            }
        }

        // Stream remaining payload `(p1, p2)` starting at 4-byte-aligned `data_off + hdr_bytes`
        // (even TCP byte offset 22 or 26) while accumulating RFC 1071 `(lo, hi)` in registers.
        let mut lo: u32 = 0;
        let mut hi: u32 = 0;
        if rem_len != 0 {
            // SAFETY: `dst` & `data_off + hdr_bytes` are 4B-aligned and `align_up4(data_off + frame_len) <= dst_len`.
            let mut dwp = unsafe { dst.add(data_off + hdr_bytes) as *mut u32 };
            let (mut cur, mut next) = if p1.is_empty() { (p2, &[][..]) } else { (p1, p2) };
            loop {
                let rem = cur.len() & 3;
                let whole_len = cur.len() - rem;
                if whole_len != 0 {
                    let mut sp = cur.as_ptr();
                    #[cfg(target_endian = "little")]
                    {
                        let src_mis = (sp as usize) & 3;
                        if src_mis == 0 {
                            // Aligned cached SRAM source -> 4×-unrolled `lw` + `sw` burst (16 B/iter).
                            // SAFETY: `sp` & `dwp` are 4B-aligned; `whole_len & !15 <= whole_len`.
                            let end16 = unsafe { sp.add(whole_len & !15) };
                            while sp < end16 {
                                let swp = sp.cast::<u32>();
                                let w = unsafe {
                                    [swp.read(), swp.add(1).read(), swp.add(2).read(), swp.add(3).read()]
                                };
                                unsafe { store_fold4(dwp, w, &mut lo, &mut hi) };
                                sp = unsafe { sp.add(16) };
                                dwp = unsafe { dwp.add(4) };
                            }
                            let end4 = unsafe { sp.add(whole_len & 12) };
                            while sp < end4 {
                                let w = unsafe { sp.cast::<u32>().read() };
                                unsafe { store_fold1(dwp, w, &mut lo, &mut hi) };
                                sp = unsafe { sp.add(4) };
                                dwp = unsafe { dwp.add(1) };
                            }
                        } else {
                            // Misaligned cached SRAM source (`src_mis` in 1..=3): 1-pass aligned
                            // `lw` shift-merge burst with ZERO out-of-bounds reads.
                            let lead = 4 - src_mis; // 3, 2, or 1
                            let sh_r = (src_mis * 8) as u32;
                            let sh_l = (lead * 8) as u32;
                            let n_words = (whole_len - lead) >> 2;
                            if n_words > 0 {
                                // SAFETY: `lead <= 3 < whole_len`.
                                let mut carry = unsafe { pack_le_1_to_3(sp, lead) };
                                // SAFETY: `(sp + lead)` is 4B-aligned and `lead + n_words * 4 <= whole_len`.
                                let mut swp = unsafe { sp.add(lead) }.cast::<u32>();
                                let end16 = unsafe { swp.add(n_words & !3) };
                                while swp < end16 {
                                    let n0 = unsafe { swp.read() };
                                    let n1 = unsafe { swp.add(1).read() };
                                    let n2 = unsafe { swp.add(2).read() };
                                    let n3 = unsafe { swp.add(3).read() };
                                    let w = [
                                        carry | (n0 << sh_l),
                                        (n0 >> sh_r) | (n1 << sh_l),
                                        (n1 >> sh_r) | (n2 << sh_l),
                                        (n2 >> sh_r) | (n3 << sh_l),
                                    ];
                                    carry = n3 >> sh_r;
                                    unsafe { store_fold4(dwp, w, &mut lo, &mut hi) };
                                    swp = unsafe { swp.add(4) };
                                    dwp = unsafe { dwp.add(4) };
                                }
                                let end4 = unsafe { swp.add(n_words & 3) };
                                while swp < end4 {
                                    let nxt = unsafe { swp.read() };
                                    let w = carry | (nxt << sh_l);
                                    carry = nxt >> sh_r;
                                    unsafe { store_fold1(dwp, w, &mut lo, &mut hi) };
                                    swp = unsafe { swp.add(1) };
                                    dwp = unsafe { dwp.add(1) };
                                }
                                sp = unsafe { sp.add(n_words << 2) };
                            }
                            // Final 4-byte word of `whole_len` (always `n_words * 4 + 4 == whole_len`).
                            let w = unsafe {
                                u32::from_le_bytes([*sp, *sp.add(1), *sp.add(2), *sp.add(3)])
                            };
                            unsafe { store_fold1(dwp, w, &mut lo, &mut hi) };
                            dwp = unsafe { dwp.add(1) };
                        }
                    }
                    #[cfg(not(target_endian = "little"))]
                    {
                        let end = unsafe { sp.add(whole_len) };
                        while sp < end {
                            let w = unsafe {
                                u32::from_le_bytes([*sp, *sp.add(1), *sp.add(2), *sp.add(3)])
                            };
                            unsafe { store_fold1(dwp, w, &mut lo, &mut hi) };
                            sp = unsafe { sp.add(4) };
                            dwp = unsafe { dwp.add(1) };
                        }
                    }
                }

                // Bridge any 1..=3 trailing bytes of `cur` with up to `4 - rem` leading bytes
                // of `next` (or zero-pad if `next` is empty/shorter) into ONE aligned volatile `sw`.
                if rem != 0 {
                    // SAFETY: `whole_len + rem == cur.len()` with `rem` in `1..=3`.
                    let mut w = unsafe { pack_le_1_to_3(cur.as_ptr().add(whole_len), rem) };
                    let take = (4 - rem).min(next.len());
                    if take > 0 {
                        // SAFETY: `take <= next.len()` with `take` in `1..=3`.
                        w |= unsafe { pack_le_1_to_3(next.as_ptr(), take) } << ((rem * 8) as u32);
                    }
                    unsafe {
                        store_fold1(dwp, w, &mut lo, &mut hi);
                        dwp = dwp.add(1);
                    }
                    next = &next[take..];
                }

                if next.is_empty() {
                    break;
                }
                cur = next;
                next = &[];
            }
        }

        // Fold RFC 1071 payload accumulator (little-endian word sum -> big-endian 16-bit sum)
        // with `tcp_partial_sum` and emit ONE aligned volatile `sw` at `data_off + 48` for word 12!
        let (sum32, carry) = lo.overflowing_add(hi);
        let payload_be = rfc1071_fold16(sum32.wrapping_add(carry as u32)).swap_bytes() as u32;
        let tcp_cksum =
            !rfc1071_fold16((rfc1071_fold16(tcp_partial_sum) as u32) + payload_be);
        let w12 = (hdr_words[12] & 0x0000_FFFF) | ((tcp_cksum.swap_bytes() as u32) << 16);
        // SAFETY: `dst` & `data_off + 48` are 4B-aligned and strictly inside `dst_len`.
        unsafe {
            write_u32_le_aligned(dst, data_off + 48, w12);
        }

        self.entries[self.count] = (data_off as u16, frame_len as u16);
        self.cursor = new_cursor;
        self.count += 1;
        Ok(())
    }

    /// Safe wrapper around [`Self::push_tcp_direct_ptr_aligned`] for 4-byte-aligned buffers.
    #[allow(clippy::too_many_arguments)]
    pub fn push_tcp_direct(
        &mut self,
        buf: &mut [u8],
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<(), NtbError> {
        if ((buf.as_mut_ptr() as usize) & 3) != 0 {
            return Err(NtbError::BufferTooSmall);
        }
        // SAFETY: `buf` is 4-byte aligned and exclusively borrowed for `buf.len()` writable bytes.
        unsafe {
            self.push_tcp_direct_ptr_aligned(
                buf.as_mut_ptr(),
                buf.len(),
                frame_len,
                hdr_words,
                tcp_partial_sum,
                p1,
                p2,
            )
        }
    }

    #[inline(always)]
    fn prepare_finish(
        &self,
        dst_len: usize,
        usb_mps: usize,
    ) -> Result<(usize, usize, usize, usize, bool), NtbError> {
        if self.count == 0 {
            return Err(NtbError::Empty);
        }
        let effective_cap = self.max_ntb_size.min(dst_len);
        let ndp_off = align_up4(self.cursor);
        let ndp_len = NDP16_HEADER_LEN + NDP16_ENTRY_LEN * (self.count + 1);
        let total = ndp_off.checked_add(ndp_len).ok_or(NtbError::BufferTooSmall)?;
        if total > effective_cap || total > u16::MAX as usize {
            return Err(NtbError::BufferTooSmall);
        }
        // ZLP elimination: pad +4 zero bytes if total is an exact multiple of usb_mps < max_ntb_size.
        // Power-of-2 bitmask fast path avoids a ~34-cycle RISC-V `remu` on every NTB16
        // (USB Bulk MPS is always 512 HS / 64 FS).
        let is_mps_multiple = if usb_mps.is_power_of_two() {
            (total & (usb_mps - 1)) == 0
        } else {
            usb_mps > 0 && total % usb_mps == 0
        };
        let zlp_pad = is_mps_multiple
            && total < self.max_ntb_size
            && total + 4 <= effective_cap;
        let final_total = if zlp_pad { total + 4 } else { total };
        Ok((ndp_off, ndp_len, total, final_total, zlp_pad))
    }

    #[inline(always)]
    unsafe fn finish_ptr_impl<const ALIGNED: bool>(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        seq: u16,
        usb_mps: usize,
    ) -> Result<usize, NtbError> {
        let (ndp_off, ndp_len, total, final_total, zlp_pad) =
            self.prepare_finish(dst_len, usb_mps)?;

        // Note: on the aligned path, `push_frame_ptr_aligned()` / `push_tcp_direct_ptr_aligned()`
        // already zero-padded `self.cursor..ndp_off`.
        // SAFETY: `ndp_off` & `total` are 4B aligned, `final_total <= dst_len`; when `ALIGNED`,
        // `dst` is also 4B aligned.
        unsafe {
            if !ALIGNED && ndp_off > self.cursor {
                zero_bytes_volatile(dst, self.cursor, ndp_off - self.cursor);
            }
            // Tail NDP16 ("NCM0"): dwSignature, (wLength | wNextNdpIndex=0)
            write_u32_le_ptr::<ALIGNED>(dst, ndp_off, NDP16_SIGNATURE_NO_CRC);
            write_u32_le_ptr::<ALIGNED>(dst, ndp_off + 4, ndp_len as u32);
            let mut eoff = ndp_off + NDP16_HEADER_LEN;
            for i in 0..self.count {
                let (idx, len) = self.entries[i];
                let entry = (idx as u32) | ((len as u32) << 16);
                write_u32_le_ptr::<ALIGNED>(dst, eoff, entry);
                eoff += NDP16_ENTRY_LEN;
            }
            // Mandatory null terminator entry (0x0000, 0x0000)
            write_u32_le_ptr::<ALIGNED>(dst, eoff, 0);
            if zlp_pad {
                write_u32_le_ptr::<ALIGNED>(dst, total, 0);
            }
            // NTH16 ("NCMH") at offset 0 (3 × 32-bit words)
            write_u32_le_ptr::<ALIGNED>(dst, 0, NTH16_SIGNATURE);
            write_u32_le_ptr::<ALIGNED>(dst, 4, (NTH16_LEN as u32) | ((seq as u32) << 16));
            write_u32_le_ptr::<ALIGNED>(dst, 8, (final_total as u32) | ((ndp_off as u32) << 16));
        }

        // Reset builder for next block
        self.cursor = NTH16_LEN;
        self.count = 0;

        Ok(final_total)
    }

    /// Finalize `NTH16` + tail `NDP16` directly into **4-byte-aligned** raw DMA memory
    /// `[dst .. dst + dst_len)` via 32-bit aligned volatile stores (`.sram_hot.dp` fast path,
    /// zero unaligned fallback code — `Elegance #5 R2`).
    ///
    /// # Safety
    /// `dst` must be 4-byte aligned, valid for volatile writes of `dst_len` bytes, and not
    /// actively accessed by DMA.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    #[inline(never)]
    pub unsafe fn finish_ptr_aligned(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        seq: u16,
        usb_mps: usize,
    ) -> Result<usize, NtbError> {
        debug_assert!(((dst as usize) & 3) == 0);
        unsafe { self.finish_ptr_impl::<true>(dst, dst_len, seq, usb_mps) }
    }

    /// Cold unaligned fallback for [`Self::finish_ptr`] (kept in `.text`, out of `.sram_hot.dp`).
    #[cold]
    #[inline(never)]
    unsafe fn finish_ptr_unaligned(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        seq: u16,
        usb_mps: usize,
    ) -> Result<usize, NtbError> {
        unsafe { self.finish_ptr_impl::<false>(dst, dst_len, seq, usb_mps) }
    }

    /// Finalize `NTH16` + tail `NDP16` directly into raw DMA memory `[dst .. dst + dst_len)`
    /// via volatile stores without constructing a Rust `&mut [u8]` over DMA memory.
    ///
    /// # Safety
    /// `dst` must be valid for volatile writes of `dst_len` bytes and not actively accessed by DMA.
    #[inline]
    pub unsafe fn finish_ptr(
        &mut self,
        dst: *mut u8,
        dst_len: usize,
        seq: u16,
        usb_mps: usize,
    ) -> Result<usize, NtbError> {
        if ((dst as usize) & 3) == 0 {
            unsafe { self.finish_ptr_aligned(dst, dst_len, seq, usb_mps) }
        } else {
            unsafe { self.finish_ptr_unaligned(dst, dst_len, seq, usb_mps) }
        }
    }

    /// Finalize `NTH16` + tail `NDP16` inside `buf` and return the final `wBlockLength`.
    ///
    /// Applies the USB-HS **ZLP Elimination Trick**: if `total % usb_mps == 0` and
    /// `total < max_ntb_size` (with room for +4 B), pads 4 zero bytes so the final USB
    /// bulk packet is a 4-byte short packet (eliminating extra ZLP transactions!).
    pub fn finish(&mut self, buf: &mut [u8], seq: u16, usb_mps: usize) -> Result<usize, NtbError> {
        // SAFETY: `buf` is exclusively borrowed for `buf.len()` writable bytes.
        unsafe { self.finish_ptr(buf.as_mut_ptr(), buf.len(), seq, usb_mps) }
    }
}

/// Convenience helper: pack a slice of Ethernet frames into one `NTB16` block.
pub fn pack_ntb16(
    frames: &[&[u8]],
    seq: u16,
    max_ntb_size: usize,
    usb_mps: usize,
    out: &mut [u8],
) -> Result<usize, NtbError> {
    let mut b = Ntb16Builder::new(max_ntb_size, NTB16_MAX_DATAGRAMS);
    for f in frames {
        b.push_frame(out, f)?;
    }
    b.finish(out, seq, usb_mps)
}

// ---------------------------------------------------------------------------
// Zero-Alloc, Zero-Panic Hardened NTB16 Parser
// ---------------------------------------------------------------------------

/// Validated, zero-allocation descriptor of all Ethernet frames inside a received `NTB16`.
///
/// Guarantees:
/// - `NTH16` (`"NCMH"`, `wHeaderLength = 12`) and all chained `NDP16` (`"NCM0"`) headers verified
/// - Zero NDP cycles, zero NDP/NTH overlaps, zero datagram/NDP overlaps, zero datagram/datagram overlaps
/// - Every `(offset, len)` entry is strictly inside `12..block_len <= buf.len()` with `14 <= len <= 1514`
#[derive(Debug, Clone, Copy, Eq)]
pub struct ParsedNtb16 {
    pub sequence: u16,
    pub block_len: u16,
    count: u8,
    datagrams: [(u16, u16); NTB16_MAX_DATAGRAMS],
}

impl PartialEq for ParsedNtb16 {
    fn eq(&self, other: &Self) -> bool {
        let n = self.count as usize;
        self.sequence == other.sequence
            && self.block_len == other.block_len
            && self.count == other.count
            && self.datagrams[..n] == other.datagrams[..n]
    }
}

impl Default for ParsedNtb16 {
    fn default() -> Self {
        Self::empty()
    }
}

impl ParsedNtb16 {
    pub const fn empty() -> Self {
        Self {
            sequence: 0,
            block_len: 0,
            count: 0,
            datagrams: [(0, 0); NTB16_MAX_DATAGRAMS],
        }
    }

    /// Clear parsed header/count metadata without zeroing unused datagram slots (`Helium #118 LOW-01`).
    #[inline(always)]
    pub const fn clear(&mut self) {
        self.count = 0;
        self.sequence = 0;
        self.block_len = 0;
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.count as usize
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Return the `(offset, length)` span of datagram `idx`.
    #[inline]
    pub const fn entry(&self, idx: usize) -> Option<(usize, usize)> {
        if idx < self.count as usize {
            let (off, len) = self.datagrams[idx];
            Some((off as usize, len as usize))
        } else {
            None
        }
    }

    /// Zero-copy slice borrow of datagram `idx` from the original `NTB16` buffer.
    #[inline]
    pub fn frame<'a>(&self, ntb_buf: &'a [u8], idx: usize) -> Option<&'a [u8]> {
        let (off, len) = self.entry(idx)?;
        let end = off.checked_add(len)?;
        ntb_buf.get(off..end)
    }

    #[inline(always)]
    unsafe fn parse_into_ptr_impl<const ALIGNED: bool>(
        out: &mut Self,
        src: *const u8,
        len: usize,
    ) -> Result<(), NtbError> {
        out.count = 0;
        if len < NTH16_LEN {
            return Err(NtbError::BufferTooSmall);
        }

        let sig =
            unsafe { read_u32_le_ptr::<ALIGNED>(src, len, 0) }.ok_or(NtbError::BufferTooSmall)?;
        let w1 =
            unsafe { read_u32_le_ptr::<ALIGNED>(src, len, 4) }.ok_or(NtbError::BufferTooSmall)?;
        let w2 =
            unsafe { read_u32_le_ptr::<ALIGNED>(src, len, 8) }.ok_or(NtbError::BufferTooSmall)?;
        let hdr_len = (w1 & 0xFFFF) as u16;
        let sequence = (w1 >> 16) as u16;
        let block_len_u16 = (w2 & 0xFFFF) as u16;
        let first_ndp = (w2 >> 16) as u16;

        if sig != NTH16_SIGNATURE || hdr_len as usize != NTH16_LEN {
            return Err(NtbError::InvalidNthHeader);
        }

        // USB CDC-NCM 1.0 Table 3-1: wBlockLength == 0 means the block extends to the
        // end of the USB transfer (`len`), terminated by a short packet.
        let block_len = if block_len_u16 == 0 {
            len
        } else {
            block_len_u16 as usize
        };
        if block_len < NTH16_LEN || block_len > len || block_len > NTB16_MAX_SIZE {
            return Err(NtbError::InvalidBlockLength);
        }

        // Track visited NDP16 spans as uninitialized compact `(u16, u16)` pairs (0 B `memset`,
        // half the stack footprint; `ndp_off < ndp_end <= block_len <= NTB16_MAX_SIZE <= u16::MAX`).
        let mut ndp_spans = [core::mem::MaybeUninit::<(u16, u16)>::uninit(); NTB16_MAX_NDPS];
        let mut ndp_count = 0usize;
        let mut count = 0usize;
        // High-water mark of accepted datagram ends for O(1) ascending non-overlap fast path
        let mut max_dg_end = 0usize;

        let mut ndp_off = first_ndp as usize;
        if ndp_off == 0 {
            return Err(NtbError::InvalidNdpOffset);
        }

        while ndp_off != 0 {
            if ndp_count >= NTB16_MAX_NDPS {
                return Err(NtbError::NdpCycleOrOverlap);
            }
            if ndp_off < NTH16_LEN
                || (ndp_off % NDP16_ALIGNMENT) != 0
                || ndp_off
                    .checked_add(NDP16_MIN_LEN)
                    .is_none_or(|e| e > block_len)
            {
                return Err(NtbError::InvalidNdpOffset);
            }

            let ndp_sig = unsafe { read_u32_le_ptr::<ALIGNED>(src, len, ndp_off) }
                .ok_or(NtbError::InvalidNdpHeader)?;
            let ndp_meta = unsafe { read_u32_le_ptr::<ALIGNED>(src, len, ndp_off + 4) }
                .ok_or(NtbError::InvalidNdpHeader)?;
            let ndp_len = (ndp_meta & 0xFFFF) as usize;
            let next_ndp = (ndp_meta >> 16) as usize;

            if ndp_sig != NDP16_SIGNATURE_NO_CRC {
                return Err(NtbError::InvalidNdpHeader);
            }
            if ndp_len < NDP16_MIN_LEN || (ndp_len % NDP16_ENTRY_LEN) != 0 {
                return Err(NtbError::InvalidNdpHeader);
            }
            let ndp_end = ndp_off
                .checked_add(ndp_len)
                .ok_or(NtbError::InvalidNdpHeader)?;
            if ndp_end > block_len {
                return Err(NtbError::InvalidNdpHeader);
            }

            // Reject any cycle or overlap with previously visited NDP16 blocks
            for prev in &ndp_spans[..ndp_count] {
                // SAFETY: `0..ndp_count` entries were initialized before `ndp_count` was incremented.
                let (prev_s, prev_e) = unsafe { prev.assume_init() };
                if ranges_overlap(ndp_off, ndp_end, prev_s as usize, prev_e as usize) {
                    return Err(NtbError::NdpCycleOrOverlap);
                }
            }
            ndp_spans[ndp_count].write((ndp_off as u16, ndp_end as u16));
            ndp_count += 1;

            // Walk (wDatagramIndex, wDatagramLength) entries inside this NDP16 (4-byte aligned)
            let mut pos = ndp_off + NDP16_HEADER_LEN;
            let mut saw_terminator = false;
            while pos < ndp_end {
                let entry = unsafe { read_u32_le_ptr::<ALIGNED>(src, len, pos) }
                    .ok_or(NtbError::MalformedNdpEntry)?;
                let dg_idx = (entry & 0xFFFF) as usize;
                let dg_len = (entry >> 16) as usize;
                pos += NDP16_ENTRY_LEN;

                if entry == 0 {
                    saw_terminator = true;
                    break;
                }
                if dg_idx == 0 || dg_len == 0 {
                    return Err(NtbError::MalformedNdpEntry);
                }
                if count >= NTB16_MAX_DATAGRAMS {
                    return Err(NtbError::TooManyDatagrams);
                }
                if !(ETH_MIN_FRAME_LEN..=ETH_MAX_FRAME_LEN).contains(&dg_len) {
                    return Err(NtbError::InvalidFrameLen);
                }
                if dg_idx < NTH16_LEN {
                    return Err(NtbError::DatagramOverlap);
                }
                let dg_end = dg_idx
                    .checked_add(dg_len)
                    .ok_or(NtbError::DatagramOutOfBounds)?;
                if dg_end > block_len {
                    return Err(NtbError::DatagramOutOfBounds);
                }

                // O(1) ascending fast-path; exact O(N) check if out-of-order datagram arrives
                if dg_idx < max_dg_end {
                    for i in 0..count {
                        let (ps, pl) = out.datagrams[i];
                        let prev_s = ps as usize;
                        let prev_e = prev_s + pl as usize;
                        if ranges_overlap(dg_idx, dg_end, prev_s, prev_e) {
                            return Err(NtbError::DatagramOverlap);
                        }
                    }
                    if dg_end > max_dg_end {
                        max_dg_end = dg_end;
                    }
                } else {
                    max_dg_end = dg_end;
                }

                out.datagrams[count] = (dg_idx as u16, dg_len as u16);
                count += 1;
            }

            if !saw_terminator {
                return Err(NtbError::MalformedNdpEntry);
            }

            ndp_off = next_ndp;
        }

        // Cross-check ALL accepted datagrams against ALL NDP16 spans in the entire chain
        // (catches reverse-order attacks where NDP #2 overlaps a datagram from NDP #1!)
        for i in 0..count {
            let (ds, dl) = out.datagrams[i];
            let dg_s = ds as usize;
            let dg_e = dg_s + dl as usize;
            for ndp in &ndp_spans[..ndp_count] {
                // SAFETY: `0..ndp_count` entries were initialized in the NDP loop above.
                let (ndp_s, ndp_e) = unsafe { ndp.assume_init() };
                if ranges_overlap(dg_s, dg_e, ndp_s as usize, ndp_e as usize) {
                    return Err(NtbError::DatagramOverlap);
                }
            }
        }

        out.sequence = sequence;
        out.block_len = block_len as u16;
        out.count = count as u8;
        Ok(())
    }

    /// Parse and strictly validate an untrusted `NTB16` buffer in-place directly from a
    /// **4-byte-aligned** raw DMA pointer via 32-bit volatile `lw` loads (`.sram_hot.dp` fast path).
    ///
    /// Writes only `0..count` datagram entries into `out` without zeroing unused slots and
    /// eliminates both stack `memset` and `136 B` struct `memcpy` (`Neon #39 Rank 6`).
    /// On error, `out.count` is guaranteed to be `0`.
    ///
    /// # Safety
    /// `src` must be 4-byte aligned, valid for volatile reads of `len` bytes, and not actively
    /// written by DMA.
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot.dp"))]
    #[inline(never)]
    pub unsafe fn parse_into_ptr_aligned(
        out: &mut Self,
        src: *const u8,
        len: usize,
    ) -> Result<(), NtbError> {
        debug_assert!(((src as usize) & 3) == 0);
        unsafe { Self::parse_into_ptr_impl::<true>(out, src, len) }
    }

    /// Cold unaligned fallback for [`Self::parse_into_ptr`] (kept in `.text`, out of `.sram_hot.dp`).
    #[cold]
    #[inline(never)]
    unsafe fn parse_into_ptr_unaligned(
        out: &mut Self,
        src: *const u8,
        len: usize,
    ) -> Result<(), NtbError> {
        unsafe { Self::parse_into_ptr_impl::<false>(out, src, len) }
    }

    /// Parse and strictly validate an untrusted `NTB16` buffer in-place from a raw DMA pointer.
    ///
    /// # Safety
    /// `src` must be valid for volatile reads of `len` bytes and not actively written by DMA.
    #[inline]
    pub unsafe fn parse_into_ptr(
        out: &mut Self,
        src: *const u8,
        len: usize,
    ) -> Result<(), NtbError> {
        if ((src as usize) & 3) == 0 {
            unsafe { Self::parse_into_ptr_aligned(out, src, len) }
        } else {
            unsafe { Self::parse_into_ptr_unaligned(out, src, len) }
        }
    }

    /// Parse and strictly validate an untrusted `NTB16` buffer in-place into `out`.
    #[inline]
    pub fn parse_into(out: &mut Self, buf: &[u8]) -> Result<(), NtbError> {
        // SAFETY: `buf` is valid for reads of `buf.len()` bytes.
        unsafe { Self::parse_into_ptr(out, buf.as_ptr(), buf.len()) }
    }

    /// Parse and strictly validate an untrusted `NTB16` buffer directly from a **4-byte-aligned**
    /// raw DMA pointer via 32-bit volatile `lw` loads.
    ///
    /// Delegates to [`Self::parse_into_ptr_aligned`].
    ///
    /// # Safety
    /// `src` must be 4-byte aligned, valid for volatile reads of `len` bytes, and not actively
    /// written by DMA.
    #[inline]
    pub unsafe fn parse_ptr_aligned(src: *const u8, len: usize) -> Result<Self, NtbError> {
        debug_assert!(((src as usize) & 3) == 0);
        let mut out = Self::empty();
        unsafe { Self::parse_into_ptr_aligned(&mut out, src, len)? };
        Ok(out)
    }

    /// Parse and strictly validate an untrusted `NTB16` buffer directly from a raw DMA
    /// pointer via volatile loads without constructing a Rust `&[u8]` over DMA memory.
    ///
    /// Delegates to [`Self::parse_into_ptr`] (which dispatches to `.sram_hot.dp` aligned `lw`
    /// or cold `.text` byte-wise fallback).
    ///
    /// # Safety
    /// `src` must be valid for volatile reads of `len` bytes and not actively written by DMA.
    #[inline]
    pub unsafe fn parse_ptr(src: *const u8, len: usize) -> Result<Self, NtbError> {
        let mut out = Self::empty();
        unsafe { Self::parse_into_ptr(&mut out, src, len)? };
        Ok(out)
    }

    /// Parse and strictly validate an untrusted `NTB16` buffer (0 allocations, 0 panics).
    /// Uses 32-bit aligned `u32` loads when `buf` is 4-byte aligned (always true for
    /// `IFRAM1` RX slots) to cut uncached AHB bus transactions by 4×.
    pub fn parse(buf: &[u8]) -> Result<Self, NtbError> {
        // SAFETY: `buf` is valid for reads of `buf.len()` bytes.
        unsafe { Self::parse_ptr(buf.as_ptr(), buf.len()) }
    }
}

#[cfg(test)]
mod direct_tx_tests {
    use super::*;

    #[repr(align(4))]
    struct AlignedNtb([u8; NTB16_MAX_SIZE]);

    fn rfc1071_sum_ref(data: &[u8]) -> u32 {
        let mut sum = 0u32;
        let mut i = 0;
        while i + 1 < data.len() {
            sum += u16::from_be_bytes([data[i], data[i + 1]]) as u32;
            i += 2;
        }
        if i < data.len() {
            sum += (data[i] as u32) << 8;
        }
        rfc1071_fold16(sum) as u32
    }

    #[allow(clippy::too_many_arguments)]
    fn build_ref_tcp_frame(
        dst_mac: [u8; 6],
        src_mac: [u8; 6],
        src_ip: u32,
        dst_ip: u32,
        src_port: u16,
        dst_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        ip_id: u16,
        p1: &[u8],
        p2: &[u8],
        out: &mut [u8; ETH_MAX_FRAME_LEN],
    ) -> usize {
        let tcp_hdr_len = if mss_opt.is_some() { 24 } else { 20 };
        let payload_len = p1.len() + p2.len();
        let tcp_len = tcp_hdr_len + payload_len;
        let ip_len = 20 + tcp_len;
        let frame_len = 14 + ip_len;
        out[0..6].copy_from_slice(&dst_mac);
        out[6..12].copy_from_slice(&src_mac);
        out[12..14].copy_from_slice(&[0x08, 0x00]);

        out[14] = 0x45;
        out[15] = 0x00;
        out[16..18].copy_from_slice(&(ip_len as u16).to_be_bytes());
        out[18..20].copy_from_slice(&ip_id.to_be_bytes());
        out[20..22].copy_from_slice(&[0x40, 0x00]);
        out[22] = 64;
        out[23] = 6;
        out[24..26].copy_from_slice(&[0, 0]);
        out[26..30].copy_from_slice(&src_ip.to_be_bytes());
        out[30..34].copy_from_slice(&dst_ip.to_be_bytes());
        let ip_ck = !rfc1071_fold16(rfc1071_sum_ref(&out[14..34]));
        out[24..26].copy_from_slice(&ip_ck.to_be_bytes());

        let tcp = &mut out[34..frame_len];
        tcp[0..2].copy_from_slice(&src_port.to_be_bytes());
        tcp[2..4].copy_from_slice(&dst_port.to_be_bytes());
        tcp[4..8].copy_from_slice(&seq.to_be_bytes());
        tcp[8..12].copy_from_slice(&ack.to_be_bytes());
        tcp[12] = ((tcp_hdr_len / 4) as u8) << 4;
        tcp[13] = flags;
        tcp[14..16].copy_from_slice(&window.to_be_bytes());
        tcp[16..20].copy_from_slice(&[0, 0, 0, 0]);
        if let Some(mss) = mss_opt {
            tcp[20] = 2;
            tcp[21] = 4;
            tcp[22..24].copy_from_slice(&mss.to_be_bytes());
        }
        tcp[tcp_hdr_len..tcp_hdr_len + p1.len()].copy_from_slice(p1);
        tcp[tcp_hdr_len + p1.len()..].copy_from_slice(p2);

        let pseudo = (src_ip >> 16)
            + (src_ip & 0xffff)
            + (dst_ip >> 16)
            + (dst_ip & 0xffff)
            + 6
            + (tcp_len as u32);
        let tcp_ck = !rfc1071_fold16(pseudo + rfc1071_sum_ref(tcp));
        tcp[16..18].copy_from_slice(&tcp_ck.to_be_bytes());
        frame_len
    }

    #[allow(clippy::too_many_arguments)]
    fn build_direct_hdr_words<'a>(
        dst_mac: [u8; 6],
        src_mac: [u8; 6],
        src_ip: u32,
        dst_ip: u32,
        src_port: u16,
        dst_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        mss_opt: Option<u16>,
        ip_id: u16,
        p1: &'a [u8],
        p2: &'a [u8],
    ) -> (usize, [u32; 15], usize, u32, &'a [u8], &'a [u8]) {
        let tcp_hdr_len = if mss_opt.is_some() { 24 } else { 20 };
        let payload_len = p1.len() + p2.len();
        let tcp_len = tcp_hdr_len + payload_len;
        let ip_len = 20 + tcp_len;
        let frame_len = 14 + ip_len;

        let ip_addrs_sum =
            (src_ip >> 16) + (src_ip & 0xffff) + (dst_ip >> 16) + (dst_ip & 0xffff);
        let ip_sum =
            0x4500u32 + (ip_len as u32) + (ip_id as u32) + 0x4000u32 + ((64u32 << 8) | 6) + ip_addrs_sum;
        let ip_ck = (!rfc1071_fold16(ip_sum)).to_be_bytes();

        let tl = (ip_len as u16).to_be_bytes();
        let id = ip_id.to_be_bytes();
        let sip = src_ip.to_be_bytes();
        let dip = dst_ip.to_be_bytes();
        let sp = src_port.to_be_bytes();
        let dp = dst_port.to_be_bytes();
        let sq = seq.to_be_bytes();
        let ak = ack.to_be_bytes();
        let wn = window.to_be_bytes();
        let doff = ((tcp_hdr_len / 4) as u8) << 4;

        let (b0, b1, rem_p1, rem_p2) = match (p1.len(), p2.len()) {
            (0, 0) => (0u8, 0u8, &[][..], &[][..]),
            (0, 1) => (p2[0], 0u8, &[][..], &[][..]),
            (0, _) => (p2[0], p2[1], &p2[2..], &[][..]),
            (1, 0) => (p1[0], 0u8, &[][..], &[][..]),
            (1, _) => (p1[0], p2[0], &p2[1..], &[][..]),
            (_, _) => (p1[0], p1[1], &p1[2..], p2),
        };

        let mut tcp_partial = ip_addrs_sum
            + 6
            + (tcp_len as u32)
            + (src_port as u32)
            + (dst_port as u32)
            + (seq >> 16)
            + (seq & 0xffff)
            + (ack >> 16)
            + (ack & 0xffff)
            + ((doff as u32) << 8)
            + (flags as u32)
            + (window as u32)
            + ((b0 as u32) << 8)
            + (b1 as u32);

        let (w13, w14, count) = if let Some(mss) = mss_opt {
            let m = mss.to_be_bytes();
            tcp_partial += 0x0204u32 + (mss as u32);
            (
                u32::from_le_bytes([0, 0, 2, 4]),
                u32::from_le_bytes([m[0], m[1], b0, b1]),
                15,
            )
        } else {
            (u32::from_le_bytes([0, 0, b0, b1]), 0, 14)
        };

        let words = [
            u32::from_le_bytes([dst_mac[0], dst_mac[1], dst_mac[2], dst_mac[3]]),
            u32::from_le_bytes([dst_mac[4], dst_mac[5], src_mac[0], src_mac[1]]),
            u32::from_le_bytes([src_mac[2], src_mac[3], src_mac[4], src_mac[5]]),
            u32::from_le_bytes([0x08, 0x00, 0x45, 0x00]),
            u32::from_le_bytes([tl[0], tl[1], id[0], id[1]]),
            u32::from_le_bytes([0x40, 0x00, 64, 6]),
            u32::from_le_bytes([ip_ck[0], ip_ck[1], sip[0], sip[1]]),
            u32::from_le_bytes([sip[2], sip[3], dip[0], dip[1]]),
            u32::from_le_bytes([dip[2], dip[3], sp[0], sp[1]]),
            u32::from_le_bytes([dp[0], dp[1], sq[0], sq[1]]),
            u32::from_le_bytes([sq[2], sq[3], ak[0], ak[1]]),
            u32::from_le_bytes([ak[2], ak[3], doff, flags]),
            u32::from_le_bytes([wn[0], wn[1], 0, 0]),
            w13,
            w14,
        ];
        (frame_len, words, count, tcp_partial, rem_p1, rem_p2)
    }

    #[test]
    fn push_tcp_direct_byte_exact_all_lengths_0_to_1460_and_synack() {
        let dst_mac = [0x02, 0x11, 0x22, 0x33, 0x44, 0x55];
        let src_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let src_ip = u32::from_be_bytes([10, 0, 0, 2]);
        let dst_ip = u32::from_be_bytes([10, 0, 0, 1]);

        let mut payload = [0u8; 1468];
        let mut x: u32 = 0x1357_9BDF;
        for b in &mut payload {
            x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            *b = (x >> 24) as u8;
        }

        let mut ref_frame = [0u8; ETH_MAX_FRAME_LEN];
        let mut ntb_ref = AlignedNtb([0xAAu8; NTB16_MAX_SIZE]);
        let mut ntb_dir = AlignedNtb([0xAAu8; NTB16_MAX_SIZE]);

        // 1. Exhaustive sweep across EVERY payload length 0..=1460!
        for plen in 0..=1460usize {
            let align = plen & 3;
            let src = &payload[align..align + plen];
            let flen = build_ref_tcp_frame(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                443,
                54_321,
                0xDEAD_0000 + plen as u32,
                0xCAFE_0000 + plen as u32,
                0x18,
                32_768,
                None,
                plen as u16,
                src,
                &[],
                &mut ref_frame,
            );
            let (dlen, words, wc, partial, rp1, rp2) = build_direct_hdr_words(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                443,
                54_321,
                0xDEAD_0000 + plen as u32,
                0xCAFE_0000 + plen as u32,
                0x18,
                32_768,
                None,
                plen as u16,
                src,
                &[],
            );
            assert_eq!(dlen, flen);

            ntb_ref.0[..2048].fill(0x5A);
            ntb_dir.0[..2048].fill(0x5A);
            let mut b_ref = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
            let mut b_dir = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
            unsafe {
                b_ref
                    .push_frame_ptr_aligned(
                        ntb_ref.0.as_mut_ptr(),
                        NTB16_MAX_SIZE,
                        &ref_frame[..flen],
                    )
                    .unwrap();
                b_dir
                    .push_tcp_direct_ptr_aligned(
                        ntb_dir.0.as_mut_ptr(),
                        NTB16_MAX_SIZE,
                        dlen,
                        &words[..wc],
                        partial,
                        rp1,
                        rp2,
                    )
                    .unwrap();
            }
            let n_ref = unsafe {
                b_ref
                    .finish_ptr_aligned(ntb_ref.0.as_mut_ptr(), NTB16_MAX_SIZE, 7, 512)
                    .unwrap()
            };
            let n_dir = unsafe {
                b_dir
                    .finish_ptr_aligned(ntb_dir.0.as_mut_ptr(), NTB16_MAX_SIZE, 7, 512)
                    .unwrap()
            };
            assert_eq!(n_dir, n_ref, "NTB len mismatch for plen={plen}");
            assert_eq!(
                &ntb_dir.0[..n_dir],
                &ntb_ref.0[..n_ref],
                "NTB wire bytes mismatch for plen={plen} align={align}"
            );
        }

        // 2. SYN-ACK 58 B (15 header words with MSS=1460) and MSS+payload edge cases.
        for plen in [0usize, 1, 2, 3, 4, 17, 64] {
            let src = &payload[..plen];
            let flen = build_ref_tcp_frame(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                443,
                49_152,
                0x1122_3344,
                0x5566_7788,
                0x12,
                65_535,
                Some(1460),
                99,
                src,
                &[],
                &mut ref_frame,
            );
            let (dlen, words, wc, partial, rp1, rp2) = build_direct_hdr_words(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                443,
                49_152,
                0x1122_3344,
                0x5566_7788,
                0x12,
                65_535,
                Some(1460),
                99,
                src,
                &[],
            );
            assert_eq!(wc, 15);
            assert_eq!(dlen, flen);
            let mut b_ref = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
            let mut b_dir = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
            b_ref.push_frame(&mut ntb_ref.0, &ref_frame[..flen]).unwrap();
            b_dir
                .push_tcp_direct(&mut ntb_dir.0, dlen, &words[..wc], partial, rp1, rp2)
                .unwrap();
            let n_ref = b_ref.finish(&mut ntb_ref.0, 1, 512).unwrap();
            let n_dir = b_dir.finish(&mut ntb_dir.0, 1, 512).unwrap();
            assert_eq!(n_dir, n_ref);
            assert_eq!(&ntb_dir.0[..n_dir], &ntb_ref.0[..n_ref]);
        }
    }

    #[test]
    fn push_tcp_direct_all_alignments_and_ring_wrap_splits_and_multi_frame_ntb() {
        let dst_mac = [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee];
        let src_mac = [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01];
        let src_ip = u32::from_be_bytes([10, 0, 0, 2]);
        let dst_ip = u32::from_be_bytes([10, 0, 0, 99]);

        let mut buf1 = [0u8; 1500];
        let mut buf2 = [0u8; 1500];
        for i in 0..1500 {
            buf1[i] = ((i * 53 + 11) & 0xFF) as u8;
            buf2[i] = ((i * 97 + 29) & 0xFF) as u8;
        }
        let mut ref_frame = [0u8; ETH_MAX_FRAME_LEN];
        let mut ntb_ref = AlignedNtb([0u8; NTB16_MAX_SIZE]);
        let mut ntb_dir = AlignedNtb([0u8; NTB16_MAX_SIZE]);

        // Exhaustive matrix over all 4×4 (p1_align, p2_align) and odd/even ring-wrap splits!
        let split_lens = [
            (0usize, 0usize),
            (0, 1),
            (0, 2),
            (0, 3),
            (0, 4),
            (0, 19),
            (1, 0),
            (1, 1),
            (1, 2),
            (1, 3),
            (1, 4),
            (1, 21),
            (2, 1),
            (2, 2),
            (2, 3),
            (2, 5),
            (3, 1),
            (3, 2),
            (3, 3),
            (3, 4),
            (3, 18),
            (4, 3),
            (5, 1),
            (5, 2),
            (5, 3),
            (5, 4),
            (5, 37),
            (6, 7),
            (7, 6),
            (15, 17),
            (16, 16),
            (17, 15),
            (18, 19),
            (19, 18),
            (535, 925),
            (729, 731),
            (730, 730),
            (1457, 3),
            (1458, 2),
            (1459, 1),
            (1460, 0),
            (0, 1460),
        ];

        for a1 in 0..4usize {
            for a2 in 0..4usize {
                for &(l1, l2) in &split_lens {
                    let p1 = &buf1[a1..a1 + l1];
                    let p2 = &buf2[a2..a2 + l2];
                    let flen = build_ref_tcp_frame(
                        dst_mac,
                        src_mac,
                        src_ip,
                        dst_ip,
                        443,
                        60_000,
                        0xAABB_CCDD,
                        0x1234_5678,
                        0x18,
                        16_384,
                        None,
                        0x4321,
                        p1,
                        p2,
                        &mut ref_frame,
                    );
                    let (dlen, words, wc, partial, rp1, rp2) = build_direct_hdr_words(
                        dst_mac,
                        src_mac,
                        src_ip,
                        dst_ip,
                        443,
                        60_000,
                        0xAABB_CCDD,
                        0x1234_5678,
                        0x18,
                        16_384,
                        None,
                        0x4321,
                        p1,
                        p2,
                    );
                    let mut b_ref = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
                    let mut b_dir = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
                    b_ref.push_frame(&mut ntb_ref.0, &ref_frame[..flen]).unwrap();
                    b_dir
                        .push_tcp_direct(&mut ntb_dir.0, dlen, &words[..wc], partial, rp1, rp2)
                        .unwrap();
                    let n_ref = b_ref.finish(&mut ntb_ref.0, 42, 512).unwrap();
                    let n_dir = b_dir.finish(&mut ntb_dir.0, 42, 512).unwrap();
                    assert_eq!(n_dir, n_ref, "a1={a1} a2={a2} l1={l1} l2={l2}");
                    assert_eq!(
                        &ntb_dir.0[..n_dir],
                        &ntb_ref.0[..n_ref],
                        "wire mismatch a1={a1} a2={a2} l1={l1} l2={l2}"
                    );
                }
            }
        }

        // Also verify direct `p1.is_empty() && !p2.is_empty()` passed straight to `push_tcp_direct`
        // AND multi-frame NTB16 aggregation (SYN-ACK + odd frames + 1514 B frames) + validation!
        ntb_ref.0.fill(0xCC);
        ntb_dir.0.fill(0xCC);
        let mut b_ref = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
        let mut b_dir = Ntb16Builder::new(NTB16_MAX_SIZE, NTB16_MAX_DATAGRAMS);
        let frames_spec: &[(Option<u16>, usize, usize)] = &[
            (Some(1460), 0, 0),
            (None, 0, 0),
            (None, 1, 0),
            (None, 3, 2),
            (None, 731, 729),
            (None, 0, 100),
            (None, 1460, 0),
        ];
        for (idx, &(mss, l1, l2)) in frames_spec.iter().enumerate() {
            let p1 = &buf1[idx..idx + l1];
            let p2 = &buf2[idx + 1..idx + 1 + l2];
            let flen = build_ref_tcp_frame(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                443,
                50_000 + idx as u16,
                idx as u32 * 1000,
                idx as u32 * 500,
                if mss.is_some() { 0x12 } else { 0x18 },
                32_768,
                mss,
                idx as u16,
                p1,
                p2,
                &mut ref_frame,
            );
            let (dlen, mut words, wc, partial, rp1, rp2) = build_direct_hdr_words(
                dst_mac,
                src_mac,
                src_ip,
                dst_ip,
                443,
                50_000 + idx as u16,
                idx as u32 * 1000,
                idx as u32 * 500,
                if mss.is_some() { 0x12 } else { 0x18 },
                32_768,
                mss,
                idx as u16,
                p1,
                p2,
            );
            // Dirty upper pad bytes when rem == 0 to verify masking zeroes NTB16 pad!
            if rp1.is_empty() && rp2.is_empty() && dlen < wc * 4 {
                words[wc - 1] |= 0xFF00_0000;
            }
            b_ref.push_frame(&mut ntb_ref.0, &ref_frame[..flen]).unwrap();
            // Exercise `p1 = &[], p2 = rp1` on one frame to cover empty-p1/non-empty-p2 path!
            if idx == 5 {
                b_dir
                    .push_tcp_direct(&mut ntb_dir.0, dlen, &words[..wc], partial, &[], rp1)
                    .unwrap();
            } else {
                b_dir
                    .push_tcp_direct(&mut ntb_dir.0, dlen, &words[..wc], partial, rp1, rp2)
                    .unwrap();
            }
        }
        let n_ref = b_ref.finish(&mut ntb_ref.0, 99, 512).unwrap();
        let n_dir = b_dir.finish(&mut ntb_dir.0, 99, 512).unwrap();
        assert_eq!(n_dir, n_ref);
        assert_eq!(&ntb_dir.0[..n_dir], &ntb_ref.0[..n_ref]);

        // Strict pre-reservation validation error tests (must leave builder untouched!).
        let mut b = Ntb16Builder::new(NTB16_MIN_SIZE, 2);
        let dummy = [0u32; 16];
        assert_eq!(
            b.push_tcp_direct(&mut ntb_dir.0, 54, &dummy[..13], 0, &[], &[]),
            Err(NtbError::InvalidFrameLen)
        );
        assert_eq!(
            b.push_tcp_direct(&mut ntb_dir.0, 54, &dummy[..16], 0, &[], &[]),
            Err(NtbError::InvalidFrameLen)
        );
        assert_eq!(
            b.push_tcp_direct(&mut ntb_dir.0, 53, &dummy[..14], 0, &[], &[]),
            Err(NtbError::InvalidFrameLen)
        );
        assert_eq!(
            b.push_tcp_direct(&mut ntb_dir.0, 57, &dummy[..14], 0, &[], &[]),
            Err(NtbError::InvalidFrameLen)
        );
        assert_eq!(
            b.push_tcp_direct(&mut ntb_dir.0, 60, &dummy[..14], 0, &[1, 2, 3], &[]),
            Err(NtbError::InvalidFrameLen)
        );
        assert_eq!(
            b.push_tcp_direct(&mut ntb_dir.0, 57, &dummy[..15], 0, &[], &[]),
            Err(NtbError::InvalidFrameLen)
        );
        assert_eq!(b.frame_count(), 0);
        // NtbError::Full must leave builder untouched.
        b.push_tcp_direct(&mut ntb_dir.0, 1514, &dummy[..14], 0, &buf1[..1458], &[])
            .unwrap();
        assert_eq!(
            b.push_tcp_direct(&mut ntb_dir.0, 1514, &dummy[..14], 0, &buf1[..1458], &[]),
            Err(NtbError::Full)
        );
        assert_eq!(b.frame_count(), 1);
    }

    #[test]
    fn wave19a_parse_into_reuse_error_reset_and_zlp_pow2_fast_path() {
        let mut ntb5 = AlignedNtb([0u8; NTB16_MAX_SIZE]);
        let mut ntb1 = AlignedNtb([0u8; NTB16_MAX_SIZE]);
        let f_small = [0xABu8; 64];
        let f_other = [0xCDu8; 96];

        // 1. Pack 5-frame NTB and 1-frame NTB into 4-byte-aligned buffers.
        let len5 = pack_ntb16(
            &[&f_small, &f_small, &f_small, &f_small, &f_small],
            11,
            NTB16_MAX_SIZE,
            512,
            &mut ntb5.0,
        )
        .unwrap();
        let len1 = pack_ntb16(&[&f_other], 22, NTB16_MAX_SIZE, 512, &mut ntb1.0).unwrap();

        // 2. Parse 5-frame NTB in-place, then overwrite the SAME `ParsedNtb16` with 1-frame NTB.
        let mut reused = ParsedNtb16::empty();
        unsafe {
            ParsedNtb16::parse_into_ptr_aligned(&mut reused, ntb5.0.as_ptr(), len5).unwrap();
        }
        assert_eq!(reused.sequence, 11);
        assert_eq!(reused.len(), 5);

        unsafe {
            ParsedNtb16::parse_into_ptr_aligned(&mut reused, ntb1.0.as_ptr(), len1).unwrap();
        }
        assert_eq!(reused.sequence, 22);
        assert_eq!(reused.len(), 1);
        assert_eq!(reused.frame(&ntb1.0[..len1], 0), Some(f_other.as_slice()));
        assert_eq!(reused.entry(1), None);
        // PartialEq compares only `0..count` so reused struct equals a freshly parsed struct.
        let fresh1 = ParsedNtb16::parse(&ntb1.0[..len1]).unwrap();
        assert_eq!(reused, fresh1);

        // 3. Parsing a malformed NTB into `reused` must return Err AND reset `count == 0`.
        let mut bad = AlignedNtb([0u8; NTB16_MAX_SIZE]);
        bad.0[..len1].copy_from_slice(&ntb1.0[..len1]);
        bad.0[0] ^= 0xFF;
        let err = unsafe { ParsedNtb16::parse_into_ptr_aligned(&mut reused, bad.0.as_ptr(), len1) };
        assert_eq!(err, Err(NtbError::InvalidNthHeader));
        assert!(reused.is_empty());
        assert_eq!(reused.entry(0), None);

        // 4. ZLP elimination across power-of-2 MPS (512 HS, 64 FS), non-power-of-2 MPS (500), and 0.
        let f484 = [0x11u8; 484]; // 12 + 484 + 16 = 512
        let mut buf = AlignedNtb([0xFFu8; NTB16_MAX_SIZE]);
        assert_eq!(
            pack_ntb16(&[&f484], 1, NTB16_MAX_SIZE, 512, &mut buf.0).unwrap(),
            516
        );
        let f36 = [0x22u8; 36]; // 12 + 36 + 16 = 64
        assert_eq!(
            pack_ntb16(&[&f36], 2, NTB16_MAX_SIZE, 64, &mut buf.0).unwrap(),
            68
        );
        let f472 = [0x33u8; 472]; // 12 + 472 + 16 = 500
        assert_eq!(
            pack_ntb16(&[&f472], 3, NTB16_MAX_SIZE, 500, &mut buf.0).unwrap(),
            504
        );
        // usb_mps == 0 must not panic/divide-by-zero and must not pad.
        assert_eq!(
            pack_ntb16(&[&f484], 4, NTB16_MAX_SIZE, 0, &mut buf.0).unwrap(),
            512
        );
    }
}
