//! IFRAM0 Zero-FIFO Volatile DMA Mailbox for Concurrent Core-3 Shoup GHASH.
//!
//! ## Architectural Rationale
//! On Baochip-1x:
//! - **`IFRAM0` (`0x5000_0000..0x5001_FFFF`) is uncached on VexRiscv** (`GenCramSoC.scala:171-181`),
//!   eliminating all `.word 0x500F` D-cache flushes between Host CPU and BIO Core 3!
//! - In **Static `3+1` mode**, Cores 0–2 execute 3-core BIO P-256 ECDSA using **all 4 hardware
//!   FIFOs (`FIFO0..FIFO3`)**. Running Core 3's 22-bit Shoup GHASH worker purely over this
//!   `IFRAM0` DMA mailbox guarantees:
//!   1. **Zero FIFO contention** (no `priority_demux` silent drops, `bio_bdma.sv:1985`).
//!   2. **Zero `FIFO3` resets** (Core 3 runs a persistent mailbox poll loop and is NEVER restarted
//!      during active P-256 ops, avoiding `a_restart[3]` resetting `regfifo[3]` in `bio_bdma.sv:1969`).
//!   3. **Hardware-enforced DMA containment**: BIO DMA range filter Window 0 whitelists ONLY
//!      `IFRAM0` (`0x5000_0000..0x5001_EFFF`); `peri_gutter` points straight into
//!      `IframMailbox::peri_gutter_sink` (`+0x4C`) so any unauthorized AHB access is trapped and
//!      detectable by the host!
//!
//! ## Fixed `IFRAM0` Layout (128 KiB total = 32 × 4 KiB pages)
//! | Address Range | Pages | Size | Purpose |
//! |---|---|---|---|
//! | `0x5000_0000..0x5000_007F` | Page 0 | 128 B | [`IframMailbox`] control & result block |
//! | `0x5000_0080..0x5000_0FFF` | Page 0 | 3,968 B | Inline small-record GHASH staging area |
//! | `0x5000_1000..0x5000_4FFF` | Pages 1–4 | 16 KiB | Bulk TLS 1.3 record GHASH DMA buffer (1,024 blocks) |
//! | `0x5000_5000..0x5001_EFFF` | Pages 5–30 | 104 KiB | Available for UDMA SPIM2 (W5500) / extra DMA |
//! | `0x5001_F000..0x5001_FFFF` | Page 31 | 4 KiB | Reserved by `boot1` UART TX DMA (`dabao.rs`) |

use core::ptr::{addr_of, addr_of_mut, read_volatile, write_volatile};

use crate::filter::{BioError, DmaFilterShadow};
use crate::regs::{IFRAM0_BASE, io_fence};

/// Fixed physical address of [`IframMailbox`] at the base of `IFRAM0` (Page 0).
pub const IFRAM0_MAILBOX_ADDR: u32 = IFRAM0_BASE; // 0x5000_0000

/// Inline small-record staging buffer immediately following the 128-byte mailbox header.
pub const IFRAM0_INLINE_BUF_ADDR: u32 = IFRAM0_MAILBOX_ADDR + 0x0080; // 0x5000_0080
pub const IFRAM0_INLINE_BUF_LEN: u32 = 0x1000 - 0x0080; // 3,968 B (248 x 16 B blocks)

/// Dedicated 16 KiB full-TLS-record GHASH DMA buffer (`Pages 1..=4`, 1,024 x 16 B blocks).
pub const IFRAM0_GHASH_BUF_ADDR: u32 = IFRAM0_MAILBOX_ADDR + 0x1000; // 0x5000_1000
pub const IFRAM0_GHASH_BUF_LEN: u32 = 16 * 1024; // 0x4000

/// Total least-privilege mailbox + bulk GHASH footprint (`Pages 0..=4` = 20 KiB).
pub const IFRAM0_GHASH_REGION_LEN: u32 = 0x5000;

/// Expected magic word (`"BIOM"` in little-endian ASCII).
pub const MAILBOX_MAGIC: u32 = 0x4249_4F4D;

/// Sentinel stored in `peri_gutter_sink` (`+0x4C`) so host can detect blocked AHB writes.
pub const GUTTER_SENTINEL: u32 = 0x5A5A_A5A5;

/// Byte offset of `peri_gutter_sink` within [`IframMailbox`].
pub const MAILBOX_PERI_GUTTER_OFFSET: u32 = 0x4C;
/// Fixed physical address of the sacrificial `SFR_PERI_GUTTER` sink word (`0x5000_004C`).
pub const IFRAM0_PERI_GUTTER_ADDR: u32 = IFRAM0_MAILBOX_ADDR + MAILBOX_PERI_GUTTER_OFFSET;

/// Mailbox command opcodes understood by Core-3 DMA-only Shoup GHASH worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum MailboxOpcode {
    /// Health-check ping: Core 3 immediately acknowledges with `status = Ok`.
    Nop = 0,
    /// Load 128-bit subkey `h_key[0..4]` and precompute 22-bit Shoup tables (`3,328 B`)
    /// inside Core-3 private 4 KiB SRAM; resets accumulator `Y = 0`.
    GhashSetKey = 1,
    /// Authenticate `num_blocks` 16-byte blocks starting at `data_ptr` (in `IFRAM0`) using
    /// the cached Shoup tables in Core-3 SRAM, writing updated 128-bit `tag_y[0..4]`.
    GhashUpdate = 2,
    /// Combined `SetKey` (if `FLAG_RELOAD_H_KEY`) + optional `Y = 0` (`FLAG_RESET_ACC_Y`) +
    /// `Update(data_ptr, num_blocks)` in one round-trip.
    GhashOneShot = 3,
    /// Zero accumulator `Y = 0` while preserving Core-3's precomputed Shoup tables (fast per-record reset!).
    GhashResetState = 4,
}

/// Bit flags for `IframMailbox::flags` (`+0x1C`).
pub mod mailbox_flags {
    /// Reset 128-bit GHASH accumulator `Y = 0` before processing `data_ptr`.
    pub const RESET_ACC_Y: u32 = 1 << 0;
    /// Rebuild Core-3 Shoup tables from `h_key[0..4]` before processing `data_ptr`.
    pub const RELOAD_H_KEY: u32 = 1 << 1;
}

/// Core-3 completion status codes (`IframMailbox::status`, `+0x10`).
pub mod mailbox_status {
    pub const OK: u32 = 0;
    pub const BUSY: u32 = 1;
    pub const INVALID_OPCODE: u32 = 2;
    pub const INVALID_ADDR: u32 = 3;
    pub const INVALID_LEN: u32 = 4;
}

/// Exact 128-byte, 64-byte-aligned volatile control block placed in uncached `IFRAM0` (`0x5000_0000`).
///
/// Every field is a naturally aligned 32-bit word so BIO Core 3 (`picorv32` single-beat AXI4-Lite/AHB
/// DMA via `lui a0, 0x50000`) accesses all fields with single `lw`/`sw` instructions and zero byte-enable
/// bodges.
///
/// ### Ownership & Lock-Free SPSC Ordering
/// - **Host writes** `opcode`, `data_ptr`, `num_blocks`, `flags`, `h_key`, issues a memory `fence`,
///   and **lastly** increments `cmd_seq` (`+0x04`).
/// - **Core 3 polls** `lw t0, 4(a0)` until `t0 != ack_seq`, executes the op, writes `tag_y`,
///   `cycles_x31`, `precomp_cycles_x31`, `jobs_completed`, `status`, and **lastly** writes
///   `sw t0, 8(a0)` (`ack_seq = cmd_seq`).
#[repr(C, align(64))]
pub struct IframMailbox {
    /// `+0x00`: Magic identifier ([`MAILBOX_MAGIC`] = `0x4249_4F4D`).
    pub magic: u32,
    /// `+0x04`: Host-incremented command sequence number (doorbell).
    pub cmd_seq: u32,
    /// `+0x08`: Core-3 completion sequence number (matches `cmd_seq` when idle/done).
    pub ack_seq: u32,
    /// `+0x0C`: [`MailboxOpcode`] as `u32`.
    pub opcode: u32,
    /// `+0x10`: Completion status (`mailbox_status::*`).
    pub status: u32,
    /// `+0x14`: Physical `IFRAM0` byte address of input GHASH blocks (4-byte aligned).
    pub data_ptr: u32,
    /// `+0x18`: Number of 16-byte GHASH blocks at `data_ptr`.
    pub num_blocks: u32,
    /// `+0x1C`: Operation flags (`mailbox_flags::*`).
    pub flags: u32,
    /// `+0x20..+0x2F`: 128-bit GHASH subkey `H = AES_K(0^128)` (4 x `u32`).
    pub h_key: [u32; 4],
    /// `+0x30..+0x3F`: 128-bit GHASH accumulator / authentication tag `Y` (4 x `u32`).
    pub tag_y: [u32; 4],
    /// `+0x40`: Measured Core-3 `x31` cycle count of last GHASH operation.
    pub cycles_x31: u32,
    /// `+0x44`: Measured Core-3 `x31` cycle count of last Shoup table precomputation.
    pub precomp_cycles_x31: u32,
    /// `+0x48`: Monotonic count of completed Core-3 mailbox jobs.
    pub jobs_completed: u32,
    /// `+0x4C`: Sacrificial 4-byte AHB peripheral gutter sink (`SFR_PERI_GUTTER`).
    /// Initialized to [`GUTTER_SENTINEL`]; any change flags a blocked BIO peripheral DMA write!
    pub peri_gutter_sink: u32,
    /// `+0x50..+0x7F`: Reserved padding to 128 bytes (48 bytes = 12 words).
    pub _reserved: [u32; 12],
}

// Compile-time ABI layout assertions for BIO Core-3 assembly interoperability.
const _: () = {
    assert!(core::mem::size_of::<IframMailbox>() == 128);
    assert!(core::mem::align_of::<IframMailbox>() == 64);
    assert!(core::mem::offset_of!(IframMailbox, magic) == 0x00);
    assert!(core::mem::offset_of!(IframMailbox, cmd_seq) == 0x04);
    assert!(core::mem::offset_of!(IframMailbox, ack_seq) == 0x08);
    assert!(core::mem::offset_of!(IframMailbox, opcode) == 0x0C);
    assert!(core::mem::offset_of!(IframMailbox, status) == 0x10);
    assert!(core::mem::offset_of!(IframMailbox, data_ptr) == 0x14);
    assert!(core::mem::offset_of!(IframMailbox, num_blocks) == 0x18);
    assert!(core::mem::offset_of!(IframMailbox, flags) == 0x1C);
    assert!(core::mem::offset_of!(IframMailbox, h_key) == 0x20);
    assert!(core::mem::offset_of!(IframMailbox, tag_y) == 0x30);
    assert!(core::mem::offset_of!(IframMailbox, cycles_x31) == 0x40);
    assert!(core::mem::offset_of!(IframMailbox, precomp_cycles_x31) == 0x44);
    assert!(core::mem::offset_of!(IframMailbox, jobs_completed) == 0x48);
    assert!(core::mem::offset_of!(IframMailbox, peri_gutter_sink) == MAILBOX_PERI_GUTTER_OFFSET as usize);
};

/// Result returned when a Core-3 [`IframMailbox`] job completes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GhashResult {
    /// Resulting 128-bit GHASH accumulator `Y` (4 x `u32`).
    pub tag_y: [u32; 4],
    /// Core-3 `x31` cycle count for the operation.
    pub cycles_x31: u32,
    /// Core-3 `x31` cycle count for Shoup table precomputation (if rebuilt).
    pub precomp_cycles_x31: u32,
}

/// Safe volatile handle over an [`IframMailbox`] located in uncached `IFRAM0` (or host test RAM).
///
/// Tracks host-private `expected_seq` so untrusted Core-3 mutations to shared IFRAM0 `cmd_seq`
/// can never forge job completion or desynchronize doorbell increments. Automatically volatile-
/// zeroizes `h_key` and `tag_y` in [`Drop`].
pub struct IframMailboxHandle {
    ptr: *mut IframMailbox,
    phys_addr: u32,
    expected_seq: u32,
}

impl IframMailboxHandle {
    /// Attach to the fixed silicon [`IframMailbox`] at [`IFRAM0_MAILBOX_ADDR`] (`0x5000_0000`).
    ///
    /// # Safety
    /// Caller must ensure `0x5000_0000..0x5000_007F` is mapped, uncached (as on VexRiscv), and
    /// exclusively owned by the host side of this mailbox handle.
    #[inline]
    pub const unsafe fn new_silicon() -> Self {
        Self {
            ptr: IFRAM0_MAILBOX_ADDR as *mut IframMailbox,
            phys_addr: IFRAM0_MAILBOX_ADDR,
            expected_seq: 0,
        }
    }

    /// Attach to a custom mailbox pointer with an explicit Baochip physical address
    /// (useful for both custom `IFRAM0` placement and host-side unit tests).
    ///
    /// # Safety
    /// `ptr` must be valid, properly aligned (64 B), and live for the entire lifetime of this
    /// handle (including through [`Drop`], which volatile-zeroizes `h_key` and `tag_y`).
    #[inline]
    pub const unsafe fn from_raw_parts(ptr: *mut IframMailbox, phys_addr: u32) -> Self {
        Self {
            ptr,
            phys_addr,
            expected_seq: 0,
        }
    }

    /// Host-private sequence number last written to `cmd_seq`.
    #[inline]
    pub const fn expected_seq(&self) -> u32 {
        self.expected_seq
    }

    /// Physical address of this mailbox in `IFRAM0`.
    #[inline]
    pub const fn phys_addr(&self) -> u32 {
        self.phys_addr
    }

    /// Physical address of this mailbox's sacrificial `SFR_PERI_GUTTER` sink word (`phys_addr + 0x4C`).
    #[inline]
    pub const fn peri_gutter_phys_addr(&self) -> u32 {
        match self.phys_addr.checked_add(MAILBOX_PERI_GUTTER_OFFSET) {
            Some(addr) => addr,
            None => panic!("IframMailboxHandle phys_addr + MAILBOX_PERI_GUTTER_OFFSET overflow"),
        }
    }

    /// Initialize all mailbox fields cleanly BEFORE starting Core 3.
    pub fn init(&mut self) {
        self.expected_seq = 0;
        // SAFETY: `self.ptr` is valid & 64-byte aligned per constructor safety contract.
        unsafe {
            write_volatile(addr_of_mut!((*self.ptr).magic), MAILBOX_MAGIC);
            write_volatile(addr_of_mut!((*self.ptr).cmd_seq), 0);
            write_volatile(addr_of_mut!((*self.ptr).ack_seq), 0);
            write_volatile(addr_of_mut!((*self.ptr).opcode), MailboxOpcode::Nop as u32);
            write_volatile(addr_of_mut!((*self.ptr).status), mailbox_status::OK);
            write_volatile(addr_of_mut!((*self.ptr).data_ptr), 0);
            write_volatile(addr_of_mut!((*self.ptr).num_blocks), 0);
            write_volatile(addr_of_mut!((*self.ptr).flags), 0);
            for i in 0..4 {
                write_volatile(addr_of_mut!((*self.ptr).h_key[i]), 0);
                write_volatile(addr_of_mut!((*self.ptr).tag_y[i]), 0);
            }
            write_volatile(addr_of_mut!((*self.ptr).cycles_x31), 0);
            write_volatile(addr_of_mut!((*self.ptr).precomp_cycles_x31), 0);
            write_volatile(addr_of_mut!((*self.ptr).jobs_completed), 0);
            write_volatile(addr_of_mut!((*self.ptr).peri_gutter_sink), GUTTER_SENTINEL);
            for i in 0..12 {
                write_volatile(addr_of_mut!((*self.ptr)._reserved[i]), 0);
            }
        }
        io_fence();
    }

    /// Verify the mailbox magic word (`MAILBOX_MAGIC`).
    pub fn check_magic(&self) -> Result<(), BioError> {
        // SAFETY: Valid pointer per constructor invariant.
        let magic = unsafe { read_volatile(addr_of!((*self.ptr).magic)) };
        if magic != MAILBOX_MAGIC {
            return Err(BioError::MailboxBadMagic { observed: magic });
        }
        Ok(())
    }

    /// Returns `true` if a command is currently in flight on Core 3 (`ack_seq != expected_seq`).
    ///
    /// Compares against host-private `expected_seq` rather than untrusted shared `cmd_seq`.
    #[inline]
    pub fn is_busy(&self) -> bool {
        // SAFETY: Valid pointer per constructor invariant.
        let ack = unsafe { read_volatile(addr_of!((*self.ptr).ack_seq)) };
        ack != self.expected_seq
    }

    /// Returns `true` iff `peri_gutter_sink` still holds [`GUTTER_SENTINEL`] (zero blocked AHB writes).
    #[inline]
    pub fn gutter_untouched(&self) -> bool {
        // SAFETY: Valid pointer per constructor invariant.
        unsafe { read_volatile(addr_of!((*self.ptr).peri_gutter_sink)) == GUTTER_SENTINEL }
    }

    /// Reset `peri_gutter_sink` back to [`GUTTER_SENTINEL`].
    #[inline]
    pub fn reset_gutter_sentinel(&mut self) {
        // SAFETY: Valid pointer per constructor invariant.
        unsafe {
            write_volatile(addr_of_mut!((*self.ptr).peri_gutter_sink), GUTTER_SENTINEL);
        }
    }

    #[inline]
    fn overlaps_mailbox_header(&self, data_ptr: u32, len_bytes: u32) -> bool {
        let mb_start = self.phys_addr;
        let mb_end = mb_start.saturating_add(core::mem::size_of::<IframMailbox>() as u32);
        let Some(end) = data_ptr.checked_add(len_bytes) else {
            return true;
        };
        data_ptr < mb_end && end > mb_start
    }

    fn validate_data_buf(
        &self,
        data_ptr: u32,
        num_blocks: u32,
        filter_shadow: &DmaFilterShadow,
    ) -> Result<(), BioError> {
        let len_bytes = num_blocks
            .checked_mul(16)
            .ok_or(BioError::MailboxInvalidBuffer {
                addr: data_ptr,
                len_bytes: u32::MAX,
            })?;
        if (data_ptr & 3) != 0
            || len_bytes == 0
            || self.overlaps_mailbox_header(data_ptr, len_bytes)
            || !filter_shadow.allows_byte_range(data_ptr, len_bytes)
        {
            return Err(BioError::MailboxInvalidBuffer {
                addr: data_ptr,
                len_bytes,
            });
        }
        Ok(())
    }

    fn submit_raw(
        &mut self,
        opcode: MailboxOpcode,
        data_ptr: u32,
        num_blocks: u32,
        flags: u32,
        h_key: Option<&[u32; 4]>,
    ) -> u32 {
        // SAFETY: Caller verified magic, idle mailbox state, and buffer bounds prior to
        // single-writer host phase before incrementing `cmd_seq`.
        unsafe {
            if let Some(h) = h_key {
                for i in 0..4 {
                    write_volatile(addr_of_mut!((*self.ptr).h_key[i]), h[i]);
                }
            }
            write_volatile(addr_of_mut!((*self.ptr).data_ptr), data_ptr);
            write_volatile(addr_of_mut!((*self.ptr).num_blocks), num_blocks);
            write_volatile(addr_of_mut!((*self.ptr).flags), flags);
            write_volatile(addr_of_mut!((*self.ptr).opcode), opcode as u32);
            write_volatile(addr_of_mut!((*self.ptr).status), mailbox_status::BUSY);
        }
        self.ring_doorbell()
    }

    #[inline]
    unsafe fn scrub_words4(words: *mut [u32; 4]) {
        // SAFETY: Caller provides valid pointer to a 4-word aligned field inside `self.ptr`.
        unsafe {
            let base = words as *mut u32;
            for i in 0..4 {
                write_volatile(base.add(i), 0);
            }
        }
        io_fence();
    }

    /// Submit a `Nop` health-check ping to Core 3.
    pub fn submit_nop(&mut self) -> Result<u32, BioError> {
        self.check_magic()?;
        if self.is_busy() {
            return Err(BioError::MailboxBusy);
        }
        Ok(self.submit_raw(MailboxOpcode::Nop, 0, 0, 0, None))
    }

    /// Submit a `GhashSetKey` job to precompute Core-3's Shoup tables for `h_key` (`XAUD-W4B-L01`: by ref).
    pub fn submit_set_key(&mut self, h_key: &[u32; 4]) -> Result<u32, BioError> {
        self.check_magic()?;
        if self.is_busy() {
            return Err(BioError::MailboxBusy);
        }
        Ok(self.submit_raw(
            MailboxOpcode::GhashSetKey,
            0,
            0,
            mailbox_flags::RELOAD_H_KEY | mailbox_flags::RESET_ACC_Y,
            Some(h_key),
        ))
    }

    /// Submit a combined `GhashOneShot` job: optional Shoup table rebuild (if `h_key.is_some()`),
    /// optional accumulator zero (`reset_acc_y`), and DMA GHASH over `num_blocks` 16-byte blocks
    /// at `data_ptr` in `IFRAM0`.
    ///
    /// Strictly validates `data_ptr` alignment, non-zero `num_blocks`, overflow-free byte length,
    /// non-overlap with the 128 B mailbox header (`XAUD-W4B-L03`), and `filter_shadow`.
    pub fn submit_oneshot(
        &mut self,
        data_ptr: u32,
        num_blocks: u32,
        h_key: Option<&[u32; 4]>,
        reset_acc_y: bool,
        filter_shadow: &DmaFilterShadow,
    ) -> Result<u32, BioError> {
        self.check_magic()?;
        if self.is_busy() {
            return Err(BioError::MailboxBusy);
        }
        self.validate_data_buf(data_ptr, num_blocks, filter_shadow)?;
        let flags = if reset_acc_y {
            mailbox_flags::RESET_ACC_Y
        } else {
            0
        } | if h_key.is_some() {
            mailbox_flags::RELOAD_H_KEY
        } else {
            0
        };
        Ok(self.submit_raw(
            MailboxOpcode::GhashOneShot,
            data_ptr,
            num_blocks,
            flags,
            h_key,
        ))
    }

    /// Volatile-zeroize the `h_key[0..4]` words (`+0x20..+0x2F`) in `IFRAM0` after Core 3 completes.
    #[inline]
    pub fn scrub_h_key(&mut self) {
        // SAFETY: Valid pointer per constructor invariant.
        unsafe { Self::scrub_words4(addr_of_mut!((*self.ptr).h_key)) };
    }

    /// Volatile-zeroize the `tag_y[0..4]` words (`+0x30..+0x3F`) in `IFRAM0` after reading out
    /// the GHASH accumulator (`XAUD-W4B-L02`: prevents residual `S = Tag ^ E_K(J0)` persistence).
    #[inline]
    pub fn scrub_tag_y(&mut self) {
        // SAFETY: Valid pointer per constructor invariant.
        unsafe { Self::scrub_words4(addr_of_mut!((*self.ptr).tag_y)) };
    }

    /// Submit a `GhashResetState` job (zeroes accumulator `Y`, retains cached Shoup tables).
    pub fn submit_reset_state(&mut self) -> Result<u32, BioError> {
        self.check_magic()?;
        if self.is_busy() {
            return Err(BioError::MailboxBusy);
        }
        Ok(self.submit_raw(
            MailboxOpcode::GhashResetState,
            0,
            0,
            mailbox_flags::RESET_ACC_Y,
            None,
        ))
    }

    /// Submit a DMA-only GHASH update over `num_blocks` 16-byte blocks at `data_ptr` in `IFRAM0`.
    ///
    /// Strictly validates against `filter_shadow` (`BLEP-003` RAM mirror) that:
    /// - `data_ptr` is 4-byte aligned,
    /// - `num_blocks > 0` and `num_blocks * 16` does not overflow,
    /// - The entire span `[data_ptr, data_ptr + num_blocks * 16)` is permitted by the active
    ///   `IFRAM0` DMA range filter windows!
    pub fn submit_ghash_blocks(
        &mut self,
        data_ptr: u32,
        num_blocks: u32,
        reset_acc_y: bool,
        filter_shadow: &DmaFilterShadow,
    ) -> Result<u32, BioError> {
        self.check_magic()?;
        if self.is_busy() {
            return Err(BioError::MailboxBusy);
        }
        self.validate_data_buf(data_ptr, num_blocks, filter_shadow)?;
        let flags = if reset_acc_y {
            mailbox_flags::RESET_ACC_Y
        } else {
            0
        };
        Ok(self.submit_raw(
            MailboxOpcode::GhashUpdate,
            data_ptr,
            num_blocks,
            flags,
            None,
        ))
    }

    /// Non-blocking poll for Core-3 completion. Returns `Ok(None)` while still busy,
    /// `Err(BioError::MailboxBadMagic { .. })` if the mailbox magic word was tampered (`LOW-19`),
    /// or `Err(BioError::MailboxSeqTampered { .. })` if Core 3 modified host-owned `cmd_seq`.
    ///
    /// Note: Preserves `tag_y` in IFRAM0 so multi-stripe streaming GHASH (`reset_acc_y = false`)
    /// can continue accumulating across calls. Single-shot callers should use
    /// [`Self::poll_complete_and_scrub`] or call [`Self::scrub_tag_y`] after the final stripe.
    pub fn poll_complete(&self) -> Result<Option<GhashResult>, BioError> {
        self.check_magic()?;
        if self.is_busy() {
            return Ok(None);
        }
        io_fence();
        self.check_magic()?;
        // SAFETY: `ack_seq == expected_seq`, so Core 3 has finished writing all result fields.
        unsafe {
            let observed_cmd = read_volatile(addr_of!((*self.ptr).cmd_seq));
            if observed_cmd != self.expected_seq {
                return Err(BioError::MailboxSeqTampered {
                    expected: self.expected_seq,
                    observed: observed_cmd,
                });
            }
            let status = read_volatile(addr_of!((*self.ptr).status));
            if status != mailbox_status::OK {
                return Err(BioError::MailboxCoreError { status });
            }
            let tag_y = [
                read_volatile(addr_of!((*self.ptr).tag_y[0])),
                read_volatile(addr_of!((*self.ptr).tag_y[1])),
                read_volatile(addr_of!((*self.ptr).tag_y[2])),
                read_volatile(addr_of!((*self.ptr).tag_y[3])),
            ];
            // `XAUD-W4B-I01`: mask 30-bit `x31` cycle deltas (`bits[31:30]` hold core_id/wrap).
            let cycles_x31 = read_volatile(addr_of!((*self.ptr).cycles_x31)) & 0x3FFF_FFFF;
            let precomp_cycles_x31 =
                read_volatile(addr_of!((*self.ptr).precomp_cycles_x31)) & 0x3FFF_FFFF;
            Ok(Some(GhashResult {
                tag_y,
                cycles_x31,
                precomp_cycles_x31,
            }))
        }
    }

    /// Non-blocking poll for completion that immediately scrubs `h_key` and `tag_y` in IFRAM0
    /// once the job finishes (or faults), preventing residual key/tag persistence in shared SRAM.
    pub fn poll_complete_and_scrub(&mut self) -> Result<Option<GhashResult>, BioError> {
        match self.poll_complete() {
            Ok(Some(res)) => {
                self.scrub_h_key();
                self.scrub_tag_y();
                Ok(Some(res))
            }
            Ok(None) => Ok(None),
            Err(e) => {
                self.scrub_h_key();
                self.scrub_tag_y();
                Err(e)
            }
        }
    }

    /// Read cumulative jobs completed counter from the mailbox.
    #[inline]
    pub fn jobs_completed(&self) -> u32 {
        // SAFETY: Valid pointer per constructor invariant.
        unsafe { read_volatile(addr_of!((*self.ptr).jobs_completed)) }
    }

    #[inline]
    fn ring_doorbell(&mut self) -> u32 {
        io_fence();
        let next = self.expected_seq.wrapping_add(1);
        self.expected_seq = next;
        // SAFETY: Valid pointer; host is the sole writer of `cmd_seq`.
        unsafe {
            write_volatile(addr_of_mut!((*self.ptr).cmd_seq), next);
        }
        io_fence();
        next
    }
}

impl Drop for IframMailboxHandle {
    fn drop(&mut self) {
        self.scrub_h_key();
        self.scrub_tag_y();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_private_expected_seq_resists_shared_cmd_seq_tamper_and_scrubs_on_drop() {
        let mut backing = core::mem::MaybeUninit::<IframMailbox>::zeroed();
        let ptr = backing.as_mut_ptr();
        {
            let mut mbox = unsafe { IframMailboxHandle::from_raw_parts(ptr, IFRAM0_MAILBOX_ADDR) };
            mbox.init();
            assert_eq!(mbox.expected_seq(), 0);

            let seq1 = mbox
                .submit_set_key(&[0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888])
                .unwrap();
            assert_eq!(seq1, 1);
            assert_eq!(mbox.expected_seq(), 1);

            // Malicious Core 3 overwrites shared `cmd_seq = 0` to match `ack_seq = 0`:
            // host-private `expected_seq = 1` STILL sees mailbox as busy!
            unsafe {
                (*ptr).cmd_seq = 0;
            }
            assert!(mbox.is_busy());
            assert_eq!(mbox.poll_complete(), Ok(None));

            // Even if Core 3 sets `ack_seq = 1` while leaving tampered `cmd_seq = 0`,
            // `poll_complete` detects `MailboxSeqTampered`!
            unsafe {
                (*ptr).ack_seq = 1;
            }
            assert_eq!(
                mbox.poll_complete(),
                Err(BioError::MailboxSeqTampered {
                    expected: 1,
                    observed: 0,
                })
            );

            // Restore honest `cmd_seq = 1` and verify `ring_doorbell` advances from host-private
            // `expected_seq` (1 -> 2), ignoring arbitrary tampered `cmd_seq` values.
            unsafe {
                (*ptr).cmd_seq = 0xDEAD_BEEF;
            }
            let seq2 = mbox.submit_nop().unwrap();
            assert_eq!(seq2, 2);
            assert_eq!(mbox.expected_seq(), 2);
            unsafe {
                assert_eq!((*ptr).cmd_seq, 2);
                (*ptr).tag_y = [0xAAAA_BBBB, 0xCCCC_DDDD, 0xEEEE_FFFF, 0x1234_5678];
                (*ptr).status = mailbox_status::OK;
                (*ptr).ack_seq = 2;
            }

            // `poll_complete_and_scrub` returns tag_y AND scrubs both h_key and tag_y in IFRAM0.
            let res = mbox.poll_complete_and_scrub().unwrap().unwrap();
            assert_eq!(
                res.tag_y,
                [0xAAAA_BBBB, 0xCCCC_DDDD, 0xEEEE_FFFF, 0x1234_5678]
            );
            unsafe {
                assert_eq!((*ptr).h_key, [0; 4]);
                assert_eq!((*ptr).tag_y, [0; 4]);
                // Plant fresh secrets before Drop to verify Drop auto-scrubs both fields!
                (*ptr).h_key = [0xFEED_FACE; 4];
                (*ptr).tag_y = [0xCAFE_BABE; 4];
            }
        }
        // After `mbox` is dropped, both `h_key` and `tag_y` MUST be zeroed in backing memory!
        unsafe {
            assert_eq!((*ptr).h_key, [0; 4]);
            assert_eq!((*ptr).tag_y, [0; 4]);
        }
    }
}
