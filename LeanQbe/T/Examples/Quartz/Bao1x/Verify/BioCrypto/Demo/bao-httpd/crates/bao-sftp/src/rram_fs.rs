//! Power-loss-safe Copy-on-Write (CoW) in-RRAM filesystem (`BaoRramFs<S: FlashStorage>`).
//!
//! # Partition Geometry (`0x603B_4000..0x603D_9000`, `148 KiB`)
//! - `Slot A` metadata: `+0x0000..+0x1800` (`6,144 B` = `192 × 32 B`)
//! - `Slot B` metadata: `+0x1800..+0x3000` (`6,144 B` = `192 × 32 B`)
//! - Data blocks:       `+0x3000..+0x25000` (`272 × 512 B` = `139,264 B` = `136 KiB`)
//!
//! # Power-Loss Atomicity
//! - Every open write handle allocates data blocks **exclusively** from blocks that are `FAT_FREE`
//!   in the currently committed metadata snapshot (never overwriting any block belonging to the
//!   committed snapshot).
//! - On commit (`close`, `remove`, `rename`, `mkdir`, `rmdir`, `setstat`), the complete new
//!   `6,144 B` metadata snapshot is written to the **inactive** metadata slot with body
//!   `[32..6144]` written FIRST and header `[0..32]` (containing `magic`, `seq`, `crc32`) written
//!   LAST.
//! - If power fails at any byte or 32-byte word during data writes or metadata commit, remounting
//!   deterministically recovers either the exact previous committed snapshot or the exact new
//!   snapshot — never a torn or corrupted filesystem.
//! - On a fresh/blank RRAM partition, `mount()` performs **zero RRAM writes**.

use alloc::vec::Vec;
use core::ops::{Deref, DerefMut};

use acme_min::FlashStorage;

use crate::error::{
    DEFAULT_DIR_MODE, DEFAULT_FILE_MODE, DirEntry, FileKind, FileStat, FsError, OpenFlags,
    POSIX_PERM_MASK, SetAttr, next_nonzero_id, sort_dir_entries, try_alloc_string, try_vec_filled,
    zeroize_bytes,
};
use crate::path::{
    MAX_PATH_LEN, canonicalize_path, direct_child_name, is_descendant_of, parent_and_name,
    validate_stored_rel_path,
};

/// Physical base address of the 148 KiB user-data RRAM filesystem partition on Baochip-1x.
/// Strictly above the 16 KiB ACME/Cert A/B partition (`0x603B_0000..0x603B_4000`).
pub const RRAM_FS_BASE: u32 = 0x603B_4000;

/// Total byte length of the RRAM filesystem partition (`148 KiB`, ending at `0x603D_9000`,
/// strictly below the 4 KiB M-mode Sv32 Key-Vault `0x603D_9000..0x603D_A000`).
pub const RRAM_FS_LEN: usize = 148 * 1024;

/// Size of each A/B metadata snapshot slot (`6,144 B` = `192 × 32 B`).
pub const RRAM_META_SLOT_SIZE: usize = 6 * 1024;

/// Byte offset of Metadata Slot A within the partition.
pub const RRAM_SLOT_A_OFFSET: usize = 0;

/// Byte offset of Metadata Slot B within the partition.
pub const RRAM_SLOT_B_OFFSET: usize = RRAM_META_SLOT_SIZE;

/// Byte offset where the 272 data blocks begin (`12 KiB`).
pub const RRAM_DATA_OFFSET: usize = 2 * RRAM_META_SLOT_SIZE;

/// Data block size in bytes (`512 B` = `16 × 32 B`).
pub const RRAM_BLOCK_SIZE: usize = 512;

/// Number of 512-byte data blocks (`272 × 512 B` = `136 KiB`).
pub const RRAM_BLOCK_COUNT: usize = 272;

/// Maximum single file size in RRAM (`136 KiB`).
pub const RRAM_MAX_FILE_SIZE: usize = RRAM_BLOCK_COUNT * RRAM_BLOCK_SIZE;

/// Maximum number of file + directory inodes in RRAM (root `/` is virtual and does not consume one).
pub const RRAM_MAX_INODES: usize = 64;

/// Maximum relative path byte length stored in an RRAM inode (no leading `/`).
pub const RRAM_MAX_PATH_LEN: usize = MAX_PATH_LEN;

/// Maximum concurrent open RRAM file handles.
pub const RRAM_MAX_OPEN_HANDLES: usize = 4;

/// On-disk magic bytes for `BaoRramFs` metadata headers.
pub const RRAM_FS_MAGIC: [u8; 4] = *b"BRFS";

/// On-disk metadata schema version.
pub const RRAM_FS_VERSION: u16 = 1;

/// FAT sentinel marking a free block.
pub const FAT_FREE: u16 = 0xFFFF;

/// FAT sentinel marking end-of-chain (or empty file / directory).
pub const FAT_EOF: u16 = 0xFFFE;

const HEADER_SIZE: usize = 32;
const FAT_OFFSET: usize = HEADER_SIZE;
const FAT_BYTES: usize = RRAM_BLOCK_COUNT * 2;
const INODE_OFFSET: usize = FAT_OFFSET + FAT_BYTES;
const INODE_SIZE: usize = 84;
const INODE_TABLE_BYTES: usize = RRAM_MAX_INODES * INODE_SIZE;
const SNAPSHOT_USED_BYTES: usize = HEADER_SIZE + FAT_BYTES + INODE_TABLE_BYTES;

const KIND_FREE: u8 = 0;
const KIND_FILE: u8 = 1;
const KIND_DIR: u8 = 2;

const _: () = {
    assert!(RRAM_FS_BASE == 0x603B_4000);
    assert!(RRAM_FS_BASE + RRAM_FS_LEN as u32 == 0x603D_9000);
    assert!(RRAM_META_SLOT_SIZE % 32 == 0);
    assert!(RRAM_SLOT_A_OFFSET % 32 == 0);
    assert!(RRAM_SLOT_B_OFFSET % 32 == 0);
    assert!(RRAM_DATA_OFFSET % 32 == 0);
    assert!(RRAM_BLOCK_SIZE % 32 == 0);
    assert!(RRAM_DATA_OFFSET + RRAM_BLOCK_COUNT * RRAM_BLOCK_SIZE == RRAM_FS_LEN);
    assert!(SNAPSHOT_USED_BYTES <= RRAM_META_SLOT_SIZE);
    assert!(RRAM_MAX_PATH_LEN == 64);
    assert!(RRAM_BLOCK_COUNT < FAT_EOF as usize);
};

/// Incremental nibble-table IEEE 802.3 CRC-32 (`0xEDB8_8320`, 64-byte table).
pub(crate) fn crc32_update(prev: u32, data: &[u8]) -> u32 {
    const TABLE: [u32; 16] = [
        0x0000_0000, 0x1db7_1064, 0x3b6e_20c8, 0x26d9_30ac, 0x76dc_4190, 0x6b6b_51f4,
        0x4db2_6158, 0x5005_713c, 0xedb8_8320, 0xf00f_9344, 0xd6d6_a3e8, 0xcb61_b38c,
        0x9b64_c2b0, 0x86d3_d2d4, 0xa00a_e278, 0xbdbd_f21c,
    ];
    let mut crc = !prev;
    for &b in data {
        crc = TABLE[((crc ^ (b as u32)) & 0x0f) as usize] ^ (crc >> 4);
        crc = TABLE[((crc ^ ((b as u32) >> 4)) & 0x0f) as usize] ^ (crc >> 4);
    }
    !crc
}

const BLOCK_BITMAP_WORDS: usize = RRAM_BLOCK_COUNT.div_ceil(32);

#[derive(Clone, Copy)]
struct BlockBitmap([u32; BLOCK_BITMAP_WORDS]);

impl BlockBitmap {
    const EMPTY: Self = Self([0u32; BLOCK_BITMAP_WORDS]);

    #[inline]
    fn get(&self, idx: usize) -> bool {
        (self.0[idx >> 5] & (1u32 << (idx & 31))) != 0
    }

    #[inline]
    fn set(&mut self, idx: usize) {
        self.0[idx >> 5] |= 1u32 << (idx & 31);
    }

    #[inline]
    fn clear(&mut self, idx: usize) {
        self.0[idx >> 5] &= !(1u32 << (idx & 31));
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ActiveSlot {
    A,
    B,
}

#[derive(Clone, Copy)]
struct FixedPath {
    buf: [u8; RRAM_MAX_PATH_LEN],
    len: u8,
}

impl FixedPath {
    const EMPTY: Self = Self {
        buf: [0u8; RRAM_MAX_PATH_LEN],
        len: 0,
    };

    fn from_str(p: &str) -> Result<Self, FsError> {
        let bytes = p.as_bytes();
        if bytes.is_empty() || bytes.len() > RRAM_MAX_PATH_LEN {
            return Err(FsError::NameTooLong);
        }
        let mut out = Self::EMPTY;
        out.buf[..bytes.len()].copy_from_slice(bytes);
        out.len = bytes.len() as u8;
        Ok(out)
    }

    #[inline]
    fn as_str(&self) -> &str {
        let len = (self.len as usize).min(RRAM_MAX_PATH_LEN);
        core::str::from_utf8(&self.buf[..len]).unwrap_or("")
    }

    fn zeroize(&mut self) {
        zeroize_bytes(&mut self.buf);
        self.len = 0;
    }
}

#[derive(Clone, Copy)]
struct Inode {
    path: FixedPath,
    kind: u8,
    mode: u16,
    size: u32,
    mtime: u32,
    first_block: u16,
    data_crc32: u32,
}

impl Inode {
    const EMPTY: Self = Self {
        path: FixedPath::EMPTY,
        kind: KIND_FREE,
        mode: 0,
        size: 0,
        mtime: 0,
        first_block: FAT_EOF,
        data_crc32: 0,
    };

    #[inline]
    fn is_free(&self) -> bool {
        self.kind == KIND_FREE
    }

    #[inline]
    fn path_str(&self) -> &str {
        self.path.as_str()
    }

    fn set_path(&mut self, p: &str) -> Result<(), FsError> {
        self.path = FixedPath::from_str(p)?;
        Ok(())
    }

    fn to_stat(&self) -> Option<FileStat> {
        let kind = match self.kind {
            KIND_FILE => FileKind::File,
            KIND_DIR => FileKind::Directory,
            _ => return None,
        };
        Some(FileStat {
            kind,
            size: self.size,
            mode: self.mode & POSIX_PERM_MASK,
            mtime: self.mtime,
            crc32: self.data_crc32,
        })
    }
}

struct RramFsMeta {
    seq: u64,
    fat: Vec<u16>,
    inodes: Vec<Inode>,
}

impl RramFsMeta {
    fn new_empty() -> Result<Self, FsError> {
        Ok(Self {
            seq: 0,
            fat: try_vec_filled(RRAM_BLOCK_COUNT, FAT_FREE)?,
            inodes: try_vec_filled(RRAM_MAX_INODES, Inode::EMPTY)?,
        })
    }

    fn reset_empty(&mut self) {
        self.seq = 0;
        self.fat.fill(FAT_FREE);
        self.inodes.fill(Inode::EMPTY);
    }

    fn copy_from(&mut self, src: &Self) {
        self.seq = src.seq;
        self.fat.copy_from_slice(&src.fat);
        self.inodes.copy_from_slice(&src.inodes);
    }

    fn find_inode(&self, rel_path: &str) -> Option<usize> {
        for (i, ino) in self.inodes.iter().enumerate() {
            if !ino.is_free() && ino.path_str() == rel_path {
                return Some(i);
            }
        }
        None
    }

    fn find_free_inode(&self) -> Option<usize> {
        self.inodes.iter().position(|ino| ino.is_free())
    }

    fn used_inodes(&self) -> usize {
        self.inodes.iter().filter(|ino| !ino.is_free()).count()
    }

    fn has_children(&self, dir_path: &str) -> bool {
        self.inodes
            .iter()
            .any(|ino| !ino.is_free() && is_descendant_of(ino.path_str(), dir_path))
    }

    fn ensure_parent_dir(&self, rel_path: &str) -> Result<(), FsError> {
        let (parent, _) = parent_and_name(rel_path);
        if parent.is_empty() {
            return Ok(());
        }
        match self.find_inode(parent) {
            Some(idx) if self.inodes[idx].kind == KIND_DIR => Ok(()),
            Some(_) => Err(FsError::NotDirectory),
            None => Err(FsError::NotFound),
        }
    }

    fn free_chain(&mut self, mut cur: u16) -> Result<(), FsError> {
        while cur != FAT_EOF {
            let b = cur as usize;
            if b >= RRAM_BLOCK_COUNT {
                return Err(FsError::Corrupt);
            }
            cur = self.fat[b];
            self.fat[b] = FAT_FREE;
        }
        Ok(())
    }

    fn collect_block_chain(&self, inode_idx: usize) -> Result<Vec<u16>, FsError> {
        let ino = &self.inodes[inode_idx];
        let expected = blocks_for_size(ino.size);
        let mut out = Vec::new();
        out.try_reserve_exact(expected)
            .map_err(|_| FsError::NoSpace)?;
        let mut cur = ino.first_block;
        while cur != FAT_EOF {
            let idx = cur as usize;
            if idx >= RRAM_BLOCK_COUNT || out.len() >= RRAM_BLOCK_COUNT {
                return Err(FsError::Corrupt);
            }
            out.push(cur);
            cur = self.fat[idx];
        }
        if out.len() != expected {
            return Err(FsError::Corrupt);
        }
        Ok(out)
    }

    fn encode_into(&self, out: &mut [u8]) {
        debug_assert_eq!(out.len(), RRAM_META_SLOT_SIZE);
        out.fill(0);
        // Header (crc32 left zero until computed)
        out[0..4].copy_from_slice(&RRAM_FS_MAGIC);
        out[4..6].copy_from_slice(&RRAM_FS_VERSION.to_le_bytes());
        out[6..8].copy_from_slice(&0u16.to_le_bytes()); // flags
        out[8..16].copy_from_slice(&self.seq.to_le_bytes());
        // [16..20] crc32 = 0 for now
        out[20..22].copy_from_slice(&(RRAM_BLOCK_COUNT as u16).to_le_bytes());
        out[22..24].copy_from_slice(&(RRAM_MAX_INODES as u16).to_le_bytes());
        // [24..32] reserved = 0

        // FAT
        for (i, &entry) in self.fat.iter().enumerate() {
            let off = FAT_OFFSET + i * 2;
            out[off..off + 2].copy_from_slice(&entry.to_le_bytes());
        }

        // Inodes
        for (i, ino) in self.inodes.iter().enumerate() {
            let off = INODE_OFFSET + i * INODE_SIZE;
            if ino.is_free() {
                continue;
            }
            out[off..off + RRAM_MAX_PATH_LEN].copy_from_slice(&ino.path.buf);
            out[off + 64] = ino.path.len;
            out[off + 65] = ino.kind;
            out[off + 66..off + 68].copy_from_slice(&(ino.mode & POSIX_PERM_MASK).to_le_bytes());
            out[off + 68..off + 72].copy_from_slice(&ino.size.to_le_bytes());
            out[off + 72..off + 76].copy_from_slice(&ino.mtime.to_le_bytes());
            out[off + 76..off + 78].copy_from_slice(&ino.first_block.to_le_bytes());
            out[off + 78..off + 82].copy_from_slice(&ino.data_crc32.to_le_bytes());
        }

        let crc = crc32_update(0, out);
        out[16..20].copy_from_slice(&crc.to_le_bytes());
    }

    fn decode_and_validate_into(raw: &[u8], dst: &mut Self) -> Result<(), FsError> {
        if raw.len() != RRAM_META_SLOT_SIZE {
            return Err(FsError::Corrupt);
        }
        if raw[0..4] != RRAM_FS_MAGIC {
            return Err(FsError::Corrupt);
        }
        let version = read_le_u16(raw, 4);
        let flags = read_le_u16(raw, 6);
        let seq = read_le_u64(raw, 8);
        let stored_crc = read_le_u32(raw, 16);
        let block_count = read_le_u16(raw, 20);
        let inode_count = read_le_u16(raw, 22);
        if version != RRAM_FS_VERSION
            || flags != 0
            || seq == 0
            || block_count as usize != RRAM_BLOCK_COUNT
            || inode_count as usize != RRAM_MAX_INODES
            || raw[24..32] != [0u8; 8]
        {
            return Err(FsError::Corrupt);
        }

        // Verify full-slot CRC-32 with [16..20] zeroed.
        let crc = crc32_update(0, &raw[0..16]);
        let crc = crc32_update(crc, &[0u8; 4]);
        let crc = crc32_update(crc, &raw[20..RRAM_META_SLOT_SIZE]);
        if crc != stored_crc {
            return Err(FsError::Corrupt);
        }

        dst.reset_empty();
        dst.seq = seq;

        for i in 0..RRAM_BLOCK_COUNT {
            dst.fat[i] = read_le_u16(raw, FAT_OFFSET + i * 2);
        }

        for i in 0..RRAM_MAX_INODES {
            let off = INODE_OFFSET + i * INODE_SIZE;
            let kind = raw[off + 65];
            if kind == KIND_FREE {
                continue;
            }
            let path_len = raw[off + 64];
            if path_len as usize > RRAM_MAX_PATH_LEN {
                return Err(FsError::Corrupt);
            }
            let mut ino = Inode::EMPTY;
            ino.path.buf[..path_len as usize].copy_from_slice(&raw[off..off + path_len as usize]);
            ino.path.len = path_len;
            ino.kind = kind;
            ino.mode = read_le_u16(raw, off + 66) & POSIX_PERM_MASK;
            ino.size = read_le_u32(raw, off + 68);
            ino.mtime = read_le_u32(raw, off + 72);
            ino.first_block = read_le_u16(raw, off + 76);
            ino.data_crc32 = read_le_u32(raw, off + 78);
            dst.inodes[i] = ino;
        }

        dst.validate_invariants()
    }

    /// Defense-in-depth invariant check on an in-memory metadata snapshot before committing to RRAM.
    fn validate_invariants(&self) -> Result<(), FsError> {
        let mut visited_blocks = BlockBitmap::EMPTY;
        for (i, ino) in self.inodes.iter().enumerate() {
            if ino.is_free() {
                continue;
            }
            if ino.kind != KIND_FILE && ino.kind != KIND_DIR {
                return Err(FsError::Corrupt);
            }
            let path_len = ino.path.len as usize;
            if path_len == 0 || path_len > RRAM_MAX_PATH_LEN {
                return Err(FsError::Corrupt);
            }
            let path_str =
                core::str::from_utf8(&ino.path.buf[..path_len]).map_err(|_| FsError::Corrupt)?;
            if !validate_stored_rel_path(path_str, RRAM_MAX_PATH_LEN) {
                return Err(FsError::Corrupt);
            }
            for prev in &self.inodes[..i] {
                if !prev.is_free() && prev.path_str() == path_str {
                    return Err(FsError::Corrupt);
                }
            }
            self.ensure_parent_dir(path_str)
                .map_err(|_| FsError::Corrupt)?;
            if ino.kind == KIND_DIR {
                if ino.size != 0 || ino.first_block != FAT_EOF {
                    return Err(FsError::Corrupt);
                }
            } else {
                if ino.size as usize > RRAM_MAX_FILE_SIZE {
                    return Err(FsError::Corrupt);
                }
                let expected_blocks = blocks_for_size(ino.size);
                let mut walked = 0usize;
                let mut cur = ino.first_block;
                while cur != FAT_EOF {
                    let b = cur as usize;
                    if b >= RRAM_BLOCK_COUNT || visited_blocks.get(b) {
                        return Err(FsError::Corrupt);
                    }
                    visited_blocks.set(b);
                    walked += 1;
                    cur = self.fat[b];
                }
                if walked != expected_blocks {
                    return Err(FsError::Corrupt);
                }
            }
        }
        for b in 0..RRAM_BLOCK_COUNT {
            if !visited_blocks.get(b) && self.fat[b] != FAT_FREE {
                return Err(FsError::Corrupt);
            }
        }
        Ok(())
    }
}

/// Heap-allocated buffers for `BaoRramFs` so stack frames stay tiny (`< 1 KiB`) on RV32.
struct RramFsInner {
    committed: RramFsMeta,
    staging: RramFsMeta,
    scratch_slot: Vec<u8>,
}

impl Drop for RramFsInner {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.scratch_slot);
    }
}

impl RramFsInner {
    fn new_empty() -> Result<Self, FsError> {
        Ok(Self {
            committed: RramFsMeta::new_empty()?,
            staging: RramFsMeta::new_empty()?,
            scratch_slot: try_vec_filled(RRAM_META_SLOT_SIZE, 0)?,
        })
    }
}

/// Opaque handle returned by [`BaoRramFs::open`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RramHandle(u32);

/// Fallible single-element heap container (replaces infallible `Box::new` without `unsafe`).
struct FallibleBox<T>(Vec<T>);

impl<T> FallibleBox<T> {
    fn try_new(val: T) -> Result<Self, FsError> {
        let mut v = Vec::new();
        v.try_reserve_exact(1).map_err(|_| FsError::NoSpace)?;
        v.push(val);
        Ok(Self(v))
    }
}

impl<T> Deref for FallibleBox<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.0[0]
    }
}

impl<T> DerefMut for FallibleBox<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0[0]
    }
}

struct WriteTx {
    path: FixedPath,
    flags: OpenFlags,
    mode: u16,
    mtime: u32,
    size: u32,
    staged_blocks: Vec<u16>,
    owned_by_tx: Vec<bool>,
    cache_block_idx: Option<usize>,
    cache_buf: Vec<u8>,
    cache_dirty: bool,
    creates_new_inode: bool,
    dirty: bool,
}

impl Drop for WriteTx {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.cache_buf);
        self.path.zeroize();
    }
}

enum OpenHandleKind {
    ReadOnly(FixedPath),
    Write(FallibleBox<WriteTx>),
}

impl OpenHandleKind {
    fn path_str(&self) -> &str {
        match self {
            Self::ReadOnly(p) => p.as_str(),
            Self::Write(tx) => tx.path.as_str(),
        }
    }

    fn is_write(&self) -> bool {
        matches!(self, Self::Write(_))
    }
}

struct OpenSlot {
    id: u32,
    kind: OpenHandleKind,
}

/// Power-loss-safe Copy-on-Write in-RRAM filesystem backed by any `acme_min::FlashStorage`
/// (e.g. `bao1x_rram_vault::RramRegion<RRAM_FS_BASE, RRAM_FS_LEN, HardwareRram>`).
pub struct BaoRramFs<S: FlashStorage> {
    storage: S,
    inner: RramFsInner,
    active_slot: Option<ActiveSlot>,
    alloc_cursor: usize,
    reserved_blocks: BlockBitmap,
    open_handles: [Option<OpenSlot>; RRAM_MAX_OPEN_HANDLES],
    next_handle_id: u32,
}

#[inline]
fn read_le_u16(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes(buf[off..off + 2].try_into().unwrap())
}

#[inline]
fn read_le_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(buf[off..off + 4].try_into().unwrap())
}

#[inline]
fn read_le_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().unwrap())
}

#[inline]
fn slot_write_tx(slot: &Option<OpenSlot>) -> Result<&WriteTx, FsError> {
    match slot.as_ref() {
        Some(OpenSlot {
            kind: OpenHandleKind::Write(tx),
            ..
        }) => Ok(tx),
        _ => Err(FsError::InvalidHandle),
    }
}

#[inline]
fn slot_write_tx_mut(slot: &mut Option<OpenSlot>) -> Result<&mut WriteTx, FsError> {
    match slot.as_mut() {
        Some(OpenSlot {
            kind: OpenHandleKind::Write(tx),
            ..
        }) => Ok(tx),
        _ => Err(FsError::InvalidHandle),
    }
}

#[inline]
const fn blocks_for_size(size: u32) -> usize {
    if size == 0 {
        0
    } else {
        (size as usize).div_ceil(RRAM_BLOCK_SIZE)
    }
}

#[inline]
const fn block_byte_offset(block: u16) -> usize {
    RRAM_DATA_OFFSET + (block as usize) * RRAM_BLOCK_SIZE
}

impl<S: FlashStorage> BaoRramFs<S> {
    /// Mount `BaoRramFs` over `storage`.
    ///
    /// - Validates `storage.total_len() >= RRAM_FS_LEN`.
    /// - Reads & verifies Slot A and Slot B, selecting the valid slot with the highest `seq`.
    /// - If neither slot is valid (fresh/blank RRAM), initializes an empty filesystem in memory
    ///   with **zero RRAM writes**.
    pub fn mount(storage: S) -> Result<Self, FsError> {
        if storage.total_len() < RRAM_FS_LEN {
            return Err(FsError::NoSpace);
        }

        let mut inner = RramFsInner::new_empty()?;

        // Check Slot A
        storage
            .read(RRAM_SLOT_A_OFFSET, &mut inner.scratch_slot)
            .map_err(|_| FsError::Io)?;
        let a_ok = RramFsMeta::decode_and_validate_into(&inner.scratch_slot, &mut inner.committed)
            .is_ok();
        let seq_a = if a_ok { inner.committed.seq } else { 0 };

        // Check Slot B
        storage
            .read(RRAM_SLOT_B_OFFSET, &mut inner.scratch_slot)
            .map_err(|_| FsError::Io)?;
        let b_ok =
            RramFsMeta::decode_and_validate_into(&inner.scratch_slot, &mut inner.staging).is_ok();
        let seq_b = if b_ok { inner.staging.seq } else { 0 };
        zeroize_bytes(&mut inner.scratch_slot);

        let active_slot = match (a_ok, b_ok) {
            (true, true) => {
                if seq_b > seq_a {
                    core::mem::swap(&mut inner.committed, &mut inner.staging);
                    Some(ActiveSlot::B)
                } else {
                    Some(ActiveSlot::A)
                }
            }
            (true, false) => Some(ActiveSlot::A),
            (false, true) => {
                core::mem::swap(&mut inner.committed, &mut inner.staging);
                Some(ActiveSlot::B)
            }
            (false, false) => {
                inner.committed.reset_empty();
                None
            }
        };

        let alloc_cursor = ((inner.committed.seq as usize).wrapping_mul(17)) % RRAM_BLOCK_COUNT;

        Ok(Self {
            storage,
            inner,
            active_slot,
            alloc_cursor,
            reserved_blocks: BlockBitmap::EMPTY,
            open_handles: [None, None, None, None],
            next_handle_id: 1,
        })
    }

    /// Access the underlying `FlashStorage` (useful in tests for wear/fault inspection).
    pub fn storage(&self) -> &S {
        &self.storage
    }

    /// Mutable access to the underlying `FlashStorage` (useful in tests for fault injection).
    pub fn storage_mut(&mut self) -> &mut S {
        &mut self.storage
    }

    /// Consume `BaoRramFs` and return the underlying `FlashStorage`.
    pub fn into_storage(self) -> S {
        self.storage
    }

    /// Current committed metadata sequence number (`0` if blank/unwritten).
    pub fn seq(&self) -> u64 {
        self.inner.committed.seq
    }

    /// Number of free 512-byte data blocks available for new writes (accounting for open CoW tx).
    pub fn free_blocks(&self) -> usize {
        let mut count = 0;
        for b in 0..RRAM_BLOCK_COUNT {
            if self.inner.committed.fat[b] == FAT_FREE && !self.reserved_blocks.get(b) {
                count += 1;
            }
        }
        count
    }

    /// Number of committed free bytes (`free_blocks() * 512`).
    pub fn free_bytes(&self) -> usize {
        self.free_blocks() * RRAM_BLOCK_SIZE
    }

    /// Number of committed inodes (files + directories, excluding virtual root `/`).
    pub fn inode_count(&self) -> usize {
        self.inner.committed.used_inodes()
    }

    /// Number of currently open handles.
    pub fn open_handle_count(&self) -> usize {
        self.open_handles.iter().filter(|h| h.is_some()).count()
    }

    fn alloc_free_block(&mut self) -> Result<u16, FsError> {
        for step in 0..RRAM_BLOCK_COUNT {
            let idx = (self.alloc_cursor + step) % RRAM_BLOCK_COUNT;
            if self.inner.committed.fat[idx] == FAT_FREE && !self.reserved_blocks.get(idx) {
                self.reserved_blocks.set(idx);
                self.alloc_cursor = (idx + 1) % RRAM_BLOCK_COUNT;
                return Ok(idx as u16);
            }
        }
        Err(FsError::NoSpace)
    }

    fn release_tx_blocks(&mut self, tx: &WriteTx) {
        for (&blk, &owned) in tx.staged_blocks.iter().zip(tx.owned_by_tx.iter()) {
            if owned && (blk as usize) < RRAM_BLOCK_COUNT {
                self.reserved_blocks.clear(blk as usize);
            }
        }
    }

    fn has_open_write_for(&self, rel_path: &str) -> bool {
        self.open_handles.iter().any(|slot| match slot {
            Some(s) => s.kind.is_write() && s.kind.path_str() == rel_path,
            None => false,
        })
    }

    fn has_open_write_in_subtree(&self, dir_path: &str) -> bool {
        self.open_handles.iter().any(|slot| match slot {
            Some(s) if s.kind.is_write() => {
                let p = s.kind.path_str();
                p == dir_path || is_descendant_of(p, dir_path)
            }
            _ => false,
        })
    }

    fn pending_new_inode_count(&self) -> usize {
        self.open_handles
            .iter()
            .filter(|slot| match slot {
                Some(OpenSlot {
                    kind: OpenHandleKind::Write(tx),
                    ..
                }) => tx.creates_new_inode,
                _ => false,
            })
            .count()
    }

    fn alloc_handle_slot(&mut self, kind: OpenHandleKind) -> Result<RramHandle, FsError> {
        let slot_idx = self
            .open_handles
            .iter()
            .position(|s| s.is_none())
            .ok_or(FsError::TooManyHandles)?;
        let id = next_nonzero_id(&mut self.next_handle_id);
        self.open_handles[slot_idx] = Some(OpenSlot { id, kind });
        Ok(RramHandle(id))
    }

    fn find_handle_slot(&self, h: RramHandle) -> Option<usize> {
        self.open_handles
            .iter()
            .position(|s| matches!(s, Some(slot) if slot.id == h.0))
    }

    /// Commit `self.inner.staging` atomically to the inactive RRAM slot:
    /// 1. Validate all metadata invariants before touching RRAM.
    /// 2. Write body `[32..6144]` FIRST.
    /// 3. Write header `[0..32]` LAST.
    /// 4. Swap `committed` and `staging` only on full write success.
    fn commit_staging(&mut self) -> Result<(), FsError> {
        self.inner.staging.validate_invariants()?;

        let next_seq = self
            .inner
            .committed
            .seq
            .checked_add(1)
            .ok_or(FsError::Io)?;
        self.inner.staging.seq = next_seq;
        self.inner.staging.encode_into(&mut self.inner.scratch_slot);

        let (target_slot, target_offset) = match self.active_slot {
            Some(ActiveSlot::A) => (ActiveSlot::B, RRAM_SLOT_B_OFFSET),
            Some(ActiveSlot::B) | None => (ActiveSlot::A, RRAM_SLOT_A_OFFSET),
        };

        // Step 1: Write body [32..6144] FIRST.
        let write_res = self
            .storage
            .write(
                target_offset + HEADER_SIZE,
                &self.inner.scratch_slot[HEADER_SIZE..RRAM_META_SLOT_SIZE],
            )
            .and_then(|()| {
                // Step 2: Write 32-byte header [0..32] LAST (atomic commit point!).
                self.storage
                    .write(target_offset, &self.inner.scratch_slot[0..HEADER_SIZE])
            });
        zeroize_bytes(&mut self.inner.scratch_slot);
        write_res.map_err(|_| FsError::Io)?;

        // Step 3: Publish new committed state in memory.
        core::mem::swap(&mut self.inner.committed, &mut self.inner.staging);
        self.active_slot = Some(target_slot);
        Ok(())
    }

    /// Stat a file or directory (accepts raw or canonical path).
    pub fn stat(&self, path: &str) -> Result<FileStat, FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.stat_rel(&rel)
    }

    pub(crate) fn stat_rel(&self, rel: &str) -> Result<FileStat, FsError> {
        if rel.is_empty() {
            return Ok(FileStat::ROOT_DIR);
        }
        let idx = self
            .inner
            .committed
            .find_inode(rel)
            .ok_or(FsError::NotFound)?;
        self.inner.committed.inodes[idx]
            .to_stat()
            .ok_or(FsError::Corrupt)
    }

    /// List direct children of a directory (committed state).
    pub fn readdir(&self, path: &str) -> Result<Vec<DirEntry>, FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.readdir_rel(&rel)
    }

    pub(crate) fn readdir_rel(&self, rel: &str) -> Result<Vec<DirEntry>, FsError> {
        if !rel.is_empty() {
            let idx = self
                .inner
                .committed
                .find_inode(rel)
                .ok_or(FsError::NotFound)?;
            if self.inner.committed.inodes[idx].kind != KIND_DIR {
                return Err(FsError::NotDirectory);
            }
        }
        let mut entries = Vec::new();
        for ino in &self.inner.committed.inodes {
            if ino.is_free() {
                continue;
            }
            if let Some(child_name) = direct_child_name(ino.path_str(), rel) {
                let name = try_alloc_string(child_name)?;
                if let Some(stat) = ino.to_stat() {
                    entries.try_reserve(1).map_err(|_| FsError::NoSpace)?;
                    entries.push(DirEntry { name, stat });
                }
            }
        }
        sort_dir_entries(&mut entries);
        Ok(entries)
    }

    /// Read directly from a committed file at `offset` into `out` (zero extra RAM copy).
    pub fn read_committed(&self, path: &str, offset: u32, out: &mut [u8]) -> Result<usize, FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.read_committed_rel(&rel, offset, out)
    }

    pub(crate) fn read_committed_rel(
        &self,
        rel: &str,
        offset: u32,
        out: &mut [u8],
    ) -> Result<usize, FsError> {
        if rel.is_empty() {
            return Err(FsError::IsDirectory);
        }
        let idx = self
            .inner
            .committed
            .find_inode(rel)
            .ok_or(FsError::NotFound)?;
        let ino = &self.inner.committed.inodes[idx];
        if ino.kind != KIND_FILE {
            return Err(FsError::IsDirectory);
        }
        if offset >= ino.size || out.is_empty() {
            return Ok(0);
        }
        let to_read = ((ino.size - offset) as usize).min(out.len());
        let start_blk = (offset as usize) / RRAM_BLOCK_SIZE;
        let mut in_blk = (offset as usize) % RRAM_BLOCK_SIZE;

        // Walk FAT to `start_blk`
        let mut cur = ino.first_block;
        for _ in 0..start_blk {
            if cur == FAT_EOF || (cur as usize) >= RRAM_BLOCK_COUNT {
                return Err(FsError::Corrupt);
            }
            cur = self.inner.committed.fat[cur as usize];
        }

        let mut written = 0usize;
        while written < to_read {
            if cur == FAT_EOF || (cur as usize) >= RRAM_BLOCK_COUNT {
                return Err(FsError::Corrupt);
            }
            let take = (RRAM_BLOCK_SIZE - in_blk).min(to_read - written);
            let phys = block_byte_offset(cur) + in_blk;
            self.storage
                .read(phys, &mut out[written..written + take])
                .map_err(|_| FsError::Io)?;
            written += take;
            in_blk = 0;
            cur = self.inner.committed.fat[cur as usize];
        }

        Ok(written)
    }

    /// Open a file for reading or CoW writing.
    pub fn open(
        &mut self,
        path: &str,
        flags: OpenFlags,
        mode: u16,
        now_unix_s: u32,
    ) -> Result<RramHandle, FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.open_rel(&rel, flags, mode, now_unix_s)
    }

    pub(crate) fn open_rel(
        &mut self,
        rel: &str,
        flags: OpenFlags,
        mode: u16,
        now_unix_s: u32,
    ) -> Result<RramHandle, FsError> {
        if rel.is_empty() {
            return Err(FsError::IsDirectory);
        }
        if flags.truncate && !flags.write {
            return Err(FsError::PermissionDenied);
        }
        let is_write = flags.write || flags.append || flags.truncate || flags.create;

        let existing = self.inner.committed.find_inode(rel);
        if let Some(idx) = existing {
            if self.inner.committed.inodes[idx].kind == KIND_DIR {
                return Err(FsError::IsDirectory);
            }
            if flags.create && flags.exclusive {
                return Err(FsError::AlreadyExists);
            }
        } else if !flags.create {
            return Err(FsError::NotFound);
        } else {
            self.inner.committed.ensure_parent_dir(rel)?;
        }

        if !is_write {
            return self.alloc_handle_slot(OpenHandleKind::ReadOnly(FixedPath::from_str(rel)?));
        }

        // Write handle: disallow two concurrent write handles to the exact same path.
        if self.has_open_write_for(rel) {
            return Err(FsError::PermissionDenied);
        }

        let creates_new_inode = existing.is_none();
        if creates_new_inode
            && self.inner.committed.used_inodes() + self.pending_new_inode_count()
                >= RRAM_MAX_INODES
        {
            return Err(FsError::TooManyInodes);
        }

        let (staged_blocks, owned_by_tx, size, eff_mode, eff_mtime) =
            if let Some(idx) = existing {
                let ino = &self.inner.committed.inodes[idx];
                if flags.truncate {
                    (Vec::new(), Vec::new(), 0u32, ino.mode, now_unix_s)
                } else {
                    let blocks = self.inner.committed.collect_block_chain(idx)?;
                    let owned = try_vec_filled(blocks.len(), false)?;
                    (blocks, owned, ino.size, ino.mode, ino.mtime)
                }
            } else {
                let perm = if mode == 0 {
                    DEFAULT_FILE_MODE
                } else {
                    mode & POSIX_PERM_MASK
                };
                (Vec::new(), Vec::new(), 0u32, perm, now_unix_s)
            };

        if self.open_handles.iter().all(|s| s.is_some()) {
            return Err(FsError::TooManyHandles);
        }

        let cache_buf = try_vec_filled(RRAM_BLOCK_SIZE, 0)?;

        let tx = FallibleBox::try_new(WriteTx {
            path: FixedPath::from_str(rel)?,
            flags,
            mode: eff_mode,
            mtime: eff_mtime,
            size,
            staged_blocks,
            owned_by_tx,
            cache_block_idx: None,
            cache_buf,
            cache_dirty: false,
            creates_new_inode,
            dirty: creates_new_inode || flags.truncate,
        })?;

        self.alloc_handle_slot(OpenHandleKind::Write(tx))
    }

    /// Read from an open handle at `offset`.
    pub fn read_handle(&self, h: RramHandle, offset: u64, out: &mut [u8]) -> Result<usize, FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let slot = self.open_handles[slot_idx]
            .as_ref()
            .ok_or(FsError::InvalidHandle)?;

        match &slot.kind {
            OpenHandleKind::ReadOnly(_) => {
                if offset > u32::MAX as u64 {
                    return Ok(0);
                }
                self.read_committed_rel(slot.kind.path_str(), offset as u32, out)
            }
            OpenHandleKind::Write(tx) => {
                if !tx.flags.read {
                    return Err(FsError::PermissionDenied);
                }
                if offset >= tx.size as u64 || out.is_empty() {
                    return Ok(0);
                }
                let to_read = ((tx.size as u64 - offset) as usize).min(out.len());
                let mut cur = offset as usize;
                let mut written = 0usize;
                while written < to_read {
                    let blk_idx = cur / RRAM_BLOCK_SIZE;
                    let in_blk = cur % RRAM_BLOCK_SIZE;
                    let take = (RRAM_BLOCK_SIZE - in_blk).min(to_read - written);
                    if tx.cache_block_idx == Some(blk_idx) {
                        out[written..written + take]
                            .copy_from_slice(&tx.cache_buf[in_blk..in_blk + take]);
                    } else {
                        let phys_blk = *tx
                            .staged_blocks
                            .get(blk_idx)
                            .ok_or(FsError::Corrupt)?;
                        let phys = block_byte_offset(phys_blk) + in_blk;
                        self.storage
                            .read(phys, &mut out[written..written + take])
                            .map_err(|_| FsError::Io)?;
                    }
                    cur += take;
                    written += take;
                }
                Ok(written)
            }
        }
    }

    /// Flush `tx.cache_buf` to its tx-owned physical block if dirty.
    fn flush_tx_cache(storage: &mut S, tx: &mut WriteTx) -> Result<(), FsError> {
        if !tx.cache_dirty {
            return Ok(());
        }
        if let Some(blk_idx) = tx.cache_block_idx {
            let phys_blk = *tx
                .staged_blocks
                .get(blk_idx)
                .ok_or(FsError::Corrupt)?;
            debug_assert!(tx.owned_by_tx[blk_idx]);
            storage
                .write(block_byte_offset(phys_blk), &tx.cache_buf)
                .map_err(|_| FsError::Io)?;
        }
        tx.cache_dirty = false;
        Ok(())
    }

    /// Ensure `tx` has `blk_idx` loaded in `cache_buf` and backed by a newly allocated tx-owned
    /// physical block (CoW if inherited from committed snapshot).
    fn prepare_tx_block_for_write(
        &mut self,
        slot_idx: usize,
        blk_idx: usize,
        full_overwrite: bool,
    ) -> Result<(), FsError> {
        // Check if already cached and owned.
        {
            let tx = slot_write_tx(&self.open_handles[slot_idx])?;
            if tx.cache_block_idx == Some(blk_idx)
                && blk_idx < tx.owned_by_tx.len()
                && tx.owned_by_tx[blk_idx]
            {
                return Ok(());
            }
        }

        // Flush previous dirty cache block first.
        Self::flush_tx_cache(
            &mut self.storage,
            slot_write_tx_mut(&mut self.open_handles[slot_idx])?,
        )?;

        // Determine whether we need to allocate a new physical block (CoW or append).
        let (needs_alloc, existing_phys) = {
            let tx = slot_write_tx(&self.open_handles[slot_idx])?;
            if blk_idx < tx.staged_blocks.len() {
                (!tx.owned_by_tx[blk_idx], Some(tx.staged_blocks[blk_idx]))
            } else {
                (true, None)
            }
        };

        let new_phys = if needs_alloc {
            Some(self.alloc_free_block()?)
        } else {
            None
        };

        let Ok(tx) = slot_write_tx_mut(&mut self.open_handles[slot_idx]) else {
            if let Some(p) = new_phys {
                self.reserved_blocks.clear(p as usize);
            }
            return Err(FsError::InvalidHandle);
        };

        // Load cache buffer contents.
        if let Some(old_phys) = existing_phys {
            if full_overwrite {
                tx.cache_buf.fill(0);
            } else if let Err(_) = self
                .storage
                .read(block_byte_offset(old_phys), &mut tx.cache_buf)
            {
                if let Some(p) = new_phys {
                    self.reserved_blocks.clear(p as usize);
                }
                return Err(FsError::Io);
            }
        } else {
            tx.cache_buf.fill(0);
        }

        // Install newly allocated block into `staged_blocks`.
        if let Some(p) = new_phys {
            if blk_idx < tx.staged_blocks.len() {
                tx.staged_blocks[blk_idx] = p;
                tx.owned_by_tx[blk_idx] = true;
            } else {
                if tx.staged_blocks.try_reserve(1).is_err()
                    || tx.owned_by_tx.try_reserve(1).is_err()
                {
                    self.reserved_blocks.clear(p as usize);
                    return Err(FsError::NoSpace);
                }
                tx.staged_blocks.push(p);
                tx.owned_by_tx.push(true);
            }
        }

        tx.cache_block_idx = Some(blk_idx);
        Ok(())
    }

    /// Zero-extend `tx` from its current `size` up to `target_size`.
    ///
    /// Atomically pre-checks free blocks and rolls back any partially allocated blocks on error
    /// (including `FsError::Io`) so `tx.staged_blocks.len() == blocks_for_size(tx.size)` always
    /// holds.
    fn extend_tx_with_zeros(&mut self, slot_idx: usize, target_size: u32) -> Result<(), FsError> {
        let (cur_size, orig_blocks, needed_blocks, saved_tail) = {
            let tx = slot_write_tx(&self.open_handles[slot_idx])?;
            let cur_size = tx.size;
            if target_size <= cur_size {
                return Ok(());
            }
            let orig_blocks = blocks_for_size(cur_size);
            if tx.staged_blocks.len() != orig_blocks || tx.owned_by_tx.len() != orig_blocks {
                return Err(FsError::Corrupt);
            }
            let needed_blocks = blocks_for_size(target_size);
            let tail_in_blk = (cur_size as usize) % RRAM_BLOCK_SIZE;
            let saved_tail = if tail_in_blk != 0 {
                let tail_blk = (cur_size as usize) / RRAM_BLOCK_SIZE;
                if !tx.owned_by_tx[tail_blk] {
                    Some((tail_blk, tx.staged_blocks[tail_blk]))
                } else {
                    None
                }
            } else {
                None
            };
            (cur_size, orig_blocks, needed_blocks, saved_tail)
        };

        // Pre-check exact free block count BEFORE allocating or mutating anything!
        let new_blocks_needed = needed_blocks.saturating_sub(orig_blocks);
        let total_blocks_needed = new_blocks_needed + usize::from(saved_tail.is_some());
        if self.free_blocks() < total_blocks_needed {
            return Err(FsError::NoSpace);
        }

        // Pre-reserve Vec capacity fallibly BEFORE allocating any RRAM blocks.
        if new_blocks_needed > 0 {
            let tx = slot_write_tx_mut(&mut self.open_handles[slot_idx])?;
            tx.staged_blocks
                .try_reserve(new_blocks_needed)
                .map_err(|_| FsError::NoSpace)?;
            tx.owned_by_tx
                .try_reserve(new_blocks_needed)
                .map_err(|_| FsError::NoSpace)?;
        }

        if let Err(e) =
            self.extend_tx_with_zeros_inner(slot_idx, cur_size, target_size, orig_blocks, needed_blocks)
        {
            self.rollback_tx_extension(slot_idx, saved_tail);
            return Err(e);
        }
        Ok(())
    }

    fn extend_tx_with_zeros_inner(
        &mut self,
        slot_idx: usize,
        cur_size: u32,
        target_size: u32,
        orig_blocks: usize,
        needed_blocks: usize,
    ) -> Result<(), FsError> {
        // If the current tail sits inside a partial block, ensure the tail bytes are zeroed.
        let tail_in_blk = (cur_size as usize) % RRAM_BLOCK_SIZE;
        if tail_in_blk != 0 {
            let tail_blk = (cur_size as usize) / RRAM_BLOCK_SIZE;
            self.prepare_tx_block_for_write(slot_idx, tail_blk, false)?;
            let tx = slot_write_tx_mut(&mut self.open_handles[slot_idx])?;
            let end_in_blk = if (target_size as usize) / RRAM_BLOCK_SIZE == tail_blk {
                (target_size as usize) % RRAM_BLOCK_SIZE
            } else {
                RRAM_BLOCK_SIZE
            };
            let zero_end = if end_in_blk == 0 {
                RRAM_BLOCK_SIZE
            } else {
                end_in_blk
            };
            tx.cache_buf[tail_in_blk..zero_end].fill(0);
            tx.cache_dirty = true;
            if zero_end == RRAM_BLOCK_SIZE {
                Self::flush_tx_cache(&mut self.storage, tx)?;
            }
        }

        for blk_idx in orig_blocks..needed_blocks {
            self.prepare_tx_block_for_write(slot_idx, blk_idx, true)?;
            let tx = slot_write_tx_mut(&mut self.open_handles[slot_idx])?;
            tx.cache_dirty = true;
            // Skip flushing a partial final block so a subsequent write into it avoids extra wear.
            let is_partial_last =
                blk_idx + 1 == needed_blocks && (target_size as usize) % RRAM_BLOCK_SIZE != 0;
            if !is_partial_last {
                Self::flush_tx_cache(&mut self.storage, tx)?;
            }
        }

        let tx = slot_write_tx_mut(&mut self.open_handles[slot_idx])?;
        tx.size = target_size;
        tx.dirty = true;
        Ok(())
    }

    fn truncate_tx_staged_blocks(
        reserved: &mut BlockBitmap,
        tx: &mut WriteTx,
        keep_blocks: usize,
    ) {
        while tx.staged_blocks.len() > keep_blocks {
            let blk = tx.staged_blocks.pop().unwrap();
            let owned = tx.owned_by_tx.pop().unwrap();
            if owned && (blk as usize) < RRAM_BLOCK_COUNT {
                reserved.clear(blk as usize);
            }
        }
    }

    fn rollback_tx_extension(&mut self, slot_idx: usize, saved_tail: Option<(usize, u16)>) {
        let Ok(tx) = slot_write_tx_mut(&mut self.open_handles[slot_idx]) else {
            return;
        };
        let keep_blocks = blocks_for_size(tx.size);
        Self::truncate_tx_staged_blocks(&mut self.reserved_blocks, tx, keep_blocks);
        if let Some(cached) = tx.cache_block_idx
            && cached >= keep_blocks
        {
            tx.cache_block_idx = None;
            tx.cache_dirty = false;
        }
        if let Some((tail_blk, old_phys)) = saved_tail
            && tail_blk < tx.staged_blocks.len()
            && tx.owned_by_tx[tail_blk]
        {
            let cow_phys = tx.staged_blocks[tail_blk];
            tx.staged_blocks[tail_blk] = old_phys;
            tx.owned_by_tx[tail_blk] = false;
            if (cow_phys as usize) < RRAM_BLOCK_COUNT {
                self.reserved_blocks.clear(cow_phys as usize);
            }
            if tx.cache_block_idx == Some(tail_blk) {
                tx.cache_block_idx = None;
                tx.cache_dirty = false;
            }
        }
    }

    /// Stream bytes into an open CoW write handle at `offset`.
    ///
    /// Buffers into a single 512 B block cache and flushes aligned 512 B blocks straight to
    /// newly allocated `FAT_FREE` RRAM blocks without modifying any committed block.
    pub fn write_handle(
        &mut self,
        h: RramHandle,
        offset: u64,
        data: &[u8],
        now_unix_s: u32,
    ) -> Result<(), FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;

        let (eff_offset, cur_size) = {
            let tx = slot_write_tx(&self.open_handles[slot_idx])
                .map_err(|_| FsError::PermissionDenied)?;
            if !tx.flags.write && !tx.flags.append {
                return Err(FsError::PermissionDenied);
            }
            let eff = if tx.flags.append { tx.size as u64 } else { offset };
            (eff, tx.size as u64)
        };

        let end_off = eff_offset
            .checked_add(data.len() as u64)
            .ok_or(FsError::NoSpace)?;
        if end_off > RRAM_MAX_FILE_SIZE as u64 {
            return Err(FsError::NoSpace);
        }

        if data.is_empty() {
            if let Ok(tx) = slot_write_tx_mut(&mut self.open_handles[slot_idx]) {
                tx.mtime = now_unix_s;
            }
            return Ok(());
        }

        // Handle sparse gap before `eff_offset`.
        if eff_offset > cur_size {
            self.extend_tx_with_zeros(slot_idx, eff_offset as u32)?;
        }

        let mut cur_off = eff_offset as usize;
        let mut rem = data;
        while !rem.is_empty() {
            let blk_idx = cur_off / RRAM_BLOCK_SIZE;
            let in_blk = cur_off % RRAM_BLOCK_SIZE;
            let take = (RRAM_BLOCK_SIZE - in_blk).min(rem.len());
            let full_overwrite = in_blk == 0 && take == RRAM_BLOCK_SIZE;

            self.prepare_tx_block_for_write(slot_idx, blk_idx, full_overwrite)?;

            let tx = slot_write_tx_mut(&mut self.open_handles[slot_idx])?;
            tx.cache_buf[in_blk..in_blk + take].copy_from_slice(&rem[..take]);
            tx.cache_dirty = true;
            tx.dirty = true;
            cur_off += take;
            if (cur_off as u32) > tx.size {
                tx.size = cur_off as u32;
            }
            tx.mtime = now_unix_s;

            // Flush immediately once a full 512 B block is filled.
            if in_blk + take == RRAM_BLOCK_SIZE {
                Self::flush_tx_cache(&mut self.storage, tx)?;
            }

            rem = &rem[take..];
        }

        Ok(())
    }

    /// Stat an open handle (returns staged size/mode/mtime for write handles).
    pub fn fstat(&self, h: RramHandle) -> Result<FileStat, FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let slot = self.open_handles[slot_idx]
            .as_ref()
            .ok_or(FsError::InvalidHandle)?;
        match &slot.kind {
            OpenHandleKind::ReadOnly(_) => self.stat_rel(slot.kind.path_str()),
            OpenHandleKind::Write(tx) => Ok(FileStat {
                kind: FileKind::File,
                size: tx.size,
                mode: tx.mode & POSIX_PERM_MASK,
                mtime: tx.mtime,
                crc32: 0,
            }),
        }
    }

    /// Update attributes on an open handle.
    pub fn fsetstat(&mut self, h: RramHandle, attr: SetAttr) -> Result<(), FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let is_ro = matches!(
            self.open_handles[slot_idx].as_ref(),
            Some(OpenSlot {
                kind: OpenHandleKind::ReadOnly(_),
                ..
            })
        );
        if is_ro {
            let slot = self.open_handles[slot_idx]
                .as_ref()
                .ok_or(FsError::InvalidHandle)?;
            let path = try_alloc_string(slot.kind.path_str())?;
            return self.setstat_rel(&path, attr);
        }

        if let Some(new_size) = attr.size {
            if new_size as usize > RRAM_MAX_FILE_SIZE {
                return Err(FsError::NoSpace);
            }
            let cur_size = slot_write_tx(&self.open_handles[slot_idx])?.size;
            if new_size > cur_size {
                self.extend_tx_with_zeros(slot_idx, new_size)?;
            } else if new_size < cur_size {
                let needed = blocks_for_size(new_size);
                let tx = slot_write_tx_mut(&mut self.open_handles[slot_idx])?;
                if let Some(cached) = tx.cache_block_idx {
                    if cached >= needed {
                        tx.cache_block_idx = None;
                        tx.cache_dirty = false;
                    } else if cached + 1 == needed && (new_size as usize) % RRAM_BLOCK_SIZE != 0 {
                        let tail = (new_size as usize) % RRAM_BLOCK_SIZE;
                        tx.cache_buf[tail..].fill(0);
                        tx.cache_dirty = true;
                    }
                }
                Self::truncate_tx_staged_blocks(&mut self.reserved_blocks, tx, needed);
                tx.size = new_size;
                tx.dirty = true;
            }
        }

        if let Ok(tx) = slot_write_tx_mut(&mut self.open_handles[slot_idx]) {
            if let Some(m) = attr.mode {
                tx.mode = m & POSIX_PERM_MASK;
                tx.dirty = true;
            }
            if let Some(t) = attr.mtime {
                tx.mtime = t;
                tx.dirty = true;
            }
        }

        Ok(())
    }

    /// Close an open handle. For write handles, flushes any pending 512 B block, computes
    /// `data_crc32`, and atomically commits the new A/B metadata snapshot!
    pub fn close(&mut self, h: RramHandle, now_unix_s: u32) -> Result<(), FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let slot = self.open_handles[slot_idx]
            .take()
            .ok_or(FsError::InvalidHandle)?;

        let mut tx = match slot.kind {
            OpenHandleKind::ReadOnly(_) => return Ok(()),
            OpenHandleKind::Write(tx) => tx,
        };

        let result = self.commit_write_tx(&mut tx, now_unix_s);
        // Always release tx-owned block reservations (either now committed in FAT or rolled back).
        self.release_tx_blocks(&tx);
        result
    }

    fn commit_write_tx(&mut self, tx: &mut WriteTx, now_unix_s: u32) -> Result<(), FsError> {
        // Defense-in-depth: never commit a transaction whose staged block list disagrees with size.
        if tx.staged_blocks.len() != blocks_for_size(tx.size)
            || tx.owned_by_tx.len() != tx.staged_blocks.len()
        {
            return Err(FsError::Corrupt);
        }

        // No-op write-mode open: skip flushing and metadata commit (zero RRAM wear).
        if !tx.dirty {
            return Ok(());
        }

        // Zero-pad tail bytes of cached final block before flushing so storage is deterministic.
        if let Some(cached) = tx.cache_block_idx {
            let needed = blocks_for_size(tx.size);
            if needed > 0 && cached + 1 == needed {
                let tail = (tx.size as usize) % RRAM_BLOCK_SIZE;
                if tail != 0 {
                    tx.cache_buf[tail..].fill(0);
                }
            }
        }
        Self::flush_tx_cache(&mut self.storage, tx)?;

        // Compute file CRC-32 by streaming staged blocks (reusing scratch_slot).
        let data_crc32 = self.compute_blocks_crc(&tx.staged_blocks, tx.size)?;

        // Build candidate metadata in `self.inner.staging`.
        self.inner.staging.copy_from(&self.inner.committed);

        let rel = tx.path.as_str();
        // Verify parent dir still exists and is a directory.
        self.inner.staging.ensure_parent_dir(rel)?;

        let target_inode_idx = match self.inner.staging.find_inode(rel) {
            Some(idx) => {
                if self.inner.staging.inodes[idx].kind != KIND_FILE {
                    return Err(FsError::IsDirectory);
                }
                // Free old blocks of this inode in `staging.fat` first (we'll relink `staged_blocks` below).
                let old_first = self.inner.staging.inodes[idx].first_block;
                self.inner.staging.free_chain(old_first)?;
                idx
            }
            None => self
                .inner
                .staging
                .find_free_inode()
                .ok_or(FsError::TooManyInodes)?,
        };

        // Link `tx.staged_blocks` in `staging.fat`.
        let first_block = if tx.staged_blocks.is_empty() {
            FAT_EOF
        } else {
            for w in tx.staged_blocks.windows(2) {
                self.inner.staging.fat[w[0] as usize] = w[1];
            }
            let last = *tx.staged_blocks.last().unwrap();
            self.inner.staging.fat[last as usize] = FAT_EOF;
            tx.staged_blocks[0]
        };

        let mut ino = Inode::EMPTY;
        ino.set_path(rel)?;
        ino.kind = KIND_FILE;
        ino.mode = tx.mode & POSIX_PERM_MASK;
        ino.size = tx.size;
        ino.mtime = if tx.mtime != 0 { tx.mtime } else { now_unix_s };
        ino.first_block = first_block;
        ino.data_crc32 = data_crc32;
        self.inner.staging.inodes[target_inode_idx] = ino;

        self.commit_staging()
    }

    fn compute_blocks_crc(&mut self, blocks: &[u16], size: u32) -> Result<u32, FsError> {
        let mut crc = 0u32;
        let mut remaining = size as usize;
        let buf = &mut self.inner.scratch_slot[..RRAM_BLOCK_SIZE];
        let mut res = Ok(());
        for &blk in blocks {
            if remaining == 0 {
                break;
            }
            let take = remaining.min(RRAM_BLOCK_SIZE);
            if self
                .storage
                .read(block_byte_offset(blk), &mut buf[..take])
                .is_err()
            {
                res = Err(FsError::Io);
                break;
            }
            crc = crc32_update(crc, &buf[..take]);
            remaining -= take;
        }
        zeroize_bytes(buf);
        res?;
        Ok(crc)
    }

    /// Abort an open handle without committing any metadata changes (safe on session disconnect).
    pub fn abort(&mut self, h: RramHandle) {
        if let Some(slot_idx) = self.find_handle_slot(h)
            && let Some(slot) = self.open_handles[slot_idx].take()
            && let OpenHandleKind::Write(tx) = slot.kind
        {
            self.release_tx_blocks(&tx);
            zeroize_bytes(&mut self.inner.scratch_slot);
            // Dropping `tx` zeroizes `tx.cache_buf` and `tx.path` via `Drop`.
        }
    }

    /// Create a directory atomically.
    pub fn mkdir(&mut self, path: &str, mode: u16, now_unix_s: u32) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.mkdir_rel(&rel, mode, now_unix_s)
    }

    pub(crate) fn mkdir_rel(
        &mut self,
        rel: &str,
        mode: u16,
        now_unix_s: u32,
    ) -> Result<(), FsError> {
        if rel.is_empty() {
            return Err(FsError::AlreadyExists);
        }
        if self.inner.committed.find_inode(rel).is_some() {
            return Err(FsError::AlreadyExists);
        }
        if self.has_open_write_for(rel) {
            return Err(FsError::PermissionDenied);
        }
        self.inner.committed.ensure_parent_dir(rel)?;
        if self.inner.committed.used_inodes() + self.pending_new_inode_count() >= RRAM_MAX_INODES {
            return Err(FsError::TooManyInodes);
        }

        self.inner.staging.copy_from(&self.inner.committed);
        let free_idx = self
            .inner
            .staging
            .find_free_inode()
            .ok_or(FsError::TooManyInodes)?;
        let mut ino = Inode::EMPTY;
        ino.set_path(rel)?;
        ino.kind = KIND_DIR;
        ino.mode = if mode == 0 {
            DEFAULT_DIR_MODE
        } else {
            mode & POSIX_PERM_MASK
        };
        ino.size = 0;
        ino.mtime = now_unix_s;
        ino.first_block = FAT_EOF;
        ino.data_crc32 = 0;
        self.inner.staging.inodes[free_idx] = ino;

        self.commit_staging()
    }

    /// Remove a regular file atomically.
    pub fn remove(&mut self, path: &str) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.remove_rel(&rel)
    }

    pub(crate) fn remove_rel(&mut self, rel: &str) -> Result<(), FsError> {
        if rel.is_empty() {
            return Err(FsError::IsDirectory);
        }
        if self.has_open_write_for(rel) {
            return Err(FsError::PermissionDenied);
        }
        let idx = self
            .inner
            .committed
            .find_inode(rel)
            .ok_or(FsError::NotFound)?;
        if self.inner.committed.inodes[idx].kind != KIND_FILE {
            return Err(FsError::IsDirectory);
        }

        self.inner.staging.copy_from(&self.inner.committed);
        let first = self.inner.staging.inodes[idx].first_block;
        self.inner.staging.free_chain(first)?;
        self.inner.staging.inodes[idx] = Inode::EMPTY;

        self.commit_staging()
    }

    /// Remove an empty directory atomically.
    pub fn rmdir(&mut self, path: &str) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.rmdir_rel(&rel)
    }

    pub(crate) fn rmdir_rel(&mut self, rel: &str) -> Result<(), FsError> {
        if rel.is_empty() {
            return Err(FsError::PermissionDenied);
        }
        let idx = self
            .inner
            .committed
            .find_inode(rel)
            .ok_or(FsError::NotFound)?;
        if self.inner.committed.inodes[idx].kind != KIND_DIR {
            return Err(FsError::NotDirectory);
        }
        if self.inner.committed.has_children(rel) || self.has_open_write_in_subtree(rel) {
            return Err(FsError::NotEmpty);
        }

        self.inner.staging.copy_from(&self.inner.committed);
        self.inner.staging.inodes[idx] = Inode::EMPTY;
        self.commit_staging()
    }

    /// Rename a file or directory (including its descendants) atomically.
    ///
    /// Follows SFTP v3 semantics: fails with `AlreadyExists` if `new_path` already exists.
    pub fn rename(&mut self, old_path: &str, new_path: &str) -> Result<(), FsError> {
        let old_rel = canonicalize_path(old_path, RRAM_MAX_PATH_LEN)?;
        let new_rel = canonicalize_path(new_path, RRAM_MAX_PATH_LEN)?;
        self.rename_rel(&old_rel, &new_rel)
    }

    pub(crate) fn rename_rel(&mut self, old_rel: &str, new_rel: &str) -> Result<(), FsError> {
        if old_rel.is_empty() || new_rel.is_empty() {
            return Err(FsError::PermissionDenied);
        }
        if old_rel == new_rel {
            // Confirm it exists.
            if self.inner.committed.find_inode(old_rel).is_none() {
                return Err(FsError::NotFound);
            }
            return Ok(());
        }
        if self.has_open_write_in_subtree(old_rel) || self.has_open_write_for(new_rel) {
            return Err(FsError::PermissionDenied);
        }
        let idx = self
            .inner
            .committed
            .find_inode(old_rel)
            .ok_or(FsError::NotFound)?;
        if self.inner.committed.find_inode(new_rel).is_some() {
            return Err(FsError::AlreadyExists);
        }
        if is_descendant_of(new_rel, old_rel) {
            return Err(FsError::InvalidPath);
        }
        self.inner.committed.ensure_parent_dir(new_rel)?;

        self.inner.staging.copy_from(&self.inner.committed);
        let is_dir = self.inner.staging.inodes[idx].kind == KIND_DIR;

        // First validate all descendant renamed lengths before mutating.
        if is_dir {
            for ino in &self.inner.staging.inodes {
                if !ino.is_free() && is_descendant_of(ino.path_str(), old_rel) {
                    let suffix_len = ino.path.len as usize - old_rel.len();
                    if new_rel.len() + suffix_len > RRAM_MAX_PATH_LEN {
                        return Err(FsError::NameTooLong);
                    }
                }
            }
        }

        self.inner.staging.inodes[idx].set_path(new_rel)?;

        if is_dir {
            let mut tmp = [0u8; RRAM_MAX_PATH_LEN];
            for ino in &mut self.inner.staging.inodes {
                if !ino.is_free() && is_descendant_of(ino.path_str(), old_rel) {
                    let old_len = ino.path.len as usize;
                    let suffix_len = old_len - old_rel.len();
                    let new_len = new_rel.len() + suffix_len;
                    tmp[..new_rel.len()].copy_from_slice(new_rel.as_bytes());
                    tmp[new_rel.len()..new_len]
                        .copy_from_slice(&ino.path.buf[old_rel.len()..old_len]);
                    ino.path = FixedPath::EMPTY;
                    ino.path.buf[..new_len].copy_from_slice(&tmp[..new_len]);
                    ino.path.len = new_len as u8;
                }
            }
        }

        self.commit_staging()
    }

    /// Update mode, mtime, and/or file size atomically.
    pub fn setstat(&mut self, path: &str, attr: SetAttr) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RRAM_MAX_PATH_LEN)?;
        self.setstat_rel(&rel, attr)
    }

    pub(crate) fn setstat_rel(&mut self, rel: &str, attr: SetAttr) -> Result<(), FsError> {
        if rel.is_empty() {
            return Ok(());
        }
        if self.has_open_write_for(rel) {
            return Err(FsError::PermissionDenied);
        }
        let idx = self
            .inner
            .committed
            .find_inode(rel)
            .ok_or(FsError::NotFound)?;

        if let Some(new_size) = attr.size {
            if self.inner.committed.inodes[idx].kind != KIND_FILE {
                return Err(FsError::IsDirectory);
            }
            if new_size as usize > RRAM_MAX_FILE_SIZE {
                return Err(FsError::NoSpace);
            }
            if new_size != self.inner.committed.inodes[idx].size {
                // Use CoW write transaction so resize is 100% power-loss atomic!
                let mtime = attr.mtime.unwrap_or(self.inner.committed.inodes[idx].mtime);
                let h = self.open_rel(
                    rel,
                    OpenFlags {
                        read: true,
                        write: true,
                        ..OpenFlags::default()
                    },
                    self.inner.committed.inodes[idx].mode,
                    mtime,
                )?;
                if let Err(e) = self.fsetstat(h, attr) {
                    self.abort(h);
                    return Err(e);
                }
                return self.close(h, mtime);
            }
        }

        let cur = &self.inner.committed.inodes[idx];
        let new_mode = attr.mode.map(|m| m & POSIX_PERM_MASK);
        let mode_changed = new_mode.is_some_and(|m| m != (cur.mode & POSIX_PERM_MASK));
        let mtime_changed = attr.mtime.is_some_and(|t| t != cur.mtime);
        if !mode_changed && !mtime_changed {
            return Ok(());
        }

        self.inner.staging.copy_from(&self.inner.committed);
        if let Some(m) = new_mode {
            self.inner.staging.inodes[idx].mode = m;
        }
        if let Some(t) = attr.mtime {
            self.inner.staging.inodes[idx].mtime = t;
        }
        self.commit_staging()
    }

    /// Convenience helper: atomically write/replace an entire file in one call.
    pub fn write_file_atomic(
        &mut self,
        path: &str,
        data: &[u8],
        mode: u16,
        now_unix_s: u32,
    ) -> Result<(), FsError> {
        let h = self.open(path, OpenFlags::write_create_truncate(), mode, now_unix_s)?;
        if let Err(e) = self.write_handle(h, 0, data, now_unix_s) {
            self.abort(h);
            return Err(e);
        }
        self.close(h, now_unix_s)
    }

    /// Convenience helper: read an entire committed file into a `Vec<u8>`.
    pub fn read_file_to_vec(&self, path: &str) -> Result<Vec<u8>, FsError> {
        let st = self.stat(path)?;
        if st.kind != FileKind::File {
            return Err(FsError::IsDirectory);
        }
        let mut out = try_vec_filled(st.size as usize, 0)?;
        let n = self.read_committed(path, 0, &mut out)?;
        out.truncate(n);
        Ok(out)
    }
}
