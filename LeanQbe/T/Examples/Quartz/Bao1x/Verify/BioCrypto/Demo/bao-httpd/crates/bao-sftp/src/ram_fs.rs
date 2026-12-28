//! Bounded ephemeral in-SRAM filesystem (`BaoRamFs`) backing `/tmp/`.
//!
//! # Memory Safety & OOM Guarantees
//! - Enforces a strict configurable byte cap (`DEFAULT_RAM_FS_CAP = 64 KiB`) and inode cap
//!   (`RAM_FS_MAX_INODES = 64`).
//! - Uses fallible allocations (`try_reserve` / `try_reserve_exact`) for every `Vec` and `String`
//!   growth so hitting the cap (or allocator exhaustion) returns `Err(FsError::NoSpace)` and
//!   can **never** panic or OOM the HTTPS server.

use alloc::string::String;
use alloc::vec::Vec;
use core::cell::Cell;

use crate::error::{
    DEFAULT_DIR_MODE, DEFAULT_FILE_MODE, DirEntry, FileKind, FileStat, FsError, OpenFlags,
    POSIX_PERM_MASK, SetAttr, next_nonzero_id, sort_dir_entries, try_alloc_string, zeroize_bytes,
};
use crate::path::{
    MAX_PATH_LEN, canonicalize_path, direct_child_name, is_descendant_of, parent_and_name,
};
use crate::rram_fs::crc32_update;

/// Default maximum total file payload bytes stored in `/tmp/` (`64 KiB`).
pub const DEFAULT_RAM_FS_CAP: usize = 64 * 1024;

/// Maximum number of files + subdirectories inside `/tmp/`.
pub const RAM_FS_MAX_INODES: usize = 64;

/// Maximum relative path byte length inside `/tmp/`.
pub const RAM_FS_MAX_PATH_LEN: usize = MAX_PATH_LEN;

/// Maximum concurrent open `/tmp/` file handles.
pub const RAM_FS_MAX_OPEN_HANDLES: usize = 4;

/// Allocation growth granularity to avoid per-chunk realloc churn while staying within `max_bytes`.
const ALLOC_GRANULARITY: usize = 512;

struct RamEntry {
    path: String,
    kind: FileKind,
    mode: u16,
    mtime: u32,
    data: Vec<u8>,
    crc32: Cell<u32>,
    crc_dirty: Cell<bool>,
}

impl Drop for RamEntry {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.data);
    }
}

impl RamEntry {
    fn current_crc32(&self) -> u32 {
        if self.crc_dirty.get() {
            let c = crc32_update(0, &self.data);
            self.crc32.set(c);
            self.crc_dirty.set(false);
            c
        } else {
            self.crc32.get()
        }
    }

    fn to_stat(&self) -> FileStat {
        FileStat {
            kind: self.kind,
            size: self.data.len() as u32,
            mode: self.mode & POSIX_PERM_MASK,
            mtime: self.mtime,
            crc32: self.current_crc32(),
        }
    }
}

/// Opaque handle returned by [`BaoRamFs::open`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RamHandle(u32);

struct OpenRamSlot {
    id: u32,
    path: String,
    flags: OpenFlags,
}

/// Ephemeral in-SRAM filesystem with strict byte-cap accounting and fallible allocations.
pub struct BaoRamFs {
    max_bytes: usize,
    used_bytes: usize,
    used_capacity: usize,
    entries: Vec<RamEntry>,
    open_handles: [Option<OpenRamSlot>; RAM_FS_MAX_OPEN_HANDLES],
    next_handle_id: u32,
}

impl BaoRamFs {
    /// Construct an empty `BaoRamFs` with the given strict payload byte cap.
    pub fn new(max_bytes: usize) -> Self {
        Self {
            max_bytes,
            used_bytes: 0,
            used_capacity: 0,
            entries: Vec::new(),
            open_handles: [None, None, None, None],
            next_handle_id: 1,
        }
    }

    /// Construct an empty `BaoRamFs` using [`DEFAULT_RAM_FS_CAP`] (`64 KiB`).
    pub fn new_default() -> Self {
        Self::new(DEFAULT_RAM_FS_CAP)
    }

    /// Configured maximum payload byte cap.
    pub fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    /// Current total payload bytes stored across all files in `/tmp/`.
    pub fn used_bytes(&self) -> usize {
        self.used_bytes
    }

    /// Current total allocated `Vec<u8>` backing capacity across all files in `/tmp/`.
    pub fn used_capacity(&self) -> usize {
        self.used_capacity
    }

    /// Remaining byte budget (`max_bytes - used_bytes`).
    pub fn free_bytes(&self) -> usize {
        self.max_bytes.saturating_sub(self.used_bytes)
    }

    /// Number of files + directories stored in `/tmp/`.
    pub fn inode_count(&self) -> usize {
        self.entries.len()
    }

    /// Number of currently open handles.
    pub fn open_handle_count(&self) -> usize {
        self.open_handles.iter().filter(|h| h.is_some()).count()
    }

    fn find_entry(&self, rel: &str) -> Option<usize> {
        self.entries.iter().position(|e| e.path == rel)
    }

    fn ensure_parent_dir(&self, rel: &str) -> Result<(), FsError> {
        let (parent, _) = parent_and_name(rel);
        if parent.is_empty() {
            return Ok(());
        }
        match self.find_entry(parent) {
            Some(idx) if self.entries[idx].kind == FileKind::Directory => Ok(()),
            Some(_) => Err(FsError::NotDirectory),
            None => Err(FsError::NotFound),
        }
    }

    fn has_children(&self, dir_rel: &str) -> bool {
        self.entries
            .iter()
            .any(|e| is_descendant_of(&e.path, dir_rel))
    }

    fn has_open_handle_for(&self, rel: &str) -> bool {
        self.open_handles
            .iter()
            .any(|s| matches!(s, Some(slot) if slot.path == rel))
    }

    fn has_open_handle_in_subtree(&self, dir_rel: &str) -> bool {
        self.open_handles.iter().any(|s| match s {
            Some(slot) => slot.path == dir_rel || is_descendant_of(&slot.path, dir_rel),
            None => false,
        })
    }

    fn shrink_entry_slack(&mut self, idx: usize) {
        let cap_before = self.entries[idx].data.capacity();
        if cap_before > self.entries[idx].data.len() {
            self.entries[idx].data.shrink_to_fit();
            let cap_after = self.entries[idx].data.capacity();
            self.used_capacity = self.used_capacity.saturating_sub(cap_before) + cap_after;
        }
    }

    /// Reclaim over-allocated `Vec` slack capacity on all entries other than `skip_idx`.
    fn reclaim_slack_except(&mut self, skip_idx: usize) {
        for i in 0..self.entries.len() {
            if i != skip_idx {
                self.shrink_entry_slack(i);
            }
        }
    }

    /// Resize `entries[idx].data` to `new_len` with strict capacity & byte-cap enforcement and
    /// fallible `try_reserve_exact`.
    fn resize_entry_data(&mut self, idx: usize, new_len: usize) -> Result<(), FsError> {
        let old_len = self.entries[idx].data.len();
        if new_len == old_len {
            return Ok(());
        }
        if new_len > old_len {
            let delta = new_len - old_len;
            let other_bytes = self.used_bytes - old_len;
            let new_total = other_bytes
                .checked_add(new_len)
                .ok_or(FsError::NoSpace)?;
            if new_total > self.max_bytes {
                return Err(FsError::NoSpace);
            }
            let old_cap = self.entries[idx].data.capacity();
            if new_len > old_cap {
                let mut other_cap = self.used_capacity.saturating_sub(old_cap);
                if new_len > self.max_bytes.saturating_sub(other_cap) {
                    self.reclaim_slack_except(idx);
                    other_cap = self.used_capacity.saturating_sub(old_cap);
                }
                let max_for_file = self.max_bytes.saturating_sub(other_cap);
                if new_len > max_for_file {
                    return Err(FsError::NoSpace);
                }
                // Grow in bounded 512 B steps, never exceeding remaining capacity budget.
                let rounded = new_len
                    .checked_add(ALLOC_GRANULARITY - 1)
                    .map(|v| (v / ALLOC_GRANULARITY) * ALLOC_GRANULARITY)
                    .unwrap_or(new_len)
                    .min(max_for_file);
                let target_cap = rounded.max(new_len);
                let data = &mut self.entries[idx].data;
                let additional = target_cap.saturating_sub(data.len());
                data.try_reserve_exact(additional)
                    .map_err(|_| FsError::NoSpace)?;
                let cap_after = data.capacity();
                self.used_capacity = self.used_capacity.saturating_sub(old_cap) + cap_after;
            }
            self.entries[idx].data.resize(new_len, 0);
            self.used_bytes += delta;
        } else {
            let delta = old_len - new_len;
            let cap_before = self.entries[idx].data.capacity();
            let data = &mut self.entries[idx].data;
            zeroize_bytes(&mut data[new_len..old_len]);
            data.truncate(new_len);
            data.shrink_to_fit();
            let cap_after = data.capacity();
            self.used_capacity = self.used_capacity.saturating_sub(cap_before) + cap_after;
            self.used_bytes -= delta;
        }
        Ok(())
    }

    fn find_handle_slot(&self, h: RamHandle) -> Option<usize> {
        self.open_handles
            .iter()
            .position(|s| matches!(s, Some(slot) if slot.id == h.0))
    }

    /// Stat a path inside `/tmp/`.
    pub fn stat(&self, path: &str) -> Result<FileStat, FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
        self.stat_rel(&rel)
    }

    pub(crate) fn stat_rel(&self, rel: &str) -> Result<FileStat, FsError> {
        if rel.is_empty() {
            return Ok(FileStat::ROOT_DIR);
        }
        let idx = self.find_entry(rel).ok_or(FsError::NotFound)?;
        Ok(self.entries[idx].to_stat())
    }

    /// List direct children of a directory inside `/tmp/`.
    pub fn readdir(&self, path: &str) -> Result<Vec<DirEntry>, FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
        self.readdir_rel(&rel)
    }

    pub(crate) fn readdir_rel(&self, rel: &str) -> Result<Vec<DirEntry>, FsError> {
        if !rel.is_empty() {
            let idx = self.find_entry(rel).ok_or(FsError::NotFound)?;
            if self.entries[idx].kind != FileKind::Directory {
                return Err(FsError::NotDirectory);
            }
        }
        let mut out = Vec::new();
        for entry in &self.entries {
            if let Some(child) = direct_child_name(&entry.path, rel) {
                let name = try_alloc_string(child)?;
                out.try_reserve(1).map_err(|_| FsError::NoSpace)?;
                out.push(DirEntry {
                    name,
                    stat: entry.to_stat(),
                });
            }
        }
        sort_dir_entries(&mut out);
        Ok(out)
    }

    /// Read bytes from a file inside `/tmp/` at `offset`.
    pub fn read_file(&self, path: &str, offset: u32, out: &mut [u8]) -> Result<usize, FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
        self.read_file_rel(&rel, offset, out)
    }

    pub(crate) fn read_file_rel(
        &self,
        rel: &str,
        offset: u32,
        out: &mut [u8],
    ) -> Result<usize, FsError> {
        if rel.is_empty() {
            return Err(FsError::IsDirectory);
        }
        let idx = self.find_entry(rel).ok_or(FsError::NotFound)?;
        let entry = &self.entries[idx];
        if entry.kind != FileKind::File {
            return Err(FsError::IsDirectory);
        }
        let off = offset as usize;
        if off >= entry.data.len() || out.is_empty() {
            return Ok(0);
        }
        let take = (entry.data.len() - off).min(out.len());
        out[..take].copy_from_slice(&entry.data[off..off + take]);
        Ok(take)
    }

    /// Open a file inside `/tmp/`.
    pub fn open(
        &mut self,
        path: &str,
        flags: OpenFlags,
        mode: u16,
        now_unix_s: u32,
    ) -> Result<RamHandle, FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
        self.open_rel(&rel, flags, mode, now_unix_s)
    }

    pub(crate) fn open_rel(
        &mut self,
        rel: &str,
        flags: OpenFlags,
        mode: u16,
        now_unix_s: u32,
    ) -> Result<RamHandle, FsError> {
        if rel.is_empty() {
            return Err(FsError::IsDirectory);
        }
        if flags.truncate && !flags.write {
            return Err(FsError::PermissionDenied);
        }
        let slot_idx = self
            .open_handles
            .iter()
            .position(|s| s.is_none())
            .ok_or(FsError::TooManyHandles)?;

        let existing = self.find_entry(rel);
        if let Some(idx) = existing {
            if self.entries[idx].kind == FileKind::Directory {
                return Err(FsError::IsDirectory);
            }
            if flags.create && flags.exclusive {
                return Err(FsError::AlreadyExists);
            }
            // Perform all fallible allocations BEFORE truncating existing entry.
            let handle_path = try_alloc_string(rel)?;
            if flags.truncate {
                self.resize_entry_data(idx, 0)?;
                self.entries[idx].crc32.set(0);
                self.entries[idx].crc_dirty.set(false);
                self.entries[idx].mtime = now_unix_s;
            }
            let id = next_nonzero_id(&mut self.next_handle_id);
            self.open_handles[slot_idx] = Some(OpenRamSlot {
                id,
                path: handle_path,
                flags,
            });
            return Ok(RamHandle(id));
        }

        if !flags.create {
            return Err(FsError::NotFound);
        }
        self.ensure_parent_dir(rel)?;
        if self.entries.len() >= RAM_FS_MAX_INODES {
            return Err(FsError::TooManyInodes);
        }

        // Perform ALL fallible allocations BEFORE pushing the new entry.
        let handle_path = try_alloc_string(rel)?;
        let path_owned = try_alloc_string(rel)?;
        self.entries
            .try_reserve(1)
            .map_err(|_| FsError::NoSpace)?;

        let perm = if mode == 0 {
            DEFAULT_FILE_MODE
        } else {
            mode & POSIX_PERM_MASK
        };
        self.entries.push(RamEntry {
            path: path_owned,
            kind: FileKind::File,
            mode: perm,
            mtime: now_unix_s,
            data: Vec::new(),
            crc32: Cell::new(0),
            crc_dirty: Cell::new(false),
        });

        let id = next_nonzero_id(&mut self.next_handle_id);
        self.open_handles[slot_idx] = Some(OpenRamSlot {
            id,
            path: handle_path,
            flags,
        });
        Ok(RamHandle(id))
    }

    /// Read from an open `/tmp/` handle.
    pub fn read_handle(&self, h: RamHandle, offset: u64, out: &mut [u8]) -> Result<usize, FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let slot = self.open_handles[slot_idx]
            .as_ref()
            .ok_or(FsError::InvalidHandle)?;
        if !slot.flags.read {
            return Err(FsError::PermissionDenied);
        }
        if offset > u32::MAX as u64 {
            return Ok(0);
        }
        self.read_file_rel(&slot.path, offset as u32, out)
    }

    /// Write to an open `/tmp/` handle, enforcing the strict byte cap with fallible allocation.
    pub fn write_handle(
        &mut self,
        h: RamHandle,
        offset: u64,
        data: &[u8],
        now_unix_s: u32,
    ) -> Result<(), FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let (idx, flags) = {
            let slot = self.open_handles[slot_idx]
                .as_ref()
                .ok_or(FsError::InvalidHandle)?;
            if !slot.flags.write && !slot.flags.append {
                return Err(FsError::PermissionDenied);
            }
            let idx = self
                .entries
                .iter()
                .position(|e| e.path == slot.path)
                .ok_or(FsError::NotFound)?;
            (idx, slot.flags)
        };

        let old_len = self.entries[idx].data.len();
        let eff_offset = if flags.append {
            old_len as u64
        } else {
            offset
        };

        let end_u64 = eff_offset
            .checked_add(data.len() as u64)
            .ok_or(FsError::NoSpace)?;
        let end = usize::try_from(end_u64).map_err(|_| FsError::NoSpace)?;
        if end > self.max_bytes {
            return Err(FsError::NoSpace);
        }

        if data.is_empty() {
            self.entries[idx].mtime = now_unix_s;
            return Ok(());
        }

        if end > old_len {
            self.resize_entry_data(idx, end)?;
        }
        let off = eff_offset as usize;
        self.entries[idx].data[off..end].copy_from_slice(data);
        self.entries[idx].mtime = now_unix_s;

        // O(data.len()) incremental CRC update on sequential EOF appends; lazy recompute otherwise.
        if off == old_len && !self.entries[idx].crc_dirty.get() {
            let next_crc = crc32_update(self.entries[idx].crc32.get(), data);
            self.entries[idx].crc32.set(next_crc);
        } else {
            self.entries[idx].crc_dirty.set(true);
        }
        Ok(())
    }

    /// Stat an open `/tmp/` handle.
    pub fn fstat(&self, h: RamHandle) -> Result<FileStat, FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let slot = self.open_handles[slot_idx]
            .as_ref()
            .ok_or(FsError::InvalidHandle)?;
        self.stat_rel(&slot.path)
    }

    /// Update attributes on an open `/tmp/` handle.
    pub fn fsetstat(&mut self, h: RamHandle, attr: SetAttr) -> Result<(), FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let idx = {
            let slot = self.open_handles[slot_idx]
                .as_ref()
                .ok_or(FsError::InvalidHandle)?;
            if slot.path.is_empty() {
                return Ok(());
            }
            self.entries
                .iter()
                .position(|e| e.path == slot.path)
                .ok_or(FsError::NotFound)?
        };
        self.setstat_idx(idx, attr)
    }

    /// Close an open `/tmp/` handle.
    pub fn close(&mut self, h: RamHandle) -> Result<(), FsError> {
        let slot_idx = self.find_handle_slot(h).ok_or(FsError::InvalidHandle)?;
        let slot = self.open_handles[slot_idx]
            .take()
            .ok_or(FsError::InvalidHandle)?;
        // Shrink unused capacity slack once no handle references this entry.
        if !self.has_open_handle_for(&slot.path)
            && let Some(idx) = self.find_entry(&slot.path)
        {
            self.shrink_entry_slack(idx);
        }
        Ok(())
    }

    /// Abort/release an open `/tmp/` handle on session disconnect.
    pub fn abort(&mut self, h: RamHandle) {
        let _ = self.close(h);
    }

    /// Create a directory inside `/tmp/`.
    pub fn mkdir(&mut self, path: &str, mode: u16, now_unix_s: u32) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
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
        if self.find_entry(rel).is_some() {
            return Err(FsError::AlreadyExists);
        }
        self.ensure_parent_dir(rel)?;
        if self.entries.len() >= RAM_FS_MAX_INODES {
            return Err(FsError::TooManyInodes);
        }
        let path_owned = try_alloc_string(rel)?;
        self.entries
            .try_reserve(1)
            .map_err(|_| FsError::NoSpace)?;
        self.entries.push(RamEntry {
            path: path_owned,
            kind: FileKind::Directory,
            mode: if mode == 0 {
                DEFAULT_DIR_MODE
            } else {
                mode & POSIX_PERM_MASK
            },
            mtime: now_unix_s,
            data: Vec::new(),
            crc32: Cell::new(0),
            crc_dirty: Cell::new(false),
        });
        Ok(())
    }

    /// Remove a file inside `/tmp/` and reclaim its SRAM immediately.
    pub fn remove(&mut self, path: &str) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
        self.remove_rel(&rel)
    }

    pub(crate) fn remove_rel(&mut self, rel: &str) -> Result<(), FsError> {
        if rel.is_empty() {
            return Err(FsError::IsDirectory);
        }
        if self.has_open_handle_for(rel) {
            return Err(FsError::PermissionDenied);
        }
        let idx = self.find_entry(rel).ok_or(FsError::NotFound)?;
        if self.entries[idx].kind != FileKind::File {
            return Err(FsError::IsDirectory);
        }
        let removed = self.entries.swap_remove(idx);
        self.used_bytes = self.used_bytes.saturating_sub(removed.data.len());
        self.used_capacity = self.used_capacity.saturating_sub(removed.data.capacity());
        // `removed` drops here, zeroizing `removed.data` via `RamEntry::drop`.
        Ok(())
    }

    /// Remove an empty directory inside `/tmp/`.
    pub fn rmdir(&mut self, path: &str) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
        self.rmdir_rel(&rel)
    }

    pub(crate) fn rmdir_rel(&mut self, rel: &str) -> Result<(), FsError> {
        if rel.is_empty() {
            return Err(FsError::PermissionDenied);
        }
        let idx = self.find_entry(rel).ok_or(FsError::NotFound)?;
        if self.entries[idx].kind != FileKind::Directory {
            return Err(FsError::NotDirectory);
        }
        if self.has_children(rel) {
            return Err(FsError::NotEmpty);
        }
        self.entries.swap_remove(idx);
        Ok(())
    }

    /// Rename a file or directory (and descendants) inside `/tmp/`.
    pub fn rename(&mut self, old_path: &str, new_path: &str) -> Result<(), FsError> {
        let old_rel = canonicalize_path(old_path, RAM_FS_MAX_PATH_LEN)?;
        let new_rel = canonicalize_path(new_path, RAM_FS_MAX_PATH_LEN)?;
        self.rename_rel(&old_rel, &new_rel)
    }

    pub(crate) fn rename_rel(&mut self, old_rel: &str, new_rel: &str) -> Result<(), FsError> {
        if old_rel.is_empty() || new_rel.is_empty() {
            return Err(FsError::PermissionDenied);
        }
        if old_rel == new_rel {
            if self.find_entry(old_rel).is_none() {
                return Err(FsError::NotFound);
            }
            return Ok(());
        }
        if self.has_open_handle_in_subtree(old_rel) || self.has_open_handle_for(new_rel) {
            return Err(FsError::PermissionDenied);
        }
        let idx = self.find_entry(old_rel).ok_or(FsError::NotFound)?;
        if self.find_entry(new_rel).is_some() {
            return Err(FsError::AlreadyExists);
        }
        if is_descendant_of(new_rel, old_rel) {
            return Err(FsError::InvalidPath);
        }
        self.ensure_parent_dir(new_rel)?;

        let is_dir = self.entries[idx].kind == FileKind::Directory;

        // Pre-validate and pre-allocate all new path strings before mutating.
        let mut updates: Vec<(usize, String)> = Vec::new();
        let new_root = try_alloc_string(new_rel)?;
        updates.try_reserve(1).map_err(|_| FsError::NoSpace)?;
        updates.push((idx, new_root));

        if is_dir {
            for (i, entry) in self.entries.iter().enumerate() {
                if is_descendant_of(&entry.path, old_rel) {
                    let suffix = &entry.path[old_rel.len()..];
                    let total_len = new_rel.len() + suffix.len();
                    if total_len > RAM_FS_MAX_PATH_LEN {
                        return Err(FsError::NameTooLong);
                    }
                    let mut s = String::new();
                    s.try_reserve_exact(total_len)
                        .map_err(|_| FsError::NoSpace)?;
                    s.push_str(new_rel);
                    s.push_str(suffix);
                    updates.try_reserve(1).map_err(|_| FsError::NoSpace)?;
                    updates.push((i, s));
                }
            }
        }

        for (i, new_p) in updates {
            self.entries[i].path = new_p;
        }
        Ok(())
    }

    /// Update mode, mtime, and/or size of a `/tmp/` entry.
    pub fn setstat(&mut self, path: &str, attr: SetAttr) -> Result<(), FsError> {
        let rel = canonicalize_path(path, RAM_FS_MAX_PATH_LEN)?;
        self.setstat_rel(&rel, attr)
    }

    pub(crate) fn setstat_rel(&mut self, rel: &str, attr: SetAttr) -> Result<(), FsError> {
        if rel.is_empty() {
            return Ok(());
        }
        let idx = self.find_entry(rel).ok_or(FsError::NotFound)?;
        self.setstat_idx(idx, attr)
    }

    fn setstat_idx(&mut self, idx: usize, attr: SetAttr) -> Result<(), FsError> {
        if let Some(new_size) = attr.size {
            if self.entries[idx].kind != FileKind::File {
                return Err(FsError::IsDirectory);
            }
            let old_len = self.entries[idx].data.len();
            self.resize_entry_data(idx, new_size as usize)?;
            if new_size == 0 {
                self.entries[idx].crc32.set(0);
                self.entries[idx].crc_dirty.set(false);
            } else if new_size as usize != old_len {
                self.entries[idx].crc_dirty.set(true);
            }
        }
        if let Some(m) = attr.mode {
            self.entries[idx].mode = m & POSIX_PERM_MASK;
        }
        if let Some(t) = attr.mtime {
            self.entries[idx].mtime = t;
        }
        Ok(())
    }

    /// Convenience helper: create/overwrite a file in `/tmp/`.
    pub fn write_file(
        &mut self,
        path: &str,
        data: &[u8],
        mode: u16,
        now_unix_s: u32,
    ) -> Result<(), FsError> {
        let h = self.open(path, OpenFlags::write_create_truncate(), mode, now_unix_s)?;
        let res = self.write_handle(h, 0, data, now_unix_s);
        let _ = self.close(h);
        res
    }
}
