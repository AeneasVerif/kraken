//! Unified Virtual Filesystem (`BaoVfs`) mounting `/` -> `BaoRramFs` (persistent 148 KiB RRAM)
//! and `/tmp` -> `BaoRamFs` (ephemeral bounded SRAM), plus HTTP serving helpers.

use alloc::string::String;
use alloc::vec::Vec;

use acme_min::FlashStorage;

use crate::error::{
    DirEntry, FileKind, FileStat, FsError, OpenFlags, SetAttr, sort_dir_entries, try_alloc_string,
};
use crate::path::{MAX_PATH_LEN, MAX_VFS_PATH_LEN, canonicalize_path};
use crate::ram_fs::{BaoRamFs, DEFAULT_RAM_FS_CAP, RAM_FS_MAX_PATH_LEN, RamHandle};
use crate::rram_fs::{BaoRramFs, RRAM_MAX_PATH_LEN, RramHandle};

/// Metadata returned by [`BaoVfs::http_stat`] / [`BaoVfs::http_lookup`] for serving files over
/// HTTP/1.1 or HTTPS.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HttpFileMeta {
    pub size: u32,
    pub mtime: u32,
    pub etag_crc32: u32,
    pub content_type: &'static str,
    pub is_ram: bool,
}

/// Unified open file handle across `/` (`BaoRramFs`) and `/tmp/` (`BaoRamFs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VfsHandle {
    Rram(RramHandle),
    Ram(RamHandle),
}

enum MountRoute<'a> {
    Root,
    TmpRoot,
    Ram(&'a str),
    Rram(&'a str),
}

fn route_canonical(canonical: &str) -> Result<MountRoute<'_>, FsError> {
    if canonical.is_empty() {
        return Ok(MountRoute::Root);
    }
    if canonical == "tmp" {
        return Ok(MountRoute::TmpRoot);
    }
    if let Some(rest) = canonical.strip_prefix("tmp/") {
        if rest.len() > RAM_FS_MAX_PATH_LEN {
            return Err(FsError::NameTooLong);
        }
        return Ok(MountRoute::Ram(rest));
    }
    if canonical.len() > RRAM_MAX_PATH_LEN {
        return Err(FsError::NameTooLong);
    }
    Ok(MountRoute::Rram(canonical))
}

/// Unified VFS mounting `/` onto persistent `BaoRramFs<S>` and `/tmp` onto ephemeral `BaoRamFs`.
pub struct BaoVfs<S: FlashStorage> {
    rram: BaoRramFs<S>,
    ram: BaoRamFs,
}

impl<S: FlashStorage> BaoVfs<S> {
    /// Construct a `BaoVfs` from pre-mounted `BaoRramFs` and `BaoRamFs` instances.
    pub fn new(rram: BaoRramFs<S>, ram: BaoRamFs) -> Self {
        Self { rram, ram }
    }

    /// Mount `BaoRramFs` over `storage` and initialize `/tmp` with `ram_cap_bytes`.
    pub fn mount(storage: S, ram_cap_bytes: usize) -> Result<Self, FsError> {
        let rram = BaoRramFs::mount(storage)?;
        let ram = BaoRamFs::new(ram_cap_bytes);
        Ok(Self { rram, ram })
    }

    /// Mount `BaoRramFs` over `storage` and initialize `/tmp` with [`DEFAULT_RAM_FS_CAP`] (`64 KiB`).
    pub fn mount_default(storage: S) -> Result<Self, FsError> {
        Self::mount(storage, DEFAULT_RAM_FS_CAP)
    }

    pub fn rram(&self) -> &BaoRramFs<S> {
        &self.rram
    }

    pub fn rram_mut(&mut self) -> &mut BaoRramFs<S> {
        &mut self.rram
    }

    pub fn ram(&self) -> &BaoRamFs {
        &self.ram
    }

    pub fn ram_mut(&mut self) -> &mut BaoRamFs {
        &mut self.ram
    }

    pub fn into_rram(self) -> BaoRramFs<S> {
        self.rram
    }

    /// Canonicalize a VFS path and return an absolute `/...` path string (root is `"/"`).
    pub fn canonicalize_abs(&self, raw: &str) -> Result<String, FsError> {
        let rel = canonicalize_path(raw, MAX_VFS_PATH_LEN)?;
        // Validate per-mount length limits too.
        let _ = route_canonical(&rel)?;
        let mut out = String::new();
        out.try_reserve_exact(1 + rel.len())
            .map_err(|_| FsError::NoSpace)?;
        out.push('/');
        out.push_str(&rel);
        Ok(out)
    }

    /// Stat any path across `/` (RRAM) and `/tmp` (SRAM).
    pub fn stat(&self, path: &str) -> Result<FileStat, FsError> {
        let rel = canonicalize_path(path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root | MountRoute::TmpRoot => Ok(FileStat::ROOT_DIR),
            MountRoute::Ram(sub) => self.ram.stat_rel(sub),
            MountRoute::Rram(sub) => self.rram.stat_rel(sub),
        }
    }

    /// List direct children of a directory across `/` (includes virtual `"tmp"`) and `/tmp`.
    pub fn readdir(&self, path: &str) -> Result<Vec<DirEntry>, FsError> {
        let rel = canonicalize_path(path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root => {
                let mut entries = self.rram.readdir_rel("")?;
                if let Some(existing) = entries.iter_mut().find(|e| e.name == "tmp") {
                    existing.stat = FileStat::ROOT_DIR;
                } else {
                    let tmp_name = try_alloc_string("tmp")?;
                    entries.try_reserve(1).map_err(|_| FsError::NoSpace)?;
                    entries.push(DirEntry {
                        name: tmp_name,
                        stat: FileStat::ROOT_DIR,
                    });
                    sort_dir_entries(&mut entries);
                }
                Ok(entries)
            }
            MountRoute::TmpRoot => self.ram.readdir_rel(""),
            MountRoute::Ram(sub) => self.ram.readdir_rel(sub),
            MountRoute::Rram(sub) => self.rram.readdir_rel(sub),
        }
    }

    /// Open a file handle on `/` (RRAM CoW) or `/tmp/` (SRAM).
    pub fn open(
        &mut self,
        path: &str,
        flags: OpenFlags,
        mode: u16,
        now_unix_s: u32,
    ) -> Result<VfsHandle, FsError> {
        let rel = canonicalize_path(path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root | MountRoute::TmpRoot => Err(FsError::IsDirectory),
            MountRoute::Ram(sub) => self
                .ram
                .open_rel(sub, flags, mode, now_unix_s)
                .map(VfsHandle::Ram),
            MountRoute::Rram(sub) => self
                .rram
                .open_rel(sub, flags, mode, now_unix_s)
                .map(VfsHandle::Rram),
        }
    }

    /// Read from an open VFS handle.
    pub fn read_handle(
        &self,
        h: VfsHandle,
        offset: u64,
        out: &mut [u8],
    ) -> Result<usize, FsError> {
        match h {
            VfsHandle::Rram(rh) => self.rram.read_handle(rh, offset, out),
            VfsHandle::Ram(rh) => self.ram.read_handle(rh, offset, out),
        }
    }

    /// Stream-write bytes to an open VFS handle.
    pub fn write_handle(
        &mut self,
        h: VfsHandle,
        offset: u64,
        data: &[u8],
        now_unix_s: u32,
    ) -> Result<(), FsError> {
        match h {
            VfsHandle::Rram(rh) => self.rram.write_handle(rh, offset, data, now_unix_s),
            VfsHandle::Ram(rh) => self.ram.write_handle(rh, offset, data, now_unix_s),
        }
    }

    /// Stat an open VFS handle.
    pub fn fstat(&self, h: VfsHandle) -> Result<FileStat, FsError> {
        match h {
            VfsHandle::Rram(rh) => self.rram.fstat(rh),
            VfsHandle::Ram(rh) => self.ram.fstat(rh),
        }
    }

    /// Update attributes on an open VFS handle.
    pub fn fsetstat(&mut self, h: VfsHandle, attr: SetAttr) -> Result<(), FsError> {
        match h {
            VfsHandle::Rram(rh) => self.rram.fsetstat(rh, attr),
            VfsHandle::Ram(rh) => self.ram.fsetstat(rh, attr),
        }
    }

    /// Close an open VFS handle (commits CoW metadata atomically for RRAM write handles).
    pub fn close(&mut self, h: VfsHandle, now_unix_s: u32) -> Result<(), FsError> {
        match h {
            VfsHandle::Rram(rh) => self.rram.close(rh, now_unix_s),
            VfsHandle::Ram(rh) => self.ram.close(rh),
        }
    }

    /// Abort an open VFS handle without committing RRAM writes (used on disconnect).
    pub fn abort(&mut self, h: VfsHandle) {
        match h {
            VfsHandle::Rram(rh) => self.rram.abort(rh),
            VfsHandle::Ram(rh) => self.ram.abort(rh),
        }
    }

    /// Create a directory.
    pub fn mkdir(&mut self, path: &str, mode: u16, now_unix_s: u32) -> Result<(), FsError> {
        let rel = canonicalize_path(path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root | MountRoute::TmpRoot => Err(FsError::AlreadyExists),
            MountRoute::Ram(sub) => self.ram.mkdir_rel(sub, mode, now_unix_s),
            MountRoute::Rram(sub) => self.rram.mkdir_rel(sub, mode, now_unix_s),
        }
    }

    /// Remove a regular file.
    pub fn remove(&mut self, path: &str) -> Result<(), FsError> {
        let rel = canonicalize_path(path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root | MountRoute::TmpRoot => Err(FsError::PermissionDenied),
            MountRoute::Ram(sub) => self.ram.remove_rel(sub),
            MountRoute::Rram(sub) => self.rram.remove_rel(sub),
        }
    }

    /// Remove an empty directory.
    pub fn rmdir(&mut self, path: &str) -> Result<(), FsError> {
        let rel = canonicalize_path(path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root | MountRoute::TmpRoot => Err(FsError::PermissionDenied),
            MountRoute::Ram(sub) => self.ram.rmdir_rel(sub),
            MountRoute::Rram(sub) => self.rram.rmdir_rel(sub),
        }
    }

    /// Rename a file or directory within the same mount (`/` or `/tmp`).
    /// Cross-mount rename (`/` <-> `/tmp`) returns `Err(FsError::Unsupported)` (`EXDEV`).
    pub fn rename(&mut self, old_path: &str, new_path: &str) -> Result<(), FsError> {
        let old_rel = canonicalize_path(old_path, MAX_VFS_PATH_LEN)?;
        let new_rel = canonicalize_path(new_path, MAX_VFS_PATH_LEN)?;
        match (route_canonical(&old_rel)?, route_canonical(&new_rel)?) {
            (MountRoute::Root, _)
            | (_, MountRoute::Root)
            | (MountRoute::TmpRoot, _)
            | (_, MountRoute::TmpRoot) => Err(FsError::PermissionDenied),
            (MountRoute::Rram(a), MountRoute::Rram(b)) => self.rram.rename_rel(a, b),
            (MountRoute::Ram(a), MountRoute::Ram(b)) => self.ram.rename_rel(a, b),
            (MountRoute::Rram(_), MountRoute::Ram(_))
            | (MountRoute::Ram(_), MountRoute::Rram(_)) => Err(FsError::Unsupported),
        }
    }

    /// Update mode, mtime, and/or file size.
    pub fn setstat(&mut self, path: &str, attr: SetAttr) -> Result<(), FsError> {
        let rel = canonicalize_path(path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root | MountRoute::TmpRoot => {
                if attr.size.is_some() {
                    Err(FsError::IsDirectory)
                } else {
                    Ok(())
                }
            }
            MountRoute::Ram(sub) => self.ram.setstat_rel(sub, attr),
            MountRoute::Rram(sub) => self.rram.setstat_rel(sub, attr),
        }
    }

    // -------------------------------------------------------------------------
    // HTTP Serving Helpers
    // -------------------------------------------------------------------------

    /// Look up a regular file for HTTP serving from committed RRAM (`/`) or SRAM (`/tmp/`).
    ///
    /// # Visibility & Atomicity
    /// - Files under `/` (`BaoRramFs`) are strictly Copy-on-Write: HTTP callers **only** observe
    ///   fully committed snapshots (in-flight SFTP uploads are invisible until `close()`).
    /// - Files under `/tmp/` (`BaoRamFs`) are **live and non-atomic**: an in-progress SFTP write
    ///   mutates the entry in place, so concurrent HTTP reads may see partial contents or a
    ///   changing `etag_crc32`. For atomic publishing in `/tmp/`, upload to a temporary filename
    ///   (e.g. `/tmp/.staging.tmp`), `close()`, and `rename()` into place.
    ///
    /// Returns `None` for missing paths, directories, invalid/traversal paths, or overlong paths.
    /// Does not perform automatic `/` -> `/index.html` mapping; callers choose their own index
    /// policy.
    pub fn http_stat(&self, clean_path: &str) -> Option<HttpFileMeta> {
        let rel = canonicalize_path(clean_path, MAX_VFS_PATH_LEN).ok()?;
        let (stat, is_ram) = match route_canonical(&rel).ok()? {
            MountRoute::Root | MountRoute::TmpRoot => return None,
            MountRoute::Ram(sub) => (self.ram.stat_rel(sub).ok()?, true),
            MountRoute::Rram(sub) => (self.rram.stat_rel(sub).ok()?, false),
        };
        if stat.kind != FileKind::File {
            return None;
        }
        Some(HttpFileMeta {
            size: stat.size,
            mtime: stat.mtime,
            etag_crc32: stat.crc32,
            content_type: mime_type_for_path(&rel),
            is_ram,
        })
    }

    /// Alias for [`Self::http_stat`].
    #[inline]
    pub fn http_lookup(&self, clean_path: &str) -> Option<HttpFileMeta> {
        self.http_stat(clean_path)
    }

    /// Read a chunk of a committed RRAM or `/tmp/` file directly into `out` (zero extra RAM copy).
    ///
    /// # Visibility & Atomicity
    /// - Reads from `/` (`BaoRramFs`) always read from the committed CoW snapshot.
    /// - Reads from `/tmp/` (`BaoRamFs`) read live SRAM contents (non-atomic if a writer currently
    ///   has the file open; upload to a temporary name and `rename()` in `/tmp/` for atomic
    ///   publishing).
    pub fn http_read_chunk(
        &self,
        clean_path: &str,
        offset: u32,
        out: &mut [u8],
    ) -> Result<usize, FsError> {
        let rel = canonicalize_path(clean_path, MAX_VFS_PATH_LEN)?;
        match route_canonical(&rel)? {
            MountRoute::Root | MountRoute::TmpRoot => Err(FsError::IsDirectory),
            MountRoute::Ram(sub) => self.ram.read_file_rel(sub, offset, out),
            MountRoute::Rram(sub) => self.rram.read_committed_rel(sub, offset, out),
        }
    }

    /// Alias for [`Self::http_read_chunk`].
    #[inline]
    pub fn http_read(
        &self,
        clean_path: &str,
        offset: u32,
        out: &mut [u8],
    ) -> Result<usize, FsError> {
        self.http_read_chunk(clean_path, offset, out)
    }
}

/// Infer an HTTP `Content-Type` header value from a file path's extension (case-insensitive ASCII,
/// zero allocation). Falls back to `"application/octet-stream"`.
///
/// Note: This is purely for HTTP `Content-Type` headers — **never** an allowlist!
pub fn mime_type_for_path(path: &str) -> &'static str {
    let basename = match path.rfind('/') {
        Some(idx) => &path[idx + 1..],
        None => path,
    };
    let ext = match basename.rfind('.') {
        Some(dot) if dot > 0 && dot + 1 < basename.len() => &basename[dot + 1..],
        _ => return "application/octet-stream",
    };

    const MIME_TYPES: &[(&str, &str)] = &[
        ("html", "text/html; charset=utf-8"),
        ("htm", "text/html; charset=utf-8"),
        ("css", "text/css; charset=utf-8"),
        ("js", "application/javascript; charset=utf-8"),
        ("mjs", "application/javascript; charset=utf-8"),
        ("json", "application/json; charset=utf-8"),
        ("txt", "text/plain; charset=utf-8"),
        ("md", "text/plain; charset=utf-8"),
        ("rs", "text/plain; charset=utf-8"),
        ("toml", "text/plain; charset=utf-8"),
        ("csv", "text/plain; charset=utf-8"),
        ("log", "text/plain; charset=utf-8"),
        ("yml", "text/plain; charset=utf-8"),
        ("yaml", "text/plain; charset=utf-8"),
        ("svg", "image/svg+xml"),
        ("png", "image/png"),
        ("jpg", "image/jpeg"),
        ("jpeg", "image/jpeg"),
        ("webp", "image/webp"),
        ("gif", "image/gif"),
        ("ico", "image/x-icon"),
        ("wasm", "application/wasm"),
        ("xml", "application/xml; charset=utf-8"),
        ("gz", "application/gzip"),
        ("tar", "application/x-tar"),
        ("pdf", "application/pdf"),
    ];

    for &(candidate, mime) in MIME_TYPES {
        if ext.eq_ignore_ascii_case(candidate) {
            return mime;
        }
    }
    "application/octet-stream"
}

const _: () = {
    assert!(MAX_VFS_PATH_LEN == MAX_PATH_LEN + 4);
};
