//! Common filesystem error and metadata types shared by `BaoRramFs`, `BaoRamFs`, `BaoVfs`, and
//! `SftpSession`.

use alloc::string::String;
use alloc::vec::Vec;

/// Default POSIX permission bits for newly created regular files.
pub const DEFAULT_FILE_MODE: u16 = 0o644;

/// Default POSIX permission bits for newly created directories.
pub const DEFAULT_DIR_MODE: u16 = 0o755;

/// Mask of valid POSIX permission/special bits stored in inodes.
pub const POSIX_PERM_MASK: u16 = 0o7777;

/// POSIX `S_IFREG` file type bitmask for SFTP attributes.
pub const S_IFREG: u32 = 0o100_000;

/// POSIX `S_IFDIR` directory type bitmask for SFTP attributes.
pub const S_IFDIR: u32 = 0o040_000;

/// Filesystem and VFS error codes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FsError {
    /// File or directory does not exist.
    NotFound,
    /// Target path already exists.
    AlreadyExists,
    /// Operation expected a regular file, found a directory.
    IsDirectory,
    /// Operation expected a directory, found a regular file.
    NotDirectory,
    /// Directory cannot be removed because it still contains entries.
    NotEmpty,
    /// Path is syntactically invalid (escapes root via `..`, contains NUL/control chars, etc.).
    InvalidPath,
    /// Canonicalized path exceeds the maximum supported byte length.
    NameTooLong,
    /// No free data blocks in RRAM or SRAM byte cap exceeded.
    NoSpace,
    /// Inode table is full.
    TooManyInodes,
    /// Open file handle table is full.
    TooManyHandles,
    /// Operation is forbidden (e.g., removing `/tmp`, writing to read-only handle).
    PermissionDenied,
    /// Handle ID is invalid or already closed.
    InvalidHandle,
    /// Operation is unsupported (e.g., cross-mount rename `/` <-> `/tmp`).
    Unsupported,
    /// Underlying `FlashStorage` read/write error (e.g., RRAM fault or power loss).
    Io,
    /// On-disk metadata failed integrity checks.
    Corrupt,
}

/// Kind of filesystem object.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FileKind {
    File,
    Directory,
}

/// Metadata returned by `stat` / `fstat` / `readdir`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FileStat {
    pub kind: FileKind,
    pub size: u32,
    pub mode: u16,
    pub mtime: u32,
    pub crc32: u32,
}

impl FileStat {
    /// Synthetic metadata for virtual root directories (`/` and `/tmp`).
    pub(crate) const ROOT_DIR: Self = Self {
        kind: FileKind::Directory,
        size: 0,
        mode: DEFAULT_DIR_MODE,
        mtime: 0,
        crc32: 0,
    };

    /// Encode POSIX `st_mode` (`S_IFREG`/`S_IFDIR` + permission bits) for SFTP v3 `ATTRS`.
    #[inline]
    pub const fn sftp_permissions(&self) -> u32 {
        let kind_bits = match self.kind {
            FileKind::File => S_IFREG,
            FileKind::Directory => S_IFDIR,
        };
        kind_bits | ((self.mode & POSIX_PERM_MASK) as u32)
    }
}

/// Single directory listing entry returned by `readdir`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirEntry {
    pub name: String,
    pub stat: FileStat,
}

/// Flags controlling `open` behavior (maps directly from SFTP `SSH_FXF_*` flags).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OpenFlags {
    pub read: bool,
    pub write: bool,
    pub append: bool,
    pub create: bool,
    pub truncate: bool,
    pub exclusive: bool,
}

impl OpenFlags {
    pub const fn read_only() -> Self {
        Self {
            read: true,
            write: false,
            append: false,
            create: false,
            truncate: false,
            exclusive: false,
        }
    }

    pub const fn write_create_truncate() -> Self {
        Self {
            read: false,
            write: true,
            append: false,
            create: true,
            truncate: true,
            exclusive: false,
        }
    }

    pub const fn read_write_create() -> Self {
        Self {
            read: true,
            write: true,
            append: false,
            create: true,
            truncate: false,
            exclusive: false,
        }
    }
}

/// Optional attribute updates for `setstat` / `fsetstat`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SetAttr {
    pub size: Option<u32>,
    pub mode: Option<u16>,
    pub mtime: Option<u32>,
}

/// Zero-allocation, tiny-stack insertion sort for directory listings (`N <= 65`).
///
/// Avoids pulling in `slice::sort_by` (`driftsort`, ~4 KiB RV32 stack frame + heap scratch).
pub(crate) fn sort_dir_entries(entries: &mut [DirEntry]) {
    for i in 1..entries.len() {
        let mut j = i;
        while j > 0 && entries[j - 1].name.as_bytes() > entries[j].name.as_bytes() {
            entries.swap(j - 1, j);
            j -= 1;
        }
    }
}

/// Best-effort `#![forbid(unsafe_code)]` buffer zeroization.
#[inline(never)]
pub(crate) fn zeroize_bytes(buf: &mut [u8]) {
    buf.fill(0);
    core::hint::black_box(buf);
}

/// Fallibly allocate an exact-sized `String` copy of `s`.
pub(crate) fn try_alloc_string(s: &str) -> Result<String, FsError> {
    let mut out = String::new();
    out.try_reserve_exact(s.len())
        .map_err(|_| FsError::NoSpace)?;
    out.push_str(s);
    Ok(out)
}

/// Fallibly allocate an exact-sized `Vec<T>` filled with `val`.
pub(crate) fn try_vec_filled<T: Clone>(len: usize, val: T) -> Result<Vec<T>, FsError> {
    let mut out = Vec::new();
    out.try_reserve_exact(len).map_err(|_| FsError::NoSpace)?;
    out.resize(len, val);
    Ok(out)
}

/// Allocate the next non-zero wrapping handle ID.
#[inline]
pub(crate) fn next_nonzero_id(counter: &mut u32) -> u32 {
    let id = *counter;
    *counter = counter.wrapping_add(1);
    if *counter == 0 {
        *counter = 1;
    }
    id
}
