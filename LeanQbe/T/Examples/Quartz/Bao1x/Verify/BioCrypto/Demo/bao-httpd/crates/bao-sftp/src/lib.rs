#![no_std]
#![forbid(unsafe_code)]
//! Power-loss-safe in-RRAM filesystem (`BaoRramFs`), bounded ephemeral `/tmp/` SRAM filesystem
//! (`BaoRamFs`), unified VFS + HTTP serving layer (`BaoVfs`), and streaming SFTP v3 server
//! (`SftpSession`, `draft-ietf-secsh-filexfer-02`) for Baochip-1x.
//!
//! # Partition Geometry (`0x603B_4000..0x603D_9000`, `148 KiB`)
//! - Strictly above the `16 KiB` ACME/Cert A/B partition (`0x603B_0000..0x603B_4000`).
//! - Strictly below the `4 KiB` M-mode Sv32 Key-Vault (`0x603D_9000..0x603D_A000`).
//! - Layout: `2 × 6 KiB` A/B atomic metadata slots + `272 × 512 B` (`136 KiB`) CoW data blocks.
//!
//! # Trust Model
//! - Authorized SSH users are trusted and may create, read, modify, and delete arbitrary files
//!   and subdirectories in `/` (RRAM) and `/tmp/` (SRAM) with **no filename or extension
//!   allowlist**.
//! - Strict memory safety (`#![forbid(unsafe_code)]`), path canonicalization (no root escape,
//!   no NUL/control characters, bounded path length), bounded SRAM budgets via fallible
//!   allocation (`try_reserve`), and strict RRAM partition bounds are always enforced.

extern crate alloc;

pub mod error;
pub mod path;
pub mod ram_fs;
pub mod rram_fs;
pub mod sftp;
pub mod vfs;

pub use error::{DirEntry, FileKind, FileStat, FsError, OpenFlags, SetAttr};
pub use path::{
    MAX_PATH_LEN, MAX_VFS_PATH_LEN, canonicalize_path, parent_and_name, validate_stored_rel_path,
};
pub use ram_fs::{BaoRamFs, DEFAULT_RAM_FS_CAP, RAM_FS_MAX_INODES, RAM_FS_MAX_PATH_LEN};
pub use rram_fs::{
    BaoRramFs, FAT_EOF, FAT_FREE, RRAM_BLOCK_COUNT, RRAM_BLOCK_SIZE, RRAM_DATA_OFFSET,
    RRAM_FS_BASE, RRAM_FS_LEN, RRAM_FS_MAGIC, RRAM_FS_VERSION, RRAM_MAX_FILE_SIZE,
    RRAM_MAX_INODES, RRAM_MAX_OPEN_HANDLES, RRAM_MAX_PATH_LEN, RRAM_META_SLOT_SIZE,
    RRAM_SLOT_A_OFFSET, RRAM_SLOT_B_OFFSET, RramHandle,
};
pub use sftp::{
    DEFAULT_MAX_READ_CHUNK, MAX_CONTROL_PACKET_LEN, MAX_OPEN_HANDLES, MAX_READ_CHUNK,
    MAX_WRITE_PACKET_LEN, SFTP_VERSION, SftpError, SftpSession, SftpTxSink, SliceTxSink,
};
pub use vfs::{BaoVfs, HttpFileMeta, VfsHandle, mime_type_for_path};
