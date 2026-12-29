//! Strict, panic-free path canonicalization with zero filename/extension allowlisting.
//!
//! Canonical paths are relative UTF-8 strings without leading or trailing `/` (root `/` is
//! represented as the empty string `""`).
//!
//! Rules enforced:
//! - Reject NUL (`\0`) and ASCII control characters (`0x00..=0x1F`, `0x7F`).
//! - Collapse repeated `/` and `.` segments.
//! - Resolve internal `..` segments; **reject** any `..` that would escape above `/`.
//! - Enforce a strict maximum byte length (`max_len`).
//! - Allow **arbitrary** printable UTF-8 filenames and extensions (dotfiles, spaces, no extension,
//!   multiple dots, etc. — no allowlist!).

use alloc::string::String;
use alloc::vec::Vec;

use crate::error::FsError;

/// Maximum canonical relative path length inside `BaoRramFs` and `BaoRamFs` (64 bytes).
pub const MAX_PATH_LEN: usize = 64;

/// Maximum canonical relative path length accepted by `BaoVfs` (`"tmp/"` + 64 bytes = 68 bytes).
pub const MAX_VFS_PATH_LEN: usize = MAX_PATH_LEN + 4;

/// Maximum number of path segments supported during canonicalization.
const MAX_SEGMENTS: usize = 32;

/// Canonicalize `raw` into a root-relative path without leading or trailing `/`.
///
/// Root (`/`, `""`, `.`, `///`) canonicalizes to `""`.
/// Paths attempting to escape root via `..` return `Err(FsError::InvalidPath)`.
pub fn canonicalize_path(raw: &str, max_len: usize) -> Result<String, FsError> {
    if raw.len() > 512 {
        return Err(FsError::NameTooLong);
    }
    for b in raw.bytes() {
        if b < 0x20 || b == 0x7F {
            return Err(FsError::InvalidPath);
        }
    }

    let mut segments: Vec<&str> = Vec::new();
    segments
        .try_reserve(8)
        .map_err(|_| FsError::NoSpace)?;

    for part in raw.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            if segments.pop().is_none() {
                return Err(FsError::InvalidPath);
            }
            continue;
        }
        if segments.len() >= MAX_SEGMENTS {
            return Err(FsError::NameTooLong);
        }
        segments
            .try_reserve(1)
            .map_err(|_| FsError::NoSpace)?;
        segments.push(part);
    }

    if segments.is_empty() {
        return Ok(String::new());
    }

    let mut total_len = segments.len() - 1; // '/' separators
    for seg in &segments {
        total_len = total_len.saturating_add(seg.len());
    }
    if total_len > max_len {
        return Err(FsError::NameTooLong);
    }

    let mut out = String::new();
    out.try_reserve_exact(total_len)
        .map_err(|_| FsError::NoSpace)?;
    for (idx, seg) in segments.iter().enumerate() {
        if idx > 0 {
            out.push('/');
        }
        out.push_str(seg);
    }
    Ok(out)
}

/// Validate that a stored on-disk relative path is already strictly canonical, non-empty,
/// and within `max_len`.
pub fn validate_stored_rel_path(path: &str, max_len: usize) -> bool {
    if path.is_empty() || path.len() > max_len {
        return false;
    }
    if path.starts_with('/') || path.ends_with('/') {
        return false;
    }
    for b in path.bytes() {
        if b < 0x20 || b == 0x7F {
            return false;
        }
    }
    for part in path.split('/') {
        if part.is_empty() || part == "." || part == ".." {
            return false;
        }
    }
    true
}

/// Split a non-empty canonical relative path into `(parent_dir, basename)`.
///
/// Examples:
/// - `"index.html"` -> `("", "index.html")`
/// - `"assets/app.css"` -> `("assets", "app.css")`
/// - `"a/b/c"` -> `("a/b", "c")`
pub fn parent_and_name(canonical: &str) -> (&str, &str) {
    match canonical.rfind('/') {
        Some(idx) => (&canonical[..idx], &canonical[idx + 1..]),
        None => ("", canonical),
    }
}

/// Return `true` if `candidate` is a strict descendant of `dir` (both canonical, non-empty `dir`).
#[inline]
pub fn is_descendant_of(candidate: &str, dir: &str) -> bool {
    if dir.is_empty() {
        return !candidate.is_empty();
    }
    candidate.len() > dir.len()
        && candidate.starts_with(dir)
        && candidate.as_bytes()[dir.len()] == b'/'
}

/// If `candidate` is a direct child of `dir` (both canonical; `dir == ""` means root),
/// return its basename.
#[inline]
pub fn direct_child_name<'a>(candidate: &'a str, dir: &str) -> Option<&'a str> {
    if candidate.is_empty() {
        return None;
    }
    if dir.is_empty() {
        if candidate.contains('/') {
            None
        } else {
            Some(candidate)
        }
    } else if is_descendant_of(candidate, dir) {
        let rest = &candidate[dir.len() + 1..];
        if rest.is_empty() || rest.contains('/') {
            None
        } else {
            Some(rest)
        }
    } else {
        None
    }
}
