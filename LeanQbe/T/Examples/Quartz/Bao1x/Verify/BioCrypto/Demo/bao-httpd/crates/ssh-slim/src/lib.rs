#![no_std]
#![forbid(unsafe_code)]
//! Zero-alloc, `#![no_std]`, `#![forbid(unsafe_code)]`, OpenSSH-interoperable SSH-2 server
//! with RFC 8032 Ed25519 public-key authentication and `exec` command dispatch for Baochip-1x.
//!
//! Supported algorithms:
//! - Key Exchange: `mlkem768x25519-sha256` (optional hybrid PQ via [`bao_traits::Mlkem768Encaps`]),
//!   `curve25519-sha256`, `curve25519-sha256@libssh.org` (+ `kex-strict-s-v00@openssh.com`
//!   Terrapin CVE-2023-48795 defense)
//! - Host Key: `ecdsa-sha2-nistp256` (offloaded via [`bao_traits::AsyncP256Sign`])
//! - Cipher / AEAD: `aes128-gcm@openssh.com` (RFC 5647 / OpenSSH `PROTOCOL` §1.6)
//! - User Authentication: `publickey` (`ssh-mldsa44-ed25519` hybrid PQ composite and
//!   `ssh-ed25519`, strict verification, constant-time allowlist)
//! - Channel Mode: single `"session"` channel with `"exec"` dispatch and optional
//!   `"subsystem"` hook (e.g. `"sftp"`); `"shell"` and `"pty-req"` strictly rejected.

pub mod ed25519;
pub mod kex;
pub mod session;
pub mod sha512;
pub mod wire;

pub use ed25519::{
    AuthorizedKey, MLDSA44_ED25519_BLOB_LEN, parse_openssh_ed25519_blob,
    parse_openssh_ed25519_pubkey_line, parse_openssh_mldsa44_ed25519_blob,
    parse_openssh_mldsa44_ed25519_pubkey_line, verify_ed25519, verify_ed25519_slices,
};
pub use kex::{KexAlg, KexError, SERVER_BANNER, SERVER_VERSION};
pub use session::{
    DEFAULT_EXEC_OUT_CAP, MAX_AUTH_ATTEMPTS, MAX_USERAUTH_BANNER_LEN, MAX_USERNAME_LEN,
    RX_BUF_CAP, SshCommandHandler, SshError, SshExecResult, SshPollStatus, SshSession, TX_BUF_CAP,
};
pub use sha512::{Sha512, sha512, sha512_slices};
pub use wire::{MAX_SSH_PACKET, WireError};
