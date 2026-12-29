//! Canonical `#![no_std]` FIPS 180-4 SHA-256 & RFC 2104 HMAC-SHA256 re-exported from
//! [`bao_traits::sha256`] (8-way unrolled, rolling 64 B stack schedule, `Drop`-auto-zeroizing,
//! zero SCE contention).

pub use bao_traits::sha256::{
    EMPTY_SHA256, Sha256, hmac_sha256, hmac_sha256_slices, sha256, sha256_slices,
};
