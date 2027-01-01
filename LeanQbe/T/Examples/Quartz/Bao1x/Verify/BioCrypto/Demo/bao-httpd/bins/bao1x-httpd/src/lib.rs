#![no_std]
//! Reusable `no_std + alloc` helpers for the bare-metal `bao1x-httpd` firmware:
//! - [`cert`]: Self-signed ECDSA P-256 X.509 v3 DER boot certificate builder (`10.77.0.2` / `bao.local`).
//! - [`nv`]: [`nv::NoOpCountersNvStore`] keeping `AppCounters` 100% in SRAM while persisting
//!   `CertBundle` / `AcmeAccount` to RRAM.

extern crate alloc;

pub mod cert;
pub mod crypto;
pub mod demo_app;
pub mod key_persist;
pub mod nv;
pub mod sram;
#[cfg(feature = "ssh")]
pub mod ssh_server;

/// Device IPv4 address (`10.77.0.2/30`, gateway `10.77.0.1`).
pub const DEVICE_IP: [u8; 4] = [10, 77, 0, 2];
/// IPv4 CIDR prefix length (`/30`).
pub const DEVICE_PREFIX_LEN: u8 = 30;
/// Device Ethernet MAC address (`02:ba:01:00:00:02`).
pub const DEVICE_MAC: [u8; 6] = [0x02, 0xba, 0x01, 0x00, 0x00, 0x02];
/// Unified configured DNS hostname for ACME, self-signed boot cert, HTTP redirects, and
/// the dynamic SSH unauthorized-user banner. Override at compile time via `BAO_DOMAIN`.
pub const SITE_DOMAIN: &str = match option_env!("BAO_DOMAIN") {
    Some(d) if !d.is_empty() => d,
    _ => {
        #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
        {
            "bao.andres.systems"
        }
        #[cfg(not(any(feature = "acme-staging", feature = "acme-prod")))]
        {
            "bao.local"
        }
    }
};
