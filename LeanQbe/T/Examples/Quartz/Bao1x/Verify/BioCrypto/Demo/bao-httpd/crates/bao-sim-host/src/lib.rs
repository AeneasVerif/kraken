#![no_std]
//! Virtual Baochip-1x host simulator and reusable `no_std + alloc` network /
//! memory / crypto primitives for `bao-httpd`.
//!
//! Modules:
//! - [`capped_alloc`]: Hard-capped counting allocators (default **1.2 MiB** =
//!   `1_258_291` bytes) — both a self-contained `no_std` coalescing arena
//!   ([`capped_alloc::CappedSlabArena`]) and a lock-free atomic wrapper
//!   ([`capped_alloc::CappedAllocator`]).
//! - [`bio_sim_model`]: Async 4-core BIO + SCE hardware crypto simulator
//!   implementing [`bao_traits::AsyncX25519`], [`bao_traits::AsyncP256Sign`],
//!   and [`bao_traits::SymCrypto`] with a bounded 32-slot queue (`QueueFull`
//!   early shedding) and `10.433 ms` per BIO X25519 op (`383.4 ops/s`).
//! - [`virtual_nic`]: Zero-root virtual L2 Ethernet NICs (`LoopbackNic`,
//!   `UdpEthernetNic`, optional Linux `TapNic`) plus a zero-allocation
//!   [`virtual_nic::SmoltcpNetAdapter`] bridging `bao_traits::NetDevice` to
//!   `smoltcp::phy::Device`.

extern crate alloc;

#[cfg(feature = "std")]
extern crate std;

#[cfg(feature = "sim")]
pub mod bio_sim_model;
pub mod capped_alloc;
#[cfg(feature = "sim")]
pub mod virtual_nic;

pub use bao_traits::{AllocStats, DEFAULT_HEAP_LIMIT_BYTES};

use bao_traits::Clock;

/// Deterministic monotonic millisecond clock for `no_std` and unit/load tests.
#[derive(Debug, Default, Clone, Copy)]
pub struct ManualClock {
    now_ms: u64,
    unix_secs: Option<u64>,
}

impl ManualClock {
    pub const fn new(start_ms: u64) -> Self {
        Self {
            now_ms: start_ms,
            unix_secs: None,
        }
    }

    pub fn advance_ms(&mut self, delta_ms: u64) {
        self.now_ms = self.now_ms.saturating_add(delta_ms);
    }

    pub fn set_ms(&mut self, ms: u64) {
        if ms > self.now_ms {
            self.now_ms = ms;
        }
    }
}

impl Clock for ManualClock {
    fn now_ms(&self) -> u64 {
        self.now_ms
    }

    fn unix_time_secs(&self) -> Option<u64> {
        self.unix_secs
    }

    fn set_unix_time_secs(&mut self, secs: u64) {
        if secs == 0 {
            self.unix_secs = None;
        } else {
            self.unix_secs = Some(secs);
        }
    }
}

/// Host wall-clock implementing [`bao_traits::Clock`] (requires `std`).
#[cfg(feature = "std")]
pub struct HostClock {
    boot: std::time::Instant,
    unix_offset_secs: Option<u64>,
    unix_synced_at_ms: u64,
}

#[cfg(feature = "std")]
impl HostClock {
    pub fn new() -> Self {
        let now_unix = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .ok()
            .map(|d| d.as_secs());
        Self {
            boot: std::time::Instant::now(),
            unix_offset_secs: now_unix,
            unix_synced_at_ms: 0,
        }
    }
}

#[cfg(feature = "std")]
impl Default for HostClock {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "std")]
impl Clock for HostClock {
    fn now_ms(&self) -> u64 {
        self.boot.elapsed().as_millis() as u64
    }

    fn unix_time_secs(&self) -> Option<u64> {
        let base = self.unix_offset_secs?;
        let elapsed_s = self.now_ms().saturating_sub(self.unix_synced_at_ms) / 1000;
        Some(base.saturating_add(elapsed_s))
    }

    fn set_unix_time_secs(&mut self, secs: u64) {
        if secs == 0 {
            self.unix_offset_secs = None;
            self.unix_synced_at_ms = 0;
        } else {
            self.unix_offset_secs = Some(secs);
            self.unix_synced_at_ms = self.now_ms();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn manual_clock_set_unix_zero_clears_sync() {
        let mut clk = ManualClock::new(1_000);
        clk.set_unix_time_secs(1_798_270_000);
        assert_eq!(clk.unix_time_secs(), Some(1_798_270_000));
        clk.set_unix_time_secs(0);
        clk.advance_ms(5_000);
        assert_eq!(clk.unix_time_secs(), None);
    }

    #[cfg(feature = "std")]
    #[test]
    fn host_clock_set_unix_zero_clears_sync_even_after_time_advances() {
        let mut clk = HostClock::new();
        clk.set_unix_time_secs(1_798_270_000);
        assert!(clk.unix_time_secs().is_some());

        // Resetting with `0` MUST clear `unix_offset_secs = None` (`XAUD-02-R3-03`).
        clk.set_unix_time_secs(0);
        assert_eq!(clk.unix_time_secs(), None);
        // Simulate elapsed time after reset by rewinding `boot` by 2 seconds.
        if let Some(earlier) = clk.boot.checked_sub(std::time::Duration::from_secs(2)) {
            clk.boot = earlier;
        }
        assert_eq!(clk.unix_time_secs(), None);
    }
}
