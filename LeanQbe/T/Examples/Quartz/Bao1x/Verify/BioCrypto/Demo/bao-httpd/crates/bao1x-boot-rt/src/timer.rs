//! Monotonic millisecond `TickTimer` (`0xE001_B000`, implementing `bao_traits::Clock`),
//! `TIMER0` (`0xE001_C000`) frequency-aware delay, and 64-bit `rdcycle`/`rdcycleh`
//! microsecond silicon benchmarking helper.
//!
//! Verified against:
//! - `xous-core/services/xous-ticktimer/src/platform/bao1x/implementation.rs:118-184`
//! - `xous-core/baremetal/src/platform/bao1x/bao1x.rs:133-182`
//! - `dabao-sdk/src/common/bao_stdlib/delay.c:64-79`

use bao_traits::Clock;

use crate::clocks::DEFAULT_ACLK_HZ;
#[cfg(target_arch = "riscv32")]
use crate::regs::{
    TICKTIMER_CLOCKS_PER_TICK, TICKTIMER_CONTROL, TICKTIMER_EV_ENABLE, TICKTIMER_EV_PENDING,
    TICKTIMER_TIME0, TICKTIMER_TIME1, TIMER0_EN, TIMER0_EV_ENABLE, TIMER0_EV_PENDING, TIMER0_LOAD,
    TIMER0_RELOAD, memory_fence, reg_read, reg_write,
};

/// Delay for `ms` milliseconds using `TIMER0 @ 0xE001_C000` at a specified `sysclk_freq` Hz.
///
/// Used during PLL / LDO transitions in [`crate::clocks::init_clock_asic()`] while running
/// temporarily off the 48 MHz crystal. Uses busy-polling (NEVER `wfi`).
pub fn delay_at_sysfreq(ms: usize, sysclk_freq: u32) {
    if ms == 0 {
        return;
    }
    let reload = (sysclk_freq / 1_000).max(1);
    #[cfg(target_arch = "riscv32")]
    unsafe {
        reg_write(TIMER0_EV_ENABLE, 0);
        reg_write(TIMER0_EN, 0);
        reg_write(TIMER0_LOAD, 0);
        reg_write(TIMER0_RELOAD, reload);
        reg_write(TIMER0_EV_PENDING, 1);
        reg_write(TIMER0_EN, 1);
        memory_fence();
        let max_iters = reload.saturating_mul(8).max(400_000);
        for _ in 0..ms {
            let mut iters = 0u32;
            while (reg_read(TIMER0_EV_PENDING) & 1) == 0 {
                iters = iters.wrapping_add(1);
                if iters >= max_iters {
                    break;
                }
                core::hint::spin_loop();
            }
            reg_write(TIMER0_EV_PENDING, 1);
        }
        reg_write(TIMER0_EN, 0);
        memory_fence();
    }
    #[cfg(not(target_arch = "riscv32"))]
    let _ = reload;
}

/// Tear-free 64-bit read of the VexRiscv hardware cycle counter (`cycle` / `cycleh` CSRs).
///
/// Runs at `ACLK` (350 MHz -> ~2.857 ns resolution, >1,660 years before 64-bit wrap).
/// On non-`riscv32` host tests, returns `0`.
#[inline(always)]
pub fn cycle_counter() -> u64 {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        loop {
            let hi1: u32;
            let lo: u32;
            let hi2: u32;
            // BAORT-44-L2: Omit `nomem` so LLVM cannot reorder benchmarked memory/MMIO
            // accesses across `cycle_counter()` reads.
            core::arch::asm!(
                "csrr {hi1}, cycleh",
                "csrr {lo}, cycle",
                "csrr {hi2}, cycleh",
                hi1 = out(reg) hi1,
                lo = out(reg) lo,
                hi2 = out(reg) hi2,
                options(nostack, preserves_flags),
            );
            if hi1 == hi2 {
                return ((hi1 as u64) << 32) | (lo as u64);
            }
        }
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        0
    }
}

/// Convert a cycle delta measured by [`cycle_counter()`] into microseconds at `aclk_hz`.
#[inline]
pub const fn cycles_to_us(cycles: u64, aclk_hz: u32) -> u64 {
    let cycles_per_us = (aclk_hz / 1_000_000) as u64;
    if cycles_per_us == 0 {
        0
    } else {
        cycles / cycles_per_us
    }
}

/// Convert a cycle delta measured by [`cycle_counter()`] into nanoseconds at `aclk_hz`.
#[inline]
pub const fn cycles_to_ns(cycles: u64, aclk_hz: u32) -> u64 {
    if aclk_hz == 0 {
        0
    } else {
        ((cycles as u128) * 1_000_000_000u128 / (aclk_hz as u128)) as u64
    }
}

/// Busy-wait for `us` microseconds using the 64-bit `rdcycle` counter (NO `wfi`).
#[inline]
pub fn delay_us(us: u64, aclk_hz: u32) {
    let cycles_per_us = (aclk_hz / 1_000_000).max(1) as u64;
    let target = us.saturating_mul(cycles_per_us);
    let start = cycle_counter();
    while cycle_counter().wrapping_sub(start) < target {
        core::hint::spin_loop();
    }
}

/// Monotonic 64-bit millisecond timer backed by Baochip-1x `TICKTIMER @ 0xE001_B000`.
///
/// Implements [`bao_traits::Clock`] with optional SNTP / RTC Unix epoch sync.
#[derive(Debug, Clone, Copy)]
pub struct TickTimer {
    aclk_hz: u32,
    unix_sync: Option<(u64, u64)>, // (unix_secs_at_sync, monotonic_ms_at_sync)
}

impl TickTimer {
    /// Initialize `TICKTIMER @ 0xE001_B000` to tick at 1 kHz (1 ms per hardware tick)
    /// for the active CPU clock `aclk_hz` (350 MHz at default 700 MHz `fclk`).
    pub fn init(aclk_hz: u32) -> Self {
        let clocks_per_ms = (aclk_hz / 1_000).max(1);
        #[cfg(target_arch = "riscv32")]
        unsafe {
            reg_write(TICKTIMER_EV_ENABLE, 0);
            reg_write(TICKTIMER_EV_PENDING, 1);
            reg_write(TICKTIMER_CLOCKS_PER_TICK, clocks_per_ms);
            // Pulse RESET (bit 0) then release to free-run (xous-ticktimer implementation.rs:173-174).
            reg_write(TICKTIMER_CONTROL, 1);
            reg_write(TICKTIMER_CONTROL, 0);
            memory_fence();
        }
        #[cfg(not(target_arch = "riscv32"))]
        let _ = clocks_per_ms;
        Self {
            aclk_hz,
            unix_sync: None,
        }
    }

    /// Initialize `TICKTIMER` assuming default 350 MHz `ACLK` (`700 MHz fclk`).
    pub fn init_default() -> Self {
        Self::init(DEFAULT_ACLK_HZ)
    }

    /// Construct a handle to an already-initialized `TICKTIMER` without resetting its count.
    #[inline]
    pub const fn from_initialized(aclk_hz: u32) -> Self {
        Self {
            aclk_hz,
            unix_sync: None,
        }
    }

    /// Tear-free 64-bit read of hardware `TICKTIMER` milliseconds (`TIME1` + `TIME0`).
    #[inline]
    pub fn raw_ms(&self) -> u64 {
        #[cfg(target_arch = "riscv32")]
        unsafe {
            loop {
                let hi1 = reg_read(TICKTIMER_TIME1);
                let lo = reg_read(TICKTIMER_TIME0);
                let hi2 = reg_read(TICKTIMER_TIME1);
                if hi1 == hi2 {
                    return ((hi1 as u64) << 32) | (lo as u64);
                }
            }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            let _ = self.aclk_hz;
            0
        }
    }

    /// Active CPU clock (`ACLK`) configured for this timer.
    #[inline]
    pub const fn aclk_hz(&self) -> u32 {
        self.aclk_hz
    }

    /// Busy-wait for `ms` milliseconds using the hardware monotonic tick timer (NO `wfi`).
    pub fn delay_ms(&self, ms: u64) {
        let start = self.raw_ms();
        while self.raw_ms().wrapping_sub(start) < ms {
            core::hint::spin_loop();
        }
    }

    #[inline]
    fn compute_unix_secs(&self, now_ms: u64) -> Option<u64> {
        let (base_secs, sync_ms) = self.unix_sync?;
        let elapsed_secs = now_ms.saturating_sub(sync_ms) / 1_000;
        Some(base_secs.saturating_add(elapsed_secs))
    }
}

impl Clock for TickTimer {
    #[inline]
    fn now_ms(&self) -> u64 {
        self.raw_ms()
    }

    #[inline]
    fn unix_time_secs(&self) -> Option<u64> {
        self.compute_unix_secs(self.now_ms())
    }

    #[inline]
    fn set_unix_time_secs(&mut self, secs: u64) {
        if secs == 0 {
            self.unix_sync = None;
        } else {
            let now = self.now_ms();
            self.unix_sync = Some((secs, now));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cycles_conversion_accuracy() {
        assert_eq!(cycles_to_us(350_000, DEFAULT_ACLK_HZ), 1_000);
        assert_eq!(cycles_to_ns(350, DEFAULT_ACLK_HZ), 1_000);
    }

    #[test]
    fn clock_epoch_math() {
        let mut tt = TickTimer::from_initialized(DEFAULT_ACLK_HZ);
        assert_eq!(tt.unix_time_secs(), None);
        tt.unix_sync = Some((1_700_000_000, 5_000));
        assert_eq!(tt.compute_unix_secs(5_000), Some(1_700_000_000));
        assert_eq!(tt.compute_unix_secs(8_500), Some(1_700_000_003));
        // Never goes backwards even on impossible skew
        assert_eq!(tt.compute_unix_secs(4_000), Some(1_700_000_000));
    }

    #[test]
    fn set_unix_time_secs_zero_clears_sync_even_after_time_advances() {
        let mut tt = TickTimer::from_initialized(DEFAULT_ACLK_HZ);
        tt.set_unix_time_secs(1_798_270_000);
        assert_eq!(tt.unix_time_secs(), Some(1_798_270_000));
        assert_eq!(tt.compute_unix_secs(5_000), Some(1_798_270_005));

        // Resetting with `0` MUST clear `unix_sync = None` so subsequent ticks never
        // report `Some(1..3599)` (`XAUD-02-R3-03`).
        tt.set_unix_time_secs(0);
        assert_eq!(tt.unix_time_secs(), None);
        assert_eq!(tt.compute_unix_secs(1_000), None);
        assert_eq!(tt.compute_unix_secs(60_000), None);
    }
}
