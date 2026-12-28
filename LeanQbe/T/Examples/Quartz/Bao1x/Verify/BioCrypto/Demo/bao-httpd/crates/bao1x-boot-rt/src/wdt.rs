//! Hardware Watchdog (`WDT @ 0x4004_1000`, ARM CMSDK APB Watchdog).
//!
//! Verified against `xous-core/libs/bao1x-hal/src/wdt.rs` and
//! `dabao-sdk/src/bao1x/hardware_wdt/wdt.c`:
//! - Clock: `PCLK = ACLK / 8 = 43.75 MHz` (note: `xous-core/wdt.rs:233` notes `pclk / 2`;
//!   either way a 25 s load at 43.75 MHz gives 50 s hard `WDOGRES` @ 43.75 MHz or 100 s @ 21.875 MHz,
//!   both safely inside the rapid-recovery window — confirm empirically with Stage-0 WDT Canary!).
//! - Two-timeout reset: 1st expiration sets `RAWINTSTAT[0]`; 2nd expiration asserts hard `WDOGRES`.
//! - Magic feed value: ONLY `0x5A` written to `INTCLR` (`0x4004_100C`) feeds the dog; any other
//!   value is silently ignored by silicon.
//! - On Dabao, `boot1` leaves WDT DISABLED when jumping to `0x6006_0400`. Therefore `_start`
//!   arms WDT as Instruction #1 BEFORE stack/BSS/clocks/USB/heap!
//!
//! SAFETY POLICY:
//! - No public `disable()` is exposed; remote Dabao firmware must ALWAYS keep WDT armed.
//! - NEVER call `wdt_feed()` from an interrupt handler, trap handler, or `panic_handler`!

#[cfg(target_arch = "riscv32")]
use crate::regs::{
    WDT_CONTROL, WDT_CONTROL_ENABLE_RESET, WDT_FEED_MAGIC, WDT_INTCLR, WDT_LOAD, WDT_LOCK,
    WDT_LOCK_CLOSE, WDT_LOCK_MAGIC, WDT_RAWINTSTAT, WDT_VALUE, memory_fence, reg_read, reg_write,
};

/// Nominal WDT clock at 700 MHz `fclk` / 350 MHz `aclk` (`PCLK = ACLK / 8 = 43.75 MHz`).
pub const WDT_PCLK_HZ: u32 = 43_750_000;

/// Maximum single-timeout period in ms that fits in the 32-bit reload counter at 43.75 MHz
/// (`u32::MAX / 43_750 = 98_170 ms` -> ~196 s hard reset on 2nd expiry).
pub const WDT_MAX_TIMEOUT_MS: u32 = 98_000;

/// Default Instruction-#1 boot timeout per expiry (25 s @ 43.75 MHz -> 50 s hard `WDOGRES`).
pub const WDT_BOOT_TIMEOUT_SECS: u32 = 25;

/// Raw reload value programmed in `_start` assembly (`25 * 43_750_000 = 1_093_750_000 = 0x4131_4CF0`).
pub const WDT_BOOT_LOAD_TICKS: u32 = WDT_BOOT_TIMEOUT_SECS * WDT_PCLK_HZ;

/// Compute raw WDT reload ticks for a desired single-expiry deadline in milliseconds
/// (hardware reset occurs at `2 * timeout_ms` if unfed).
#[inline]
pub const fn timeout_ms_to_ticks(timeout_ms: u32) -> u32 {
    let clamped = if timeout_ms == 0 {
        1
    } else if timeout_ms > WDT_MAX_TIMEOUT_MS {
        WDT_MAX_TIMEOUT_MS
    } else {
        timeout_ms
    };
    let ticks = (WDT_PCLK_HZ / 1_000) * clamped;
    if ticks == 0 { 1 } else { ticks }
}

/// Arm (or reconfigure) the hardware watchdog with a single-expiry deadline in seconds.
/// Hardware `WDOGRES` fires after `2 * timeout_secs` without a [`wdt_feed()`] call.
///
/// Recommended operational values: `15..=30` s (30..=60 s hard reset).
pub fn wdt_arm_secs(timeout_secs: u32) {
    let ms = timeout_secs.saturating_mul(1_000);
    wdt_arm_ms(ms);
}

/// Arm (or reconfigure) the hardware watchdog with a single-expiry deadline in milliseconds.
/// Hardware `WDOGRES` fires after `2 * timeout_ms` without a [`wdt_feed()`] call.
pub fn wdt_arm_ms(timeout_ms: u32) {
    wdt_arm_raw(timeout_ms_to_ticks(timeout_ms));
}

/// Arm (or reconfigure) the hardware watchdog with a raw 32-bit reload tick count.
///
/// Unlocks `WDT_LOCK` (`0x4004_1C00 = 0x1ACCE551`), writes `LOAD`, clears any stale
/// first-expiry `RAWINTSTAT` via `INTCLR = 0x5A`, sets `CONTROL = 0b11` (`RESEN | INTEN`),
/// and re-locks `WDT_LOCK`.
pub fn wdt_arm_raw(load_ticks: u32) {
    let load = if load_ticks == 0 { 1 } else { load_ticks };
    #[cfg(target_arch = "riscv32")]
    unsafe {
        reg_write(WDT_LOCK, WDT_LOCK_MAGIC);
        memory_fence();
        reg_write(WDT_LOAD, load);
        reg_write(WDT_INTCLR, WDT_FEED_MAGIC);
        reg_write(WDT_CONTROL, WDT_CONTROL_ENABLE_RESET);
        memory_fence();
        reg_write(WDT_LOCK, WDT_LOCK_CLOSE);
        memory_fence();
    }
    #[cfg(not(target_arch = "riscv32"))]
    let _ = load;
}

/// Feed the hardware watchdog (`INTCLR = 0x5A`) to reload the counter and clear any
/// first-expiry interrupt flag.
///
/// **CRITICAL**: Call ONLY from the healthy main event loop — NEVER from an ISR,
/// trap handler, or panic handler!
#[inline]
pub fn wdt_feed() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        reg_write(WDT_LOCK, WDT_LOCK_MAGIC);
        memory_fence();
        reg_write(WDT_INTCLR, WDT_FEED_MAGIC);
        memory_fence();
        reg_write(WDT_LOCK, WDT_LOCK_CLOSE);
        memory_fence();
    }
}

/// Current WDT down-counter value in raw ticks.
#[inline]
pub fn wdt_remaining_ticks() -> u32 {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        reg_read(WDT_VALUE)
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        0
    }
}

/// Approximate remaining time until the next WDT expiry (in ms at `PCLK = 43.75 MHz`).
#[inline]
pub fn wdt_remaining_ms() -> u32 {
    wdt_remaining_ticks() / (WDT_PCLK_HZ / 1_000)
}

/// Returns `true` if `(WDT_CONTROL & 0b11) == WDT_CONTROL_ENABLE_RESET` (both `INTEN` and `RESEN` enabled).
#[inline]
pub fn wdt_is_enabled() -> bool {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        (reg_read(WDT_CONTROL) & 0b11) == WDT_CONTROL_ENABLE_RESET
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        false
    }
}

/// Returns `true` if the first WDT timeout has already fired (`RAWINTSTAT[0] == 1`).
/// The next expiry without a [`wdt_feed()`] will assert hard `WDOGRES`.
#[inline]
pub fn wdt_first_timeout_expired() -> bool {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        (reg_read(WDT_RAWINTSTAT) & 1) != 0
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boot_load_constant_matches_asm() {
        assert_eq!(WDT_BOOT_LOAD_TICKS, 0x4131_4CF0);
        assert_eq!(WDT_BOOT_LOAD_TICKS, 1_093_750_000);
        assert_eq!(timeout_ms_to_ticks(25_000), WDT_BOOT_LOAD_TICKS);
    }

    #[test]
    fn timeout_clamping_never_overflows() {
        assert_eq!(timeout_ms_to_ticks(0), 43_750);
        assert_eq!(timeout_ms_to_ticks(u32::MAX), 98_000 * 43_750);
    }
}
