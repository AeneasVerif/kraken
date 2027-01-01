#![no_std]
#![no_main]

//! Stage-0 Baochip-1x **WDT Canary** (`riscv32imac-unknown-none-elf`).
//!
//! Verifies the full remote-safety startup path before deploying `bao-httpd`:
//! 1. `_start` arms WDT (`0x4004_1000`, 25 s @ 43.75 MHz `PCLK` -> 50 s hard `WDOGRES`)
//!    as Instruction #1 before RAM/clocks/USB.
//! 2. `early_init(true)` applies 810 mV SRAM trims, locks 700 MHz `fclk` / 350 MHz `aclk` /
//!    43.75 MHz `pclk` / ~100 MHz `perclk`, and starts `TickTimer` (`bao_traits::Clock`).
//! 3. Releases Dabao `PC13` (`SE0`), logs reset reason, WDT state, `TickTimer` (`now_ms`),
//!    and `rdcycle` calibration over DUART (`0x4004_2000`).
//! 4. Runs a short healthy heartbeat loop feeding WDT (`0x5A`), then intentionally triggers
//!    `soft_reboot_to_boot1()` (`SFR_RCURST0 = 0x55AA`) to prove automated return to `boot1`.

use core::alloc::{GlobalAlloc, Layout};
use core::fmt::Write;
use core::ptr::null_mut;

use bao_traits::Clock;
use bao1x_boot_rt::{
    Duart, ResetReason, cycle_counter, cycles_to_us, early_init, heap_region,
    soft_reboot_to_boot1, usb_se0_release, wdt_feed, wdt_is_enabled, wdt_remaining_ms,
};

/// Zero-allocation global allocator for Stage-0 WDT Canary (`bao-traits` links `alloc`).
struct NullAlloc;
unsafe impl GlobalAlloc for NullAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: NullAlloc = NullAlloc;

bao1x_boot_rt::entry!(canary_main);

fn canary_main() -> ! {
    // Capture reset reason before clock init.
    let reset = ResetReason::read();

    // Bring up SRAM trims, 700/350/100/43.75 MHz clocks, and 1 ms TickTimer.
    let (clks, mut clock) = early_init(true);
    usb_se0_release();

    let (heap_ptr, heap_len) = heap_region();
    let mut duart = Duart;
    let _ = writeln!(
        duart,
        "\r\n=== BAO1X STAGE-0 WDT CANARY ALIVE ===\r\n\
         reset=0x{:04x} (wdt={} sw_chip={}) wdt_en={} wdt_rem={}ms\r\n\
         fclk={}MHz aclk={}MHz pclk={}kHz perclk={}kHz\r\n\
         heap=0x{:08x} ({} KiB)",
        reset.0,
        reset.wdt_reset() as u8,
        reset.sw_chip_reset() as u8,
        wdt_is_enabled() as u8,
        wdt_remaining_ms(),
        clks.fclk_hz / 1_000_000,
        clks.aclk_hz / 1_000_000,
        clks.pclk_hz / 1_000,
        clks.perclk_hz / 1_000,
        heap_ptr as usize,
        heap_len / 1024,
    );

    // Exercise `bao_traits::Clock` epoch tracking + `rdcycle` calibration.
    clock.set_unix_time_secs(1_735_689_600);
    let c0 = cycle_counter();
    clock.delay_ms(10);
    let c1 = cycle_counter();
    let measured_us = cycles_to_us(c1.wrapping_sub(c0), clks.aclk_hz);
    let _ = writeln!(
        duart,
        "cal: 10ms ticktimer = {} us (rdcycle), now_ms={}, unix={:?}",
        measured_us,
        clock.now_ms(),
        clock.unix_time_secs(),
    );

    // 5 healthy heartbeats (5 s total), feeding WDT only from the healthy main loop.
    for beat in 1u32..=5 {
        wdt_feed();
        let _ = writeln!(
            duart,
            "canary beat {}/5 t={}ms wdt_rem={}ms",
            beat,
            clock.now_ms(),
            wdt_remaining_ms(),
        );
        clock.delay_ms(1_000);
    }

    let _ = writeln!(duart, "canary complete -> soft_reboot_to_boot1()");
    soft_reboot_to_boot1()
}
