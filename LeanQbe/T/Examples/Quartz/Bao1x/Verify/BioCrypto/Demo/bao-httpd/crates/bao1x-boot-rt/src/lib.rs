#![no_std]
//! Bare-metal Baochip-1x (`bao1x` / Dabao) RV32IMAC startup runtime, clocks,
//! Instruction-#1 hardware watchdog auto-recovery, `TickTimer` (`bao_traits::Clock`),
//! cache flush, and safe `soft_reboot_to_boot1()`.
//!
//! # Anti-Brick & Remote-Recovery Guarantees
//! 1. **Instruction-#1 WDT (`0x4004_1000`)**: `_start` masks IRQs and arms WDT (25 s @ 43.75 MHz
//!    `PCLK`, 2× expiry = 50 s hard `WDOGRES`) BEFORE touching stack, `.data`, `.bss`, clocks,
//!    USB, or heap.
//! 2. **Panic & Trap Auto-Recovery**: Neither `_trap_entry` nor `#[panic_handler]` ever feeds
//!    WDT; both emit bounded DUART diagnostics and call [`soft_reboot_to_boot1()`], with WDT
//!    standing behind them as an unconditional hardware fallback.
//! 3. **Clean `soft_reboot_to_boot1()`**: Clears `AOBUREG[1].warm_boot`, halts Corigine UDC if
//!    clocked, asserts Dabao `PC13` (`SE0`) LOW for ~200 ms, and writes `SFR_RCURST0 = 0x55AA`.
//!    Under Dabao's factory `BootWaitCoding == Enable`, the board ALWAYS lands cleanly back in
//!    `boot1` UF2 + USB CDC REPL.
//! 4. **Zero Forbidden Hardware Accesses**: Never touches `RRC` (`0x4000_0000`), `EVC`
//!    (`0x4004_4000`), RRAM `< 0x6006_0000` (`boot0`/`boot1`), RRAM `>= 0x603D_A000`
//!    (OWC/ACL/Slots/IFR), `BootWaitCoding`, AORAM erratum offsets (`0x5030_0000..0x20`,
//!    `0x5030_2000..0x20`), `wfi`, or `flip-link`.

pub mod clocks;
pub mod duart;
pub mod heap;
pub mod regs;
pub mod se0;
pub mod sram_trim;
pub mod start;
pub mod static_slot;
pub mod timer;
pub mod wdt;

pub use clocks::{ClockConfig, DEFAULT_ACLK_HZ, DEFAULT_FCLK_HZ, ResetReason, init_clock_asic};
pub use duart::{BOOT_LOG_CAP, Duart, boot_log_cursor, boot_log_read_from, boot_log_snapshot};
pub use heap::GuardedLinkerHeap;
pub use se0::{usb_se0_assert, usb_se0_release};
pub use sram_trim::{DABAO_VDD_LDO_BOOT_MV, apply_sram_trims};
pub use static_slot::{StaticBuf, StaticSlot};
pub use timer::{TickTimer, cycle_counter, cycles_to_ns, cycles_to_us, delay_at_sysfreq, delay_us};
pub use wdt::{
    WDT_BOOT_LOAD_TICKS, WDT_BOOT_TIMEOUT_SECS, WDT_PCLK_HZ, wdt_arm_ms, wdt_arm_raw, wdt_arm_secs,
    wdt_feed, wdt_first_timeout_expired, wdt_is_enabled, wdt_remaining_ms, wdt_remaining_ticks,
};

/// RAII guard that atomically clears `mstatus.MIE` (bit 3) and restores its previous state
/// on drop. Omits `nomem` on both CSR instructions so LLVM cannot hoist MMIO accesses across
/// the critical section boundary.
pub(crate) struct MieGuard {
    #[cfg(target_arch = "riscv32")]
    prev_mie: u32,
}

impl MieGuard {
    #[inline(always)]
    pub(crate) unsafe fn mask() -> Self {
        #[cfg(target_arch = "riscv32")]
        {
            let prev: u32;
            unsafe {
                core::arch::asm!("csrrci {0}, mstatus, 8", out(reg) prev, options(nostack));
            }
            Self { prev_mie: prev & 8 }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            Self {}
        }
    }
}

impl Drop for MieGuard {
    #[inline(always)]
    fn drop(&mut self) {
        #[cfg(target_arch = "riscv32")]
        if self.prev_mie != 0 {
            unsafe {
                core::arch::asm!("csrs mstatus, {0}", in(reg) self.prev_mie, options(nostack));
            }
        }
    }
}

/// Mask M-mode interrupts (`MIE = 0x8`, `mie = 0`) and clear `MPRV` (`0x20000`) so secret
/// scrubbing, panic DUART output, and reboot MMIO execute with physical M-mode addressing.
/// Omits `nomem` so LLVM cannot reorder memory/MMIO accesses across this barrier (`BAORT-44-M1`).
#[cfg(target_arch = "riscv32")]
#[inline(always)]
unsafe fn mask_irqs_and_mprv() {
    unsafe {
        core::arch::asm!(
            "csrc mstatus, {mask}",
            "csrw mie, zero",
            mask = in(reg) 0x0002_0008u32,
            options(nostack, preserves_flags),
        );
    }
}

/// Lock-free single-shot panic/trap secret-scrub callback pointer (`Helium #64 HIGH-1` /
/// `Helium #97 LOW-11` strict provenance).
///
/// Stores `hook as *mut ()` (`null_mut()` = none). Uses `Release` on registration and
/// `swap(null_mut(), AcqRel)` on invocation so the hook executes at most once and cannot
/// infinitely recurse if it panics/traps.
static PANIC_SCRUB_HOOK: core::sync::atomic::AtomicPtr<()> =
    core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());

/// Register a lock-free zeroization/scrub callback invoked at most once in the panic handler
/// and machine-trap / [`soft_reboot_to_boot1`] path right before reset (`Helium #64 HIGH-1`).
///
/// The hook must be minimal, non-blocking, and must NEVER feed WDT, execute `wfi`, read `RRC_CR`,
/// or write `0x4000_x0F0`. Re-entrancy is unconditionally prevented via atomic `swap(null, AcqRel)`.
#[inline]
pub fn register_panic_scrub_hook(hook: fn()) {
    PANIC_SCRUB_HOOK.store(hook as *mut (), core::sync::atomic::Ordering::Release);
}

/// Clear any previously registered panic/trap scrub hook.
#[inline]
pub fn clear_panic_scrub_hook() {
    PANIC_SCRUB_HOOK.store(core::ptr::null_mut(), core::sync::atomic::Ordering::Release);
}

/// Atomically take (`swap(null, AcqRel)`) and invoke the registered panic/trap scrub hook at most
/// once (`Helium #64 HIGH-1` / `Helium #97 LOW-11`).
#[inline]
pub(crate) fn invoke_panic_scrub_hook_once() {
    let ptr = PANIC_SCRUB_HOOK.swap(core::ptr::null_mut(), core::sync::atomic::Ordering::AcqRel);
    if !ptr.is_null() {
        // SAFETY: `ptr` was stored exclusively by `register_panic_scrub_hook(hook: fn())`
        // as a non-null `fn()` pointer via `hook as *mut ()`, preserving strict provenance.
        let hook: fn() = unsafe { core::mem::transmute(ptr) };
        hook();
    }
}

/// Define the bare-metal entry point invoked by `_start` after Instruction-#1 WDT arming,
/// `.bss` zeroing, `.data` copy, and cache flush.
///
/// # Example
/// ```ignore
/// bao1x_boot_rt::entry!(main);
/// fn main() -> ! {
///     let (_clks, clock) = bao1x_boot_rt::early_init(true);
///     loop {
///         bao1x_boot_rt::wdt_feed();
///         clock.delay_ms(500);
///     }
/// }
/// ```
#[macro_export]
macro_rules! entry {
    ($path:path) => {
        #[unsafe(export_name = "bao1x_main")]
        pub extern "C" fn __bao1x_rt_main() -> ! {
            let f: fn() -> ! = $path;
            f()
        }
    };
}

/// Exact VexRiscv D-cache + I-cache flush (`fence iorw, iorw` -> `.word 0x500F` -> `fence.i`,
/// flushing D-cache strictly BEFORE invalidating I-cache per `R2-MED-03`).
#[inline(always)]
pub fn cache_flush() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        core::arch::asm!(
            "fence iorw, iorw",
            ".word 0x500F",
            "nop",
            "nop",
            "nop",
            "nop",
            "fence.i",
            "nop",
            "nop",
            "nop",
            "nop",
            options(nostack, preserves_flags),
        );
    }
    #[cfg(not(target_arch = "riscv32"))]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}

/// Standard Baochip-1x Dabao early initialization:
/// 1. Applies 0.8V (`810 mV`) SRAM voltage trims (`RBIST_WRP @ 0x4004_5000`).
/// 2. Configures ASIC clocks to 700 MHz `fclk` / 350 MHz `aclk` / 175 MHz `hclk` /
///    87.5 MHz `iclk` / 43.75 MHz `pclk` / ~100 MHz `perclk` (with `fast_bio` selectable,
///    zero `wfi`, `clktop` clock-skipping OFF).
/// 3. Initializes `TICKTIMER @ 0xE001_B000` at 1 ms/tick (`bao_traits::Clock`).
/// 4. Flushes caches and feeds WDT once so the full boot budget starts clean after PLL lock.
pub fn early_init(fast_bio: bool) -> (ClockConfig, TickTimer) {
    #[cfg(target_arch = "riscv32")]
    {
        sram_trim::apply_sram_trims(DABAO_VDD_LDO_BOOT_MV);
        let clks = unsafe { clocks::init_clock_asic(DEFAULT_FCLK_HZ, fast_bio, true) };
        let tick = TickTimer::init(clks.aclk_hz);
        cache_flush();
        wdt::wdt_feed();
        (clks, tick)
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        let clks = ClockConfig {
            fclk_hz: DEFAULT_FCLK_HZ,
            aclk_hz: DEFAULT_ACLK_HZ,
            hclk_hz: clocks::DEFAULT_HCLK_HZ,
            iclk_hz: clocks::DEFAULT_ICLK_HZ,
            pclk_hz: clocks::DEFAULT_PCLK_HZ,
            perclk_hz: clocks::TARGET_PERCLK_HZ,
            fast_bio,
        };
        let tick = TickTimer::from_initialized(clks.aclk_hz);
        (clks, tick)
    }
}

/// Replace the machine trap vector (`mtvec`, direct mode).
///
/// # Safety
/// `handler_addr` must be 4-byte aligned and point to a valid machine-mode trap handler.
#[inline]
pub unsafe fn set_mtvec(handler_addr: usize) {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        // BAORT-44-M1: Omit `nomem` so LLVM cannot reorder memory/MMIO accesses across `mtvec` update.
        core::arch::asm!(
            "csrw mtvec, {addr}",
            addr = in(reg) (handler_addr & !0x3),
            options(nostack, preserves_flags),
        );
    }
    #[cfg(not(target_arch = "riscv32"))]
    let _ = handler_addr;
}

/// Returns the `(start, len)` of the unallocated SRAM heap region (`_sheap .. _eheap`)
/// provided by `bao1x.x` or `bao1x_sram.x`.
#[cfg(target_arch = "riscv32")]
pub fn heap_region() -> (*mut u8, usize) {
    unsafe extern "C" {
        static mut _sheap: core::cell::UnsafeCell<u8>;
        static _eheap: u8;
    }
    let start_addr = core::ptr::addr_of_mut!(_sheap) as usize;
    let end_addr = core::ptr::addr_of!(_eheap) as usize;
    let len = end_addr.saturating_sub(start_addr);
    (core::ptr::with_exposed_provenance_mut(start_addr), len)
}

/// Safety margin kept below `cur_sp` when wiping the unused main stack from a main-stack frame.
pub const MAIN_STACK_WIPE_REDZONE_BYTES: usize = 256;

/// Compute the byte range `[start, end)` of unused main stack that is safe to volatile-zero.
///
/// - When `cur_sp` is on the main stack (`stack_bottom <= cur_sp <= stack_top`), returns
///   `Some((stack_bottom, cur_sp.saturating_sub(redzone)))` (or `None` if empty), leaving all
///   active frames above `cur_sp - redzone` untouched.
/// - When `cur_sp` is inside `_trap_stack` (`cur_sp > stack_top`), clamps strictly to
///   `Some((stack_bottom, stack_top))` so the dead main stack is scrubbed while touching
///   **0 bytes** of `_trap_stack`.
#[inline]
pub fn compute_unused_main_stack_span(
    stack_bottom: usize,
    stack_top: usize,
    cur_sp: usize,
    redzone: usize,
) -> Option<(usize, usize)> {
    if stack_bottom >= stack_top {
        return None;
    }
    let end = if cur_sp > stack_top {
        // Running on `_trap_stack` (above `_main_stack_top`): strictly clamp to `stack_top`
        // so `_trap_stack` is never touched.
        stack_top
    } else {
        cur_sp.saturating_sub(redzone)
    };
    if end <= stack_bottom {
        None
    } else {
        Some((stack_bottom, end))
    }
}

/// Volatile-zero `[ptr .. ptr + len)` with 32-bit word stores for the aligned interior,
/// byte stores for unaligned head/tail, and a trailing `SeqCst` compiler fence.
///
/// # Safety
/// `ptr` must be valid for writes of `len` contiguous bytes (or null / `len == 0`).
#[inline(never)]
pub unsafe fn volatile_zero_bytes(ptr: *mut u8, len: usize) {
    if ptr.is_null() || len == 0 {
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
        return;
    }
    let mut off = 0usize;
    while off < len && ((ptr as usize).wrapping_add(off) & 3) != 0 {
        unsafe { core::ptr::write_volatile(ptr.add(off), 0) };
        off += 1;
    }
    let words_end = off + ((len - off) & !3);
    while off < words_end {
        unsafe { core::ptr::write_volatile(ptr.add(off).cast::<u32>(), 0) };
        off += 4;
    }
    while off < len {
        unsafe { core::ptr::write_volatile(ptr.add(off), 0) };
        off += 1;
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Volatile-zero ONLY the unused portion of the main stack (`_stack_bottom .. current_sp`),
/// strictly clamped by [`compute_unused_main_stack_span`] so it NEVER touches `_trap_stack`
/// or any active stack frame.
///
/// # Safety
/// Must only be called when no live references point into the unused main stack region
/// below `sp - MAIN_STACK_WIPE_REDZONE_BYTES` (or into the dead main stack when executing
/// on `_trap_stack` during trap/panic scrub).
#[inline(never)]
pub unsafe fn wipe_unused_main_stack() {
    #[cfg(target_arch = "riscv32")]
    {
        unsafe extern "C" {
            static mut _stack_bottom: core::cell::UnsafeCell<u8>;
            static _main_stack_top: u8;
        }
        let stack_bottom = core::ptr::addr_of_mut!(_stack_bottom) as usize;
        let stack_top = core::ptr::addr_of!(_main_stack_top) as usize;
        let cur_sp: usize;
        unsafe {
            core::arch::asm!(
                "mv {}, sp",
                out(reg) cur_sp,
                options(nomem, nostack, preserves_flags),
            );
        }
        if let Some((start, end)) = compute_unused_main_stack_span(
            stack_bottom,
            stack_top,
            cur_sp,
            MAIN_STACK_WIPE_REDZONE_BYTES,
        ) {
            unsafe {
                volatile_zero_bytes(core::ptr::with_exposed_provenance_mut(start), end - start);
            }
        }
    }
}

/// Bounded busy-spin on `rdcycle` with a hard iteration cap so it always terminates
/// even if `rdcycle` is frozen or clocks are slow. Never executes `wfi` or feeds WDT.
fn bounded_cycle_spin(target_cycles: u64, max_iters: u32) {
    #[cfg(target_arch = "riscv32")]
    {
        let start = timer::cycle_counter();
        let mut iters = 0u32;
        while timer::cycle_counter().wrapping_sub(start) < target_cycles && iters < max_iters {
            iters += 1;
            core::hint::spin_loop();
        }
    }
    #[cfg(not(target_arch = "riscv32"))]
    let _ = (target_cycles, max_iters);
}

/// Trigger a clean SoC hardware reset (`SFR_RCURST0 = 0x55AA`) that lands reliably back
/// in `boot1` UF2 + USB CDC REPL mode under Dabao's factory `BootWaitCoding == Enable`.
///
/// Sequence (verified against `boot1/src/main.rs:407-437`, `boot1/src/repl.rs:136-158`,
/// and `BAO1X_ERRATA_AND_ISSUES.md` §4.1):
/// 1. Mask all CPU interrupts (never feeds WDT).
/// 2. Clear `AOBUREG[1].warm_boot` (bit 1 at `0x4006_5004`) so `boot1` does NOT auto-boot.
///    (Never touches AORAM soft-reset erratum ranges `0x5030_0000..0x20` or `0x5030_2000..0x20`.)
/// 3. If Corigine UDC clock gate (`ICLKGR` bit 4 = `0x10`) is enabled, clear `USBCMD.INT_ENABLE`
///    and `USBCMD.RUN_STOP` (`0x5020_2420`).
/// 4. Drive Dabao `PC13` (`SE0`) LOW for ~200 ms so the host sees a clean USB disconnect.
/// 5. Write `0x0000_55AA` to `SYSCTRL.SFR_RCURST0` (`0x4004_0080`).
/// 6. Spin forever (NO `wfi`, NO WDT feed) with WDT as unconditional fallback.
#[unsafe(export_name = "bao1x_rt_soft_reboot_to_boot1")]
pub extern "C" fn soft_reboot_to_boot1() -> ! {
    #[cfg(target_arch = "riscv32")]
    {
        use regs::{
            AOBUREG_FLAGS, BACKUP_FLAG_WARM_BOOT_BIT, CORIGINE_USBCMD, CORIGINE_USBCMD_INT_ENABLE,
            CORIGINE_USBCMD_RUN_STOP, ICLKGR_UDC_BIT, RCURST_MAGIC, SYSCTRL_SFR_ICLKGR,
            SYSCTRL_SFR_RCURST0, memory_fence, reg_read, reg_write,
        };

        unsafe {
            mask_irqs_and_mprv();
        }

        // `Helium #64 HIGH-1`: Invoke any registered secret-scrub hook ONCE before reset
        // (covers machine-trap handler `bao1x_rt_trap_handler` and direct `soft_reboot_to_boot1`
        // callers; already consumed if invoked from `bao1x_panic_handler`).
        invoke_panic_scrub_hook_once();

        unsafe {
            // Ensure boot1 sees warm_boot == false (stays in recovery REPL/UF2 under bootwait=Enable).
            let flags = reg_read(AOBUREG_FLAGS);
            reg_write(AOBUREG_FLAGS, flags & !BACKUP_FLAG_WARM_BOOT_BIT);

            // Halt Corigine UDC cleanly if its ICLK gate (bit 4 = 0x10) is currently enabled.
            if (reg_read(SYSCTRL_SFR_ICLKGR) & ICLKGR_UDC_BIT) != 0 {
                let cmd = reg_read(CORIGINE_USBCMD);
                reg_write(
                    CORIGINE_USBCMD,
                    cmd & !(CORIGINE_USBCMD_RUN_STOP | CORIGINE_USBCMD_INT_ENABLE),
                );
            }
            memory_fence();
        }

        // Force hardware USB SE0 disconnect on Dabao PC13 for ~200 ms @ 350 MHz ACLK.
        se0::usb_se0_assert();
        bounded_cycle_spin(70_000_000, 35_000_000);

        // Assert full SoC reset (`SFR_RCURST0 = 0x55AA`).
        unsafe {
            reg_write(SYSCTRL_SFR_RCURST0, RCURST_MAGIC);
            memory_fence();
        }
    }

    #[cfg(not(target_arch = "riscv32"))]
    {
        invoke_panic_scrub_hook_once();
        bounded_cycle_spin(70_000_000, 35_000_000);
    }

    // Unconditional fallback: wait without WFI and without feeding WDT so hardware WDOGRES fires.
    loop {
        core::hint::spin_loop();
    }
}

/// Hard upper bound on bytes emitted over DUART by the panic handler (`LOW-02`) so verbose
/// panic payloads cannot stall recovery or risk encroaching on the hardware WDT timeout.
pub const PANIC_DUART_MAX_BYTES: usize = 256;

#[cfg(any(test, all(target_arch = "riscv32", feature = "panic-reboot")))]
struct BoundedDuartWriter {
    remaining: usize,
    written: usize,
    timed_out: bool,
}

#[cfg(any(test, all(target_arch = "riscv32", feature = "panic-reboot")))]
impl BoundedDuartWriter {
    #[inline]
    const fn new(limit: usize) -> Self {
        Self {
            remaining: limit,
            written: 0,
            timed_out: false,
        }
    }

    /// Write bytes using a custom byte sink, aborting all remaining output immediately on the
    /// first `false` (timeout) so an unclocked DUART never burns `256 * TX_SPIN_LIMIT` (`BAORT-44-L4`).
    fn write_with(&mut self, bytes: &[u8], mut try_emit: impl FnMut(u8) -> bool) {
        if self.timed_out || self.remaining == 0 {
            return;
        }
        let take = bytes.len().min(self.remaining);
        for &b in &bytes[..take] {
            if !try_emit(b) {
                self.timed_out = true;
                self.remaining = 0;
                return;
            }
            self.remaining -= 1;
            self.written += 1;
        }
    }
}

#[cfg(any(test, all(target_arch = "riscv32", feature = "panic-reboot")))]
impl core::fmt::Write for BoundedDuartWriter {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.write_with(s.as_bytes(), Duart::try_write_byte);
        Ok(())
    }
}

/// Default panic handler: masks `MIE`/`mie`/`MPRV`, immediately scrubs registered secrets via
/// [`invoke_panic_scrub_hook_once`] (`NEON23-BOOTRT-02`), NEVER feeds WDT, emits bounded
/// (`<= 256 B`) panic info over DUART (aborting on first TX timeout), drains briefly (~10 ms),
/// and triggers [`soft_reboot_to_boot1()`].
#[cfg(all(target_arch = "riscv32", feature = "panic-reboot"))]
#[panic_handler]
fn bao1x_panic_handler(info: &core::panic::PanicInfo<'_>) -> ! {
    use core::fmt::Write;

    unsafe {
        mask_irqs_and_mprv();
    }

    // `Helium #64 HIGH-1` / `NEON23-BOOTRT-02`: Scrub secrets ONCE (re-entrancy-guarded via
    // `swap(null_mut(), AcqRel)`) IMMEDIATELY after masking `MIE`/`mie`/`MPRV`, strictly BEFORE DUART
    // formatting and the ~10 ms drain spin so keys cannot linger if DUART stalls or WDT fires.
    invoke_panic_scrub_hook_once();

    let mut duart = BoundedDuartWriter::new(PANIC_DUART_MAX_BYTES);
    let _ = writeln!(duart, "\r\n!PANIC: {}", info);

    // Brief drain (~10 ms @ 350 MHz ACLK) without feeding WDT.
    bounded_cycle_spin(3_500_000, 2_000_000);

    soft_reboot_to_boot1()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn iclkgr_udc_bit_is_bit4_not_bio_bit7() {
        assert_eq!(regs::ICLKGR_UDC_BIT, 0x10);
        assert_eq!(regs::ICLKGR_UDC_BIT, 1 << 4);
        assert_eq!(regs::ICLKGR_BIO_BIT, 0x80);
        assert_eq!(regs::ICLKGR_BIO_BIT, 1 << 7);
        assert_ne!(regs::ICLKGR_UDC_BIT, regs::ICLKGR_BIO_BIT);
    }

    #[test]
    fn host_safe_mmio_wrappers_do_not_segfault() {
        apply_sram_trims(DABAO_VDD_LDO_BOOT_MV);
        let (clks, tick) = early_init(true);
        assert_eq!(clks.fclk_hz, DEFAULT_FCLK_HZ);
        assert_eq!(tick.aclk_hz(), DEFAULT_ACLK_HZ);
        wdt_feed();
        wdt_arm_secs(25);
        assert_eq!(wdt_remaining_ticks(), 0);
        assert!(!wdt_is_enabled());
        assert!(!wdt_first_timeout_expired());
        usb_se0_assert();
        usb_se0_release();
        Duart::init(48);
        delay_at_sysfreq(1, 48_000_000);
        let _ = ResetReason::read();
    }

    #[test]
    fn panic_duart_writer_enforces_256_byte_cap() {
        use core::fmt::Write;
        let mut w = BoundedDuartWriter::new(PANIC_DUART_MAX_BYTES);
        for _ in 0..20 {
            let _ = write!(w, "0123456789abcdef0123456789abcdef");
        }
        assert_eq!(w.written, PANIC_DUART_MAX_BYTES);
        assert_eq!(w.remaining, 0);
        assert!(!w.timed_out);
    }

    #[test]
    fn panic_duart_writer_aborts_remaining_output_on_first_timeout() {
        let mut w = BoundedDuartWriter::new(PANIC_DUART_MAX_BYTES);
        let mut calls = 0usize;
        w.write_with(b"abcdef", |_| {
            calls += 1;
            calls <= 2 // 3rd byte times out
        });
        assert!(w.timed_out);
        assert_eq!(w.written, 2);
        assert_eq!(w.remaining, 0);
        assert_eq!(calls, 3);

        // Subsequent writes after timeout must emit zero bytes and never call the sink again.
        w.write_with(b"more panic text", |_| {
            calls += 1;
            true
        });
        assert_eq!(calls, 3);
        assert_eq!(w.written, 2);
    }

    #[test]
    fn panic_scrub_hook_runs_once_and_prevents_reentrancy_helium64_high1() {
        use core::sync::atomic::{AtomicUsize, Ordering};

        static CALL_COUNT: AtomicUsize = AtomicUsize::new(0);

        fn reentrant_scrub_hook() {
            CALL_COUNT.fetch_add(1, Ordering::SeqCst);
            // Simulate a panic/trap occurring INSIDE the scrub hook and re-invoking the hook path:
            // must NOT infinitely recurse because `swap(null_mut(), AcqRel)` already cleared the slot!
            invoke_panic_scrub_hook_once();
        }

        CALL_COUNT.store(0, Ordering::SeqCst);
        clear_panic_scrub_hook();
        invoke_panic_scrub_hook_once();
        assert_eq!(CALL_COUNT.load(Ordering::SeqCst), 0);

        register_panic_scrub_hook(reentrant_scrub_hook);
        invoke_panic_scrub_hook_once();
        assert_eq!(CALL_COUNT.load(Ordering::SeqCst), 1);

        // Subsequent invocation must be a no-op until re-registered.
        invoke_panic_scrub_hook_once();
        assert_eq!(CALL_COUNT.load(Ordering::SeqCst), 1);

        // Clearing before invoke prevents execution.
        register_panic_scrub_hook(reentrant_scrub_hook);
        clear_panic_scrub_hook();
        invoke_panic_scrub_hook_once();
        assert_eq!(CALL_COUNT.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn unused_main_stack_span_clamps_strictly_below_trap_stack() {
        let stack_bottom = 0x611E_EFE0usize;
        let stack_top = 0x611F_EFE0usize;
        let trap_stack_top = 0x611F_FFE0usize;
        let redzone = MAIN_STACK_WIPE_REDZONE_BYTES;

        // Executing on `_trap_stack` (`cur_sp > stack_top`): must clamp strictly to
        // `stack_bottom..stack_top` and NEVER touch a single byte of `_trap_stack`.
        for trap_sp in [stack_top + 4, stack_top + 128, trap_stack_top - 64, trap_stack_top] {
            let span = compute_unused_main_stack_span(stack_bottom, stack_top, trap_sp, redzone);
            assert_eq!(span, Some((stack_bottom, stack_top)));
            let (_, end) = span.unwrap();
            assert!(end <= stack_top, "trap stack must never be touched (0 B)");
        }

        // Executing on main stack: zeroes `stack_bottom .. cur_sp - redzone`, leaving
        // active stack frames untouched.
        let main_sp = 0x611F_A000usize;
        let span = compute_unused_main_stack_span(stack_bottom, stack_top, main_sp, redzone);
        assert_eq!(span, Some((stack_bottom, main_sp - redzone)));

        // Simulated buffer verification: active main-stack frames and trap stack stay intact.
        let mut buf = [0xA5u8; 4096];
        let base = 0x1000usize;
        let main_top = base + 3072; // [0..3072) = main stack, [3072..4096) = trap stack
        let sim_sp = base + 2048;
        let (s, e) = compute_unused_main_stack_span(base, main_top, sim_sp, 256).unwrap();
        unsafe { volatile_zero_bytes(buf.as_mut_ptr().add(s - base), e - s) };
        assert!(buf[..1792].iter().all(|&b| b == 0));
        assert!(buf[1792..3072].iter().all(|&b| b == 0xA5));
        assert!(buf[3072..].iter().all(|&b| b == 0xA5));

        // Trap-stack simulation: wipes entire main stack [0..3072), 0 B of trap stack [3072..4096).
        buf.fill(0xA5);
        let (ts, te) = compute_unused_main_stack_span(base, main_top, main_top + 512, 256).unwrap();
        unsafe { volatile_zero_bytes(buf.as_mut_ptr().add(ts - base), te - ts) };
        assert!(buf[..3072].iter().all(|&b| b == 0));
        assert!(buf[3072..].iter().all(|&b| b == 0xA5));

        // Edge cases: cur_sp near/below stack_bottom or invalid bounds return None.
        assert_eq!(
            compute_unused_main_stack_span(stack_bottom, stack_top, stack_bottom + 64, redzone),
            None
        );
        assert_eq!(
            compute_unused_main_stack_span(stack_bottom, stack_top, stack_bottom - 16, redzone),
            None
        );
        assert_eq!(
            compute_unused_main_stack_span(stack_top, stack_top, stack_top, redzone),
            None
        );
    }
}
