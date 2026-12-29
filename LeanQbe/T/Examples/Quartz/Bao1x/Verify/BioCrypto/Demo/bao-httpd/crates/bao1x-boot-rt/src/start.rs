//! RV32IMAC startup assembly (`_entry`, `_start`, `_trap_entry`) for Baochip-1x.
//!
//! Layout under `bao1x.x` (RRAM boot):
//! - `0x6006_0000..0x6006_02FF`: 768 B `SignatureInFlash` (prepended by `tools/mkuf2.py`)
//! - `0x6006_0300`: `_entry` (`j _start`, 32-bit `jal x0, +0x100`) — dual-compat with
//!   `jal x0, +0x300` trampoline & legacy `boot1`
//! - `0x6006_0400`: `_start` — exact jump target of current `xous-core` `boot1` (`HEADER_LEN = 0x400`)
//!
//! Layout under `bao1x_sram.x` (Stage-1.5 SRAM boot):
//! - `0x6100_0000`: `_start` directly
//!
//! INSTRUCTION-#1 HARDWARE WATCHDOG INVARIANT:
//! The very first hardware register writes in `_start` (immediately after masking interrupts,
//! BEFORE stack, `.data`, `.bss`, clocks, USB, or heap) unlock and arm `WDT @ 0x4004_1000`
//! with a 25 s reload (`0x4131_4CF0` @ `PCLK = 43.75 MHz` -> 50 s hard `WDOGRES`).

#[cfg(all(target_arch = "riscv32", feature = "entry"))]
core::arch::global_asm!(
    r#"
    /* Dual-entry trampoline at 0x6006_0300 (right after 768 B SIGBLOCK). */
    .section .text.entry, "ax", @progbits
    .option push
    .option norvc
    .globl _entry
    .type _entry, @function
_entry:
    j _start
    .size _entry, . - _entry
    .option pop

    /* Primary entry point: 0x6006_0400 (bao1x.x) or 0x6100_0000 (bao1x_sram.x). */
    .section .text.start, "ax", @progbits
    .align 2
    .globl _start
    .type _start, @function
_start:
    /* 1. Clear mstatus.MPRV (0x20000) & mstatus.MIE (0x8) and mask mie immediately
     *    (boot1 or a prior Sv32 environment may leave pending IRQs or MPRV=1; BAORT-44-L1). */
    li      t0, 0x20008
    csrc    mstatus, t0
    csrw    mie, zero

    /* 2. INSTRUCTION-#1 HARDWARE WATCHDOG ARM (WDT @ 0x4004_1000).
     *    Executes BEFORE touching RAM, sp, gp, .data, .bss, clocks, USB, or heap!
     *    - Unlock:  0x4004_1C00 = 0x1ACCE551
     *    - Load:    0x4004_1000 = 0x4131_4CF0 (25 s @ PCLK 43.75 MHz -> 50 s hard WDOGRES)
     *    - Clear:   0x4004_100C = 0x5A        (clear any stale 1st-expiry RIS)
     *    - Control: 0x4004_1008 = 0b11        (RESEN | INTEN)
     *    - Lock:    0x4004_1C00 = 0x0
     */
    li      t0, 0x40041000
    li      t1, 0x1ACCE551
    li      t2, 0x40041C00
    sw      t1, 0(t2)
    fence   iorw, iorw

    li      t1, {wdt_boot_load}
    sw      t1, 0x00(t0)
    li      t1, 0x5A
    sw      t1, 0x0C(t0)
    li      t1, 0x3
    sw      t1, 0x08(t0)
    fence   iorw, iorw

    sw      zero, 0(t2)
    fence   iorw, iorw

    /* 3. Initialize global pointer (norelax prevents relaxing la gp into mv gp, gp!). */
    .option push
    .option norelax
    la      gp, __global_pointer$
    .option pop

    /* 4. Initialize main stack pointer at top of SRAM (below dedicated trap stack). */
    la      sp, _main_stack_top

    /* 5. Install machine trap vector (direct mode, 4-byte aligned). */
    la      t0, _trap_entry
    csrw    mtvec, t0

    /* 6. Zero .bss in SRAM. */
    la      t0, _sbss
    la      t1, _ebss
1:
    bgeu    t0, t1, 2f
    sw      zero, 0(t0)
    addi    t0, t0, 4
    j       1b
2:

    /* 7. Copy .data from LMA (RRAM) to VMA (SRAM); skipped when _sidata == _sdata (SRAM boot). */
    la      t0, _sidata
    la      t1, _sdata
    la      t2, _edata
    beq     t0, t1, 4f
3:
    bgeu    t1, t2, 4f
    lw      t3, 0(t0)
    sw      t3, 0(t1)
    addi    t0, t0, 4
    addi    t1, t1, 4
    j       3b
4:

    /* 8. Copy .sram_hot code from LMA (RRAM) to VMA (SRAM); skipped when _sisram_hot == _ssram_hot (SRAM boot). */
    la      t0, _sisram_hot
    la      t1, _ssram_hot
    la      t2, _esram_hot
    beq     t0, t1, 6f
5:
    bgeu    t1, t2, 6f
    lw      t3, 0(t0)
    sw      t3, 0(t1)
    addi    t0, t0, 4
    addi    t1, t1, 4
    j       5b
6:

    /* 9. Flush VexRiscv D-cache (.word 0x500F) BEFORE I-cache (fence.i) so copied .sram_hot code is coherent (`LOW-1`). */
    fence   iorw, iorw
    .word   0x500F
    nop
    nop
    nop
    nop
    fence.i
    nop
    nop
    nop
    nop

    /* 10. Jump into Rust application entry `extern "C" fn bao1x_main() -> !`. */
    call    bao1x_main

    /* Unreachable fallback: force clean reboot back to boot1 (never WFI, never feed WDT). */
    call    bao1x_rt_soft_reboot_to_boot1
7:
    j       7b
    .size _start, . - _start

    /* Machine-mode trap handler on dedicated trap stack.
     * NEVER feeds WDT; prints trap CSRs to DUART and triggers soft_reboot_to_boot1().
     * LOW-2: Reloads gp (norelax) and redirects mtvec to a 4-byte-aligned halt stub (NO wfi!)
     * before entering Rust so a corrupted gp or double-fault cannot loop printing forever. */
    .section .text.trap, "ax", @progbits
    .align 2
    .globl _trap_entry
    .type _trap_entry, @function
_trap_entry:
    /* LOW-02: Clear mstatus.MPRV (0x20000) & mstatus.MIE (0x8) and mask mie immediately
     * so trap stack, DUART, and reboot MMIO execute with physical M-mode addressing. */
    li      t0, 0x20008
    csrc    mstatus, t0
    csrw    mie, zero
    csrw    mscratch, sp
    la      sp, _trap_stack_top
    .option push
    .option norelax
    la      gp, __global_pointer$
    .option pop
    la      t0, _trap_double_fault_halt
    csrw    mtvec, t0
    csrr    a0, mcause
    csrr    a1, mepc
    csrr    a2, mtval
    call    bao1x_rt_trap_handler
    .align 2
_trap_double_fault_halt:
    j       _trap_double_fault_halt
    .size _trap_entry, . - _trap_entry
"#,
    wdt_boot_load = const crate::wdt::WDT_BOOT_LOAD_TICKS,
);

/// Default machine trap handler invoked by `_trap_entry`.
/// Does NOT feed WDT; writes crash registers to DUART and immediately calls
/// [`crate::soft_reboot_to_boot1()`].
#[cfg(all(target_arch = "riscv32", feature = "entry"))]
#[unsafe(no_mangle)]
pub extern "C" fn bao1x_rt_trap_handler(mcause: usize, mepc: usize, mtval: usize) -> ! {
    use crate::duart::Duart;

    // `Helium #97 MED-1`: Scrub secrets ONCE immediately on trap entry, strictly BEFORE
    // DUART writes so private keys cannot linger in SRAM/BIO if DUART stalls or WDT fires.
    crate::invoke_panic_scrub_hook_once();

    // BAORT-44-L4: Abort remaining trap diagnostics immediately on first DUART timeout.
    let _ = Duart::try_write_bytes(b"\r\n!TRAP mcause=")
        && Duart::try_write_hex_u32(mcause as u32)
        && Duart::try_write_bytes(b" mepc=")
        && Duart::try_write_hex_u32(mepc as u32)
        && Duart::try_write_bytes(b" mtval=")
        && Duart::try_write_hex_u32(mtval as u32)
        && Duart::try_write_bytes(b"\r\n");

    crate::soft_reboot_to_boot1()
}
