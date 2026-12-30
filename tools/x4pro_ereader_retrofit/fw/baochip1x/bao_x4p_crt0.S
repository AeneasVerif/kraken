/*
 * bao_x4p_crt0.S — Bare-Metal VexRiscv RV32IMAC Startup & Real Trap Handler for Baochip-1x
 *
 * Closes R3-CRIT-10: replaces infinite `_trap_handler: mret` with full caller-saved
 * context save, C IRQ dispatch/acknowledge (`bao_trap_dispatch`), and clean fatal
 * halt on synchronous exceptions (never livelocks re-executing faulting mepc!).
 */

.section .text.entry, "ax"
.globl _entry
_entry:
    .option push
    .option norvc
    jal  x0, _start
    .option pop

.section .text.start, "ax"
.globl _start
_start:
    /* Set up 16-byte aligned main stack at top of 2 MiB SRAM */
    la   sp, _stack_top

    /* Install 16-byte aligned machine trap vector */
    la   t0, _trap_handler
    csrw mtvec, t0

    /* Copy .data from RRAM (_sidata) to Main SRAM (_sdata.._edata) */
    la   t0, _sidata
    la   t1, _sdata
    la   t2, _edata
1:
    bgeu t1, t2, 2f
    lw   t3, 0(t0)
    sw   t3, 0(t1)
    addi t0, t0, 4
    addi t1, t1, 4
    j    1b

    /* Zero .bss (_sbss.._ebss) */
2:
    la   t1, _sbss
    la   t2, _ebss
3:
    bgeu t1, t2, 4f
    sw   zero, 0(t1)
    addi t1, t1, 4
    j    3b

4:
    call bao_x4p_main

5:
    csrci mstatus, 8
    wfi
    j    5b

/*
 * Machine-Mode Trap Handler:
 *   Saves all 16 caller-saved registers (64 bytes, 16-byte aligned stack),
 *   passes (mcause, mepc, mtval) to C `bao_trap_dispatch(a0, a1, a2)`.
 *   - Return 0: interrupt handled & acknowledged -> restore context and mret.
 *   - Return != 0: fatal synchronous trap -> disable MIE and halt cleanly!
 */
.align 4
.globl _trap_handler
_trap_handler:
    addi sp, sp, -64
    sw   ra,  0(sp)
    sw   t0,  4(sp)
    sw   t1,  8(sp)
    sw   t2, 12(sp)
    sw   a0, 16(sp)
    sw   a1, 20(sp)
    sw   a2, 24(sp)
    sw   a3, 28(sp)
    sw   a4, 32(sp)
    sw   a5, 36(sp)
    sw   a6, 40(sp)
    sw   a7, 44(sp)
    sw   t3, 48(sp)
    sw   t4, 52(sp)
    sw   t5, 56(sp)
    sw   t6, 60(sp)

    csrr a0, mcause
    csrr a1, mepc
    csrr a2, mtval
    call bao_trap_dispatch

    bnez a0, _trap_fatal_halt

    lw   ra,  0(sp)
    lw   t0,  4(sp)
    lw   t1,  8(sp)
    lw   t2, 12(sp)
    lw   a0, 16(sp)
    lw   a1, 20(sp)
    lw   a2, 24(sp)
    lw   a3, 28(sp)
    lw   a4, 32(sp)
    lw   a5, 36(sp)
    lw   a6, 40(sp)
    lw   a7, 44(sp)
    lw   t3, 48(sp)
    lw   t4, 52(sp)
    lw   t5, 56(sp)
    lw   t6, 60(sp)
    addi sp, sp, 64
    mret

_trap_fatal_halt:
    csrci mstatus, 8
    wfi
    j    _trap_fatal_halt
