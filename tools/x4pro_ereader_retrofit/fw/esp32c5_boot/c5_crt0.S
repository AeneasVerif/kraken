/*
 * c5_crt0.S — Bare-Metal ESP32-C5HF4 RV32IMAC Unified-SRAM Startup, Early WDT Disarm & Trap Vector
 */

.section .text.entry, "ax"
.globl _start
.globl _c5_start
_start:
_c5_start:
    la   sp, _c5_stack_top

    la   t0, _c5_trap_vector
    csrw mtvec, t0

    /* Copy .data only if LMA != VMA (in unified HP_SRAM they match 1:1) */
    la   t0, _c5_sidata
    la   t1, _c5_sdata
    beq  t0, t1, 2f
    la   t2, _c5_edata
1:
    bgeu t1, t2, 2f
    lw   t3, 0(t0)
    sw   t3, 0(t1)
    addi t0, t0, 4
    addi t1, t1, 4
    j    1b

2:
    la   t1, _c5_sbss
    la   t2, _c5_ebss
3:
    bgeu t1, t2, 4f
    sw   zero, 0(t1)
    addi t1, t1, 4
    j    3b

4:
    fence rw, rw
    fence.i
    call c5_wdt_early_init
    call c5_app_main

5:
    csrci mstatus, 8
    wfi
    j    5b

.align 4
.globl _c5_trap_vector
_c5_trap_vector:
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
    call c5_trap_dispatch
    bnez a0, _c5_trap_halt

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

_c5_trap_halt:
    csrci mstatus, 8
    wfi
    j    _c5_trap_halt
