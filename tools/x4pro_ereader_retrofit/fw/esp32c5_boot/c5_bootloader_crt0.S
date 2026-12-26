/*
 * c5_bootloader_crt0.S — Minimal RV32IMAC Startup for ESP32-C5 2nd-Stage Bootloader (@ 0x4085_0000)
 */

.section .text.entry, "ax"
.globl _c5_bl_start
_c5_bl_start:
    la   sp, _c5_bl_stack_top

    la   t0, _c5_bl_sbss
    la   t1, _c5_bl_ebss
1:
    bgeu t0, t1, 2f
    sw   zero, 0(t0)
    addi t0, t0, 4
    j    1b

2:
    call c5_bootloader_2nd_stage_main

3:
    csrci mstatus, 8
    wfi
    j    3b
