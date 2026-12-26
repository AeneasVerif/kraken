/*
 * bao_boot0_crt0.S — Bare-Metal VexRiscvAxi4 RV32IMAC Startup for Two-Hop Signed Stage-A Verifier
 *
 * Closes R1-H13, R1-M30 & R2K-H1 (a)+(b):
 *   - 0x6006_0000..0x6006_02FF (.boot_sig)      : 768 B upstream `SignatureInFlash` (`0x3000006F` = `jal x0, +0x300`)
 *   - 0x6006_0300..0x6006_03FF (.text.entry)    : 256 B `_boot0_entry` trampoline (`0x1000006F` = `jal x0, +0x100`)
 *   - 0x6006_0400              (.text.boot0_start): `_boot0_start` startup -> `bao_boot0_entry()`
 *
 * Accesses ONLY CSRs in taped-out `VexRiscvAxi4` 37-CSR `CsrId.all` (`mtvec=0x305`, `mstatus=0x300`,
 * `mepc=0x341`, `mcause=0x342`, `mtval=0x343`); ZERO PMP CSRs (`0x3A0..0x3BF`).
 */

.section .text.entry, "ax"
.globl _boot0_entry
_boot0_entry:
    .option push
    .option norvc
    jal  x0, _boot0_start
    .option pop

.section .text.boot0_start, "ax"
.globl _boot0_start
_boot0_start:
    la   sp, _boot0_stack_top

    la   t0, _boot0_trap_handler
    csrw mtvec, t0

    la   t0, _boot0_sidata
    la   t1, _boot0_sdata
    la   t2, _boot0_edata
1:
    bgeu t1, t2, 2f
    lw   t3, 0(t0)
    sw   t3, 0(t1)
    addi t0, t0, 4
    addi t1, t1, 4
    j    1b

2:
    la   t1, _boot0_sbss
    la   t2, _boot0_ebss
3:
    bgeu t1, t2, 4f
    sw   zero, 0(t1)
    addi t1, t1, 4
    j    3b

4:
    call bao_boot0_entry

5:
    csrci mstatus, 8
    wfi
    j    5b

.align 4
.globl _boot0_trap_handler
_boot0_trap_handler:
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

    bnez a0, _boot0_trap_fatal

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

_boot0_trap_fatal:
    csrci mstatus, 8
    wfi
    j    _boot0_trap_fatal
