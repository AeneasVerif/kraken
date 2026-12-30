/* W5-C 3-Core FIFO-Broadcast Self-Overlay Loader — Core 1 (Core 3 DISABLED!) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    j       _ovl3_loader
    .org    0x0FC0
    .globl _ovl3_loader
_ovl3_loader:
    .option rvc
    c.mv    x11, x17
    c.mv    x18, x11
    c.li    x10, 0
    c.nop
    .option norvc
    beqz    x11, .Lldr_halt
.Lldr_loop:
    .option rvc
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 0(x10)
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 4(x10)
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 8(x10)
    c.mv    x12, x17
    c.mv    x18, x12
    c.sw    x12, 12(x10)
    .option norvc
    addi    x10, x10, 16
    bne     x10, x11, .Lldr_loop
    jalr    zero, zero, 0
.Lldr_halt:
    .word   0x00000000
