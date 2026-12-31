/* K2-E Heterogeneous 4-Core Stream Micro-Stub — Core 1 */
/* 4 B trampoline at 0x0000 + body at 0x0F50 (<= 56 B total, 0 B stack) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    j       _micro_stub
    .org    0x0F50
    .balign 4
    .globl _micro_stub
_micro_stub:
    .option rvc
    c.mv    x11, x17
.Lf:
    c.mv    x12, x17
    c.mv    x18, x12
    c.addi  x11, -4
    c.bnez  x11, .Lf
    c.mv    x11, x17
    c.li    x10, 0
.Ls:
    c.mv    x12, x17
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    c.addi  x11, -4
    c.bnez  x11, .Ls
    /* Wait C2+C3 (bit 14), signal C1..C3 (bit 15), wait GO (bit 16) */
    c.lui   x12, 4
    c.mv    x27, x12
    c.mv    x12, x30
    c.lui   x12, 8
    c.mv    x28, x12
    c.lui   x12, 16
    c.mv    x27, x12
    c.mv    x12, x30
    .balign 4
    .option norvc
    jalr    x0, x0, 0
_micro_stub_end:
