/* K2-E Heterogeneous 4-Core Stream Micro-Stub — Core 3 */
/* 4 B trampoline at 0x0000 + body at 0x0F60 (<= 56 B total, 0 B stack) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    j       _micro_stub
    .org    0x0F60
    .balign 4
    .globl _micro_stub
_micro_stub:
    .option rvc
    c.mv    x11, x19
    c.li    x10, 0
.Ls:
    c.mv    x12, x19
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    c.addi  x11, -4
    c.bnez  x11, .Ls
    /* Signal C3 done (bit 13), wait GO (bit 16) */
    c.lui   x12, 2
    c.mv    x28, x12
    c.lui   x12, 16
    c.mv    x27, x12
    c.mv    x12, x30
    .balign 4
    .option norvc
    jalr    x0, x0, 0
_micro_stub_end:
