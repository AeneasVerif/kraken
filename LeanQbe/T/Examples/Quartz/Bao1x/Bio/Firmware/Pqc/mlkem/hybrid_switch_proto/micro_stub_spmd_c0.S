/* K2-E Ultra-Tiny SPMD Broadcast Micro-Stub — Core 0 */
/* 4 B trampoline at 0x0000 + body at 0x0F30 (28-36 B FIFO / 40-60 B 4x-unrolled DMA) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    j       _micro_stub
    .org    0x0F30
    .balign 4
    .globl _micro_stub
_micro_stub:
#ifdef USE_EXT_DMA
    .option rvc
    c.mv    x13, x16
    c.lw    x11, 0(x13)
    c.addi  x13, 4
#ifdef MEASURE_X31
    c.mv    x8, x31
#endif
    c.mv    x17, x11
    c.li    x10, 0
.L_dma:
    c.lw    x12, 0(x13)
    c.mv    x17, x12
    c.sw    x12, 0(x10)
    c.lw    x12, 4(x13)
    c.mv    x17, x12
    c.sw    x12, 4(x10)
    c.lw    x12, 8(x13)
    c.mv    x17, x12
    c.sw    x12, 8(x10)
    c.lw    x12, 12(x13)
    c.mv    x17, x12
    c.sw    x12, 12(x10)
    c.addi  x13, 16
    c.addi  x10, 16
    c.addi  x11, -16
    c.bnez  x11, .L_dma
#else
    .option rvc
    c.mv    x11, x16
    c.mv    x17, x11
    c.li    x10, 0
.L:
    c.mv    x12, x16
    c.mv    x17, x12
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    c.addi  x11, -4
    c.bnez  x11, .L
#endif
    /* Wait for C3 last-word completion (bit 15 = 0x8000) */
    c.lui   x12, 8
    c.mv    x27, x12
    c.mv    x12, x30
#ifdef MEASURE_X31
    c.mv    x10, x31
    c.sub   x10, x8
#endif
    .balign 4
    .option norvc
    jalr    x0, x0, 0
_micro_stub_end:
