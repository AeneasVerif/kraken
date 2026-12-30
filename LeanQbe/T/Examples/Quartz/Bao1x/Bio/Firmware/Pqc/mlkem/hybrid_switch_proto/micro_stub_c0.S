/* K2-E Heterogeneous 4-Core Stream Micro-Stub — Core 0 */
/* 4 B trampoline at 0x0000 + body at 0x0F30 (<= 56 B total, 0 B stack) */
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
.Lf_dma:
    c.lw    x12, 0(x13)
    c.mv    x17, x12
    c.addi  x13, 4
    c.addi  x11, -4
    c.bnez  x11, .Lf_dma
    c.lw    x11, 0(x13)
    c.addi  x13, 4
    c.li    x10, 0
.Ls_dma:
    c.lw    x12, 0(x13)
    c.sw    x12, 0(x10)
    c.addi  x13, 4
    c.addi  x10, 4
    c.addi  x11, -4
    c.bnez  x11, .Ls_dma
#else
    .option rvc
    c.mv    x11, x16
#ifdef MEASURE_X31
    c.mv    x8, x31
#endif
.Lf:
    c.mv    x12, x16
    c.mv    x17, x12
    c.addi  x11, -4
    c.bnez  x11, .Lf
    c.mv    x11, x16
    c.li    x10, 0
.Ls:
    c.mv    x12, x16
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    c.addi  x11, -4
    c.bnez  x11, .Ls
#endif
    /* Wait for C1+C2+C3 done (bit 15 = 0x8000), then release all (bit 16 = 0x10000) */
    c.lui   x12, 8
    c.mv    x27, x12
    c.mv    x12, x30
    c.lui   x12, 16
    c.mv    x28, x12
#ifdef MEASURE_X31
    c.mv    x10, x31
    c.sub   x10, x8
#endif
    .balign 4
    .option norvc
    jalr    x0, x0, 0
_micro_stub_end:
