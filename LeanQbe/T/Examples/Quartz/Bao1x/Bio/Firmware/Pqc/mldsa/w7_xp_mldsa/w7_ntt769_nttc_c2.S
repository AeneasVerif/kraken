/* W7-XP Zero-Barrier K1-5 SWAR 4-core Split-NTT(c) + Ring (p'=769, core=2) */
    .section .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -768
    .option rvc
    c.addi  x2, -32
    c.mv    x10, x31
    c.swsp  x10, 28(sp)
    c.lui   x11, 16
    c.addi  x11, -1
    c.lui   x10, 1
    c.lui   x4, 1
    c.lui   x1, 1
    .option norvc
    addi    x3, x0, 769
    addi    x10, x10, -128
    addi    x4, x4, -256
    addi    x1, x1, -64
    .balign 4
.Lload_in:
    lb      x8, 0(x10)
    lb      x9, 1(x10)
    .option rvc
    c.add   x8, x3
    c.add   x9, x3
    c.slli  x9, 16
    c.or    x8, x9
    .option norvc
    sw      x8, 0(x4)
    lb      x8, 2(x10)
    lb      x9, 3(x10)
    .option rvc
    c.add   x8, x3
    c.add   x9, x3
    c.slli  x9, 16
    c.or    x8, x9
    .option norvc
    sw      x8, 4(x4)
    .option rvc
    c.addi  x10, 4
    c.addi  x4, 8
    .option norvc
    bne     x10, x1, .Lload_in
    lui     x10, 0x1
    .option rvc
    c.lui   x11, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -224
    addi    x11, x11, -288
    addi    x1, x1, -192
    .balign 4
.Lra_d3:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     x10, x1, .Lra_d3
    lui     x10, 0x1
    .option rvc
    c.lui   x11, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -256
    addi    x11, x11, -384
    addi    x1, x1, -224
    .balign 4
.Lra_d2:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     x10, x1, .Lra_d2
    lui     x10, 0x1
    .option rvc
    c.lui   x11, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -160
    addi    x11, x11, -352
    addi    x1, x1, -128
    .balign 4
.Lra_d1:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     x10, x1, .Lra_d1
    .option rvc
    c.lui   x11, 16
    c.addi  x11, -1
    c.lui   x10, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -384
    addi    x1, x1, -352
    lui     x5, 0x15071
    addi    x5, x5, 1287
    la      x4, .Lntt_twid
    lw      x6, 0(x4)
    lw      x7, 4(x4)
    lw      x26, 8(x4)
    .balign 4
.Ll01:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 32(x10)
    .option norvc
    lw      x14, 192(x10)
    lw      x15, 96(x10)
    .option rvc
    c.add   x12, x5
    c.add   x13, x5
    .option norvc
    srli    x8, x14, 16
    and     x9, x14, x11
    mul     x8, x8, x6
    mul     x9, x9, x6
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x14, x12, x8
    add     x12, x12, x8
    srli    x8, x15, 16
    and     x9, x15, x11
    mul     x8, x8, x6
    mul     x9, x9, x6
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x15, x13, x8
    add     x13, x13, x8
    srli    x8, x13, 16
    and     x9, x13, x11
    mul     x8, x8, x7
    mul     x9, x9, x7
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x13, x12, x8
    add     x12, x12, x8
    srli    x8, x15, 16
    and     x9, x15, x11
    mul     x8, x8, x26
    mul     x9, x9, x26
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x15, x14, x8
    add     x14, x14, x8
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 32(x10)
    .option norvc
    sw      x14, 192(x10)
    .option rvc
    c.sw    x15, 96(x10)
    c.addi  x10, 4
    .option norvc
    bne     x10, x1, .Ll01
    lui     x10, 0x1
    .option rvc
    c.lui   x11, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -352
    addi    x11, x11, -160
    addi    x1, x1, -320
    .balign 4
.Lrb_d3:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     x10, x1, .Lrb_d3
    lui     x10, 0x1
    .option rvc
    c.lui   x11, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -384
    addi    x11, x11, -256
    addi    x1, x1, -352
    .balign 4
.Lrb_d2:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     x10, x1, .Lrb_d2
    lui     x10, 0x1
    .option rvc
    c.lui   x11, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -288
    addi    x11, x11, -224
    addi    x1, x1, -256
    .balign 4
.Lrb_d1:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x18, x12
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     x10, x1, .Lrb_d1
    .option rvc
    c.lui   x11, 16
    c.addi  x11, -1
    c.lui   x10, 1
    c.lui   x1, 1
    .option norvc
    addi    x10, x10, -256
    addi    x1, x1, -240
    la      x4, .Lntt_twid + 20
    .balign 4
.Lr8:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 16(x10)
    c.lw    x14, 32(x10)
    c.lw    x15, 48(x10)
    .option norvc
    lw      x5, 64(x10)
    lw      x6, 80(x10)
    lw      x7, 96(x10)
    lw      x26, 112(x10)
    lw      x27, -8(x4)
    srli    x8, x5, 16
    and     x9, x5, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x5, x12, x8
    add     x12, x12, x8
    srli    x8, x6, 16
    and     x9, x6, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x6, x13, x8
    add     x13, x13, x8
    srli    x8, x7, 16
    and     x9, x7, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x7, x14, x8
    add     x14, x14, x8
    srli    x8, x26, 16
    and     x9, x26, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x26, x15, x8
    add     x15, x15, x8
    lw      x27, -4(x4)
    srli    x8, x14, 16
    and     x9, x14, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x14, x12, x8
    add     x12, x12, x8
    srli    x8, x15, 16
    and     x9, x15, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x15, x13, x8
    add     x13, x13, x8
    lw      x27, 0(x4)
    srli    x8, x7, 16
    and     x9, x7, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x7, x5, x8
    add     x5, x5, x8
    srli    x8, x26, 16
    and     x9, x26, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x26, x6, x8
    add     x6, x6, x8
    lw      x27, 4(x4)
    srli    x8, x13, 16
    and     x9, x13, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x13, x12, x8
    add     x12, x12, x8
    lw      x27, 8(x4)
    srli    x8, x15, 16
    and     x9, x15, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x15, x14, x8
    add     x14, x14, x8
    lw      x27, 12(x4)
    srli    x8, x6, 16
    and     x9, x6, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x6, x5, x8
    add     x5, x5, x8
    lw      x27, 16(x4)
    srli    x8, x26, 16
    and     x9, x26, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x26, x7, x8
    add     x7, x7, x8
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 16(x10)
    c.sw    x14, 32(x10)
    c.sw    x15, 48(x10)
    .option norvc
    sw      x5, 64(x10)
    sw      x6, 80(x10)
    sw      x7, 96(x10)
    sw      x26, 112(x10)
    addi    x10, x10, 4
    bne     x10, x1, .Lr8
    lui     x10, 0x1
    .option rvc
    c.lui   x1, 1
    c.lui   x5, 1
    .option norvc
    addi    x10, x10, -256
    addi    x1, x1, -128
    addi    x5, x5, -512
    lui     x6, 0x554
    addi    x6, x6, -1810
    la      x4, .Lntt_twid + 40
    .balign 4
.Lr4:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    .option norvc
    lw      x27, 0(x4)
    srli    x8, x14, 16
    and     x9, x14, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x14, x12, x8
    add     x12, x12, x8
    srli    x8, x15, 16
    and     x9, x15, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x15, x13, x8
    add     x13, x13, x8
    lw      x27, 4(x4)
    srli    x8, x13, 16
    and     x9, x13, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x13, x12, x8
    add     x12, x12, x8
    lw      x27, 8(x4)
    srli    x8, x15, 16
    and     x9, x15, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x15, x14, x8
    add     x14, x14, x8
    srli    x8, x12, 16
    and     x9, x12, x11
    mul     x8, x8, x6
    mul     x9, x9, x6
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 21
    or      x12, x8, x9
    sw      x12, 0(x5)
    srli    x8, x13, 16
    and     x9, x13, x11
    mul     x8, x8, x6
    mul     x9, x9, x6
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 21
    or      x13, x8, x9
    sw      x13, 4(x5)
    srli    x8, x14, 16
    and     x9, x14, x11
    mul     x8, x8, x6
    mul     x9, x9, x6
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 21
    or      x14, x8, x9
    sw      x14, 8(x5)
    srli    x8, x15, 16
    and     x9, x15, x11
    mul     x8, x8, x6
    mul     x9, x9, x6
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 21
    c.addi  x10, 16
    .option norvc
    or      x15, x8, x9
    sw      x15, 12(x5)
    .option rvc
    c.addi  x4, 12
    c.addi  x5, 16
    .option norvc
    bne     x10, x1, .Lr4
    .option rvc
    c.mv    x10, x31
    c.lwsp  x11, 28(sp)
    c.sub   x10, x11
    c.lui   x12, 1
    .option norvc
    addi    x12, x12, -64
    .option rvc
    c.sw    x10, 0(x12)
    c.li    x13, 2
    c.li    x14, 3
    c.lui   x12, 1
    .option norvc
    addi    x12, x12, -768
    .balign 4
.Lring_hop:
    slli    x8, x13, 7
    add     x8, x8, x12
    .option rvc
    c.addi  x13, -1
    c.andi  x13, 3
    .option norvc
    slli    x9, x13, 7
    add     x9, x9, x12
    addi    x15, x8, 128
    .balign 4
.Lring_burst:
    .option rvc
    c.lw    x10, 0(x8)
    c.mv    x18, x10
    c.lw    x10, 4(x8)
    c.mv    x18, x10
    c.lw    x10, 8(x8)
    c.mv    x18, x10
    c.lw    x10, 12(x8)
    c.mv    x18, x10
    c.mv    x10, x17
    c.sw    x10, 0(x9)
    c.mv    x10, x17
    c.sw    x10, 4(x9)
    c.mv    x10, x17
    c.sw    x10, 8(x9)
    c.mv    x10, x17
    c.sw    x10, 12(x9)
    c.addi  x8, 16
    c.addi  x9, 16
    .option norvc
    bne     s0, a5, .Lring_burst
    addi    x14, x14, -1
    bne     a4, zero, .Lring_hop
    .option rvc
    c.mv    x10, x31
    c.lwsp  x11, 28(sp)
    c.sub   x10, x11
    c.lui   x12, 1
    .option norvc
    addi    x12, x12, -64
    .option rvc
    c.sw    x10, 4(x12)
    c.addi16sp sp, 32
    .option norvc
.Lhalt:
    j       .Lhalt
    .balign 4
    .section .rodata
    .balign 4
    .word   0x00000000
.Lntt_twid:
    .word   0xeb5c3699, 0x3997782e, 0x0d50e509, 0x2d463dec
    .word   0x65339978, 0x7d80d50f, 0xe3b4194d, 0xda61df61
    .word   0xe0b518f8, 0x9423f404, 0x558e25f4, 0x6e85d365
    .word   0x3b96cdbc, 0x4792cf11, 0xb06fdab8, 0x44e907a9
    .word   0xd10fa574, 0x6433eeb1, 0xbb6c3145, 0x5e35ee06
    .word   0xb7184d3c, 0xa81d4b92, 0xf3598cd2, 0x5d36433f
    .word   0x6cdbb6c4, 0x104fe55f, 0xfdab7185, 0x907a81d5
    .word   0x73842948, 0x3eeb06fe, 0xc3144e91, 0x05fe00ab
    .word   0x84d3b96d, 0xd4b917a3
