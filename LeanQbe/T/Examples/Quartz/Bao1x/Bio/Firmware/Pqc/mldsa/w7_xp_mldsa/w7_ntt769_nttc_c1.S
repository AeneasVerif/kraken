/* W7-XP Zero-Barrier K1-5 SWAR 4-core Split-NTT(c) + Ring (p'=769, core=1) */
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
    addi    x10, x10, -256
    addi    x11, x11, -320
    addi    x1, x1, -224
    .balign 4
.Lra_d3:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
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
    addi    x10, x10, -160
    addi    x11, x11, -288
    addi    x1, x1, -128
    .balign 4
.Lra_d2:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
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
    addi    x10, x10, -192
    addi    x11, x11, -384
    addi    x1, x1, -160
    .balign 4
.Lra_d1:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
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
    lw      x12, 0(x10)
    lw      x13, 160(x10)
    .option rvc
    c.add   x12, x5
    c.lw    x14, 64(x10)
    c.lw    x15, 96(x10)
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
    .option rvc
    c.add   x14, x8
    c.sw    x12, 0(x10)
    .option norvc
    sw      x13, 160(x10)
    sw      x14, 64(x10)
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
    addi    x10, x10, -384
    addi    x11, x11, -192
    addi    x1, x1, -352
    .balign 4
.Lrb_d3:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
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
    addi    x10, x10, -288
    addi    x11, x11, -160
    addi    x1, x1, -256
    .balign 4
.Lrb_d2:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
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
    addi    x10, x10, -320
    addi    x11, x11, -256
    addi    x1, x1, -288
    .balign 4
.Lrb_d1:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.mv    x17, x12
    c.mv    x17, x13
    c.mv    x17, x14
    c.mv    x17, x15
    c.mv    x12, x16
    c.mv    x13, x16
    c.mv    x14, x16
    c.mv    x15, x16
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
    addi    x5, x5, -640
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
    c.li    x13, 1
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
    c.mv    x17, x10
    c.lw    x10, 4(x8)
    c.mv    x17, x10
    c.lw    x10, 8(x8)
    c.mv    x17, x10
    c.lw    x10, 12(x8)
    c.mv    x17, x10
    c.mv    x10, x16
    c.sw    x10, 0(x9)
    c.mv    x10, x16
    c.sw    x10, 4(x9)
    c.mv    x10, x16
    c.sw    x10, 8(x9)
    c.mv    x10, x16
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
    .word   0xeb5c3699, 0x3997782e, 0x0d50e509, 0x9877d80e
    .word   0x7782d464, 0x0e508fd1, 0x4194ce66, 0x1df60355
    .word   0x518f7ad8, 0x3f403feb, 0x63897cd7, 0x8bd164df
    .word   0x23499225, 0xe4b3c414, 0x7c812a48, 0xd8b7c2c0
    .word   0x43e95ce2, 0xde608a7d, 0x249e75d9, 0x8d7b8180
    .word   0x473d9624, 0xbf15a375, 0xd6633444, 0x164de609
    .word   0x992249e8, 0x13f9578e, 0x12a473da, 0x7c2bf15b
    .word   0xe10a51e5, 0x08a7c813, 0xe75d8b7d, 0x7f802a9d
    .word   0xd962349a, 0x5a3742ea
