/* W7-XP SWAR-Upgraded Fused Kronecker PWM+INTT (p'=769, sh=21) */
    .section .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -2048
    addi    x11, x0, 2016
    addi    x11, x11, 1024
    addi    x11, x11, 1024
    addi    x2, x2, -32
    .option rvc
    c.mv    x12, x31
    c.sw    x12, 16(x11)
    c.jal   fused_pwm_intt
    c.mv    x13, x31
    .option norvc
    addi    x11, x0, 2016
    addi    x11, x11, 1024
    addi    x11, x11, 1024
    .option rvc
    c.lw    x12, 16(x11)
    c.sub   x13, x12
    c.sw    x10, 12(x11)
    c.sw    x13, 16(x11)
    .option norvc
.Lhalt:
    j       .Lhalt

    .balign 4
.Lkmul_l6:
    lw      x12, 0(x8)
    lw      x6, 512(x8)
    mul     a0, a2, t1
    mulhu   a1, a2, t1
    srli    x5, x11, 10
    mul     t0, t0, a5
    mulhu   t0, t0, x27
    .option rvc
    c.mv    x12, x10
    c.slli  x12, 11
    c.srli  x12, 11
    c.add   x12, x5
    .option norvc
    andi    x11, x11, 1023
    srli    x10, x10, 21
    .option rvc
    c.slli  x11, 11
    c.or    x10, x11
    c.mv    x13, x10
    c.lw    x10, 4(x8)
    .option norvc
    lw      x6, 516(x8)
    mul     t0, a0, t1
    mulhu   a1, a0, t1
    srli    x10, x11, 10
    mul     a0, a0, a5
    mulhu   a0, a0, x27
    slli    x6, x5, 11
    srli    x6, x6, 11
    sub     x7, x6, x10
    add     x7, x7, x27
    srli    x5, x5, 21
    andi    x11, x11, 1023
    slli    x11, x11, 11
    or      x6, x5, x11
    sub     x10, x7, x12
    .option rvc
    c.add   x12, x7
    c.add   x10, x26
    .option norvc
    mul     a0, a0, a4
    mulhu   a0, a0, x27
    sub     x11, x6, x13
    .option rvc
    c.add   x13, x6
    c.add   x11, x26
    .option norvc
    mul     a1, a1, a4
    mulhu   a1, a1, x27
    jalr    x0, x1, 0

    .balign 4
.Lswar_uplant:
    srli    x8, x9, 16
    and     x9, x9, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 16
    .option rvc
    c.or    x8, x9
    c.jr    x1
    .option norvc

    .balign 4
fused_pwm_intt:
    .option rvc
    c.addi16sp sp, -48
    c.swsp  x1, 24(sp)
    .option norvc
    addi    x8, x0, 2016
    addi    x10, x8, 512
    sw      x10, 16(x2)
    la      a0, ZETAS_U_BASE
    addi    x9, x10, 248
    addi    x11, x9, 248
    sw      x11, 0(x2)
    addi    x11, x9, -4
    lui     x10, 0x240
    addi    x10, x10, 765
    .option rvc
    c.swsp  x11, 4(sp)
    c.swsp  x10, 8(sp)
    .option norvc
    lui     x10, 0x554
    addi    x10, x10, -1810
    sw      x10, 12(x2)
    addi    x27, x0, 769
    lui     x26, 0x120
    addi    x26, x26, 767
    .balign 4
.Lp1_loop:
    .option rvc
    c.lw    x15, 0(x9)
    c.lwsp  x10, 0(sp)
    c.lw    x14, 4(x10)
    c.jal   .Lkmul_l6
    c.mv    x3, x12
    c.mv    x4, x13
    c.slli  x11, 16
    c.or    x10, x11
    c.swsp  x10, 32(sp)
    c.addi  x8, 8
    c.lw    x15, 4(x9)
    c.addi  x9, 8
    c.lwsp  x10, 0(sp)
    c.lw    x14, 0(x10)
    c.addi  x10, -8
    c.swsp  x10, 0(sp)
    c.jal   .Lkmul_l6
    c.lwsp  x5, 4(sp)
    .option norvc
    lw      x14, 0(x5)
    .option rvc
    c.addi  x5, -4
    c.swsp  x5, 4(sp)
    c.lwsp  x15, 8(sp)
    c.lwsp  x7, 12(sp)
    .option norvc
    sub     x5, x12, x3
    .option rvc
    c.add   x3, x12
    c.add   x5, x15
    .option norvc
    mul     t0, t0, a4
    mulhu   t0, t0, x27
    mul     gp, gp, t2
    mulhu   gp, gp, x27
    sub     x6, x13, x4
    .option rvc
    c.add   x4, x13
    c.add   x6, x15
    .option norvc
    mul     t1, t1, a4
    mulhu   t1, t1, x27
    mul     tp, tp, t2
    mulhu   tp, tp, x27
    .option rvc
    c.slli  x4, 16
    c.slli  x6, 16
    .option norvc
    or      x3, x3, x4
    sw      x3, 504(x8)
    or      x5, x5, x6
    sw      x5, 512(x8)
    .option rvc
    c.lwsp  x15, 32(sp)
    c.mv    x12, x15
    c.slli  x12, 16
    c.srli  x12, 16
    .option norvc
    sub     x5, x10, x12
    srli    x15, x15, 16
    .option rvc
    c.add   x12, x10
    c.add   x5, x27
    .option norvc
    mul     t0, t0, a4
    mulhu   t0, t0, x27
    sub     x6, x11, x15
    .option rvc
    c.add   x15, x11
    c.add   x6, x27
    .option norvc
    mul     t1, t1, a4
    mulhu   t1, t1, x27
    .option rvc
    c.slli  x15, 16
    c.or    x12, x15
    .option norvc
    sw      x12, 508(x8)
    slli    x6, x6, 16
    or      x5, x5, x6
    sw      x5, 516(x8)
    .option rvc
    c.addi  x8, 8
    c.lwsp  x5, 16(sp)
    .option norvc
    bne     s0, t0, .Lp1_loop

    addi    x10, x0, 2016
    addi    x10, x10, 512
    addi    x8, x10, 512
    sw      x8, 28(x2)
    la      x9, ZETAS_U_BASE
    addi    x4, x9, 104
    addi    x8, x9, 48
    sw      x8, 4(x2)
    addi    x8, x9, 16
    .option rvc
    c.addi  x8, 4
    c.swsp  x8, 8(sp)
    .option norvc
    addi    x3, x0, 769
    .option rvc
    c.lui   x11, 16
    c.addi  x11, -1
    .option norvc
    .balign 4
.Lp2_blk:
    addi    x8, x10, 16
    sw      x8, 16(x2)
    .option rvc
    c.lwsp  x8, 4(sp)
    c.lw    x9, 4(x8)
    .option norvc
    lw      x27, 0(x8)
    addi    x8, x8, -8
    .option rvc
    c.swsp  x8, 4(sp)
    c.swsp  x9, 32(sp)
    c.swsp  x27, 36(sp)
    c.lwsp  x8, 8(sp)
    c.lw    x9, 0(x8)
    c.addi  x8, -4
    c.swsp  x8, 8(sp)
    c.swsp  x9, 40(sp)
    .option norvc
    .balign 4
.Lp2_iter:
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
    lui     x1, 0x6020
    addi    x1, x1, 1538
    lw      x27, 12(x4)
    add     x9, x13, x1
    .option rvc
    c.sub   x9, x12
    c.add   x12, x13
    .option norvc
    srli    x8, x9, 16
    and     x9, x9, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 16
    or      x13, x8, x9
    lw      x27, 8(x4)
    add     x9, x15, x1
    .option rvc
    c.sub   x9, x14
    c.add   x14, x15
    .option norvc
    srli    x8, x9, 16
    and     x9, x9, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 16
    or      x15, x8, x9
    lw      x27, 4(x4)
    add     x9, x6, x1
    sub     x9, x9, x5
    srli    x8, x9, 16
    .option rvc
    c.add   x5, x6
    c.and   x9, x11
    .option norvc
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 16
    or      x6, x8, x9
    lw      x27, 0(x4)
    add     x9, x26, x1
    sub     x9, x9, x7
    srli    x8, x9, 16
    .option rvc
    c.add   x7, x26
    c.and   x9, x11
    .option norvc
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 16
    or      x26, x8, x9
    .option rvc
    c.slli  x1, 1
    c.lwsp  x27, 32(sp)
    .option norvc
    add     x9, x14, x1
    .option rvc
    c.sub   x9, x12
    c.add   x12, x14
    .option norvc
    srli    x8, x9, 16
    and     x9, x9, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 16
    or      x14, x8, x9
    add     x9, x15, x1
    .option rvc
    c.sub   x9, x13
    c.add   x13, x15
    .option norvc
    srli    x8, x9, 16
    and     x9, x9, x11
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.swsp  x4, 44(sp)
    .option norvc
    or      x15, x8, x9
    .option rvc
    c.mv    x4, x1
    c.lwsp  x27, 36(sp)
    .option norvc
    add     x9, x7, x4
    sub     x9, x9, x5
    .option rvc
    c.add   x5, x7
    c.jal   .Lswar_uplant
    .option norvc
    add     x9, x26, x4
    sub     x9, x9, x6
    .option rvc
    c.mv    x7, x8
    c.add   x6, x26
    c.jal   .Lswar_uplant
    c.mv    x26, x8
    c.slli  x4, 1
    c.lwsp  x27, 40(sp)
    .option norvc
    add     x9, x5, x4
    .option rvc
    c.sub   x9, x12
    c.add   x12, x5
    c.jal   .Lswar_uplant
    c.mv    x5, x8
    .option norvc
    add     x9, x6, x4
    .option rvc
    c.sub   x9, x13
    c.add   x13, x6
    c.jal   .Lswar_uplant
    c.mv    x6, x8
    .option norvc
    add     x9, x7, x4
    .option rvc
    c.sub   x9, x14
    c.add   x14, x7
    c.jal   .Lswar_uplant
    c.mv    x7, x8
    .option norvc
    add     x9, x26, x4
    sub     x9, x9, x15
    .option rvc
    c.add   x15, x26
    c.jal   .Lswar_uplant
    c.mv    x26, x8
    c.lwsp  x4, 44(sp)
    c.sw    x12, 0(x10)
    c.sw    x13, 16(x10)
    c.sw    x14, 32(x10)
    c.sw    x15, 48(x10)
    .option norvc
    sw      x5, 64(x10)
    sw      x6, 80(x10)
    sw      x7, 96(x10)
    sw      x26, 112(x10)
    .option rvc
    c.addi  x10, 4
    c.lwsp  x8, 16(sp)
    .option norvc
    bne     x10, x8, .Lp2_iter
    addi    x10, x10, 112
    .option rvc
    c.addi  x4, -16
    c.lwsp  x8, 28(sp)
    .option norvc
    bne     x10, x8, .Lp2_blk

    addi    x9, x0, 2016
    addi    x9, x9, 512
    addi    x8, x9, 512
    addi    x1, x9, 128
    addi    x10, x8, 1024
    lw      x3, 4(x10)
    lw      x4, 8(x10)
    lw      x7, 0(x10)
    sw      x7, 32(x2)
    addi    x27, x0, 769
    addi    x26, x0, 1
    la      a1, ZETAS_U_BASE
    .option rvc
    c.lw    x12, 4(x11)
    c.swsp  x12, 0(sp)
    c.lw    x12, 0(x11)
    c.swsp  x12, 4(sp)
    .option norvc
    lui     x12, 0xfe00b
    addi    x12, x12, -1422
    sw      x12, 8(x2)
    lui     x12, 0x7bd6c
    addi    x12, x12, -1938
    .option rvc
    c.swsp  x12, 12(sp)
    c.lui   x12, 6
    .option norvc
    addi    x12, x12, 678
    sw      x12, 28(x2)
    .balign 4
.Lp3_loop:
    lhu     a0, 0(s1)
    lhu     a1, 128(s1)
    lhu     a2, 256(s1)
    lhu     a3, 384(s1)
    slli    x14, x27, 4
    sub     x5, x11, x10
    lw      x15, 0(x2)
    .option rvc
    c.add   x10, x11
    c.add   x5, x14
    .option norvc
    mul     t0, t0, a5
    mulhu   a1, t0, x27
    sub     x5, x13, x12
    lw      x15, 4(x2)
    .option rvc
    c.add   x12, x13
    c.add   x5, x14
    .option norvc
    mul     t0, t0, a5
    mulhu   a3, t0, x27
    .option rvc
    c.lwsp  x14, 8(sp)
    c.lwsp  x15, 12(sp)
    .option norvc
    add     x5, x10, x12
    addi    x5, x5, 705
    sub     x6, x12, x10
    .option rvc
    c.lwsp  x7, 28(sp)
    c.add   x6, x7
    .option norvc
    mul     t0, t0, a4
    mulhu   a0, t0, x27
    mul     t1, t1, a5
    mulhu   a2, t1, x27
    add     x5, x11, x13
    addi    x5, x5, 705
    sub     x6, x13, x11
    addi    x6, x6, 1415
    mul     t0, t0, a4
    mulhu   a1, t0, x27
    mul     t1, t1, a5
    mulhu   a3, t1, x27
    addi    x10, x10, -384
    addi    x11, x11, -384
    addi    x12, x12, -384
    addi    x13, x13, -384
    lw      x14, 32(x2)
    bne     a4, zero, .Lp3_sub
    lw      x5, 0(x8)
    add     x5, x5, x10
    sw      x5, 0(x8)
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    lw      x5, 256(x8)
    add     x5, x5, x11
    sw      x5, 256(x8)
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    lw      x5, 512(x8)
    add     x5, x5, x12
    sw      x5, 512(x8)
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    lw      x5, 768(x8)
    add     x5, x5, x13
    sw      x5, 768(x8)
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    .option rvc
    c.addi  x9, 2
    c.addi  x8, 4
    .option norvc
    bne     s1, ra, .Lp3_loop
    j       .Lp3_done
    .balign 4
.Lp3_sub:
    lw      x5, 0(x8)
    sub     x5, x5, x10
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    lw      x5, 256(x8)
    sub     x5, x5, x11
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    lw      x5, 512(x8)
    sub     x5, x5, x12
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    lw      x5, 768(x8)
    sub     x5, x5, x13
    add     x6, x5, x3
    sltu    t1, t1, tp
    and     x26, x26, x6
    .option rvc
    c.addi  x9, 2
    c.addi  x8, 4
    .option norvc
    bne     s1, ra, .Lp3_loop
    .balign 4
.Lp3_done:
    .option rvc
    c.mv    x10, x26
    c.lwsp  x1, 24(sp)
    c.addi16sp sp, 48
    c.jr    x1
    .option norvc

    .balign 4
    .section .rodata
    .balign 4
    .word   0x00000000
    .word   0x00000000
ZETAS_U_BASE:
    .word   0x3997782e
    .word   0x0d50e509
    .word   0xed06533a
    .word   0x9877d80e
    .word   0x2d463dec
    .word   0x08fd0100
    .word   0x538ed066
    .word   0xc369877e
    .word   0x7782d464
    .word   0x0e508fd1
    .word   0x65339978
    .word   0x7d80d50f
    .word   0x63deb5c4
    .word   0xd00ffaad
    .word   0x154e3b42
    .word   0xd70da61e
    .word   0x65de0b52
    .word   0x54394240
    .word   0x4194ce66
    .word   0x1df60355
    .word   0x518f7ad8
    .word   0x3f403feb
    .word   0xe3b4194d
    .word   0xda61df61
    .word   0xe0b518f8
    .word   0x9423f404
    .word   0x4ce65de1
    .word   0x60354395
    .word   0xf7ad70db
    .word   0x03feab1d
    .word   0xfd563898
    .word   0xa51e4b3d
    .word   0x33443e96
    .word   0x9578d7b9
    .word   0x97cd6634
    .word   0x3c413f96
    .word   0x95ce10a6
    .word   0xb817f803
    .word   0x63897cd7
    .word   0xe4b3c414
    .word   0x43e95ce2
    .word   0x8d7b8180
    .word   0xd6633444
    .word   0x13f9578e
    .word   0xe10a51e5
    .word   0x7f802a9d
    .word   0x558e25f4
    .word   0x4792cf11
    .word   0xd10fa574
    .word   0x5e35ee06
    .word   0xf3598cd2
    .word   0x104fe55f
    .word   0x73842948
    .word   0x05fe00ab
    .word   0xe25f3599
    .word   0x2cf104ff
    .word   0xfa573843
    .word   0x5ee05fe1
    .word   0x98cd10fb
    .word   0xfe55e35f
    .word   0x4294792d
    .word   0xe00aa71e
    .word   0x722f4594
    .word   0x588d2649
    .word   0x29f204aa
    .word   0xd762df0b
    .word   0x9379822a
    .word   0x489279d8
    .word   0xa91cf659
    .word   0x0afc568e
    .word   0xf4593799
    .word   0xd2648928
    .word   0x204a91d0
    .word   0x2df0afc6
    .word   0x98229f21
    .word   0x279d762e
    .word   0xcf6588d3
    .word   0xc568dd0c
    .word   0x8bd164df
    .word   0x23499225
    .word   0x7c812a48
    .word   0xd8b7c2c0
    .word   0xde608a7d
    .word   0x249e75d9
    .word   0x473d9624
    .word   0xbf15a375
    .word   0x164de609
    .word   0x992249e8
    .word   0x12a473da
    .word   0x7c2bf15b
    .word   0x08a7c813
    .word   0xe75d8b7d
    .word   0xd962349a
    .word   0x5a3742ea
    .word   0x6e85d365
    .word   0x3b96cdbc
    .word   0xb06fdab8
    .word   0x44e907a9
    .word   0x6433eeb1
    .word   0xbb6c3145
    .word   0xb7184d3c
    .word   0xa81d4b92
    .word   0x5d36433f
    .word   0x6cdbb6c4
    .word   0xfdab7185
    .word   0x907a81d5
    .word   0x3eeb06fe
    .word   0xc3144e91
    .word   0x84d3b96d
    .word   0xd4b917a3
    .word   0xa174d90d
    .word   0xe5b36edc
    .word   0x1bf6adc7
    .word   0x3a41ea08
    .word   0x0cfbac1c
    .word   0xdb0c513b
    .word   0xc6134ee6
    .word   0x0752e45f
    .word   0x4d90cfbb
    .word   0x36edb0c6
    .word   0x6adc6135
    .word   0x1ea0752f
    .word   0xbac1bf6b
    .word   0xc513a41f
    .word   0x34ee5b37
    .word   0x2e45e8b3
