/* Auto-generated W5-D 1-core-per-poly fused Kronecker PWM+INTT (p'=769, sh=21, no-r0-store) */
.option rvc
.section .text
.globl _start
.balign 4
_start:
    lui     sp, 1
    addi    sp, sp, -2048
    .option norvc
    addi    sp, sp, -32
    .option rvc
    addi    t1, zero, 2016
    addi    t1, t1, 1024
    addi    t1, t1, 1024
    .option norvc
    mv      t0, x31
    .option rvc
    sw      t0, 16(t1)
    jal     ra, fused_pwm_intt
    mv      t2, x31
    addi    t1, zero, 2016
    addi    t1, t1, 1024
    addi    t1, t1, 1024
    lw      t0, 16(t1)
    sub     t2, t2, t0
    sw      a0, 12(t1)
    sw      t2, 16(t1)
.Lhalt:
    j       .Lhalt

.balign 4
.Lkmul_l6:
    lw      t0, 0(s0)
    lw      t1, 512(s0)
    mul     a0, t0, t1
    mulhu   a1, t0, t1
    srli    t0, a1, 10
    mul     t0, t0, a5
    mulhu   t0, t0, x27
    slli    t1, a0, 11
    srli    t1, t1, 11
    add     a2, t1, t0
    srli    t0, a0, 21
    andi    t1, a1, 1023
    .option norvc
    slli    t1, t1, 11
    .option rvc
    or      a3, t0, t1
    lw      t0, 4(s0)
    lw      t1, 516(s0)
    mul     a0, t0, t1
    mulhu   a1, t0, t1
    srli    t0, a1, 10
    mul     t0, t0, a5
    mulhu   t0, t0, x27
    slli    t1, a0, 11
    srli    t1, t1, 11
    sub     t1, t1, t0
    add     t2, t1, x27
    srli    t0, a0, 21
    andi    t1, a1, 1023
    .option norvc
    slli    t1, t1, 11
    .option rvc
    or      t1, t0, t1
    add     a0, a2, t2
    sub     t2, t2, a2
    .option norvc
    add     t2, t2, x26
    .option rvc
    mul     t2, t2, a4
    mulhu   a2, t2, x27
    add     a1, a3, t1
    sub     t1, t1, a3
    .option norvc
    add     t1, t1, x26
    .option rvc
    mul     t1, t1, a4
    mulhu   a3, t1, x27
    ret

.balign 4
fused_pwm_intt:
    addi    sp, sp, -48
    sw      ra, 24(sp)
    addi    s0, zero, 2016
    addi    t0, s0, 512
    .option norvc
    sw      t0, 16(sp)
    .option rvc
    la      t0, ZETAS_U_BASE
    addi    s1, t0, 256
    addi    t1, s1, 248
    .option norvc
    sw      t1, 0(sp)
    .option rvc
    addi    t1, s1, -4
    .option norvc
    sw      t1, 4(sp)
    .option rvc
    lui     t0, 0x240
    addi    t0, t0, 765
    .option norvc
    sw      t0, 8(sp)
    .option rvc
    lui     t0, 0x554
    addi    t0, t0, -1810
    .option norvc
    sw      t0, 12(sp)
    .option rvc
    addi    x27, zero, 769
    lui     x26, 0x120
    addi    x26, x26, 767
.balign 4
.Lp1_loop:
    lw      a5, 0(s1)
    lw      t1, 0(sp)
    lw      a4, 4(t1)
    jal     ra, .Lkmul_l6
    mv      gp, a0
    mv      tp, a1
    slli    a3, a3, 16
    or      a2, a2, a3
    sw      a2, 32(sp)
    addi    s0, s0, 8
    lw      a5, 4(s1)
    addi    s1, s1, 8
    lw      t1, 0(sp)
    lw      a4, 0(t1)
    addi    t1, t1, -8
    sw      t1, 0(sp)
    jal     ra, .Lkmul_l6
    lw      t0, 4(sp)
    lw      a4, 0(t0)
    addi    t0, t0, -4
    sw      t0, 4(sp)
    lw      a5, 8(sp)
    lw      t2, 12(sp)
    add     t0, gp, a0
    sub     t1, a0, gp
    .option norvc
    add     t1, t1, a5
    .option rvc
    mul     t1, t1, a4
    mulhu   t1, t1, x27
    mul     t0, t0, t2
    mulhu   t0, t0, x27
    sh      t0, 504(s0)
    sh      t1, 512(s0)
    add     t0, tp, a1
    sub     t1, a1, tp
    .option norvc
    add     t1, t1, a5
    .option rvc
    mul     t1, t1, a4
    mulhu   t1, t1, x27
    mul     t0, t0, t2
    mulhu   t0, t0, x27
    sh      t0, 506(s0)
    sh      t1, 514(s0)
    .option norvc
    lw      t2, 32(sp)
    .option rvc
    slli    t0, t2, 16
    srli    t0, t0, 16
    srli    a5, t2, 16
    add     t1, t0, a2
    sub     t2, a2, t0
    .option norvc
    add     t2, t2, x27
    .option rvc
    mul     t2, t2, a4
    mulhu   t2, t2, x27
    sh      t1, 508(s0)
    sh      t2, 516(s0)
    add     t1, a5, a3
    sub     t2, a3, a5
    .option norvc
    add     t2, t2, x27
    .option rvc
    mul     t2, t2, a4
    mulhu   t2, t2, x27
    sh      t1, 510(s0)
    sh      t2, 518(s0)
    addi    s0, s0, 8
    lw      t0, 16(sp)
    bne     s0, t0, .Lp1_loop

    addi    s1, zero, 2016
    addi    s1, s1, 512
    addi    t0, s1, 512
    .option norvc
    sw      t0, 28(sp)
    .option rvc
    la      t1, ZETAS_U_BASE
    addi    s0, t1, 112
    addi    t0, t1, 56
    .option norvc
    sw      t0, 4(sp)
    .option rvc
    addi    t0, t1, 28
    .option norvc
    sw      t0, 8(sp)
    .option rvc
    slli    x26, x27, 2
    lw      ra, 12(sp)
.balign 4
.Lp2_blk:
    addi    t0, s1, 16
    sw      t0, 16(sp)
    lw      t0, 4(sp)
    lw      t1, 4(t0)
    lw      t2, 0(t0)
    addi    t0, t0, -8
    sw      t0, 4(sp)
    sw      t1, 32(sp)
    sw      t2, 36(sp)
    .option norvc
    lw      t0, 8(sp)
    .option rvc
    lw      t1, 0(t0)
    addi    t0, t0, -4
    sw      t0, 8(sp)
    sw      t1, 40(sp)
.balign 4
.Lp2_iter:
    lhu     a0, 0(s1)
    lhu     a1, 16(s1)
    lhu     a2, 32(s1)
    lhu     a3, 48(s1)
    lhu     a4, 64(s1)
    lhu     a5, 80(s1)
    lhu     gp, 96(s1)
    lhu     tp, 112(s1)
    lw      t2, 12(s0)
    sub     t0, a1, a0
    .option norvc
    add     a0, a0, a1
    .option rvc
    addi    t0, t0, 1538
    mul     t0, t0, t2
    mulhu   a1, t0, x27
    lw      t2, 8(s0)
    sub     t0, a3, a2
    .option norvc
    add     a2, a2, a3
    .option rvc
    addi    t0, t0, 1538
    mul     t0, t0, t2
    mulhu   a3, t0, x27
    lw      t2, 4(s0)
    sub     t0, a5, a4
    .option norvc
    add     a4, a4, a5
    .option rvc
    addi    t0, t0, 1538
    mul     t0, t0, t2
    mulhu   a5, t0, x27
    lw      t2, 0(s0)
    sub     t0, tp, gp
    .option norvc
    add     gp, gp, tp
    .option rvc
    addi    t0, t0, 1538
    mul     t0, t0, t2
    mulhu   tp, t0, x27
    .option norvc
    lw      t2, 32(sp)
    .option rvc
    sub     t0, a2, a0
    add     a0, a0, a2
    add     t0, t0, x26
    mul     t0, t0, t2
    mulhu   a2, t0, x27
    sub     t0, a3, a1
    add     a1, a1, a3
    add     t0, t0, x27
    mul     t0, t0, t2
    mulhu   a3, t0, x27
    .option norvc
    lw      t2, 36(sp)
    .option rvc
    sub     t0, gp, a4
    add     a4, a4, gp
    add     t0, t0, x26
    mul     t0, t0, t2
    mulhu   gp, t0, x27
    sub     t0, tp, a5
    add     a5, a5, tp
    add     t0, t0, x27
    mul     t0, t0, t2
    mulhu   tp, t0, x27
    .option norvc
    lw      t2, 40(sp)
    .option rvc
    slli    t1, x26, 1
    sub     t0, a4, a0
    add     a0, a0, a4
    add     t0, t0, t1
    mul     t0, t0, t2
    mulhu   a4, t0, x27
    mul     a0, a0, ra
    mulhu   a0, a0, x27
    sub     t0, a5, a1
    .option norvc
    add     a1, a1, a5
    .option rvc
    addi    t0, t0, 1538
    mul     t0, t0, t2
    mulhu   a5, t0, x27
    sub     t0, gp, a2
    add     a2, a2, gp
    add     t0, t0, x27
    mul     t0, t0, t2
    mulhu   gp, t0, x27
    sub     t0, tp, a3
    add     a3, a3, tp
    add     t0, t0, x27
    mul     t0, t0, t2
    mulhu   tp, t0, x27
    sh      a0, 0(s1)
    sh      a1, 16(s1)
    sh      a2, 32(s1)
    sh      a3, 48(s1)
    sh      a4, 64(s1)
    sh      a5, 80(s1)
    sh      gp, 96(s1)
    sh      tp, 112(s1)
    addi    s1, s1, 2
    lw      t0, 16(sp)
    bne     s1, t0, .Lp2_iter
    addi    s1, s1, 112
    addi    s0, s0, -16
    lw      t0, 28(sp)
    bne     s1, t0, .Lp2_blk

    addi    s1, zero, 2016
    addi    s1, s1, 512
    addi    s0, s1, 512
    addi    ra, s1, 128
    addi    t0, s0, 1024
    lw      gp, 4(t0)
    lw      tp, 8(t0)
    .option norvc
    addi    x26, zero, 1
    .option rvc
    lw      t1, 0(t0)
    .option norvc
    sw      t1, 32(sp)
    .option rvc
    la      t1, ZETAS_U_BASE
    lw      t2, 12(t1)
    .option norvc
    sw      t2, 0(sp)
    .option rvc
    lw      t2, 8(t1)
    .option norvc
    sw      t2, 4(sp)
    .option rvc
    lui     t2, 0xfe00b
    addi    t2, t2, -1422
    .option norvc
    sw      t2, 8(sp)
    .option rvc
    lui     t2, 0x7bd6c
    addi    t2, t2, -1938
    sw      t2, 12(sp)
    lui     t2, 0x2
    addi    t2, t2, -1394
    sw      t2, 28(sp)
.balign 4
.Lp3_loop:
    lhu     a0, 0(s1)
    lhu     a1, 128(s1)
    lhu     a2, 256(s1)
    lhu     a3, 384(s1)
    slli    a4, x27, 2
    .option norvc
    lw      a5, 0(sp)
    .option rvc
    sub     t0, a1, a0
    add     a0, a0, a1
    add     t0, t0, a4
    mul     t0, t0, a5
    mulhu   a1, t0, x27
    .option norvc
    lw      a5, 4(sp)
    .option rvc
    sub     t0, a3, a2
    add     a2, a2, a3
    add     t0, t0, a4
    mul     t0, t0, a5
    mulhu   a3, t0, x27
    lw      a4, 8(sp)
    lw      a5, 12(sp)
    .option norvc
    lw      t2, 28(sp)
    .option rvc
    add     t0, a0, a2
    addi    t0, t0, 705
    sub     t1, a2, a0
    .option norvc
    add     t1, t1, t2
    .option rvc
    mul     t0, t0, a4
    mulhu   a0, t0, x27
    mul     t1, t1, a5
    mulhu   a2, t1, x27
    add     t0, a1, a3
    addi    t0, t0, 705
    sub     t1, a3, a1
    addi    t1, t1, 1415
    mul     t0, t0, a4
    mulhu   a1, t0, x27
    mul     t1, t1, a5
    mulhu   a3, t1, x27
    addi    a0, a0, -384
    addi    a1, a1, -384
    addi    a2, a2, -384
    addi    a3, a3, -384
    .option norvc
    lw      t2, 32(sp)
    .option rvc
    bnez    t2, .Lp3_sub
    lw      t0, 0(s0)
    .option norvc
    add     t0, t0, a0
    .option rvc
    sw      t0, 0(s0)
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    lw      t0, 256(s0)
    .option norvc
    add     t0, t0, a1
    .option rvc
    sw      t0, 256(s0)
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    lw      t0, 512(s0)
    .option norvc
    add     t0, t0, a2
    .option rvc
    sw      t0, 512(s0)
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    lw      t0, 768(s0)
    .option norvc
    add     t0, t0, a3
    .option rvc
    sw      t0, 768(s0)
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    addi    s1, s1, 2
    addi    s0, s0, 4
    bne     s1, ra, .Lp3_loop
    j       .Lp3_done
.balign 4
.Lp3_sub:
    lw      t0, 0(s0)
    sub     t0, t0, a0
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    lw      t0, 256(s0)
    sub     t0, t0, a1
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    lw      t0, 512(s0)
    sub     t0, t0, a2
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    lw      t0, 768(s0)
    sub     t0, t0, a3
    add     t1, t0, gp
    sltu    t1, t1, tp
    and     x26, x26, t1
    addi    s1, s1, 2
    addi    s0, s0, 4
    bne     s1, ra, .Lp3_loop
.balign 4
.Lp3_done:
    mv      a0, x26
    lw      ra, 24(sp)
    addi    sp, sp, 48
    ret

.section .rodata
.balign 4
ZETAS_U_BASE:
    .word 0x005538ee
    .word 0xeb5c3699
    .word 0x3997782e
    .word 0x0d50e509
    .word 0xed06533a
    .word 0x9877d80e
    .word 0x2d463dec
    .word 0x08fd0100
    .word 0x538ed066
    .word 0xc369877e
    .word 0x7782d464
    .word 0x0e508fd1
    .word 0x65339978
    .word 0x7d80d50f
    .word 0x63deb5c4
    .word 0xd00ffaad
    .word 0x154e3b42
    .word 0xd70da61e
    .word 0x65de0b52
    .word 0x54394240
    .word 0x4194ce66
    .word 0x1df60355
    .word 0x518f7ad8
    .word 0x3f403feb
    .word 0xe3b4194d
    .word 0xda61df61
    .word 0xe0b518f8
    .word 0x9423f404
    .word 0x4ce65de1
    .word 0x60354395
    .word 0xf7ad70db
    .word 0x03feab1d
    .word 0xfd563898
    .word 0xa51e4b3d
    .word 0x33443e96
    .word 0x9578d7b9
    .word 0x97cd6634
    .word 0x3c413f96
    .word 0x95ce10a6
    .word 0xb817f803
    .word 0x63897cd7
    .word 0xe4b3c414
    .word 0x43e95ce2
    .word 0x8d7b8180
    .word 0xd6633444
    .word 0x13f9578e
    .word 0xe10a51e5
    .word 0x7f802a9d
    .word 0x558e25f4
    .word 0x4792cf11
    .word 0xd10fa574
    .word 0x5e35ee06
    .word 0xf3598cd2
    .word 0x104fe55f
    .word 0x73842948
    .word 0x05fe00ab
    .word 0xe25f3599
    .word 0x2cf104ff
    .word 0xfa573843
    .word 0x5ee05fe1
    .word 0x98cd10fb
    .word 0xfe55e35f
    .word 0x4294792d
    .word 0xe00aa71e
    .word 0x722f4594
    .word 0x588d2649
    .word 0x29f204aa
    .word 0xd762df0b
    .word 0x9379822a
    .word 0x489279d8
    .word 0xa91cf659
    .word 0x0afc568e
    .word 0xf4593799
    .word 0xd2648928
    .word 0x204a91d0
    .word 0x2df0afc6
    .word 0x98229f21
    .word 0x279d762e
    .word 0xcf6588d3
    .word 0xc568dd0c
    .word 0x8bd164df
    .word 0x23499225
    .word 0x7c812a48
    .word 0xd8b7c2c0
    .word 0xde608a7d
    .word 0x249e75d9
    .word 0x473d9624
    .word 0xbf15a375
    .word 0x164de609
    .word 0x992249e8
    .word 0x12a473da
    .word 0x7c2bf15b
    .word 0x08a7c813
    .word 0xe75d8b7d
    .word 0xd962349a
    .word 0x5a3742ea
    .word 0x6e85d365
    .word 0x3b96cdbc
    .word 0xb06fdab8
    .word 0x44e907a9
    .word 0x6433eeb1
    .word 0xbb6c3145
    .word 0xb7184d3c
    .word 0xa81d4b92
    .word 0x5d36433f
    .word 0x6cdbb6c4
    .word 0xfdab7185
    .word 0x907a81d5
    .word 0x3eeb06fe
    .word 0xc3144e91
    .word 0x84d3b96d
    .word 0xd4b917a3
    .word 0xa174d90d
    .word 0xe5b36edc
    .word 0x1bf6adc7
    .word 0x3a41ea08
    .word 0x0cfbac1c
    .word 0xdb0c513b
    .word 0xc6134ee6
    .word 0x0752e45f
    .word 0x4d90cfbb
    .word 0x36edb0c6
    .word 0x6adc6135
    .word 0x1ea0752f
    .word 0xbac1bf6b
    .word 0xc513a41f
    .word 0x34ee5b37
    .word 0x2e45e8b3
