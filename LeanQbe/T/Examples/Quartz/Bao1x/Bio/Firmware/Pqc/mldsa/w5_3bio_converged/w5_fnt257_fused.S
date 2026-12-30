/* Auto-generated W5-D 1-core-per-poly fused Kronecker PWM+INTT (p'=257, sh=18, no-r0-store) */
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
    srli    t0, a1, 4
    mul     t0, t0, a5
    mulhu   t0, t0, x27
    slli    t1, a0, 14
    srli    t1, t1, 14
    add     a2, t1, t0
    srli    t0, a0, 18
    andi    t1, a1, 15
    .option norvc
    slli    t1, t1, 14
    .option rvc
    or      a3, t0, t1
    lw      t0, 4(s0)
    lw      t1, 516(s0)
    mul     a0, t0, t1
    mulhu   a1, t0, t1
    srli    t0, a1, 4
    mul     t0, t0, a5
    mulhu   t0, t0, x27
    slli    t1, a0, 14
    srli    t1, t1, 14
    sub     t1, t1, t0
    add     t2, t1, x27
    srli    t0, a0, 18
    andi    t1, a1, 15
    .option norvc
    slli    t1, t1, 14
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
    addi    s1, t0, 240
    addi    t1, s1, 248
    .option norvc
    sw      t1, 0(sp)
    .option rvc
    addi    t1, s1, -4
    .option norvc
    sw      t1, 4(sp)
    .option rvc
    lui     t0, 0x40
    addi    t0, t0, 253
    .option norvc
    sw      t0, 8(sp)
    .option rvc
    lui     t0, 0xfe8
    addi    t0, t0, 256
    lui     t2, 0x8
    add     t0, t0, t2
    .option norvc
    sw      t0, 12(sp)
    .option rvc
    addi    x27, zero, 257
    lui     x26, 0x20
    addi    x26, x26, 255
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
    addi    s0, t1, 96
    addi    t0, t1, 40
    .option norvc
    sw      t0, 4(sp)
    .option rvc
    addi    t0, t1, 12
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
    addi    t0, t0, 514
    mul     t0, t0, t2
    mulhu   a1, t0, x27
    lw      t2, 8(s0)
    sub     t0, a3, a2
    .option norvc
    add     a2, a2, a3
    .option rvc
    addi    t0, t0, 514
    mul     t0, t0, t2
    mulhu   a3, t0, x27
    lw      t2, 4(s0)
    sub     t0, a5, a4
    .option norvc
    add     a4, a4, a5
    .option rvc
    addi    t0, t0, 514
    mul     t0, t0, t2
    mulhu   a5, t0, x27
    lw      t2, 0(s0)
    sub     t0, tp, gp
    .option norvc
    add     gp, gp, tp
    .option rvc
    addi    t0, t0, 514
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
    addi    t0, t0, 514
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
    lw      t2, 0(t0)
    lui     a4, 0x800
    lw      a5, 12(sp)
.balign 4
.Lp3_loop:
    lhu     a0, 0(s1)
    lhu     a1, 128(s1)
    lhu     a2, 256(s1)
    lhu     a3, 384(s1)
    sub     t0, a1, a0
    .option norvc
    add     a0, a0, a1
    .option rvc
    slli    a1, t0, 2
    sub     t0, a3, a2
    .option norvc
    add     a2, a2, a3
    .option rvc
    slli    a3, t0, 6
    add     t0, a0, a2
    sub     t1, a2, a0
    .option norvc
    slli    t0, t0, 1
    .option rvc
    sub     t0, a4, t0
    mul     t0, t0, a5
    mulhu   a0, t0, x27
    slli    t1, t1, 5
    add     t1, a4, t1
    mul     t1, t1, a5
    mulhu   a2, t1, x27
    add     t0, a1, a3
    sub     t1, a3, a1
    .option norvc
    slli    t0, t0, 1
    .option rvc
    sub     t0, a4, t0
    mul     t0, t0, a5
    mulhu   a1, t0, x27
    slli    t1, t1, 5
    add     t1, a4, t1
    mul     t1, t1, a5
    mulhu   a3, t1, x27
    addi    a0, a0, -128
    addi    a1, a1, -128
    addi    a2, a2, -128
    addi    a3, a3, -128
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
    .word 0xf807f808
    .word 0x7f807f81
    .word 0x01fe01ff
    .word 0xe01fe020
    .word 0x87788779
    .word 0x88778878
    .word 0xde21de22
    .word 0x1de21de3
    .word 0xc43bc43c
    .word 0xbc43bc44
    .word 0x0ef10ef2
    .word 0x10ef10f0
    .word 0x50af50b0
    .word 0xf50af50b
    .word 0x2bd42bd5
    .word 0x42bd42be
    .word 0x7a857a86
    .word 0x57a857a9
    .word 0xa15ea15f
    .word 0xea15ea16
    .word 0xdd22dd23
    .word 0x2dd22dd3
    .word 0x48b748b8
    .word 0x748b748c
    .word 0x16e916ea
    .word 0x916e916f
    .word 0xba45ba46
    .word 0x5ba45ba5
    .word 0x08f708f8
    .word 0x708f7090
    .word 0x3dc23dc3
    .word 0x23dc23dd
    .word 0xb847b848
    .word 0x7b847b85
    .word 0x11ee11ef
    .word 0xe11ee11f
    .word 0xc33cc33d
    .word 0xcc33cc34
    .word 0xcf30cf31
    .word 0x0cf30cf4
    .word 0xe619e61a
    .word 0x9e619e62
    .word 0x8679867a
    .word 0x98679868
    .word 0xd629d62a
    .word 0x9d629d63
    .word 0x8a758a76
    .word 0x58a758a8
    .word 0x4eb14eb2
    .word 0x14eb14ec
    .word 0xac53ac54
    .word 0x3ac53ac6
    .word 0xc639c63a
    .word 0x9c639c64
    .word 0x8e718e72
    .word 0x18e718e8
    .word 0xce31ce32
    .word 0x1ce31ce4
    .word 0x8c738c74
    .word 0x38c738c8
    .word 0x02fd02fe
    .word 0xd02fd030
    .word 0xbf40bf41
    .word 0x0bf40bf5
    .word 0xe817e818
    .word 0x7e817e82
    .word 0x05fa05fb
    .word 0xa05fa060
    .word 0x9669966a
    .word 0x99669967
    .word 0x9a659a66
    .word 0x59a659a7
    .word 0x4cb34cb4
    .word 0x34cb34cc
    .word 0x2cd32cd4
    .word 0x32cd32ce
    .word 0xf20df20e
    .word 0xdf20df21
    .word 0x837c837d
    .word 0xc837c838
    .word 0x6f906f91
    .word 0x06f906fa
    .word 0xe41be41c
    .word 0xbe41be42
    .word 0x97689769
    .word 0x89768977
    .word 0xda25da26
    .word 0x5da25da3
    .word 0x44bb44bc
    .word 0xb44bb44c
    .word 0x2ed12ed2
    .word 0x12ed12ee
    .word 0x1ae51ae6
    .word 0x51ae51af
    .word 0xb946b947
    .word 0x6b946b95
    .word 0x28d728d8
    .word 0x728d728e
    .word 0x35ca35cb
    .word 0xa35ca35d
    .word 0x49b649b7
    .word 0x649b649c
    .word 0x6d926d93
    .word 0x26d926da
    .word 0xb24db24e
    .word 0xdb24db25
    .word 0x936c936d
    .word 0xc936c937
    .word 0x827d827e
    .word 0xd827d828
    .word 0x9f609f61
    .word 0x09f609f7
    .word 0xec13ec14
    .word 0x3ec13ec2
    .word 0x04fb04fc
    .word 0xb04fb050
    .word 0x52ad52ae
    .word 0xd52ad52b
    .word 0xab54ab55
    .word 0x4ab54ab6
    .word 0x6a956a96
    .word 0x56a956aa
    .word 0xa55aa55b
    .word 0xaa55aa56
