/* W7-XP SWAR-Upgraded Fused Kronecker PWM+INTT (p'=257, sh=18) */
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
    srli    x5, x11, 4
    mul     t0, t0, a5
    mulhu   t0, t0, x27
    .option rvc
    c.mv    x12, x10
    c.slli  x12, 14
    c.srli  x12, 14
    c.add   x12, x5
    c.srli  x10, 18
    c.andi  x11, 15
    c.slli  x11, 14
    c.or    x10, x11
    c.mv    x13, x10
    c.lw    x10, 4(x8)
    .option norvc
    lw      x6, 516(x8)
    mul     t0, a0, t1
    mulhu   a1, a0, t1
    srli    x10, x11, 4
    mul     a0, a0, a5
    mulhu   a0, a0, x27
    slli    x6, x5, 14
    srli    x6, x6, 14
    sub     x7, x6, x10
    add     x7, x7, x27
    .option rvc
    c.andi  x11, 15
    c.slli  x11, 14
    .option norvc
    srli    x5, x5, 18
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
    addi    x9, x10, 240
    addi    x11, x9, 248
    sw      x11, 0(x2)
    addi    x11, x9, -4
    lui     x10, 0x40
    addi    x10, x10, 253
    .option rvc
    c.swsp  x11, 4(sp)
    c.swsp  x10, 8(sp)
    .option norvc
    lui     x10, 0xfe8
    addi    x10, x10, 256
    lui     x7, 0x8
    .option rvc
    c.add   x10, x7
    c.swsp  x10, 12(sp)
    .option norvc
    addi    x27, x0, 257
    lui     x26, 0x20
    addi    x26, x26, 255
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
    addi    x4, x9, 96
    addi    x8, x9, 40
    .option rvc
    c.swsp  x8, 4(sp)
    c.lui   x11, 16
    .option norvc
    addi    x8, x9, 12
    .option rvc
    c.addi  x11, -1
    c.swsp  x8, 8(sp)
    .option norvc
    addi    x3, x0, 257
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
    lui     x1, 0x2020
    addi    x1, x1, 514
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
    slli    x8, x8, 16
    or      x15, x8, x9
    lw      x27, 36(x2)
    add     x9, x7, x1
    sub     x9, x9, x5
    srli    x8, x9, 16
    .option rvc
    c.add   x5, x7
    c.and   x9, x11
    .option norvc
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    slli    x8, x8, 16
    or      x7, x8, x9
    add     x9, x26, x1
    sub     x9, x9, x6
    srli    x8, x9, 16
    .option rvc
    c.add   x6, x26
    c.and   x9, x11
    .option norvc
    mul     x8, x8, x27
    mul     x9, x9, x27
    mulhu   x8, x8, x3
    mulhu   x9, x9, x3
    .option rvc
    c.slli  x8, 16
    c.swsp  x4, 44(sp)
    .option norvc
    or      x26, x8, x9
    slli    x4, x1, 1
    lw      x27, 40(x2)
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
    addi    x27, x0, 257
    .option rvc
    c.li    x26, 1
    c.lwsp  x15, 12(sp)
    .option norvc
    lui     x14, 0x800
    .balign 4
.Lp3_loop:
    lhu     a0, 0(s1)
    lhu     a1, 128(s1)
    lhu     a2, 256(s1)
    lhu     a3, 384(s1)
    sub     x5, x11, x10
    add     x10, x10, x11
    slli    x11, x5, 2
    sub     x5, x13, x12
    add     x12, x12, x13
    slli    x13, x5, 6
    add     x5, x10, x12
    sub     x6, x12, x10
    slli    x5, x5, 1
    sub     x5, x14, x5
    mul     t0, t0, a5
    mulhu   a0, t0, x27
    .option rvc
    c.slli  x6, 5
    c.add   x6, x14
    .option norvc
    mul     t1, t1, a5
    mulhu   a2, t1, x27
    add     x5, x11, x13
    sub     x6, x13, x11
    slli    x5, x5, 1
    sub     x5, x14, x5
    mul     t0, t0, a5
    mulhu   a1, t0, x27
    .option rvc
    c.slli  x6, 5
    c.add   x6, x14
    .option norvc
    mul     t1, t1, a5
    mulhu   a3, t1, x27
    addi    x10, x10, -128
    addi    x11, x11, -128
    addi    x12, x12, -128
    addi    x13, x13, -128
    bne     t2, zero, .Lp3_sub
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
ZETAS_U_BASE:
    .word   0xf807f808
    .word   0x7f807f81
    .word   0x01fe01ff
    .word   0xe01fe020
    .word   0x87788779
    .word   0x88778878
    .word   0xde21de22
    .word   0x1de21de3
    .word   0xc43bc43c
    .word   0xbc43bc44
    .word   0x0ef10ef2
    .word   0x10ef10f0
    .word   0x50af50b0
    .word   0xf50af50b
    .word   0x2bd42bd5
    .word   0x42bd42be
    .word   0x7a857a86
    .word   0x57a857a9
    .word   0xa15ea15f
    .word   0xea15ea16
    .word   0xdd22dd23
    .word   0x2dd22dd3
    .word   0x48b748b8
    .word   0x748b748c
    .word   0x16e916ea
    .word   0x916e916f
    .word   0xba45ba46
    .word   0x5ba45ba5
    .word   0x08f708f8
    .word   0x708f7090
    .word   0x3dc23dc3
    .word   0x23dc23dd
    .word   0xb847b848
    .word   0x7b847b85
    .word   0x11ee11ef
    .word   0xe11ee11f
    .word   0xc33cc33d
    .word   0xcc33cc34
    .word   0xcf30cf31
    .word   0x0cf30cf4
    .word   0xe619e61a
    .word   0x9e619e62
    .word   0x8679867a
    .word   0x98679868
    .word   0xd629d62a
    .word   0x9d629d63
    .word   0x8a758a76
    .word   0x58a758a8
    .word   0x4eb14eb2
    .word   0x14eb14ec
    .word   0xac53ac54
    .word   0x3ac53ac6
    .word   0xc639c63a
    .word   0x9c639c64
    .word   0x8e718e72
    .word   0x18e718e8
    .word   0xce31ce32
    .word   0x1ce31ce4
    .word   0x8c738c74
    .word   0x38c738c8
    .word   0x02fd02fe
    .word   0xd02fd030
    .word   0xbf40bf41
    .word   0x0bf40bf5
    .word   0xe817e818
    .word   0x7e817e82
    .word   0x05fa05fb
    .word   0xa05fa060
    .word   0x9669966a
    .word   0x99669967
    .word   0x9a659a66
    .word   0x59a659a7
    .word   0x4cb34cb4
    .word   0x34cb34cc
    .word   0x2cd32cd4
    .word   0x32cd32ce
    .word   0xf20df20e
    .word   0xdf20df21
    .word   0x837c837d
    .word   0xc837c838
    .word   0x6f906f91
    .word   0x06f906fa
    .word   0xe41be41c
    .word   0xbe41be42
    .word   0x97689769
    .word   0x89768977
    .word   0xda25da26
    .word   0x5da25da3
    .word   0x44bb44bc
    .word   0xb44bb44c
    .word   0x2ed12ed2
    .word   0x12ed12ee
    .word   0x1ae51ae6
    .word   0x51ae51af
    .word   0xb946b947
    .word   0x6b946b95
    .word   0x28d728d8
    .word   0x728d728e
    .word   0x35ca35cb
    .word   0xa35ca35d
    .word   0x49b649b7
    .word   0x649b649c
    .word   0x6d926d93
    .word   0x26d926da
    .word   0xb24db24e
    .word   0xdb24db25
    .word   0x936c936d
    .word   0xc936c937
    .word   0x827d827e
    .word   0xd827d828
    .word   0x9f609f61
    .word   0x09f609f7
    .word   0xec13ec14
    .word   0x3ec13ec2
    .word   0x04fb04fc
    .word   0xb04fb050
    .word   0x52ad52ae
    .word   0xd52ad52b
    .word   0xab54ab55
    .word   0x4ab54ab6
    .word   0x6a956a96
    .word   0x56a956aa
    .word   0xa55aa55b
    .word   0xaa55aa56
