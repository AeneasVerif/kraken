/* W7 ML-DSA-87 Single-Pass Row-Major (Radix-4) + Sparse-Hint Verify — Core 1 (k=8, l=7, SINGLE-PASS, Sparse-Hint) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -1024
    addi    x2, x2, -1336
    lui     x26, 0x7fe
    addi    x26, x26, 1
    .option rvc
    c.li    x3, 1
    c.swsp  x3, 8(sp)
    .option norvc
    addi    x3, x2, 56
    sw      x3, 4(x2)
.Lcol_loop:
    .option rvc
    c.lwsp  x10, 4(sp)
    c.lui   x14, 1
    .option norvc
    addi    x14, x14, -512
    beq     x10, x14, .Lload_neg_c
    addi    x15, x10, 256
    .option rvc
    c.li    x8, 1
    c.slli  x8, 19
    .option norvc
    lui     x9, 0x100
    addi    x9, x9, -1
.Lunpack_y:
    .option rvc
    c.mv    x11, x17
    c.mv    x12, x11
    c.and   x12, x9
    c.srli  x11, 12
    c.srli  x11, 8
    c.mv    x13, x17
    .option norvc
    sub     x12, x8, x12
    slli    x14, x13, 12
    .option rvc
    c.sw    x12, 0(x10)
    c.or    x11, x14
    c.and   x11, x9
    c.mv    x12, x13
    .option norvc
    sub     x11, x8, x11
    srli    x14, x13, 28
    .option rvc
    c.sw    x11, 4(x10)
    c.srli  x12, 8
    c.and   x12, x9
    c.mv    x13, x17
    .option norvc
    sub     x12, x8, x12
    slli    x11, x13, 4
    .option rvc
    c.sw    x12, 8(x10)
    c.or    x14, x11
    c.and   x14, x9
    c.srli  x13, 16
    .option norvc
    sub     x14, x8, x14
    .option rvc
    c.sw    x14, 12(x10)
    c.mv    x12, x17
    .option norvc
    slli    x11, x12, 16
    .option rvc
    c.or    x13, x11
    c.and   x13, x9
    .option norvc
    sub     x13, x8, x13
    srli    x14, x12, 24
    .option rvc
    c.sw    x13, 16(x10)
    c.srli  x12, 4
    c.and   x12, x9
    c.mv    x13, x17
    .option norvc
    sub     x12, x8, x12
    slli    x11, x13, 8
    .option rvc
    c.sw    x12, 20(x10)
    c.or    x14, x11
    c.and   x14, x9
    c.srli  x13, 12
    .option norvc
    sub     x14, x8, x14
    sub     x13, x8, x13
    .option rvc
    c.sw    x14, 24(x10)
    c.sw    x13, 28(x10)
    .option norvc
    addi    x10, x10, 32
    bne     a0, a5, .Lunpack_y
    .option rvc
    c.lwsp  x10, 4(sp)
    c.lwsp  x13, 8(sp)
    .option norvc
    addi    x15, x10, 256
    addi    x8, x0, 1
    .option rvc
    c.slli  x8, 19
    c.li    x9, 1
    c.slli  x9, 16
    c.slli  x9, 4
    .option norvc
    addi    x8, x8, -121
    addi    x9, x9, -241
.Lchknorm:
    .option rvc
    c.lw    x12, 0(x10)
    c.add   x12, x8
    .option norvc
    sltu    x12, x12, x9
    .option rvc
    c.and   x13, x12
    c.addi  x10, 4
    .option norvc
    bne     x10, x15, .Lchknorm
    .option rvc
    c.swsp  x13, 8(sp)
    c.j     .Lcol_ntt
    .option norvc
.Lload_neg_c:
    addi    x11, x10, 256
.Lrd_c:
    addi    x12, x17, 0
    .option rvc
    c.sw    x12, 0(x10)
    c.mv    x13, x17
    c.sw    x13, 4(x10)
    c.mv    x14, x17
    c.sw    x14, 8(x10)
    c.mv    x15, x17
    c.sw    x15, 12(x10)
    c.addi  x10, 16
    .option norvc
    bne     a0, a1, .Lrd_c
.Lcol_ntt:
    .option rvc
    c.jal   .Lbarrier_4core
    c.mv    x14, x14
    .option norvc
.Ltw_ntt_ref:
    auipc   x12, %pcrel_hi(.Ltwiddles)
    addi    x12, x12, %pcrel_lo(.Ltw_ntt_ref)
    lui     x13, 0x3802
    addi    x13, x13, 1
    .option rvc
    c.lw    x14, 0(x12)
    c.lwsp  x10, 4(sp)
    .option norvc
    mul     x15, x14, x13
    addi    x7, x10, 128
.Lntt_l0:
    .option rvc
    c.lw    x11, 0(x10)
    c.mv    x18, x11
    .option norvc
    lw      x4, 128(x10)
    addi    x5, x19, 0
    mulh    x27, x5, x14
    mul     x5, x5, x15
    mulh    x5, x5, x26
    sub     x27, x27, x5
    sub     x5, x4, x27
    add     x4, x4, x27
    sw      x4, 128(x10)
    .option rvc
    c.mv    x18, x5
    c.mv    x11, x19
    c.sw    x11, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, x7, .Lntt_l0
    jal     ra, .Lbarrier_4core
    .option rvc
    c.lw    x14, 4(x12)
    c.lwsp  x10, 4(sp)
    .option norvc
    mul     x15, x14, x13
    addi    x7, x10, 128
.Lntt_l1:
    lw      x5, 128(x10)
    addi    x17, x5, 0
    .option rvc
    c.lw    x11, 0(x10)
    c.mv    x3, x16
    .option norvc
    mulh    x27, x11, x14
    mul     x11, x11, x15
    mulh    x11, x11, x26
    sub     x27, x27, x11
    sub     x11, x3, x27
    .option rvc
    c.add   x3, x27
    c.mv    x17, x3
    c.sw    x11, 0(x10)
    c.mv    x5, x16
    .option norvc
    sw      x5, 128(x10)
    addi    x10, x10, 4
    bne     a0, x7, .Lntt_l1
    .option rvc
    c.addi  x12, 8
    c.lwsp  x11, 4(sp)
    .option norvc
    addi    x6, x11, 64
.Lntt_r4_p1:
    .option rvc
    c.jal   .Lld4_s64
    c.jal   .Lr4_ct
    c.jal   .Lst4_s64
    c.addi  x11, 4
    .option norvc
    bne     x11, x6, .Lntt_r4_p1
    .option rvc
    c.addi  x12, 12
    c.lwsp  x11, 4(sp)
    .option norvc
    addi    x5, x11, 256
.Lntt_r4_p2b:
    addi    x6, x11, 16
.Lntt_r4_p2:
    .option rvc
    c.jal   .Lld4_s16
    c.jal   .Lr4_ct
    c.jal   .Lst4_s16
    c.addi  x11, 4
    .option norvc
    bne     x11, x6, .Lntt_r4_p2
    addi    x11, x11, 48
    addi    x12, x12, 12
    bne     x11, x5, .Lntt_r4_p2b
    lw      x11, 4(x2)
.Lntt_r4_p3:
    lw      x7, 0(x11)
    .option rvc
    c.lw    x8, 4(x11)
    c.lw    x9, 8(x11)
    c.lw    x10, 12(x11)
    c.jal   .Lr4_ct
    c.sw    x8, 4(x11)
    c.sw    x9, 8(x11)
    c.sw    x10, 12(x11)
    c.addi  x12, 12
    .option norvc
    sw      x7, 0(x11)
    addi    x11, x11, 16
    bne     x11, x5, .Lntt_r4_p3
    .option rvc
    c.swsp  x11, 4(sp)
    c.lui   x14, 1
    .option norvc
    addi    x14, x14, -256
    bne     x11, x14, .Lcol_loop
    .option rvc
    c.li    x3, 8
    c.swsp  x3, 4(sp)
    .option norvc
.Lrow_loop:
    .option rvc
    c.addi4spn x8, sp, 56
    c.lui   x9, 1
    .option norvc
    addi    x9, x9, -256
    lui     x6, 0x3802
    .option rvc
    c.lui   x5, 1
    c.addi  x6, 1
    .option norvc
.Lmac_i32_loop:
    .option rvc
    c.lw    x12, 0(x8)
    c.mv    x13, x17
    .option norvc
    mul     a0, a3, a2
    mulh    a1, a3, a2
    addi    x3, x8, 256
    addi    x4, x9, 0
.Lmac_i32_j:
    lw      x12, 0(x3)
    addi    x13, x17, 0
    mul     a4, a3, a2
    mulh    a5, a3, a2
    .option rvc
    c.add   x10, x14
    c.add   x11, x15
    .option norvc
    sltu    t2, a0, a4
    add     x11, x11, x7
    addi    x3, x3, 256
    bne     x3, x4, .Lmac_i32_j
    mul     a4, a0, t1
    mulh    a4, a4, x26
    .option rvc
    c.sub   x11, x14
    c.sw    x11, 0(x9)
    c.addi  x8, 4
    c.addi  x9, 4
    .option norvc
    bne     s1, t0, .Lmac_i32_loop
    addi    x3, x17, 0
    .option rvc
    c.mv    x4, x17
    c.swsp  x3, 12(sp)
    c.swsp  x4, 48(sp)
    c.jal   .Lbarrier_4core
    .option norvc
.Ltw_intt_ref:
    auipc   x12, %pcrel_hi(.Ltwiddles)
    addi    x12, x12, %pcrel_lo(.Ltw_intt_ref)
    addi    x12, x12, 248
    lui     x13, 0x3802
    .option rvc
    c.addi  x13, 1
    c.lui   x11, 1
    .option norvc
    addi    x11, x11, -256
    lui     x5, 1
.Lintt_r4_p1:
    lw      x7, 0(x11)
    .option rvc
    c.lw    x8, 4(x11)
    c.lw    x9, 8(x11)
    c.lw    x10, 12(x11)
    c.mv    x18, x7
    c.mv    x18, x8
    c.mv    x18, x9
    c.mv    x18, x10
    c.mv    x7, x19
    c.mv    x8, x19
    c.mv    x9, x19
    c.mv    x10, x19
    c.jal   .Lr4_gs
    c.sw    x8, 4(x11)
    c.sw    x9, 8(x11)
    c.sw    x10, 12(x11)
    c.addi  x12, -12
    .option norvc
    sw      x7, 0(x11)
    addi    x11, x11, 16
    bne     x11, x5, .Lintt_r4_p1
    addi    x11, x11, -256
.Lintt_r4_p2b:
    addi    x6, x11, 16
.Lintt_r4_p2:
    .option rvc
    c.jal   .Lld4_s16
    c.jal   .Lr4_gs
    c.jal   .Lst4_s16
    c.addi  x11, 4
    .option norvc
    bne     x11, x6, .Lintt_r4_p2
    addi    x11, x11, 48
    .option rvc
    c.addi  x12, -6
    c.addi  x12, -6
    .option norvc
    bne     x11, x5, .Lintt_r4_p2b
    addi    x11, x11, -256
    addi    x6, x11, 64
.Lintt_r4_p3:
    .option rvc
    c.jal   .Lld4_s64
    c.jal   .Lr4_gs
    c.jal   .Lst4_s64
    c.addi  x11, 4
    .option norvc
    bne     x11, x6, .Lintt_r4_p3
    .option rvc
    c.jal   .Lbarrier_4core
    c.addi  x12, -8
    c.lw    x14, 4(x12)
    c.lui   x10, 1
    .option norvc
    mul     x15, x14, x13
    addi    x10, x10, -256
    addi    x7, x10, 128
.Lintt_l6:
    .option rvc
    c.lw    x11, 0(x10)
    c.mv    x16, x11
    .option norvc
    lw      x4, 128(x10)
    addi    x5, x17, 0
    sub     x27, x5, x4
    add     x4, x4, x5
    mulh    x5, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x5, x5, x27
    sw      x4, 128(x10)
    .option rvc
    c.mv    x16, x5
    c.mv    x11, x17
    c.sw    x11, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, x7, .Lintt_l6
    jal     ra, .Lbarrier_4core
    lw      x14, 260(x12)
    mul     x15, x14, x13
    addi    x6, x0, 1023
    slli    x6, x6, 9
    lui     x7, 0x40
    addi    x7, x7, -257
    lui     x8, 0x10040
    addi    x8, x8, 257
    addi    x9, x7, 1
    addi    x10, x2, 16
    .option rvc
    c.lui   x11, 1
    c.lwsp  x1, 12(sp)
    .option norvc
    addi    x5, x10, 32
    addi    x11, x11, -256
.Ll7_wloop:
    addi    x4, x11, 32
.Ll7_cloop:
    lw      x12, 0(x11)
    .option rvc
    c.mv    x19, x12
    c.mv    x13, x18
    .option norvc
    sub     x13, x12, x13
    mulh    a2, a3, a4
    mul     a3, a3, a5
    mulh    a3, a3, x26
    sub     x12, x12, x13
    .option rvc
    c.mv    x13, x12
    c.srai  x13, 31
    .option norvc
    and     x13, x13, x26
    add     x12, x12, x13
    .option rvc
    c.mv    x13, x12
    c.add   x13, x7
    .option norvc
    mulh    a3, a3, s0
    .option rvc
    c.srli  x13, 15
    c.andi  x13, 15
    .option norvc
    beq     x1, zero, .Ll7_pack
    andi    x27, x1, 1
    srli    x1, x1, 1
    beq     x27, zero, .Ll7_pack
    mul     x27, a3, t1
    sub     x12, x12, x27
    addi    x12, x12, -1
    sltu    x27, a2, s1
    .option rvc
    c.slli  x27, 1
    c.addi  x27, -1
    c.add   x13, x27
    c.andi  x13, 15
    .option norvc
.Ll7_pack:
    srli    x3, x3, 4
    .option rvc
    c.slli  x13, 28
    c.addi  x11, 4
    .option norvc
    or      x3, x3, x13
    bne     a1, x4, .Ll7_cloop
    sw      x3, 0(x10)
    addi    x10, x10, 4
    addi    x27, x10, 16
    bne     x27, x5, .Ll7_nohi
    lw      x1, 48(x2)
.Ll7_nohi:
    bne     a0, x5, .Ll7_wloop
    .option rvc
    c.jal   .Lbarrier_4core
    c.addi4spn x10, sp, 16
    .option norvc
    addi    x11, x10, 32
.Lout_w1:
    lw      x12, 0(x10)
    .option rvc
    c.mv    x17, x12
    c.lw    x13, 4(x10)
    c.mv    x17, x13
    c.lw    x14, 8(x10)
    c.mv    x17, x14
    c.lw    x15, 12(x10)
    c.mv    x17, x15
    c.addi  x10, 16
    .option norvc
    bne     a0, a1, .Lout_w1
    addi    x14, x0, 256
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    c.jal   .Lbarrier_4core
    c.lwsp  x3, 4(sp)
    c.addi  x3, -1
    c.swsp  x3, 4(sp)
    .option norvc
    bne     x3, x0, .Lrow_loop
    lw      x3, 8(x2)
    .option rvc
    c.mv    x17, x3
    c.jal   .Lbarrier_4core
    .option norvc
    .balign 4
    .word   0
    .balign 4
.Lbarrier_4core:
    addi    x14, x0, 1
    .option rvc
    c.mv    x28, x14
    c.li    x14, 8
    c.mv    x27, x14
    c.mv    x14, x30
    c.li    x14, 16
    c.mv    x28, x14
    .option norvc
    addi    x14, x0, 128
    addi    x27, x14, 0
    .option rvc
    c.mv    x14, x30
    c.jr    x1
    .option norvc
    .balign 4
.Lld4_s64:
    lw      x7, 0(x11)
    lw      x8, 64(x11)
    lw      x9, 128(x11)
    lw      x10, 192(x11)
    jalr    x0, x1, 0
    .balign 4
.Lst4_s64:
    sw      x7, 0(x11)
    sw      x8, 64(x11)
    sw      x9, 128(x11)
    sw      x10, 192(x11)
    jalr    x0, x1, 0
    .balign 4
.Lld4_s16:
    lw      x7, 0(x11)
    .option rvc
    c.lw    x8, 16(x11)
    c.lw    x9, 32(x11)
    c.lw    x10, 48(x11)
    c.jr    x1
    .option norvc
    .balign 4
.Lst4_s16:
    sw      x7, 0(x11)
    .option rvc
    c.sw    x8, 16(x11)
    c.sw    x9, 32(x11)
    c.sw    x10, 48(x11)
    c.jr    x1
    .option norvc
    .balign 4
.Lr4_ct:
    lw      x14, 0(x12)
    mul     x15, x14, x13
    mulh    x27, x9, x14
    mul     x9, x9, x15
    mulh    x9, x9, x26
    sub     x27, x27, x9
    sub     x9, x7, x27
    add     x7, x7, x27
    mulh    x27, x10, x14
    mul     x10, x10, x15
    mulh    x10, x10, x26
    sub     x27, x27, x10
    sub     x10, x8, x27
    .option rvc
    c.add   x8, x27
    c.lw    x14, 4(x12)
    .option norvc
    mul     x15, x14, x13
    mulh    x27, x8, x14
    mul     x8, x8, x15
    mulh    x8, x8, x26
    sub     x27, x27, x8
    sub     x8, x7, x27
    .option rvc
    c.add   x7, x27
    c.lw    x14, 8(x12)
    .option norvc
    mul     x15, x14, x13
    mulh    x27, x10, x14
    mul     x10, x10, x15
    mulh    x10, x10, x26
    sub     x27, x27, x10
    sub     x10, x9, x27
    .option rvc
    c.add   x9, x27
    c.jr    x1
    .option norvc
    .balign 4
.Lr4_gs:
    lw      x14, 8(x12)
    mul     x15, x14, x13
    sub     x27, x8, x7
    add     x7, x7, x8
    mulh    x8, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x8, x8, x27
    sub     x27, x10, x9
    .option rvc
    c.add   x9, x10
    c.lw    x14, 4(x12)
    .option norvc
    mul     x15, x14, x13
    mulh    x10, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x10, x10, x27
    sub     x27, x9, x7
    .option rvc
    c.add   x7, x9
    c.lw    x14, 0(x12)
    .option norvc
    mul     x15, x14, x13
    mulh    x9, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x9, x9, x27
    sub     x27, x10, x8
    add     x8, x8, x10
    mulh    x10, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x10, x10, x27
    jalr    x0, x1, 0
    .section .rodata
    .balign 4
.Ltwiddles:
    .word   0x000064f7, 0xffd83102, 0xfff42118, 0xfffa84ad, 0xffe0147f, 0xfff79d90
    .word   0xffc51585, 0xffd18e7c, 0xffeeeaa0, 0x00368a96, 0xffd43e41, 0x0027f968
    .word   0x00360400, 0xfffb6a4d, 0xffdfd37b, 0x0023d69c, 0xfff7c55d, 0x003410f2
    .word   0x00053919, 0x0004610c, 0xfff0fe85, 0xffdacd41, 0x003eb01b, 0x0020c638
    .word   0x003472e7, 0xffcd003b, 0x00296e9f, 0x001a7cc7, 0x00031924, 0xffd2b7a3
    .word   0x002b5ee5, 0x00291199, 0xffc7a44b, 0xffd87a3a, 0x00134d71, 0xfff9ba6d
    .word   0x003de11c, 0x00130984, 0xffda3409, 0x0025f051, 0x00185a46, 0xfff5c282
    .word   0xffc68518, 0x001314be, 0xffed4113, 0x00283891, 0xffc9db90, 0xffffa63b
    .word   0xffd25089, 0x001c853f, 0xffec09f7, 0x001d0b4b, 0xffeff6a6, 0xfffa2bdd
    .word   0xffeba8be, 0x0012e11b, 0x001495d4, 0xffcd5e3e, 0xffea2d2f, 0x001c4563
    .word   0xfff91de4, 0x001406c7, 0xffea2c62, 0x00327283, 0xffe20d6e, 0xffc355df
