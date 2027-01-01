/* Wave-5 (W5-D) Streamlined Check-3 + d_hat + 2x-L7 Full-Z Engine — Core 2 */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -800
    lui     x26, 0x7fe
    addi    x26, x26, 1
.Lcmd_loop:
    jal     ra, barrier_4core
    .option rvc
    c.mv    x5, x18
    c.mv    x19, x5
    .option norvc
    andi    x6, x5, 255
    srli    x5, x5, 8
    .option rvc
    c.swsp  x6, 0(sp)
    c.swsp  x5, 4(sp)
    .option norvc
    .option rvc
    c.jal   barrier_4core
    c.mv    x14, x14
    .option norvc
    .option rvc
    c.lwsp  x6, 0(sp)
    c.li    x7, 3
    .option norvc
    beq     x6, x7, .Lcmd_load
    addi    x7, x0, 4
    beq     x6, x7, .Lcmd_store
    addi    x7, x0, 6
    beq     x6, x7, .Lcmd_overlay
    addi    x7, x0, 255
    beq     x6, x7, .Lcmd_halt
    beq     x6, zero, .Lcmd_ntt_c
    addi    x7, x0, 2
    beq     x6, x7, .Lcmd_pack_z
    j       .Lcmd_intt_common
.Lcmd_overlay:
    lui     x1, 1
    addi    x1, x1, -328
    jalr    x0, x1, 0
.Lcmd_ntt_c:
.Ltw_ntt_ref:
    auipc   x12, %pcrel_hi(.Ltwiddles)
    addi    x12, x12, %pcrel_lo(.Ltw_ntt_ref)
    lw      x14, 520(x12)
    lui     x11, 1
    addi    x11, x11, -256
    addi    x13, x11, 128
.Lntt_l0:
    .option rvc
    c.lw    x8, 0(x11)
    c.mv    x18, x8
    .option norvc
    lw      x9, 128(x11)
    addi    x10, x19, 0
    mul     x10, x10, x14
    sub     x1, x9, x10
    .option rvc
    c.add   x9, x10
    c.mv    x18, x1
    .option norvc
    sw      x9, 128(x11)
    addi    x8, x19, 0
    .option rvc
    c.sw    x8, 0(x11)
    c.addi  x11, 4
    .option norvc
    bne     x11, x13, .Lntt_l0
    .option rvc
    c.jal   barrier_4core
    c.mv    x14, x14
    .option norvc
    lw      x14, 504(x12)
    lw      x15, 508(x12)
    addi    x11, x11, -128
    addi    x13, x11, 128
.Lntt_l1:
    lw      x10, 128(x11)
    addi    x17, x10, 0
    .option rvc
    c.lw    x9, 0(x11)
    c.mv    x8, x16
    .option norvc
    mulh    x1, x9, x14
    mul     x9, x9, x15
    mulh    x9, x9, x26
    sub     x1, x1, x9
    sub     x9, x8, x1
    .option rvc
    c.add   x8, x1
    c.mv    x17, x8
    c.sw    x9, 0(x11)
    c.mv    x10, x16
    .option norvc
    sw      x10, 128(x11)
    addi    x11, x11, 4
    bne     x11, x13, .Lntt_l1
    addi    x12, x12, 448
    addi    x11, x11, -128
    addi    x13, x11, 32
.Lntt_p1:
    lw      x3, 0(x11)
    lw      x4, 32(x11)
    lw      x5, 64(x11)
    lw      x6, 96(x11)
    lw      x7, 128(x11)
    lw      x8, 160(x11)
    lw      x9, 192(x11)
    lw      x10, 224(x11)
    jal     ra, radix8_ct
    sw      x3, 0(x11)
    sw      x4, 32(x11)
    sw      x5, 64(x11)
    sw      x6, 96(x11)
    sw      x7, 128(x11)
    sw      x8, 160(x11)
    sw      x9, 192(x11)
    sw      x10, 224(x11)
    addi    x11, x11, 4
    bne     x11, x13, .Lntt_p1
    .option rvc
    c.jal   barrier_4core
    c.mv    x14, x14
    .option norvc
    .option rvc
    c.addi  x11, -32
    c.lui   x13, 1
    .option norvc
    addi    x12, x12, -56
    addi    x13, x13, -768
.Lntt_p2:
    lw      x3, 0(x11)
    lw      x4, 4(x11)
    lw      x5, 8(x11)
    lw      x6, 12(x11)
    lw      x7, 16(x11)
    .option rvc
    c.lw    x8, 20(x11)
    c.lw    x9, 24(x11)
    c.lw    x10, 28(x11)
    c.jal   radix8_ct
    c.mv    x19, x3
    c.mv    x19, x4
    c.mv    x19, x5
    c.mv    x19, x6
    c.mv    x14, x18
    c.mv    x15, x18
    c.sw    x14, 0(x13)
    c.sw    x15, 4(x13)
    c.mv    x14, x18
    c.mv    x15, x18
    c.sw    x14, 8(x13)
    c.sw    x15, 12(x13)
    c.mv    x19, x7
    c.mv    x19, x8
    c.mv    x19, x9
    c.mv    x19, x10
    c.mv    x14, x18
    c.mv    x15, x18
    c.sw    x14, 16(x13)
    c.sw    x15, 20(x13)
    c.mv    x14, x18
    c.mv    x15, x18
    c.sw    x14, 24(x13)
    c.sw    x15, 28(x13)
    .option norvc
    addi    x12, x12, -56
    addi    x13, x13, 32
    addi    x11, x11, 32
    lui     x1, 1
    bne     x11, x1, .Lntt_p2
    j       .Lcmd_done
    .balign 4
    .word   0x00000013
radix8_gs:
    .option rvc
    c.lw    x14, 0(x12)
    c.lw    x15, 4(x12)
    .option norvc
    sub     x27, x4, x3
    add     x3, x3, x4
    mulh    x4, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x4, x4, x27
    .option rvc
    c.lw    x14, 8(x12)
    c.lw    x15, 12(x12)
    .option norvc
    sub     x27, x6, x5
    add     x5, x5, x6
    mulh    x6, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x6, x6, x27
    .option rvc
    c.lw    x14, 16(x12)
    c.lw    x15, 20(x12)
    .option norvc
    sub     x27, x8, x7
    add     x7, x7, x8
    mulh    x8, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x8, x8, x27
    .option rvc
    c.lw    x14, 24(x12)
    c.lw    x15, 28(x12)
    .option norvc
    sub     x27, x10, x9
    add     x9, x9, x10
    mulh    x10, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x10, x10, x27
    .option rvc
    c.lw    x14, 32(x12)
    c.lw    x15, 36(x12)
    .option norvc
    sub     x27, x5, x3
    add     x3, x3, x5
    mulh    x5, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x5, x5, x27
    sub     x27, x6, x4
    add     x4, x4, x6
    mulh    x6, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x6, x6, x27
    .option rvc
    c.lw    x14, 40(x12)
    c.lw    x15, 44(x12)
    .option norvc
    sub     x27, x9, x7
    add     x7, x7, x9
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
    .option rvc
    c.lw    x14, 48(x12)
    c.lw    x15, 52(x12)
    .option norvc
    sub     x27, x7, x3
    add     x3, x3, x7
    mulh    x7, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x7, x7, x27
    sub     x27, x8, x4
    add     x4, x4, x8
    mulh    x8, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x8, x8, x27
    sub     x27, x9, x5
    add     x5, x5, x9
    mulh    x9, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x9, x9, x27
    sub     x27, x10, x6
    add     x6, x6, x10
    mulh    x10, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x10, x10, x27
    jalr    x0, x1, 0
    .balign 4
radix8_ct:
    .option rvc
    c.lw    x14, 48(x12)
    c.lw    x15, 52(x12)
    .option norvc
    mulh    x27, x7, x14
    mul     x7, x7, x15
    mulh    x7, x7, x26
    sub     x27, x27, x7
    sub     x7, x3, x27
    add     x3, x3, x27
    mulh    x27, x8, x14
    mul     x8, x8, x15
    mulh    x8, x8, x26
    sub     x27, x27, x8
    sub     x8, x4, x27
    add     x4, x4, x27
    mulh    x27, x9, x14
    mul     x9, x9, x15
    mulh    x9, x9, x26
    sub     x27, x27, x9
    sub     x9, x5, x27
    add     x5, x5, x27
    mulh    x27, x10, x14
    mul     x10, x10, x15
    mulh    x10, x10, x26
    sub     x27, x27, x10
    sub     x10, x6, x27
    add     x6, x6, x27
    .option rvc
    c.lw    x14, 40(x12)
    c.lw    x15, 44(x12)
    .option norvc
    mulh    x27, x5, x14
    mul     x5, x5, x15
    mulh    x5, x5, x26
    sub     x27, x27, x5
    sub     x5, x3, x27
    add     x3, x3, x27
    mulh    x27, x6, x14
    mul     x6, x6, x15
    mulh    x6, x6, x26
    sub     x27, x27, x6
    sub     x6, x4, x27
    add     x4, x4, x27
    .option rvc
    c.lw    x14, 32(x12)
    c.lw    x15, 36(x12)
    .option norvc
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
    add     x8, x8, x27
    .option rvc
    c.lw    x14, 24(x12)
    c.lw    x15, 28(x12)
    .option norvc
    mulh    x27, x4, x14
    mul     x4, x4, x15
    mulh    x4, x4, x26
    sub     x27, x27, x4
    sub     x4, x3, x27
    add     x3, x3, x27
    .option rvc
    c.lw    x14, 16(x12)
    c.lw    x15, 20(x12)
    .option norvc
    mulh    x27, x6, x14
    mul     x6, x6, x15
    mulh    x6, x6, x26
    sub     x27, x27, x6
    sub     x6, x5, x27
    add     x5, x5, x27
    .option rvc
    c.lw    x14, 8(x12)
    c.lw    x15, 12(x12)
    .option norvc
    mulh    x27, x8, x14
    mul     x8, x8, x15
    mulh    x8, x8, x26
    sub     x27, x27, x8
    sub     x8, x7, x27
    add     x7, x7, x27
    .option rvc
    c.lw    x14, 0(x12)
    c.lw    x15, 4(x12)
    .option norvc
    mulh    x27, x10, x14
    mul     x10, x10, x15
    mulh    x10, x10, x26
    sub     x27, x27, x10
    sub     x10, x9, x27
    .option rvc
    c.add   x9, x27
    c.jr    x1
    .option norvc
.Lcmd_intt_common:
.Ltw_intt_ref:
    auipc   x12, %pcrel_hi(.Ltwiddles)
    addi    x12, x12, %pcrel_lo(.Ltw_intt_ref)
    lw      x27, 524(x12)
    .option rvc
    c.swsp  x27, 24(sp)
    c.lui   x11, 1
    .option norvc
    addi    x11, x11, -256
    lui     x13, 1
    addi    x13, x13, -768
.Lc3_pass1:
    .option rvc
    c.lw    x14, 0(x13)
    c.lw    x15, 0(x11)
    .option norvc
    mulh    x3, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    sub     x3, x3, x15
    .option rvc
    c.lw    x14, 4(x13)
    c.lw    x15, 4(x11)
    .option norvc
    mulh    x4, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    sub     x4, x4, x15
    .option rvc
    c.lw    x14, 8(x13)
    c.lw    x15, 8(x11)
    .option norvc
    mulh    x5, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    sub     x5, x5, x15
    .option rvc
    c.lw    x14, 12(x13)
    c.lw    x15, 12(x11)
    .option norvc
    mulh    x6, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    sub     x6, x6, x15
    .option rvc
    c.lw    x14, 16(x13)
    c.lw    x15, 16(x11)
    .option norvc
    mulh    x7, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    sub     x7, x7, x15
    .option rvc
    c.lw    x14, 20(x13)
    c.lw    x15, 20(x11)
    .option norvc
    mulh    x8, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    sub     x8, x8, x15
    .option rvc
    c.lw    x14, 24(x13)
    c.lw    x15, 24(x11)
    .option norvc
    mulh    x9, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    sub     x9, x9, x15
    .option rvc
    c.lw    x14, 28(x13)
    c.lw    x15, 28(x11)
    .option norvc
    mulh    x10, x15, x14
    mul     x14, x14, x27
    mul     x15, x15, x14
    mulh    x15, x15, x26
    .option rvc
    c.sub   x10, x15
    c.jal   radix8_gs
    .option norvc
    sw      x3, 0(x11)
    sw      x4, 4(x11)
    sw      x5, 8(x11)
    sw      x6, 12(x11)
    sw      x7, 16(x11)
    .option rvc
    c.sw    x8, 20(x11)
    c.sw    x9, 24(x11)
    c.sw    x10, 28(x11)
    c.lwsp  x27, 24(sp)
    .option norvc
    addi    x12, x12, 56
    addi    x13, x13, 32
    addi    x11, x11, 32
    lui     x1, 1
    bne     x11, x1, .Lc3_pass1
    addi    x11, x11, -256
    addi    x13, x11, 32
.Lc3_pass2:
    lw      x3, 0(x11)
    lw      x4, 32(x11)
    lw      x5, 64(x11)
    lw      x6, 96(x11)
    lw      x7, 128(x11)
    lw      x8, 160(x11)
    lw      x9, 192(x11)
    lw      x10, 224(x11)
    jal     ra, radix8_gs
    sw      x3, 0(x11)
    sw      x4, 32(x11)
    sw      x5, 64(x11)
    sw      x6, 96(x11)
    sw      x7, 128(x11)
    sw      x8, 160(x11)
    sw      x9, 192(x11)
    sw      x10, 224(x11)
    addi    x11, x11, 4
    bne     x11, x13, .Lc3_pass2
    addi    x12, x12, 56
    lw      x14, 0(x12)
    .option rvc
    c.lw    x15, 4(x12)
    c.addi  x11, -32
    .option norvc
    addi    x13, x11, 128
.Lc3_l6:
    .option rvc
    c.lw    x8, 0(x11)
    c.lw    x9, 4(x11)
    c.mv    x18, x8
    c.mv    x18, x9
    .option norvc
    lw      x3, 128(x11)
    lw      x4, 132(x11)
    .option rvc
    c.mv    x8, x19
    c.mv    x9, x19
    .option norvc
    sub     x1, x8, x3
    add     x3, x3, x8
    mulh    x8, x1, x14
    mul     x1, x1, x15
    mulh    x1, x1, x26
    sub     x8, x8, x1
    sub     x1, x9, x4
    add     x4, x4, x9
    mulh    x9, x1, x14
    mul     x1, x1, x15
    mulh    x1, x1, x26
    sub     x9, x9, x1
    .option rvc
    c.mv    x18, x8
    c.mv    x18, x9
    .option norvc
    sw      x3, 128(x11)
    sw      x4, 132(x11)
    addi    x8, x19, 0
    .option rvc
    c.mv    x9, x19
    c.sw    x8, 0(x11)
    c.sw    x9, 4(x11)
    c.addi  x11, 8
    .option norvc
    bne     x11, x13, .Lc3_l6
    .option rvc
    c.jal   barrier_4core
    c.lui   x11, 1
    .option norvc
    lw      x1, 8(x12)
    lw      x3, 12(x12)
    addi    x11, x11, -256
    lui     x12, 1
    .option rvc
    c.lwsp  x6, 0(sp)
    c.li    x7, 5
    .option norvc
    addi    x12, x12, -512
    beq     x6, x7, .Lfull_z_l7
    lw      x6, 4(x2)
    .option rvc
    c.li    x7, 1
    c.li    x14, 0
    c.li    x15, 0
    c.lwsp  x13, 12(sp)
    .option norvc
    lui     x4, 0x20
    bltu    x6, x4, .Lc3_l7_44_init
    addi    x4, x11, 128
.Lc3_l7_6587:
    .option rvc
    c.lw    x8, 0(x11)
    c.lw    x9, 4(x11)
    c.mv    x17, x8
    c.mv    x17, x9
    c.mv    x27, x9
    c.mv    x9, x16
    .option norvc
    sub     x10, x8, x9
    mulh    x8, x10, x1
    mul     x9, x10, x3
    mulh    x9, x9, x26
    sub     x8, x8, x9
    .option rvc
    c.lw    x9, 0(x12)
    c.add   x8, x9
    .option norvc
    slt     x10, x6, x8
    andi    x9, x13, 1
    .option rvc
    c.srli  x13, 1
    c.add   x8, x6
    c.sub   x8, x9
    c.srli  x8, 31
    c.or    x8, x10
    c.add   x15, x8
    c.slli  x8, 31
    c.srli  x14, 1
    c.or    x14, x8
    c.mv    x9, x16
    .option norvc
    sub     x10, x27, x9
    mulh    x8, x10, x1
    mul     x9, x10, x3
    mulh    x9, x9, x26
    sub     x8, x8, x9
    .option rvc
    c.lw    x9, 4(x12)
    c.add   x8, x9
    .option norvc
    slt     x10, x6, x8
    andi    x9, x13, 1
    srli    x13, x13, 1
    .option rvc
    c.add   x8, x6
    c.sub   x8, x9
    c.srli  x8, 31
    c.or    x8, x10
    c.add   x15, x8
    c.slli  x8, 31
    c.srli  x14, 1
    c.or    x14, x8
    c.addi  x12, 8
    c.addi  x11, 8
    .option norvc
    bne     x11, x4, .Lc3_l7_6587
    lui     x9, 1
    beq     x11, x9, .Lc3_l7_h1
    sw      x14, 24(x2)
    .option rvc
    c.lwsp  x13, 16(sp)
    c.li    x14, 0
    c.mv    x4, x9
    c.j     .Lc3_l7_6587
    .option norvc
.Lc3_l7_44_init:
    addi    x4, x6, -79
    add     x5, x4, x4
    addi    x5, x5, 1
.Lc3_l7_44:
    .option rvc
    c.lw    x8, 0(x11)
    c.lw    x9, 4(x11)
    c.mv    x17, x8
    c.mv    x17, x9
    c.mv    x27, x9
    c.mv    x9, x16
    .option norvc
    sub     x10, x8, x9
    mulh    x8, x10, x1
    mul     x9, x10, x3
    mulh    x9, x9, x26
    sub     x8, x8, x9
    add     x9, x8, x4
    sltu    x9, x9, x5
    and     x7, x7, x9
    .option rvc
    c.lw    x9, 0(x12)
    c.add   x8, x9
    .option norvc
    slt     x10, x6, x8
    andi    x9, x13, 1
    .option rvc
    c.srli  x13, 1
    c.add   x8, x6
    c.sub   x8, x9
    c.srli  x8, 31
    c.or    x8, x10
    c.add   x15, x8
    c.slli  x8, 31
    c.srli  x14, 1
    c.or    x14, x8
    c.mv    x9, x16
    .option norvc
    sub     x10, x27, x9
    mulh    x8, x10, x1
    mul     x9, x10, x3
    mulh    x9, x9, x26
    sub     x8, x8, x9
    add     x9, x8, x4
    sltu    x9, x9, x5
    and     x7, x7, x9
    .option rvc
    c.lw    x9, 4(x12)
    c.add   x8, x9
    .option norvc
    slt     x10, x6, x8
    andi    x9, x13, 1
    srli    x13, x13, 1
    .option rvc
    c.add   x8, x6
    c.sub   x8, x9
    c.srli  x8, 31
    c.or    x8, x10
    c.add   x15, x8
    c.slli  x8, 31
    c.srli  x14, 1
    c.or    x14, x8
    c.addi  x12, 8
    c.addi  x11, 8
    .option norvc
    andi    x9, x11, 127
    bne     x9, zero, .Lc3_l7_44
    lui     x9, 1
    beq     x11, x9, .Lc3_l7_h1
    .option rvc
    c.swsp  x14, 24(sp)
    c.lwsp  x13, 16(sp)
    c.li    x14, 0
    c.j     .Lc3_l7_44
    .option norvc
.Lc3_l7_h1:
    .option rvc
    c.swsp  x14, 28(sp)
    c.mv    x8, x7
    c.mv    x9, x15
    c.jal   barrier_4core
    .option norvc
    xori    x8, x8, 1
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    c.mv    x3, x19
    c.add   x8, x3
    c.mv    x18, x8
    c.j     .Lcmd_done_ret
    .option norvc
.Lfull_z_l7:
    lui     x13, 1
.Lfz_l7_loop:
    .option rvc
    c.lw    x8, 0(x11)
    c.lw    x9, 4(x11)
    c.mv    x17, x8
    c.mv    x17, x9
    c.mv    x27, x9
    c.mv    x9, x16
    .option norvc
    sub     x10, x8, x9
    mulh    x8, x10, x1
    mul     x9, x10, x3
    mulh    x9, x9, x26
    sub     x8, x8, x9
    .option rvc
    c.lw    x9, 0(x12)
    c.add   x8, x9
    c.sw    x8, 0(x11)
    c.mv    x9, x16
    .option norvc
    sub     x10, x27, x9
    mulh    x8, x10, x1
    mul     x9, x10, x3
    mulh    x9, x9, x26
    .option rvc
    c.sub   x8, x9
    c.lw    x9, 4(x12)
    c.add   x8, x9
    c.sw    x8, 4(x11)
    c.addi  x12, 8
    c.addi  x11, 8
    .option norvc
    bne     x11, x13, .Lfz_l7_loop
    lw      x5, 4(x2)
    beq     x5, zero, .Lcmd_done
    addi    x5, x5, -1
    .option rvc
    c.swsp  x5, 4(sp)
    c.j     .Lcmd_pack_z
    .option norvc
    .balign 4
barrier_4core:
    addi    x14, x0, 1
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    c.li    x14, 2
    c.mv    x28, x14
    c.li    x14, 8
    c.mv    x27, x14
    c.mv    x14, x30
    c.li    x14, 16
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 32
    addi    x28, x14, 0
    addi    x14, x0, 128
    addi    x27, x14, 0
    .option rvc
    c.mv    x14, x30
    c.jr    x1
    .option norvc
.Lcmd_pack_z:
    .option rvc
    c.lui   x10, 1
    c.lui   x11, 1
    c.lui   x15, 1
    c.lwsp  x5, 4(sp)
    .option norvc
    addi    x10, x10, -256
    addi    x11, x11, -512
    bne     x5, zero, .Lpz44
    .option rvc
    c.li    x8, 1
    c.slli  x8, 19
    .option norvc
.Lpz65_loop:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    .option norvc
    sub     x12, x8, x12
    sub     x13, x8, x13
    addi    x9, x13, 0
    .option rvc
    c.slli  x9, 12
    c.slli  x9, 8
    c.or    x12, x9
    c.sw    x12, 0(x11)
    c.mv    x12, x13
    c.srli  x12, 12
    c.lw    x13, 8(x10)
    c.lw    x14, 12(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    .option rvc
    c.slli  x13, 8
    c.or    x12, x13
    c.mv    x9, x14
    c.slli  x9, 28
    c.or    x12, x9
    c.sw    x12, 4(x11)
    c.mv    x12, x14
    c.srli  x12, 4
    c.lw    x13, 16(x10)
    c.lw    x14, 20(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    .option rvc
    c.mv    x9, x13
    c.slli  x9, 16
    c.or    x12, x9
    c.sw    x12, 8(x11)
    c.mv    x12, x13
    c.srli  x12, 16
    c.slli  x14, 4
    c.or    x12, x14
    c.lw    x13, 24(x10)
    c.lw    x14, 28(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    .option rvc
    c.mv    x9, x13
    c.slli  x9, 24
    c.or    x12, x9
    c.sw    x12, 12(x11)
    c.mv    x12, x13
    c.srli  x12, 8
    c.slli  x14, 12
    c.or    x12, x14
    c.sw    x12, 16(x11)
    c.addi  x11, 20
    .option norvc
    addi    x10, x10, 32
    bne     a0, a5, .Lpz65_loop
    j       .Lcmd_done
.Lpz44:
    lui     x8, 0x20
.Lpz44_loop:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    .option norvc
    sub     x12, x8, x12
    sub     x13, x8, x13
    .option rvc
    c.mv    x9, x13
    c.slli  x9, 18
    c.or    x12, x9
    c.sw    x12, 0(x11)
    c.mv    x12, x13
    c.srli  x12, 14
    c.lw    x13, 8(x10)
    c.lw    x14, 12(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    .option rvc
    c.slli  x13, 4
    c.or    x12, x13
    c.mv    x9, x14
    c.slli  x9, 22
    c.or    x12, x9
    c.sw    x12, 4(x11)
    c.mv    x12, x14
    c.srli  x12, 10
    c.lw    x13, 16(x10)
    c.lw    x14, 20(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    .option rvc
    c.slli  x13, 8
    c.or    x12, x13
    c.mv    x9, x14
    c.slli  x9, 26
    c.or    x12, x9
    c.sw    x12, 8(x11)
    c.mv    x12, x14
    c.srli  x12, 6
    c.lw    x13, 24(x10)
    c.lw    x14, 28(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    slli    x13, x13, 12
    .option rvc
    c.or    x12, x13
    c.mv    x9, x14
    c.slli  x9, 15
    c.slli  x9, 15
    c.or    x12, x9
    c.sw    x12, 12(x11)
    c.mv    x12, x14
    c.srli  x12, 2
    c.lw    x13, 32(x10)
    c.lw    x14, 36(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    .option rvc
    c.mv    x9, x13
    c.slli  x9, 16
    c.or    x12, x9
    c.sw    x12, 16(x11)
    c.mv    x12, x13
    c.srli  x12, 16
    c.slli  x14, 2
    c.or    x12, x14
    c.lw    x13, 40(x10)
    c.lw    x14, 44(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    addi    x9, x13, 0
    .option rvc
    c.slli  x9, 12
    c.slli  x9, 8
    c.or    x12, x9
    c.sw    x12, 20(x11)
    c.mv    x12, x13
    c.srli  x12, 12
    c.slli  x14, 6
    c.or    x12, x14
    c.lw    x13, 48(x10)
    c.lw    x14, 52(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    .option rvc
    c.mv    x9, x13
    c.slli  x9, 24
    c.or    x12, x9
    c.sw    x12, 24(x11)
    c.mv    x12, x13
    c.srli  x12, 8
    c.slli  x14, 10
    c.or    x12, x14
    c.lw    x13, 56(x10)
    c.lw    x14, 60(x10)
    .option norvc
    sub     x13, x8, x13
    sub     x14, x8, x14
    addi    x9, x13, 0
    .option rvc
    c.slli  x9, 28
    c.or    x12, x9
    c.sw    x12, 28(x11)
    c.mv    x12, x13
    c.srli  x12, 4
    c.slli  x14, 14
    c.or    x12, x14
    c.sw    x12, 32(x11)
    .option norvc
    addi    x10, x10, 64
    addi    x11, x11, 36
    bne     a0, a5, .Lpz44_loop
    .option rvc
    c.j     .Lcmd_done
    c.mv    x14, x14
    .option norvc
.Lcmd_load:
    .option rvc
    c.lwsp  x5, 4(sp)
    c.li    x6, 2
    .option norvc
    beq     x5, x6, .Lload_w1nz
    lui     x10, 1
    addi    x10, x10, -256
    beq     x5, zero, .Lload_go
    addi    x10, x10, -256
.Lload_go:
    addi    x12, x10, 256
.Lload_loop:
    addi    x6, x18, 0
    sw      x6, 0(x10)
    addi    x10, x10, 4
    bne     x10, x12, .Lload_loop
    jal     ra, barrier_4core
    j       .Lcmd_loop
.Lload_w1nz:
    addi    x6, x18, 0
    .option rvc
    c.swsp  x6, 12(sp)
    c.mv    x6, x18
    c.swsp  x6, 16(sp)
    c.jal   barrier_4core
    .option norvc
    j       .Lcmd_loop
.Lcmd_store:
    lw      x5, 4(x2)
    andi    x6, x5, 3
    srli    x5, x5, 8
    .option rvc
    c.lui   x10, 1
    c.slli  x5, 2
    .option norvc
    addi    x10, x10, -256
    beq     x6, zero, .Lstore_go
    addi    x7, x0, 1
    addi    x10, x10, -256
    beq     x6, x7, .Lstore_go
    .option rvc
    c.addi4spn x10, sp, 24
    c.li    x7, 2
    .option norvc
    beq     x6, x7, .Lstore_go
    addi    x10, x2, 32
.Lstore_go:
    .option rvc
    c.mv    x12, x10
    c.add   x12, x5
    c.jal   barrier_4core
    c.jal   barrier_4core
    .option norvc
.Lstore_loop:
    lw      x6, 0(x10)
    .option rvc
    c.mv    x18, x6
    c.addi  x10, 4
    .option norvc
    bne     x10, x12, .Lstore_loop
    .option rvc
    c.jal   barrier_4core
    c.jal   barrier_4core
    .option norvc
    j       .Lcmd_loop
.Lcmd_done:
    jal     ra, barrier_4core
    j       .Lcmd_loop
.Lcmd_done_ret:
    jal     ra, barrier_4core
    j       .Lcmd_loop
.Lcmd_halt:
    .word   0x00000000
    .section .rodata
    .balign 4
.Ltwiddles:
    .word   0xffe20d6e, 0x428fcd6e, 0x00327283, 0x1902d283
    .word   0x001406c7, 0x396ce6c7, 0xfff91de4, 0xc1b59de4
    .word   0xffea2c62, 0x9c766c62, 0x001c4563, 0x6348a563
    .word   0xfff7c55d, 0xbe23655d, 0xffea2d2f, 0x6a100d2f
    .word   0xffcd5e3e, 0x84951e3e, 0x0012e11b, 0x3ab6411b
    .word   0xffeba8be, 0x0e0368be, 0x001495d4, 0xf8cf15d4
    .word   0xfffa2bdd, 0xcaf5cbdd, 0x0023d69c, 0x9cf7569c
    .word   0xffeff6a6, 0x43c4b6a6, 0x001d0b4b, 0x28066b4b
    .word   0x001c853f, 0xed44653f, 0xffd25089, 0x29637089
    .word   0xffec09f7, 0x61aae9f7, 0xffffa63b, 0xc347063b
    .word   0xfffb6a4d, 0x7ac50a4d, 0xffc9db90, 0xb33bdb90
    .word   0x00283891, 0x02ba5891, 0x001314be, 0xfbaad4be
    .word   0xffc68518, 0xa4698518, 0xffed4113, 0x6a8fa113
    .word   0xfff5c282, 0x7f460282, 0x00360400, 0xc0b60400
    .word   0x00185a46, 0x00611a46, 0x0025f051, 0xd9b01051
    .word   0x00130984, 0xaf438984, 0x003de11c, 0x9e61611c
    .word   0xffda3409, 0x65db5409, 0xfff9ba6d, 0xb4c75a6d
    .word   0xffd43e41, 0x6b1c5e41, 0x00134d71, 0x75416d71
    .word   0xffd87a3a, 0xda1fba3a, 0x00291199, 0xb9dc3199
    .word   0x002b5ee5, 0x8d87fee5, 0xffc7a44b, 0xfad1044b
    .word   0xffd2b7a3, 0x114717a3, 0x00368a96, 0xde894a96
    .word   0x00031924, 0x61279924, 0x001a7cc7, 0x08335cc7
    .word   0xffcd003b, 0x6e54603b, 0x003472e7, 0xb71152e7
    .word   0x00296e9f, 0x5a7d4e9f, 0x0020c638, 0xdce7c638
    .word   0xffd18e7c, 0xe3a10e7c, 0x003eb01b, 0x34c2101b
    .word   0xffdacd41, 0xbd02ed41, 0x0004610c, 0x3625e10c
    .word   0x00053919, 0x7ea85919, 0xfff0fe85, 0xf1419e85
    .word   0x003410f2, 0xd15250f2, 0xffc51585, 0xf3f5b585
    .word   0xffdfd37b, 0x28cf337b, 0x0027f968, 0xeb54f968
    .word   0xffeeeaa0, 0x0d42eaa0, 0xfff79d90, 0x6ba99d90
    .word   0xffe0147f, 0xbeeff47f, 0xfffa84ad, 0xae1024ad
    .word   0xfff42118, 0x58172118, 0xffd83102, 0x8cf87102
    .word   0x00047f45, 0x016d1f45, 0xffc97e01, 0x03802001
