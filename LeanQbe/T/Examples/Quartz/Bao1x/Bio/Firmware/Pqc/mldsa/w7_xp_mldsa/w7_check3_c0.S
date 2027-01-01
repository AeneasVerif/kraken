/* Wave-5 (W5-D) Streamlined Check-3 + d_hat + 2x-L7 Full-Z Engine — Core 0 */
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
    addi    x5, x16, 0
    jal     ra, barrier_4core
    addi    x17, x5, 0
    andi    x6, x5, 255
    srli    x5, x5, 8
    .option rvc
    c.swsp  x6, 0(sp)
    c.swsp  x5, 4(sp)
    .option norvc
    jal     ra, barrier_4core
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
    .option rvc
    c.mv    x7, x31
    c.swsp  x7, 8(sp)
    .option norvc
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
    lw      x10, 128(x11)
    addi    x19, x10, 0
    .option rvc
    c.lw    x9, 0(x11)
    c.mv    x8, x18
    .option norvc
    mul     x9, x9, x14
    add     x1, x8, x9
    .option rvc
    c.sub   x8, x9
    c.mv    x19, x1
    c.sw    x8, 0(x11)
    c.mv    x10, x18
    .option norvc
    sw      x10, 128(x11)
    addi    x11, x11, 4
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
    addi    x19, x10, 0
    .option rvc
    c.lw    x9, 0(x11)
    c.mv    x8, x18
    .option norvc
    mulh    x1, x9, x14
    mul     x9, x9, x15
    mulh    x9, x9, x26
    sub     x1, x1, x9
    sub     x9, x8, x1
    .option rvc
    c.add   x8, x1
    c.mv    x19, x8
    c.sw    x9, 0(x11)
    c.mv    x10, x18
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
    c.mv    x16, x3
    c.mv    x16, x4
    c.mv    x16, x5
    c.mv    x16, x6
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x14, 0(x13)
    c.sw    x15, 4(x13)
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x14, 8(x13)
    c.sw    x15, 12(x13)
    c.mv    x16, x7
    c.mv    x16, x8
    c.mv    x16, x9
    c.mv    x16, x10
    c.mv    x14, x17
    c.mv    x15, x17
    c.sw    x14, 16(x13)
    c.sw    x15, 20(x13)
    c.mv    x14, x17
    c.mv    x15, x17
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
    c.mv    x16, x8
    c.mv    x16, x9
    .option norvc
    lw      x3, 128(x11)
    lw      x4, 132(x11)
    .option rvc
    c.mv    x8, x17
    c.mv    x9, x17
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
    c.mv    x16, x8
    c.mv    x16, x9
    .option norvc
    sw      x3, 128(x11)
    sw      x4, 132(x11)
    addi    x8, x17, 0
    .option rvc
    c.mv    x9, x17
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
    c.mv    x16, x8
    c.mv    x16, x9
    c.mv    x27, x9
    c.mv    x9, x17
    .option norvc
    add     x10, x8, x9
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
    c.mv    x9, x17
    .option norvc
    add     x10, x27, x9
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
    c.mv    x16, x8
    c.mv    x16, x9
    c.mv    x27, x9
    c.mv    x9, x17
    .option norvc
    add     x10, x8, x9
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
    c.mv    x9, x17
    .option norvc
    add     x10, x27, x9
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
    slli    x8, x8, 16
    .option rvc
    c.or    x8, x9
    c.mv    x3, x17
    c.add   x8, x3
    c.j     .Lcmd_done_ret
    .option norvc
.Lfull_z_l7:
    lui     x13, 1
.Lfz_l7_loop:
    .option rvc
    c.lw    x8, 0(x11)
    c.lw    x9, 4(x11)
    c.mv    x16, x8
    c.mv    x16, x9
    c.mv    x27, x9
    c.mv    x9, x17
    .option norvc
    add     x10, x8, x9
    mulh    x8, x10, x1
    mul     x9, x10, x3
    mulh    x9, x9, x26
    sub     x8, x8, x9
    .option rvc
    c.lw    x9, 0(x12)
    c.add   x8, x9
    c.sw    x8, 0(x11)
    c.mv    x9, x17
    .option norvc
    add     x10, x27, x9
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
    .word   0x00000013
barrier_4core:
    addi    x14, x0, 4
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 135
    addi    x29, x14, 0
    .option rvc
    c.li    x14, 8
    c.mv    x28, x14
    .option norvc
    addi    x14, x0, 64
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 120
    addi    x29, x14, 0
    addi    x14, x0, 128
    .option rvc
    c.mv    x28, x14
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
    addi    x6, x16, 0
    sw      x6, 0(x10)
    addi    x10, x10, 4
    bne     x10, x12, .Lload_loop
    jal     ra, barrier_4core
    j       .Lcmd_loop
.Lload_w1nz:
    addi    x6, x16, 0
    .option rvc
    c.swsp  x6, 12(sp)
    c.mv    x6, x16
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
    c.jal   barrier_4core
    c.jal   barrier_4core
    .option norvc
    j       .Lcmd_loop
.Lcmd_done:
    jal     ra, barrier_4core
    .option rvc
    c.mv    x5, x31
    c.lwsp  x6, 8(sp)
    .option norvc
    sub     x5, x5, x6
    addi    x19, x5, 0
    j       .Lcmd_loop
.Lcmd_done_ret:
    jal     ra, barrier_4core
    .option rvc
    c.mv    x5, x31
    c.lwsp  x6, 8(sp)
    .option norvc
    sub     x5, x5, x6
    .option rvc
    c.mv    x19, x8
    c.mv    x19, x5
    .option norvc
    j       .Lcmd_loop
.Lcmd_halt:
    .word   0x00000000
    .section .rodata
    .balign 4
.Ltwiddles:
    .word   0x001e29ce, 0x1657e9ce, 0xfff316b6, 0xdfc9d6b6
    .word   0x00155e68, 0x17e25e68, 0x003c15ca, 0xc5f555ca
    .word   0x003a97d9, 0xcab5b7d9, 0xffc8a057, 0x44538057
    .word   0xffd54f2d, 0xc73aef2d, 0xffeb36df, 0x734716df
    .word   0xffff434e, 0x7969034e, 0x003bcf2c, 0x94214f2c
    .word   0xfff78a50, 0x09418a50, 0xffc4c79c, 0x3ab8479c
    .word   0xffd1eea2, 0x74a62ea2, 0x001f9d54, 0x99ca1d54
    .word   0xffc9e5a9, 0x0bff05a9, 0x00189c2a, 0xa69ddc2a
    .word   0xfff11805, 0x3471b805, 0x0002cc93, 0x5c152c93
    .word   0xffea0802, 0x47ea4802, 0xfff39944, 0xe11c1944
    .word   0xffd8fc30, 0xc75efc30, 0xffdd1d09, 0x42fe3d09
    .word   0xfff993dd, 0xb7f533dd, 0xffdde1af, 0xa093c1af
    .word   0xffd32764, 0x42bfa764, 0xffe7d0e0, 0x0a03d0e0
    .word   0x00139e25, 0xf5583e25, 0x003b8534, 0xa6e20534
    .word   0xffc57fdb, 0x2e40dfdb, 0xfffc05da, 0xfbb745da
    .word   0xffef2633, 0x97358633, 0xffe68e98, 0xe5b98e98
    .word   0x00147792, 0x0e06b792, 0x00141305, 0x13f4b305
    .word   0x003b3853, 0x89c59853, 0x001d2668, 0x10ea2668
    .word   0xffe47cae, 0xf07a3cae, 0x001a4cd0, 0x21b44cd0
    .word   0xfff97d45, 0xa1221d45, 0xfffd4ae0, 0xb9594ae0
    .word   0xffdb3c93, 0x69ed9c93, 0x000e8f76, 0xeefd4f76
    .word   0x0007340e, 0x1788f40e, 0x001a35e7, 0xef5715e7
    .word   0xfff11bf4, 0xf96f9bf4, 0x0021c4f7, 0x9940a4f7
    .word   0xffe3bff6, 0x54e27ff6, 0x003036c2, 0xae0876c2
    .word   0x00081b9a, 0x9e7b5b9a, 0x00041dc0, 0xa3bc1dc0
    .word   0x003b0115, 0x29dda115, 0x0035c539, 0x005ce539
    .word   0xffd1a13c, 0x85f9213c, 0xffc9c808, 0x54cac808
    .word   0x0002e46c, 0xd690646c, 0x000c63a8, 0x588163a8
    .word   0x000445c5, 0xba3ce5c5, 0x003d3201, 0xa9fd5201
    .word   0xffffb422, 0x6d83f422, 0x001ad035, 0x13a17035
    .word   0x0028e527, 0x254dc527, 0x002f7a49, 0xeef89a49
    .word   0x00071e24, 0x61cb9e24, 0xfff81503, 0x8d187503
    .word   0x00003ffe, 0x00fffffe, 0xffc97e01, 0x03802001
