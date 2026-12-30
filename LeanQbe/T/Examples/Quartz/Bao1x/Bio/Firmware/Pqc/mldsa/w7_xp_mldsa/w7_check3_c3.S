/* Wave-5 (W5-D) Streamlined Check-3 + d_hat + 2x-L7 Full-Z Engine — Core 3 */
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
    addi    x5, x19, 0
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
    c.mv    x16, x8
    .option norvc
    lw      x9, 128(x11)
    addi    x10, x17, 0
    mul     x10, x10, x14
    sub     x1, x9, x10
    .option rvc
    c.add   x9, x10
    c.mv    x16, x1
    .option norvc
    sw      x9, 128(x11)
    addi    x8, x17, 0
    .option rvc
    c.sw    x8, 0(x11)
    c.addi  x11, 4
    .option norvc
    bne     x11, x13, .Lntt_l0
    jal     ra, barrier_4core
    lw      x14, 504(x12)
    lw      x15, 508(x12)
    addi    x11, x11, -128
    addi    x13, x11, 128
.Lntt_l1:
    .option rvc
    c.lw    x8, 0(x11)
    c.mv    x16, x8
    .option norvc
    lw      x9, 128(x11)
    addi    x10, x17, 0
    mulh    x1, x10, x14
    mul     x10, x10, x15
    mulh    x10, x10, x26
    sub     x1, x1, x10
    sub     x10, x9, x1
    .option rvc
    c.add   x9, x1
    c.mv    x16, x10
    .option norvc
    sw      x9, 128(x11)
    addi    x8, x17, 0
    .option rvc
    c.sw    x8, 0(x11)
    c.addi  x11, 4
    .option norvc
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
    jal     ra, barrier_4core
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
    c.mv    x17, x3
    c.mv    x17, x4
    c.mv    x17, x5
    c.mv    x17, x6
    c.mv    x14, x16
    c.mv    x15, x16
    c.sw    x14, 0(x13)
    c.sw    x15, 4(x13)
    c.mv    x14, x16
    c.mv    x15, x16
    c.sw    x14, 8(x13)
    c.sw    x15, 12(x13)
    c.mv    x17, x7
    c.mv    x17, x8
    c.mv    x17, x9
    c.mv    x17, x10
    c.mv    x14, x16
    c.mv    x15, x16
    c.sw    x14, 16(x13)
    c.sw    x15, 20(x13)
    c.mv    x14, x16
    c.mv    x15, x16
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
    lw      x3, 128(x11)
    lw      x4, 132(x11)
    .option rvc
    c.mv    x19, x3
    c.mv    x19, x4
    c.lw    x8, 0(x11)
    c.lw    x9, 4(x11)
    c.mv    x3, x18
    c.mv    x4, x18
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
    c.mv    x19, x3
    c.mv    x19, x4
    c.sw    x8, 0(x11)
    c.sw    x9, 4(x11)
    c.mv    x3, x18
    c.mv    x4, x18
    .option norvc
    sw      x3, 128(x11)
    sw      x4, 132(x11)
    addi    x11, x11, 8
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
    c.mv    x19, x8
    c.mv    x19, x9
    c.mv    x27, x9
    c.mv    x9, x18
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
    c.mv    x9, x18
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
    c.mv    x19, x8
    c.mv    x19, x9
    c.mv    x27, x9
    c.mv    x9, x18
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
    c.mv    x9, x18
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
    c.mv    x19, x8
    c.j     .Lcmd_done_ret
    .option norvc
.Lfull_z_l7:
    lui     x13, 1
.Lfz_l7_loop:
    .option rvc
    c.lw    x8, 0(x11)
    c.lw    x9, 4(x11)
    c.mv    x19, x8
    c.mv    x19, x9
    c.mv    x27, x9
    c.mv    x9, x18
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
    c.mv    x9, x18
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
    .option rvc
    c.li    x14, 2
    c.mv    x27, x14
    c.mv    x14, x30
    c.li    x14, 4
    c.mv    x28, x14
    c.li    x14, 8
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 32
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 64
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
    .option rvc
    c.j     .Lcmd_done
    c.mv    x14, x14
    .option norvc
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
    j       .Lcmd_done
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
    addi    x6, x19, 0
    sw      x6, 0(x10)
    addi    x10, x10, 4
    bne     x10, x12, .Lload_loop
    jal     ra, barrier_4core
    j       .Lcmd_loop
.Lload_w1nz:
    addi    x6, x19, 0
    .option rvc
    c.swsp  x6, 12(sp)
    c.mv    x6, x19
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
    addi    x12, x10, 0
    .option rvc
    c.add   x12, x5
    c.jal   barrier_4core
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
    jal     ra, barrier_4core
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
    .word   0xffc921c2, 0x4b0161c2, 0xfff44592, 0x07a68592
    .word   0xfff7fcd6, 0xec92bcd6, 0xffc9b97d, 0x6c79597d
    .word   0x0001efca, 0x80fb2fca, 0xffc890e0, 0x21e490e0
    .word   0x003bbeaf, 0xdc919eaf, 0x0030ef86, 0x7321af86
    .word   0x001f0084, 0xae2f8084, 0xffd05af6, 0x682f1af6
    .word   0xfff60021, 0x337a2021, 0xffcfd2ae, 0x5b2592ae
    .word   0xffcf5280, 0xaa1f5280, 0xffd947d4, 0x8ed3c7d4
    .word   0xfff806fc, 0x72d786fc, 0xffff5704, 0x78dfd704
    .word   0xffe7628a, 0xcf38a28a, 0x00078f83, 0x3c77ef83
    .word   0xfff0bcf6, 0x748f7cf6, 0xffc1b072, 0xc4cff072
    .word   0xffc9302c, 0xbfceb02c, 0x000c7f5a, 0x4af7bf5a
    .word   0x000de0e6, 0xe12aa0e6, 0x001c5e1a, 0xe6df9e1a
    .word   0x000dbe5e, 0x00d97e5e, 0x001d9772, 0xc20bd772
    .word   0xffeccf75, 0xb35b6f75, 0xffe6a503, 0x5f070503
    .word   0xffcf45de, 0x718b05de, 0xffedbb56, 0x64587b56
    .word   0xffc6a2fc, 0x462622fc, 0xffca48a0, 0x78de48a0
    .word   0xffe7cfbb, 0x085f2fbb, 0x002135c7, 0x5f5a15c7
    .word   0x0035dec5, 0x6d8e7ec5, 0x00359b5d, 0x79213b5d
    .word   0xffed24f0, 0xec8b24f0, 0x00252587, 0xfd560587
    .word   0x000412f5, 0xdbe2b2f5, 0x003509ee, 0x6272c9ee
    .word   0xffe9d65d, 0x8035765d, 0x002ef4cd, 0xac4894cd
    .word   0xffc9a422, 0xab4de422, 0xffdaab9f, 0x01ce8b9f
    .word   0x00223dfb, 0x36619dfb, 0xffccff72, 0xaebb3f72
    .word   0xffd19819, 0x8a54b819, 0xffc7e1cf, 0x5081c1cf
    .word   0x00017620, 0x9ec57620, 0x003a41f8, 0x2c7941f8
    .word   0x002358d4, 0x513dd8d4, 0x0033ff5a, 0x3b1f3f5a
    .word   0x001fea93, 0xfff24a93, 0xffe8ac81, 0xd8f8cc81
    .word   0xffc406e5, 0xa220a6e5, 0x00294a67, 0x91f62a67
    .word   0x0036b788, 0x3327b788, 0xffef85a4, 0xaea405a4
    .word   0x000fa070, 0x7c1da070, 0x00299658, 0x66f49658
    .word   0x0023e92b, 0x93c9492b, 0x001bde2b, 0x12613e2b
    .word   0x00039e44, 0x61cc1e44, 0xffd83102, 0x8cf87102
    .word   0x00047f45, 0x016d1f45, 0xffc97e01, 0x03802001
