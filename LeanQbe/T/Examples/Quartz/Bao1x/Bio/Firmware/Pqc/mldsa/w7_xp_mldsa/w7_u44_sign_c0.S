/* True — Core 0 (k=4, l=4, g1=18b, g2=95232) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -1344
    lui     x26, 0x7fe
    addi    x26, x26, 1
.Lcmd_loop:
    .option rvc
    c.mv    x8, x16
    c.mv    x9, x31
    c.swsp  x9, 0(sp)
    c.beqz  x8, .Lcmd_front
    .option norvc
    addi    x8, x8, -1
    beq     x8, zero, .Lcmd_nttc
    addi    x8, x8, -1
    beq     x8, zero, .Lcmd_chk12
    addi    x8, x8, -1
    beq     x8, zero, .Lcmd_chk3
    .balign 4
    .word   0
.Lcmd_front:
    .option rvc
    c.addi4spn x10, sp, 64
    c.swsp  x10, 4(sp)
    .option norvc
.Lcol_loop:
    .option rvc
    c.lwsp  x10, 4(sp)
    c.jal   .Lunpack_y_fn
    .option norvc
    jal     ra, .Lntt_full
    .option rvc
    c.swsp  x11, 4(sp)
    c.lui   x14, 1
    .option norvc
    addi    x14, x14, -256
    bne     x11, x14, .Lcol_loop
    .option rvc
    c.li    x3, 4
    c.swsp  x3, 4(sp)
    .option norvc
.Lrow_loop:
    .option rvc
    c.addi4spn x8, sp, 64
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
    c.mv    x13, x16
    .option norvc
    mul     a0, a3, a2
    mulh    a1, a3, a2
    addi    x13, x16, 0
    lw      x12, 256(x8)
    mul     a4, a3, a2
    mulh    a5, a3, a2
    .option rvc
    c.add   x10, x14
    c.add   x11, x15
    .option norvc
    sltu    t2, a0, a4
    .option rvc
    c.add   x11, x7
    c.mv    x13, x16
    .option norvc
    lw      x12, 512(x8)
    mul     a4, a3, a2
    mulh    a5, a3, a2
    .option rvc
    c.add   x10, x14
    c.add   x11, x15
    .option norvc
    sltu    t2, a0, a4
    .option rvc
    c.add   x11, x7
    c.mv    x13, x16
    .option norvc
    lw      x12, 768(x8)
    mul     a4, a3, a2
    mulh    a5, a3, a2
    .option rvc
    c.add   x10, x14
    c.add   x11, x15
    .option norvc
    sltu    t2, a0, a4
    mul     a4, a0, t1
    mulh    a4, a4, x26
    add     x11, x11, x7
    .option rvc
    c.sub   x11, x14
    c.sw    x11, 0(x9)
    c.addi  x8, 4
    c.addi  x9, 4
    .option norvc
    bne     s1, t0, .Lmac_i32_loop
    jal     ra, .Lintt_wrow
    lw      x14, 260(x12)
    mul     x15, x14, x13
    lui     x6, 0x2f
    addi    x6, x6, -2048
    lui     x7, 0x17
    addi    x7, x7, 1023
    lui     x8, 0x16058
    addi    x8, x8, 353
    lui     x9, 0x3ff
    addi    x10, x2, 16
    .option rvc
    c.lui   x11, 1
    c.li    x3, 0
    .option norvc
    addi    x5, x10, 48
    addi    x11, x11, -256
.Ll7_44_blk:
    addi    x4, x11, 16
.Ll7_44_cloop:
    lw      x12, 0(x11)
    .option rvc
    c.mv    x17, x12
    c.mv    x13, x16
    .option norvc
    sub     x13, x12, x13
    mulh    x12, x13, x14
    mul     x13, x13, x15
    mulh    x13, x13, x26
    sub     x12, x12, x13
    srai    x13, x12, 31
    and     x13, x13, x26
    add     x12, x12, x13
    add     x13, x12, x7
    mulh    x13, x13, x8
    srli    x13, x13, 14
    sltiu   x27, x13, 44
    sub     x27, x0, x27
    and     x13, x13, x27
    mul     x27, x13, x6
    sub     x12, x12, x27
    sub     x27, x9, x12
    srai    x27, x27, 31
    and     x27, x27, x26
    sub     x12, x12, x27
    sw      x12, 0(x11)
    .option rvc
    c.slli  x13, 18
    c.addi  x11, 4
    .option norvc
    srli    x3, x3, 6
    or      x3, x3, x13
    bne     x11, x4, .Ll7_44_cloop
    sb      x3, 0(x10)
    srli    x3, x3, 8
    sb      x3, 1(x10)
    srli    x3, x3, 8
    sb      x3, 2(x10)
    addi    x10, x10, 3
    bne     x10, x5, .Ll7_44_blk
    jal     ra, .Lbarrier_4core
    addi    x10, x2, 16
    addi    x11, x10, 48
    .option rvc
    c.jal   .Lst_fifo
    c.lui   x10, 1
    .option norvc
    addi    x10, x10, -256
    .option rvc
    c.lui   x11, 1
    c.jal   .Lst_fifo
    c.jal   .Ldrain_sync
    c.lwsp  x3, 4(sp)
    c.addi  x3, -1
    c.swsp  x3, 4(sp)
    .option norvc
    bne     x3, zero, .Lrow_loop
    j       .Lcmd_done_cyc
.Lcmd_nttc:
    addi    x10, x2, 64
    .option rvc
    c.swsp  x10, 4(sp)
    c.jal   .Lld64_fifo
    c.jal   .Lntt_full
    c.j     .Lcmd_done_cyc
    .option norvc
.Lcmd_chk12:
    addi    x8, x16, 0
    .option rvc
    c.mv    x9, x16
    c.mv    x12, x16
    c.swsp  x8, 32(sp)
    c.swsp  x9, 36(sp)
    c.swsp  x12, 40(sp)
    c.addi4spn x10, sp, 320
    c.andi  x8, 2
    c.bnez  x8, .Lchk12_unp_y
    .option norvc
    .option rvc
    c.jal   .Lld64_fifo
    c.j     .Lchk12_pwm
    .option norvc
.Lchk12_unp_y:
    jal     ra, .Lunpack_y_fn
.Lchk12_pwm:
    .option rvc
    c.jal   .Lpwm_stream
    c.jal   .Lintt_wrow
    .option norvc
    lw      x14, 260(x12)
    mul     x15, x14, x13
    lw      x8, 32(x2)
    .option rvc
    c.andi  x8, 1
    c.mv    x3, x8
    c.lwsp  x4, 36(sp)
    c.lwsp  x5, 40(sp)
    c.li    x6, 1
    c.lui   x11, 1
    c.lui   x7, 1
    c.addi4spn x10, sp, 320
    .option norvc
    sub     x3, x0, x3
    addi    x11, x11, -256
.Ll7_chk12:
    lw      x8, 0(x11)
    .option rvc
    c.mv    x17, x8
    c.mv    x9, x16
    .option norvc
    sub     x9, x8, x9
    mulh    x8, x9, x14
    mul     x9, x9, x15
    mulh    x9, x9, x26
    sub     x8, x8, x9
    .option rvc
    c.mv    x9, x3
    c.xor   x8, x9
    c.sub   x8, x9
    c.lw    x9, 0(x10)
    c.add   x8, x9
    c.sw    x8, 0(x10)
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    add     x9, x8, x4
    sltu    x9, x9, x5
    and     x6, x6, x9
    bne     x11, x7, .Ll7_chk12
    .option rvc
    c.jal   .Lbarrier_4core
    c.mv    x16, x6
    c.lwsp  x8, 32(sp)
    c.srli  x8, 2
    .option norvc
    beq     x8, zero, .Lcmd_done_cyc
    addi    x10, x2, 320
    .option rvc
    c.addi  x8, -1
    c.bnez  x8, .Lchk12_packz
    .option norvc
    addi    x11, x10, 256
.Lchk12_out_raw:
    lw      x8, 0(x10)
    .option rvc
    c.lw    x9, 4(x10)
    c.mv    x16, x8
    c.mv    x16, x9
    c.addi  x10, 8
    .option norvc
    bne     x10, x11, .Lchk12_out_raw
    j       .Lcmd_done_cyc
.Lchk12_packz:
    lui     x14, 0x20
    addi    x11, x10, 256
    .option rvc
    c.li    x12, 0
    c.li    x13, 0
    .option norvc
.Lpkz_loop:
    .option rvc
    c.lw    x8, 0(x10)
    c.mv    x9, x14
    c.sub   x9, x8
    c.addi  x10, 4
    .option norvc
    sll     x8, x9, x13
    .option rvc
    c.or    x12, x8
    c.addi  x13, 18
    .option norvc
    addi    x15, x13, -32
    blt     x15, zero, .Lpkz_next
    .option rvc
    c.mv    x16, x12
    c.li    x8, 18
    c.sub   x8, x15
    c.mv    x13, x15
    .option norvc
    srl     x12, x9, x8
.Lpkz_next:
    bne     x10, x11, .Lpkz_loop
    j       .Lcmd_done_cyc
.Lcmd_chk3:
    .option rvc
    c.mv    x8, x16
    c.mv    x9, x16
    c.swsp  x8, 32(sp)
    c.swsp  x9, 36(sp)
    c.addi4spn x10, sp, 320
    c.jal   .Lld64_fifo
    c.jal   .Lpwm_stream
    c.jal   .Lintt_wrow
    .option norvc
    lw      x14, 260(x12)
    mul     x15, x14, x13
    .option rvc
    c.swsp  x14, 12(sp)
    c.swsp  x15, 16(sp)
    c.lui   x6, 23
    c.lui   x4, 23
    .option norvc
    addi    x6, x6, 1024
    addi    x4, x4, 1023
    lui     x5, 0x2e
    addi    x5, x5, 2047
    .option rvc
    c.li    x7, 1
    c.li    x27, 0
    c.lui   x11, 1
    c.lwsp  x13, 32(sp)
    c.li    x3, 0
    c.addi4spn x10, sp, 320
    .option norvc
    addi    x11, x11, -256
.Lchk3_half:
    addi    x12, x0, 0
    addi    x1, x11, 128
.Lchk3_cloop:
    lw      x8, 0(x11)
    .option rvc
    c.mv    x17, x8
    c.mv    x9, x16
    c.lwsp  x14, 12(sp)
    c.lwsp  x15, 16(sp)
    .option norvc
    sub     x9, x8, x9
    mulh    x8, x9, x14
    mul     x9, x9, x15
    mulh    x9, x9, x26
    sub     x8, x8, x9
    add     x9, x8, x4
    sltu    x9, x9, x5
    and     x7, x7, x9
    .option rvc
    c.lw    x9, 0(x10)
    c.add   x8, x9
    .option norvc
    slt     x14, x6, x8
    andi    x9, x13, 1
    add     x8, x8, x6
    .option rvc
    c.srli  x13, 1
    c.sub   x8, x9
    c.srli  x8, 31
    c.or    x8, x14
    c.add   x27, x8
    c.slli  x8, 31
    c.srli  x12, 1
    c.or    x12, x8
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     x11, x1, .Lchk3_cloop
    bne     x3, zero, .Lchk3_h1_done
    .option rvc
    c.swsp  x12, 24(sp)
    c.lwsp  x13, 36(sp)
    c.li    x3, 1
    c.j     .Lchk3_half
    .option norvc
.Lchk3_h1_done:
    .option rvc
    c.swsp  x12, 28(sp)
    c.swsp  x27, 40(sp)
    c.jal   .Lbarrier_4core
    c.lwsp  x8, 24(sp)
    c.lwsp  x9, 28(sp)
    c.lwsp  x12, 40(sp)
    c.mv    x16, x8
    c.mv    x16, x9
    c.mv    x16, x12
    c.mv    x16, x7
    .option norvc
.Lcmd_done_cyc:
    .option rvc
    c.mv    x8, x31
    c.lwsp  x9, 0(sp)
    c.sub   x8, x9
    c.mv    x16, x8
    c.jal   .Ldrain_sync
    c.j     .Lcmd_loop
    .option norvc
.Lst_fifo:
    lw      x8, 0(x10)
    .option rvc
    c.mv    x16, x8
    c.lw    x9, 4(x10)
    c.mv    x16, x9
    c.addi  x10, 8
    .option norvc
    bne     x10, x11, .Lst_fifo
    jalr    x0, x1, 0
.Lld64_fifo:
    addi    x11, x10, 256
.Lld64_loop:
    addi    x8, x16, 0
    .option rvc
    c.mv    x9, x16
    c.sw    x8, 0(x10)
    c.sw    x9, 4(x10)
    c.addi  x10, 8
    .option norvc
    bne     x10, x11, .Lld64_loop
    jalr    x0, x1, 0
.Ldrain_sync:
    addi    x14, x0, 256
    .option rvc
    c.swsp  x1, 60(sp)
    c.mv    x27, x14
    c.mv    x14, x30
    c.jal   .Lbarrier_4core
    .option norvc
    addi    x14, x0, 256
    addi    x29, x14, 0
    .option rvc
    c.lwsp  x1, 60(sp)
    c.jr    x1
    .option norvc
.Lunpack_y_fn:
    addi    x15, x10, 256
    lui     x8, 0x20
    lui     x9, 0x40
    addi    x9, x9, -1
.Lunpack_y:
    .option rvc
    c.mv    x11, x16
    c.mv    x12, x11
    c.and   x12, x9
    c.srli  x11, 18
    .option norvc
    sub     x12, x8, x12
    .option rvc
    c.sw    x12, 0(x10)
    c.mv    x12, x16
    .option norvc
    slli    x13, x12, 14
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 4(x10)
    c.srli  x12, 4
    c.mv    x11, x12
    c.and   x12, x9
    .option norvc
    sub     x12, x8, x12
    sw      x12, 8(x10)
    .option rvc
    c.srli  x11, 18
    c.mv    x12, x16
    .option norvc
    slli    x13, x12, 10
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 12(x10)
    c.srli  x12, 8
    c.mv    x11, x12
    c.and   x12, x9
    .option norvc
    sub     x12, x8, x12
    sw      x12, 16(x10)
    .option rvc
    c.srli  x11, 18
    c.mv    x12, x16
    .option norvc
    slli    x13, x12, 6
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 20(x10)
    c.srli  x12, 12
    c.mv    x11, x12
    c.and   x12, x9
    .option norvc
    sub     x12, x8, x12
    sw      x12, 24(x10)
    .option rvc
    c.srli  x11, 18
    c.mv    x12, x16
    .option norvc
    slli    x13, x12, 2
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 28(x10)
    c.srli  x12, 16
    c.mv    x11, x12
    c.mv    x12, x16
    .option norvc
    slli    x13, x12, 16
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 32(x10)
    c.srli  x12, 2
    c.mv    x11, x12
    c.and   x12, x9
    .option norvc
    sub     x12, x8, x12
    sw      x12, 36(x10)
    .option rvc
    c.srli  x11, 18
    c.mv    x12, x16
    .option norvc
    slli    x13, x12, 12
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 40(x10)
    c.srli  x12, 6
    c.mv    x11, x12
    c.and   x12, x9
    .option norvc
    sub     x12, x8, x12
    sw      x12, 44(x10)
    .option rvc
    c.srli  x11, 18
    c.mv    x12, x16
    .option norvc
    slli    x13, x12, 8
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 48(x10)
    c.srli  x12, 10
    c.mv    x11, x12
    c.and   x12, x9
    .option norvc
    sub     x12, x8, x12
    .option rvc
    c.sw    x12, 52(x10)
    c.srli  x11, 18
    .option norvc
    addi    x12, x16, 0
    slli    x13, x12, 4
    .option rvc
    c.or    x11, x13
    c.and   x11, x9
    .option norvc
    sub     x11, x8, x11
    .option rvc
    c.sw    x11, 56(x10)
    c.srli  x12, 14
    .option norvc
    sub     x12, x8, x12
    sw      x12, 60(x10)
    addi    x10, x10, 64
    bne     a0, a5, .Lunpack_y
    jalr    x0, x1, 0
.Lpwm_stream:
    lui     x13, 0x3802
    .option rvc
    c.addi  x13, 1
    c.addi4spn x10, sp, 64
    c.lui   x11, 1
    c.lui   x7, 1
    .option norvc
    addi    x11, x11, -256
.Lpwm_loop:
    .option rvc
    c.lw    x8, 0(x10)
    c.mv    x9, x16
    .option norvc
    mul     x14, x8, x9
    mulh    x12, x8, x9
    mul     x14, x14, x13
    mulh    x14, x14, x26
    .option rvc
    c.sub   x12, x14
    c.sw    x12, 0(x11)
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     x11, x7, .Lpwm_loop
    jalr    x0, x1, 0
.Lntt_full:
    .option rvc
    c.swsp  x1, 60(sp)
    c.jal   .Lbarrier_4core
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
    .option rvc
    c.jal   .Lxcore_ct
    c.jal   .Lbarrier_4core
    c.lw    x14, 4(x12)
    c.lwsp  x10, 4(sp)
    .option norvc
    mul     x15, x14, x13
    addi    x7, x10, 128
    .option rvc
    c.jal   .Lxcore_ct
    c.jal   .Lbarrier_4core
    c.addi  x12, 8
    c.lwsp  x11, 4(sp)
    .option norvc
    addi    x1, x11, 32
    sw      x1, 8(x2)
.Lntt_p1:
    jal     ra, .Lld8_s32
    .option rvc
    c.jal   .Lr8_ct
    c.jal   .Lst8_s32
    c.lwsp  x14, 8(sp)
    c.addi  x11, 4
    .option norvc
    bne     x11, x14, .Lntt_p1
    .option rvc
    c.addi  x12, 28
    c.lwsp  x11, 4(sp)
    .option norvc
    addi    x1, x11, 256
    sw      x1, 8(x2)
.Lntt_p2:
    jal     ra, .Lld8_s4
    .option rvc
    c.jal   .Lr8_ct
    c.jal   .Lst8_s4
    c.lwsp  x14, 8(sp)
    c.addi  x12, 28
    .option norvc
    addi    x11, x11, 32
    bne     x11, x14, .Lntt_p2
    .option rvc
    c.lwsp  x1, 60(sp)
    c.jr    x1
    .option norvc
.Lintt_wrow:
    .option rvc
    c.swsp  x1, 60(sp)
    c.jal   .Lbarrier_4core
    .option norvc
.Ltw_intt_ref:
    auipc   x12, %pcrel_hi(.Ltwiddles)
    addi    x12, x12, %pcrel_lo(.Ltw_intt_ref)
    addi    x12, x12, 232
    lui     x13, 0x3802
    .option rvc
    c.addi  x13, 1
    c.lui   x11, 1
    .option norvc
    addi    x11, x11, -256
.Lintt_p1:
    jal     ra, .Lld8_s4
    .option rvc
    c.mv    x16, x3
    c.mv    x16, x4
    c.mv    x16, x5
    c.mv    x16, x6
    c.mv    x16, x7
    c.mv    x16, x8
    c.mv    x16, x9
    c.mv    x16, x10
    c.mv    x3, x17
    c.mv    x4, x17
    c.mv    x5, x17
    c.mv    x6, x17
    c.mv    x7, x17
    c.mv    x8, x17
    c.mv    x9, x17
    c.mv    x10, x17
    c.jal   .Lr8_gs
    c.jal   .Lst8_s4
    c.addi  x12, -28
    c.lui   x14, 1
    .option norvc
    addi    x11, x11, 32
    bne     x11, x14, .Lintt_p1
    addi    x11, x11, -256
    addi    x1, x11, 32
    sw      x1, 8(x2)
.Lintt_p2:
    jal     ra, .Lld8_s32
    .option rvc
    c.jal   .Lr8_gs
    c.jal   .Lst8_s32
    c.lwsp  x14, 8(sp)
    c.addi  x11, 4
    .option norvc
    bne     x11, x14, .Lintt_p2
    addi    x12, x12, -8
    .option rvc
    c.lw    x14, 4(x12)
    c.lui   x10, 1
    .option norvc
    mul     x15, x14, x13
    addi    x10, x10, -256
    addi    x7, x10, 128
.Lintt_l6:
    lw      x5, 128(x10)
    addi    x17, x5, 0
    .option rvc
    c.lw    x11, 0(x10)
    c.mv    x3, x16
    .option norvc
    sub     x27, x11, x3
    add     x3, x3, x11
    mulh    x11, x27, x14
    mul     x27, x27, x15
    mulh    x27, x27, x26
    sub     x11, x11, x27
    addi    x17, x3, 0
    .option rvc
    c.sw    x11, 0(x10)
    c.mv    x5, x16
    .option norvc
    sw      x5, 128(x10)
    addi    x10, x10, 4
    bne     a0, x7, .Lintt_l6
    .option rvc
    c.jal   .Lbarrier_4core
    c.lwsp  x1, 60(sp)
    .option norvc
    jalr    x0, x1, 0
    .balign 4
.Lbarrier_4core:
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
    .balign 4
.Lld8_s32:
    lw      x3, 0(x11)
    lw      x4, 32(x11)
    lw      x5, 64(x11)
    lw      x6, 96(x11)
    lw      x7, 128(x11)
    lw      x8, 160(x11)
    lw      x9, 192(x11)
    lw      x10, 224(x11)
    jalr    x0, x1, 0
    .balign 4
.Lst8_s32:
    sw      x3, 0(x11)
    sw      x4, 32(x11)
    sw      x5, 64(x11)
    sw      x6, 96(x11)
    sw      x7, 128(x11)
    sw      x8, 160(x11)
    sw      x9, 192(x11)
    sw      x10, 224(x11)
    jalr    x0, x1, 0
    .balign 4
.Lld8_s4:
    lw      x3, 0(x11)
    lw      x4, 4(x11)
    lw      x5, 8(x11)
    lw      x6, 12(x11)
    lw      x7, 16(x11)
    .option rvc
    c.lw    x8, 20(x11)
    c.lw    x9, 24(x11)
    c.lw    x10, 28(x11)
    c.jr    x1
    .option norvc
    .balign 4
.Lst8_s4:
    sw      x3, 0(x11)
    sw      x4, 4(x11)
    sw      x5, 8(x11)
    sw      x6, 12(x11)
    sw      x7, 16(x11)
    .option rvc
    c.sw    x8, 20(x11)
    c.sw    x9, 24(x11)
    c.sw    x10, 28(x11)
    c.jr    x1
    .option norvc
    .balign 4
.Lxcore_ct:
    .option rvc
    c.lw    x11, 0(x10)
    c.mv    x16, x11
    .option norvc
    lw      x4, 128(x10)
    addi    x5, x17, 0
    mulh    x27, x5, x14
    mul     x5, x5, x15
    mulh    x5, x5, x26
    sub     x27, x27, x5
    sub     x5, x4, x27
    add     x4, x4, x27
    sw      x4, 128(x10)
    .option rvc
    c.mv    x16, x5
    c.mv    x11, x17
    c.sw    x11, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, x7, .Lxcore_ct
    jalr    x0, x1, 0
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
.Lr8_ct:
    .option rvc
    c.swsp  x1, 12(sp)
    c.lw    x14, 0(x12)
    .option norvc
    mul     x15, x14, x13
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
    .option rvc
    c.add   x6, x27
    c.addi  x12, 16
    c.jal   .Lr4_ct
    c.swsp  x7, 16(sp)
    c.swsp  x8, 20(sp)
    c.swsp  x9, 24(sp)
    c.swsp  x10, 28(sp)
    c.mv    x7, x3
    c.mv    x8, x4
    c.mv    x9, x5
    c.mv    x10, x6
    c.addi  x12, -12
    c.jal   .Lr4_ct
    c.mv    x3, x7
    c.mv    x4, x8
    c.mv    x5, x9
    c.mv    x6, x10
    c.lwsp  x7, 16(sp)
    c.lwsp  x8, 20(sp)
    c.lwsp  x9, 24(sp)
    c.lwsp  x10, 28(sp)
    c.lwsp  x1, 12(sp)
    c.addi  x12, -4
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
    .balign 4
.Lr8_gs:
    sw      x1, 12(x2)
    .option rvc
    c.addi  x12, 4
    c.jal   .Lr4_gs
    c.swsp  x7, 16(sp)
    c.swsp  x8, 20(sp)
    c.swsp  x9, 24(sp)
    c.swsp  x10, 28(sp)
    c.mv    x7, x3
    c.mv    x8, x4
    c.mv    x9, x5
    c.mv    x10, x6
    c.addi  x12, 12
    c.jal   .Lr4_gs
    c.mv    x3, x7
    c.mv    x4, x8
    c.mv    x5, x9
    c.mv    x6, x10
    c.lwsp  x7, 16(sp)
    c.lwsp  x8, 20(sp)
    c.lwsp  x9, 24(sp)
    c.lwsp  x10, 28(sp)
    c.addi  x12, -16
    c.lw    x14, 0(x12)
    .option norvc
    mul     x15, x14, x13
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
    .option rvc
    c.lwsp  x1, 12(sp)
    c.jr    x1
    .option norvc
    .section .rodata
    .balign 4
.Ltwiddles:
    .word   0x000064f7, 0xffd83102, 0x00039e44, 0x001bde2b, 0x00299658, 0x000fa070
    .word   0x0023e92b, 0xffef85a4, 0x0036b788, 0x00294a67, 0xffc406e5, 0x001fea93
    .word   0x0033ff5a, 0xffe8ac81, 0x002358d4, 0x003a41f8, 0x00017620, 0xffc7e1cf
    .word   0xffccff72, 0x00223dfb, 0xffd19819, 0xffdaab9f, 0xffc9a422, 0x002ef4cd
    .word   0xffe9d65d, 0x000412f5, 0x00252587, 0x003509ee, 0xffed24f0, 0x00359b5d
    .word   0x0035dec5, 0x002135c7, 0xffca48a0, 0xffc6a2fc, 0xffe7cfbb, 0xffedbb56
    .word   0xffcf45de, 0xffe6a503, 0xffeccf75, 0x000dbe5e, 0x001c5e1a, 0x001d9772
    .word   0x000de0e6, 0x000c7f5a, 0xffc9302c, 0xffc1b072, 0x00078f83, 0xffe7628a
    .word   0xfff0bcf6, 0xffff5704, 0xfff806fc, 0xffd947d4, 0xffcf5280, 0xfff60021
    .word   0xffd05af6, 0xffcfd2ae, 0x001f0084, 0x0030ef86, 0x003bbeaf, 0xffc890e0
    .word   0xffc9b97d, 0xfff7fcd6, 0x0001efca, 0xfff44592, 0xffc921c2, 0xffc355df
