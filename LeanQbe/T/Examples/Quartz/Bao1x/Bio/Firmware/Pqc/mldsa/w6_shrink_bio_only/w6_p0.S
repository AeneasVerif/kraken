/* W6-S3 Cross-Pollinated & Shrunk 2-Core Split Poly Engine P0 (Core 2) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -1072
    lui     x26, 0x007FE
    addi    x26, x26, 1
    lui     x27, 0x03802
    addi    x27, x27, 1
    .option rvc
    c.swsp  x0, 12(sp)
    c.swsp  x0, 16(sp)
    .option norvc
    .balign 4
.Lcmd_loop:
    addi    x8, x18, 0
    .option rvc
    c.mv    x18, x8
    c.li    x14, 4
    c.mv    x28, x14
    c.jal   wait_f2_empty_restore
    .option norvc
    andi    x10, x8, 15
    srli    x11, x8, 4
    sw      x11, 4(x2)
    .option rvc
    c.mv    x12, x31
    c.swsp  x12, 8(sp)
    .option norvc
    beq     x10, x0, .Lcmd_ntt
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Ltr_intt
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Ltr_mac
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Ltr_unpy
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Ltr_sib
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Ltr_aux
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Lcmd_load
    .option norvc
    addi    x10, x10, -1
    beq     x10, x0, .Lcmd_store
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Lcmd_get_cyc
    .option norvc
    .option rvc
    c.j     .Lcmd_halt
    c.nop
    .option norvc
    .balign 4
    .option rvc
.Ltr_intt:
    c.j     .Lcmd_intt
.Ltr_mac:
    c.j     .Lcmd_mac
.Ltr_unpy:
    c.j     .Lcmd_unpack_y_ntt
.Ltr_sib:
    c.j     .Lcmd_recv_sib_ntt
.Ltr_aux:
    c.j     .Lcmd_aux
    c.nop
    .option norvc
.Lcmd_done_compute:
    addi    x18, x0, 0
    .option rvc
    c.jal   wait_f2_empty_restore
    c.jal   rec_p0_cyc
    c.j     .Lcmd_loop
    c.nop
    .option norvc
.Lcmd_done_io:
    addi    x18, x0, 0
    .option rvc
    c.j     .Lwait_f2_empty_and_done
    c.nop
    .option norvc
rec_p0_cyc:
    .option rvc
    c.mv    x10, x31
    c.lwsp  x11, 8(sp)
    c.sub   x10, x11
    c.slli  x10, 2
    c.srli  x10, 2
    c.swsp  x10, 12(sp)
    c.lwsp  x11, 16(sp)
    c.add   x11, x10
    c.swsp  x11, 16(sp)
    c.jr    x1
    .option norvc
.Lwait_f2_empty_and_done:
    .option rvc
    c.jal   wait_f2_empty_restore
    c.j     .Lcmd_loop
    .option norvc
    .balign 4
wait_f2_empty_restore:
    nop
    nop
    lui     x14, 0x10000
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    lui     x27, 0x03802
    .option rvc
    c.addi  x27, 1
    c.jr    x1
    .option norvc
    .balign 4
fwd_k0_p1:
    addi    x5, x16, 0
    .option rvc
    c.mv    x18, x5
    c.addi  x6, -1
    .option norvc
    bne     x6, x0, fwd_k0_p1
    jalr    x0, x1, 0
    .balign 4
.Lcmd_halt:
    .word   0x00000000
.Lcmd_get_cyc:
    .option rvc
    c.lwsp  x10, 12(sp)
    c.lwsp  x11, 16(sp)
    c.mv    x12, x31
    c.mv    x18, x10
    c.mv    x18, x11
    c.mv    x18, x12
    c.lwsp  x13, 4(sp)
    c.beqz  x13, .Lwait_f2_empty_and_done
    .option norvc
    .option rvc
    c.swsp  x0, 16(sp)
    c.j     .Lwait_f2_empty_and_done
    .option norvc
.Lcmd_load:
    .option rvc
    c.jal   decode_buf
    c.nop
    .option norvc
1:
    addi    x13, x18, 0
    .option rvc
    c.sw    x13, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, 1b
    .option rvc
    c.j     .Lcmd_done_io
    c.nop
    .option norvc
.Lcmd_store:
    .option rvc
    c.jal   decode_buf
    c.nop
    .option norvc
1:
    lw      x13, 0(x10)
    .option rvc
    c.mv    x18, x13
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, 1b
    .option rvc
    c.j     .Lwait_f2_empty_and_done
    c.nop
    .option norvc
    .balign 4
decode_buf:
    lw      x12, 4(x2)
    andi    x13, x12, 3
    .option rvc
    c.srli  x12, 8
    c.bnez  x12, 1f
    .option norvc
    addi    x12, x0, 128
1:
    slli    x12, x12, 2
    .option rvc
    c.addi4spn x10, sp, 560
    c.beqz  x13, 2f
    .option norvc
    .option rvc
    c.li    x14, 1
    c.addi4spn x10, sp, 48
    .option norvc
    beq     a3, a4, 2f
    addi    x10, x2, 32
2:
    add     x11, x10, x12
    jalr    x0, x1, 0
.Lcmd_ntt:
    .option rvc
    c.lwsp  x12, 4(sp)
    c.beqz  x12, .Lntt_go
    .option norvc
    .option rvc
    c.addi4spn x10, sp, 560
    c.addi4spn x11, sp, 48
    c.lui   x5, 1
    c.li    x6, 1
    .option norvc
.Lntt_pre:
    lw      x13, 0(x10)
    beq     a2, t1, .Lntt_shl
    lw      x14, 0(x11)
    .option rvc
    c.sub   x13, x14
    c.j     .Lntt_st
    .option norvc
.Lntt_shl:
    slli    x13, x13, 13
.Lntt_st:
    sw      x13, 0(x10)
    .option rvc
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     a0, t0, .Lntt_pre
.Lntt_go:
    .option rvc
    c.jal   do_ntt2_lazy
    c.j     .Lcmd_done_compute
    .option norvc
    .balign 4
do_ntt2_lazy:
    .option rvc
    c.swsp  x1, 24(sp)
    c.addi4spn x10, sp, 560
    .option norvc
1:
    auipc   a1, %pcrel_hi(zetas_shared)
    addi    a1, a1, %pcrel_lo(1b)
    lw      x5, 0(x11)
    mul     t1, t0, x27
    addi    x11, x11, 4
    addi    x3, x10, 256
    .balign 4
.Lntt_l0:
    .option rvc
    c.lw    x12, 0(x10)
    c.mv    x18, x12
    .option norvc
    lw      x13, 256(x10)
    addi    x14, x19, 0
    mulh    s0, a4, t0
    mul     s1, a4, t1
    mulh    s1, s1, x26
    sub     x8, x8, x9
    sub     x14, x13, x8
    .option rvc
    c.add   x13, x8
    c.mv    x18, x14
    .option norvc
    sw      x13, 256(x10)
    addi    x12, x19, 0
    .option rvc
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, gp, .Lntt_l0
    .option rvc
    c.jal   .Lr4_load_fwd
    c.addi4spn x10, sp, 560
    .option norvc
    .balign 4
.Lntt_p1:
    lw      x12, 0(x10)
    lw      x13, 128(x10)
    lw      x14, 256(x10)
    lw      x15, 384(x10)
    .option rvc
    c.jal   r4_ct_4bfly
    c.sw    x12, 0(x10)
    .option norvc
    sw      x13, 128(x10)
    sw      x14, 256(x10)
    sw      x15, 384(x10)
    addi    x10, x10, 4
    andi    x8, x10, 127
    bne     x8, x0, .Lntt_p1
    addi    x10, x2, 560
.Lntt_p2_out:
    .option rvc
    c.lwsp  x11, 28(sp)
    c.jal   .Lr4_load_fwd
    .option norvc
    .balign 4
.Lntt_p2_in:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 32(x10)
    c.lw    x14, 64(x10)
    c.lw    x15, 96(x10)
    c.jal   r4_ct_4bfly
    c.sw    x12, 0(x10)
    c.sw    x13, 32(x10)
    c.sw    x14, 64(x10)
    c.sw    x15, 96(x10)
    c.addi  x10, 4
    .option norvc
    andi    x8, x10, 31
    bne     x8, x0, .Lntt_p2_in
    addi    x10, x10, 96
    lui     x8, 1
    bne     a0, s0, .Lntt_p2_out
    addi    x10, x2, 560
.Lntt_p3_out:
    .option rvc
    c.lwsp  x11, 28(sp)
    c.jal   .Lr4_load_fwd
    .option norvc
    .balign 4
.Lntt_p3_in:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 8(x10)
    c.lw    x14, 16(x10)
    c.lw    x15, 24(x10)
    c.jal   r4_ct_4bfly
    c.sw    x12, 0(x10)
    c.sw    x13, 8(x10)
    c.sw    x14, 16(x10)
    c.sw    x15, 24(x10)
    c.addi  x10, 4
    .option norvc
    andi    x8, x10, 7
    bne     x8, x0, .Lntt_p3_in
    .option rvc
    c.addi  x10, 24
    c.lui   x8, 1
    .option norvc
    bne     a0, s0, .Lntt_p3_out
    lw      x11, 28(x2)
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x3, 1
    .option norvc
    .balign 4
.Lntt_l7:
    lw      x5, 0(x11)
    mul     t1, t0, x27
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    .option norvc
    mulh    s0, a3, t0
    mul     s1, a3, t1
    mulh    s1, s1, x26
    sub     x8, x8, x9
    sub     x13, x12, x8
    add     x12, x12, x8
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 4(x10)
    c.addi  x10, 8
    c.addi  x11, 4
    .option norvc
    bne     a0, gp, .Lntt_l7
    .option rvc
    c.lwsp  x1, 24(sp)
    c.jr    x1
    .option norvc
    .balign 4
.Lr4_load_fwd:
    lw      x5, 0(x11)
    mul     t1, t0, x27
    lw      x7, 4(x11)
    lw      x3, 8(x11)
    .option rvc
    c.addi  x11, 12
    c.swsp  x11, 28(sp)
    .option norvc
    mul     a1, t2, x27
    mul     tp, gp, x27
    jalr    x0, x1, 0
    .balign 4
r4_ct_4bfly:
    mulh    s0, a4, t0
    mul     s1, a4, t1
    mulh    s1, s1, x26
    sub     x8, x8, x9
    sub     x14, x12, x8
    add     x12, x12, x8
    mulh    s0, a5, t0
    mul     s1, a5, t1
    mulh    s1, s1, x26
    sub     x8, x8, x9
    sub     x15, x13, x8
    add     x13, x13, x8
    mulh    s0, a3, t2
    mul     s1, a3, a1
    mulh    s1, s1, x26
    sub     x8, x8, x9
    sub     x13, x12, x8
    add     x12, x12, x8
    mulh    s0, a5, gp
    mul     s1, a5, tp
    mulh    s1, s1, x26
    sub     x8, x8, x9
    sub     x15, x14, x8
    .option rvc
    c.add   x14, x8
    c.jr    x1
    .option norvc
.Lcmd_intt:
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x11, 1
    .option norvc
    .balign 4
.Lintt_swap:
    lw      x12, 0(x10)
    .option rvc
    c.mv    x18, x12
    c.mv    x13, x19
    c.sw    x13, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, .Lintt_swap
1:
    auipc   a1, %pcrel_hi(zetas_shared + 508)
    addi    a1, a1, %pcrel_lo(1b)
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x3, 1
    .option norvc
    .balign 4
.Lintt_l0:
    lw      x5, 0(x11)
    mul     t1, t0, x27
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    .option norvc
    sub     x8, x13, x12
    add     x12, x12, x13
    mulh    a3, s0, t0
    mul     s1, s0, t1
    mulh    s1, s1, x26
    srai    x8, x12, 23
    mul     s0, s0, x26
    .option rvc
    c.sub   x13, x9
    c.sub   x12, x8
    c.sw    x12, 0(x10)
    c.sw    x13, 4(x10)
    c.addi  x10, 8
    c.addi  x11, -4
    .option norvc
    bne     a0, gp, .Lintt_l0
    .option rvc
    c.swsp  x11, 28(sp)
    c.addi4spn x10, sp, 560
    .option norvc
.Lintt_p1_out:
    .option rvc
    c.lwsp  x11, 28(sp)
    c.jal   .Lr4_load_bwd
    .option norvc
    .balign 4
.Lintt_p1_in:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 8(x10)
    c.lw    x14, 16(x10)
    c.lw    x15, 24(x10)
    c.jal   r4_gs_4bfly
    c.sw    x12, 0(x10)
    c.sw    x13, 8(x10)
    c.sw    x14, 16(x10)
    c.sw    x15, 24(x10)
    c.addi  x10, 4
    .option norvc
    andi    x8, x10, 7
    bne     x8, x0, .Lintt_p1_in
    .option rvc
    c.addi  x10, 24
    c.lui   x8, 1
    .option norvc
    bne     a0, s0, .Lintt_p1_out
    addi    x10, x2, 560
.Lintt_p2_out:
    .option rvc
    c.lwsp  x11, 28(sp)
    c.jal   .Lr4_load_bwd
    .option norvc
    .balign 4
.Lintt_p2_in:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 32(x10)
    c.lw    x14, 64(x10)
    c.lw    x15, 96(x10)
    c.jal   r4_gs_4bfly
    c.sw    x12, 0(x10)
    c.sw    x13, 32(x10)
    c.sw    x14, 64(x10)
    c.sw    x15, 96(x10)
    c.addi  x10, 4
    .option norvc
    andi    x8, x10, 31
    bne     x8, x0, .Lintt_p2_in
    addi    x10, x10, 96
    lui     x8, 1
    bne     a0, s0, .Lintt_p2_out
    lw      x11, 28(x2)
    .option rvc
    c.jal   .Lr4_load_bwd
    c.addi4spn x10, sp, 560
    .option norvc
    .balign 4
.Lintt_p3:
    lw      x12, 0(x10)
    lw      x13, 128(x10)
    lw      x14, 256(x10)
    lw      x15, 384(x10)
    .option rvc
    c.jal   r4_gs_4bfly
    c.sw    x12, 0(x10)
    .option norvc
    sw      x13, 128(x10)
    sw      x14, 256(x10)
    sw      x15, 384(x10)
    addi    x10, x10, 4
    andi    x8, x10, 127
    bne     x8, x0, .Lintt_p3
.Lintt_l7_entry:
1:
    auipc   a1, %pcrel_hi(intt_scale_tbl)
    addi    a1, a1, %pcrel_lo(1b)
    lw      x12, 4(x2)
    andi    x13, x12, 1
    .option rvc
    c.slli  x13, 2
    c.add   x11, x13
    .option norvc
    lw      x5, 0(x11)
    mul     t1, t0, x27
    andi    x13, x12, 6
    .option rvc
    c.addi4spn x10, sp, 560
    c.bnez  x13, .Lintt_l7_fused_init
    .option norvc
    lui     x3, 1
    .balign 4
.Lintt_l7_plain:
    lw      x12, 0(x10)
    .option rvc
    c.mv    x18, x12
    c.mv    x13, x19
    .option norvc
    add     x14, x13, x12
    mulh    a2, a4, t0
    mul     a5, a4, t1
    mulh    a5, a5, x26
    sub     x12, x12, x15
    .option rvc
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, gp, .Lintt_l7_plain
    .option rvc
    c.j     .Lcmd_done_compute
    c.nop
    .option norvc
.Lintt_l7_fused_init:
    jal     ra, load_decomp_ptr
    lw      x7, 0(x11)
    lw      x1, 4(x11)
    lw      x3, 8(x11)
    lw      x4, 12(x11)
    addi    x11, x2, 48
    .option rvc
    c.li    x8, 0
    c.li    x9, 0
    c.addi4spn x13, sp, 32
    c.swsp  x13, 28(sp)
    .option norvc
    addi    x27, x0, 0
    .balign 4
.Lintt_l7:
    andi    x14, x10, 127
    bne     x14, x0, 1f
    lw      x14, 4(x2)
    .option rvc
    c.andi  x14, 4
    c.beqz  x14, 1f
    .option norvc
    lw      x14, 28(x2)
    lw      x27, 0(x14)
    .option rvc
    c.addi  x14, 4
    c.swsp  x14, 28(sp)
    .option norvc
1:
    lw      x12, 0(x10)
    .option rvc
    c.mv    x18, x12
    c.mv    x13, x19
    .option norvc
    add     x14, x13, x12
    mulh    a2, a4, t0
    mul     a5, a4, t1
    mulh    a5, a5, x26
    sub     x12, x12, x15
    srai    x15, x12, 31
    and     x15, x15, x26
    .option rvc
    c.lwsp  x14, 4(sp)
    c.add   x12, x15
    .option norvc
    add     x13, x12, x7
    mulh    a3, a3, ra
    andi    x15, x14, 8
    bne     x15, x0, .Lfl_hb44
    srli    x13, x13, 15
    .option rvc
    c.andi  x13, 15
    c.j     .Lfl_post_hb
    .option norvc
.Lfl_hb44:
    srli    x13, x13, 14
    sltiu   a5, a3, 44
    sub     x15, x0, x15
    and     x13, x13, x15
.Lfl_post_hb:
    andi    x15, x14, 4
    bne     x15, x0, .Lfl_usehint
    mul     a5, a3, gp
    sub     x12, x12, x15
    lui     x15, 0x3FF
    .option rvc
    c.sub   x15, x12
    c.srai  x15, 31
    .option norvc
    and     x15, x15, x26
    .option rvc
    c.sub   x12, x15
    c.sw    x12, 0(x10)
    .option norvc
    sltu    a5, zero, a3
    slli    x15, x15, 31
    srli    x27, x27, 1
    or      x27, x27, x15
    andi    x15, x10, 127
    addi    x15, x15, -124
    bne     x15, x0, .Lfl_pack
    lw      x15, 28(x2)
    sw      x27, 0(x15)
    addi    x15, x15, 4
    .option rvc
    c.swsp  x15, 28(sp)
    c.j     .Lfl_pack
    .option norvc
.Lfl_usehint:
    beq     x27, x0, .Lfl_pack
    andi    x15, x27, 1
    srli    x27, x27, 1
    beq     x15, x0, .Lfl_pack
    mul     a5, a3, gp
    .option rvc
    c.sub   x12, x15
    c.addi  x12, -1
    .option norvc
    sltu    a2, a2, tp
    .option rvc
    c.slli  x12, 1
    c.addi  x12, -1
    .option norvc
    andi    x15, x14, 8
    .option rvc
    c.add   x13, x12
    c.bnez  x15, .Lfl_uh44
    .option norvc
    .option rvc
    c.andi  x13, 15
    c.j     .Lfl_pack
    .option norvc
.Lfl_uh44:
    srai    x15, x13, 31
    andi    x15, x15, 44
    add     x13, x13, x15
    sltiu   a5, a3, 44
    sub     x15, x0, x15
    and     x13, x13, x15
.Lfl_pack:
    sll     a3, a3, s1
    andi    x15, x14, 8
    .option rvc
    c.or    x8, x13
    c.bnez  x15, .Lfl_pk44
    .option norvc
    addi    x9, x9, 4
    addi    x15, x0, 32
    bne     s1, a5, .Lfl_next
    sw      x8, 0(x11)
    .option rvc
    c.addi  x11, 4
    c.li    x8, 0
    c.li    x9, 0
    c.j     .Lfl_next
    .option norvc
.Lfl_pk44:
    .option rvc
    c.addi  x9, 6
    c.li    x15, 24
    .option norvc
    bne     s1, a5, .Lfl_next
    sb      s0, 0(a1)
    srli    x8, x8, 8
    sb      s0, 1(a1)
    .option rvc
    c.li    x9, 0
    c.srli  x8, 8
    .option norvc
    sb      s0, 2(a1)
    .option rvc
    c.addi  x11, 3
    c.li    x8, 0
    .option norvc
.Lfl_next:
    .option rvc
    c.addi  x10, 4
    c.lui   x15, 1
    .option norvc
    bne     a0, a5, .Lintt_l7
    lui     x27, 0x03802
    .option rvc
    c.addi  x27, 1
    c.lwsp  x12, 4(sp)
    .option norvc
    andi    x13, x12, 16
    beq     x13, x0, .Lcmd_done_compute
    andi    x13, x12, 8
    .option rvc
    c.li    x11, 16
    c.beqz  x13, 1f
    .option norvc
    addi    x11, x0, 24
1:
    slli    x12, x11, 2
    .option rvc
    c.addi4spn x10, sp, 48
    c.add   x12, x10
    .option norvc
2:
    lw      x13, 0(x10)
    .option rvc
    c.mv    x16, x13
    c.addi  x10, 4
    .option norvc
    bne     a0, a2, 2b
3:
    .option rvc
    c.mv    x13, x19
    c.mv    x16, x13
    c.addi  x11, -1
    c.bnez  x11, 3b
    .option norvc
    j       .Lcmd_done_compute
    .balign 4
.Lr4_load_bwd:
    lw      x5, 0(x11)
    mul     t1, t0, x27
    lw      x7, -4(x11)
    lw      x3, -8(x11)
    .option rvc
    c.addi  x11, -12
    c.swsp  x11, 28(sp)
    .option norvc
    mul     a1, t2, x27
    mul     tp, gp, x27
    jalr    x0, x1, 0
    .balign 4
r4_gs_4bfly:
    sub     x8, x13, x12
    add     x12, x12, x13
    mulh    a3, s0, t0
    mul     s1, s0, t1
    mulh    s1, s1, x26
    sub     x8, x15, x14
    .option rvc
    c.sub   x13, x9
    c.add   x14, x15
    .option norvc
    mulh    a5, s0, t2
    mul     s1, s0, a1
    mulh    s1, s1, x26
    sub     x8, x14, x12
    .option rvc
    c.sub   x15, x9
    c.add   x12, x14
    .option norvc
    mulh    a4, s0, gp
    mul     s1, s0, tp
    mulh    s1, s1, x26
    sub     x8, x15, x13
    .option rvc
    c.sub   x14, x9
    c.add   x13, x15
    .option norvc
    mulh    a5, s0, gp
    mul     s1, s0, tp
    mulh    s1, s1, x26
    .option rvc
    c.sub   x15, x9
    c.jr    x1
    .option norvc
    nop
.Lcmd_mac:
    .option rvc
    c.lwsp  x12, 4(sp)
    c.li    x13, 2
    .option norvc
    andi    x8, x12, 3
    bne     s0, a3, 1f
    addi    x8, x0, -1
1:
    srli    x9, x12, 2
    .option rvc
    c.andi  x9, 3
    c.addi4spn x10, sp, 560
    c.addi4spn x11, sp, 48
    c.bnez  x9, .Lmac_p24
    .option norvc
    .balign 4
.Lmac_i32_loop:
    addi    x12, x18, 0
    .option rvc
    c.jal   mac_1coeff
    c.lui   x3, 1
    .option norvc
    bne     a0, gp, .Lmac_i32_loop
    j       .Lcmd_done_compute
.Lmac_p24:
    addi    x5, x0, 2
    bne     s1, t0, .Lmac_p24_run
    addi    x6, x0, 96
    jal     ra, fwd_k0_p1
.Lmac_p24_run:
    addi    x4, x0, 32
    .balign 4
.Lmac_p24_grp:
    .option rvc
    c.jal   mac_pull3
    c.nop
    .option norvc
    slli    x12, x5, 9
    .option rvc
    c.srli  x12, 9
    c.jal   mac_1coeff
    .option norvc
    srli    x12, x5, 24
    slli    x13, x6, 16
    srli    x13, x13, 8
    .option rvc
    c.or    x12, x13
    c.jal   mac_1coeff
    .option norvc
    srli    x12, x6, 16
    andi    x13, x7, 255
    slli    x13, x13, 16
    .option rvc
    c.or    x12, x13
    c.jal   mac_1coeff
    .option norvc
    srli    x12, x7, 8
    .option rvc
    c.jal   mac_1coeff
    c.addi  x4, -1
    .option norvc
    bne     x4, x0, .Lmac_p24_grp
    j       .Lcmd_done_compute
    .balign 4
mac_pull3:
    addi    x12, x0, 1
    bne     s1, a2, 1f
    .option rvc
    c.mv    x5, x18
    c.mv    x6, x18
    c.mv    x7, x18
    c.jr    x1
    .option norvc
1:
    addi    x12, x0, 2
    bne     s1, a2, 3f
    .option rvc
    c.mv    x5, x16
    c.mv    x6, x16
    c.mv    x7, x16
    c.jr    x1
    .option norvc
3:
    .option rvc
    c.mv    x5, x19
    c.mv    x6, x19
    c.mv    x7, x19
    c.jr    x1
    .option norvc
    .balign 4
mac_1coeff:
    lw      x13, 0(x11)
    mul     a5, a2, a3
    mulh    a4, a2, a3
    mul     a5, a5, x27
    mulh    gp, a5, x26
    sub     x14, x14, x3
    beq     x8, x0, 1f
    lw      x15, 0(x10)
    bltz    s0, 2f
    add     x14, x14, x15
1:
    .option rvc
    c.sw    x14, 0(x10)
    c.addi  x10, 4
    c.addi  x11, 4
    c.jr    x1
    .option norvc
2:
    sub     x14, x15, x14
    .option rvc
    c.j     1b
    c.nop
    .option norvc
.Lcmd_unpack_y_ntt:
    lw      x12, 4(x2)
    andi    x8, x12, 1
    srli    x9, x12, 1
    addi    x7, x0, 80
    .option rvc
    c.andi  x9, 3
    c.beqz  x8, 1f
    .option norvc
    addi    x7, x0, 72
1:
    .option rvc
    c.swsp  x7, 28(sp)
    c.li    x13, 2
    .option norvc
    bne     s1, a3, .Lunpy_run
    addi    x6, x7, 0
    jal     ra, fwd_k0_p1
.Lunpy_run:
    .option rvc
    c.li    x5, 20
    c.li    x3, 1
    c.slli  x3, 19
    c.beqz  x8, 1f
    .option norvc
    addi    x5, x0, 18
    srli    x3, x3, 2
1:
    slli    x4, x3, 1
    addi    x4, x4, -1
    .option rvc
    c.addi4spn x10, sp, 560
    c.addi4spn x11, sp, 48
    c.li    x12, 0
    c.li    x13, 0
    .option norvc
    addi    x6, x0, 128
    .balign 4
.Lunpy_loop:
    bge     a3, t0, .Lunpy_enough
    andi    x15, x9, 1
    bne     x15, x0, 2f
    .option rvc
    c.mv    x14, x16
    c.j     3f
    .option norvc
2:
    addi    x15, x0, 1
    bne     s1, a5, 4f
    .option rvc
    c.mv    x14, x19
    c.j     3f
    .option norvc
4:
    addi    x14, x18, 0
3:
    sll     a5, a4, a3
    or      x15, x15, x12
    and     x15, x15, x4
    sub     x7, x5, x13
    srl     a2, a4, t2
    addi    x14, x0, 32
    sub     x13, x14, x7
    .option rvc
    c.j     .Lunpy_store
    c.nop
    .option norvc
.Lunpy_enough:
    and     x15, x12, x4
    srl     a2, a2, t0
    sub     x13, x13, x5
.Lunpy_store:
    sub     x15, x3, x15
    sw      x15, 0(x10)
    .option rvc
    c.sw    x15, 0(x11)
    c.addi  x10, 4
    c.addi  x11, 4
    c.addi  x6, -1
    .option norvc
    bne     x6, x0, .Lunpy_loop
    bne     x9, x0, 1f
    lw      x6, 28(x2)
    jal     ra, fwd_k0_p1
    .option rvc
    c.j     .Lunpy_ntt
    c.nop
    .option norvc
1:
    addi    x13, x0, 3
    bne     s1, a3, .Lunpy_ntt
    addi    x18, x0, 0
    jal     ra, wait_f2_empty_restore
.Lunpy_ntt:
    jal     ra, do_ntt2_lazy
    j       .Lcmd_done_compute
.Lcmd_recv_sib_ntt:
    addi    x6, x0, 32
    jal     ra, fwd_k0_p1
    addi    x10, x2, 560
    addi    x6, x0, 32
.Lsib_unp:
    .option rvc
    c.mv    x12, x16
    c.li    x14, 4
    .option norvc
2:
    slli    x13, x12, 24
    .option rvc
    c.srai  x13, 24
    c.sw    x13, 0(x10)
    c.srli  x12, 8
    c.addi  x10, 4
    c.addi  x14, -1
    c.bnez  x14, 2b
    .option norvc
    addi    x6, x6, -1
    bne     x6, x0, .Lsib_unp
    jal     ra, do_ntt2_lazy
    lw      x12, 4(x2)
    beq     x12, x0, .Lcmd_done_compute
    addi    x10, x2, 560
    .option rvc
    c.addi4spn x11, sp, 48
    c.lui   x13, 1
    .option norvc
3:
    .option rvc
    c.lw    x14, 0(x10)
    c.sw    x14, 0(x11)
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     a0, a3, 3b
    j       .Lcmd_done_compute
.Lcmd_aux:
    .option rvc
    c.lwsp  x12, 4(sp)
    c.li    x14, 3
    .option norvc
    andi    x13, x12, 7
    beq     a3, a4, .Laux_dhat_mh
    srli    x5, x12, 4
    addi    x4, x13, 0
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x3, 1
    c.li    x8, 0
    c.li    x6, 1
    .option norvc
    .balign 4
1:
    lw      x12, 0(x10)
    blt     t1, tp, 3f
    addi    x13, x18, 0
    beq     x4, x0, 2f
    sub     x12, x13, x12
    .option rvc
    c.j     3f
    c.nop
    .option norvc
2:
    .option rvc
    c.add   x12, x13
    c.sw    x12, 0(x10)
    .option norvc
3:
    srai    x13, x12, 31
    .option rvc
    c.xor   x12, x13
    c.sub   x12, x13
    .option norvc
    sltu    a3, a2, t0
    xori    a3, a3, 1
    .option rvc
    c.or    x8, x13
    c.addi  x10, 4
    .option norvc
    bne     a0, gp, 1b
.Laux_ret_or:
    addi    x18, x0, 0
    jal     ra, wait_f2_empty_restore
    addi    x10, x19, 0
    .option rvc
    c.or    x8, x10
    c.j     .Laux_finish_ret
    .option norvc
.Laux_dhat_mh:
    .option rvc
    c.jal   load_decomp_ptr
    c.addi4spn x10, sp, 560
    .option norvc
    lw      x4, 12(x11)
    addi    x13, x2, 32
    .option rvc
    c.lwsp  x12, 4(sp)
    c.addi4spn x11, sp, 560
    c.swsp  x13, 28(sp)
    c.li    x8, 0
    c.li    x9, 0
    c.li    x5, 0
    .option norvc
    andi    x7, x12, 8
    addi    x3, x4, -78
    .balign 4
.Lmh_loop:
    andi    x14, x10, 127
    bne     x14, x0, 1f
    lw      x14, 28(x2)
    lw      x27, 0(x14)
    .option rvc
    c.addi  x14, 4
    c.swsp  x14, 28(sp)
    .option norvc
1:
    lw      x12, 0(x10)
    beq     x7, x0, 2f
    srai    x14, x12, 31
    xor     x13, x12, x14
    sub     x13, x13, x14
    sltu    a3, a3, gp
    xori    a3, a3, 1
    .option rvc
    c.slli  x13, 16
    c.or    x8, x13
    .option norvc
2:
    .option rvc
    c.mv    x13, x18
    c.add   x12, x13
    .option norvc
    slt     a4, tp, a2
    andi    x15, x27, 1
    srli    x27, x27, 1
    add     x12, x12, x4
    .option rvc
    c.sub   x12, x15
    c.srli  x12, 31
    c.or    x14, x12
    c.add   x8, x14
    .option norvc
    sll     a4, a4, t0
    .option rvc
    c.or    x9, x14
    c.addi  x5, 1
    .option norvc
    addi    x14, x0, 32
    bne     t0, a4, 3f
    .option rvc
    c.sw    x9, 0(x11)
    c.addi  x11, 4
    c.li    x9, 0
    c.li    x5, 0
    .option norvc
3:
    .option rvc
    c.addi  x10, 4
    c.lui   x14, 1
    .option norvc
    bne     a0, a4, .Lmh_loop
    lui     x27, 0x03802
    addi    x27, x27, 1
    addi    x18, x0, 0
    jal     ra, wait_f2_empty_restore
    addi    x10, x19, 0
    srli    x11, x10, 16
    slli    x11, x11, 16
    .option rvc
    c.or    x8, x11
    c.slli  x10, 16
    c.srli  x10, 16
    c.add   x8, x10
    .option norvc
.Laux_finish_ret:
    jal     ra, rec_p0_cyc
    addi    x18, x8, 0
    j       .Lwait_f2_empty_and_done
    .balign 4
load_decomp_ptr:
1:
    auipc   a1, %pcrel_hi(decomp_consts)
    addi    a1, a1, %pcrel_lo(1b)
    lw      x12, 4(x2)
    .option rvc
    c.andi  x12, 8
    c.beqz  x12, 2f
    .option norvc
    addi    x11, x11, 16
2:
    jalr    x0, x1, 0
    .section .rodata
    .balign 4
zetas_shared:
    .word   25847, -2608894, 237124, -777960, 1826347, 2725464, 1024112, 2353451
    .word   -1079900, 3585928, -359251, -549488, -1119584, -2091905, 2619752, -2108549
    .word   2706023, -3930395, -1528703, 95776, -3677745, -3041255, 3077325, -1452451
    .word   3475950, 3530437, 2176455, -1585221, -1661693, -1257611, 1939314, -3592148
    .word   -4083598, -1000202, -2537516, -3190144, -3157330, 3915439, -3632928, 126922
    .word   -3861115, 3412210, -983419, -3043716, 2147896, 2715295, 3574422, -2967645
    .word   -3693493, -2867647, -411027, -2477047, 3539968, -671102, -1228525, -300467
    .word   -22981, -1308169, 2348700, -381987, 1349076, -539299, 1852771, -1430430
    .word   2091667, 3407706, 2316500, 3817976, -3342478, 2244091, -2446433, -3562462
    .word   266997, 2434439, -1235728, 3513181, -3520352, -3759364, -1197226, -3193378
    .word   900702, 1859098, 909542, 819034, 495491, -1613174, -43260, -522500
    .word   -655327, -3122442, 2031748, 3207046, -3556995, -525098, -768622, -3595838
    .word   342297, 286988, -2437823, 4108315, 3437287, -3342277, 1735879, 203044
    .word   2842341, 2691481, -2590150, 1265009, 4055324, 1247620, 2486353, 1595974
    .word   -3767016, 1250494, 2635921, -3548272, -2994039, 1869119, 1903435, -1050970
    .word   -1333058, 1237275, -3318210, -1430225, -451100, 1312455, 3306115, -1962642
intt_scale_tbl:
    .word   16382, 41978
decomp_consts:
    .word   261887, 268697857, 523776, 261888
    .word   95231, 369459553, 190464, 95232
