/* W6-S2 1-Bio Shrunk Uncached-A ML-DSA Engine (256B Twiddles + W1-23 Sparse UseHint + 0 mis32) */
    .text
    .option rvc
    .balign 4
    .globl _start
_start:
    .option push
    .option norvc
    lui     sp, 1
    addi    sp, sp, -1088
    lui     x26, 0x7fe
    addi    x26, x26, 1
    lui     x27, 0x3802
    addi    x27, x27, 1
    .option pop
    .balign 4
.Lcmd_loop:
    .option push
    .option norvc
    mv      a0, x16
    .option pop
    andi    a1, a0, 0xff
    srli    a0, a0, 8
    sw      a0, 32(sp)
    sltiu   a2, a1, 10
    c.beqz  a2, .Lcmd_halt
    mv      a2, x31
    sw      a2, 28(sp)
    c.bnez  a1, .Ldp_0
    c.j     .Lcmd_load_w
.Ldp_0:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_1
    c.j     .Lcmd_store_w
.Ldp_1:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_2
    c.j     .Lcmd_zero_w
.Ldp_2:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_3
    c.j     .Lcmd_ntt
.Ldp_3:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_4
    c.j     .Lcmd_intt
.Ldp_4:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_5
    c.j     .Lcmd_rej_mac
.Ldp_5:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_6
    c.j     .Lcmd_sub_mac
.Ldp_6:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_7
    c.j     .Lcmd_chk_norm
.Ldp_7:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_8
    c.j     .Lcmd_use_hint_w1
.Ldp_8:
    c.j     .Lcmd_add_s2_p2r
    .balign 4
.Lcmd_halt:
    .word   0x00000000
.Ldone_ret:
    mv      x19, a0
.Ldone:
    mv      a0, x31
    lw      a1, 28(sp)
    sub     a0, a0, a1
    slli    a0, a0, 2
    srli    a0, a0, 2
    mv      x19, a0
    c.j     .Lcmd_loop
.Lcmd_load_w:
    addi    a0, sp, 64
    lui     a1, 1
    .balign 4
.Llw_loop:
    .option push
    .option norvc
    mv      a2, x16
    .option pop
    sw      a2, 0(a0)
    addi    a0, a0, 4
    bne     a0, a1, .Llw_loop
    c.j     .Lcmd_loop
.Lcmd_store_w:
    addi    a0, sp, 64
    .option push
    .option norvc
    lui     a1, 1
    .option pop
    .balign 4
.Lsw_loop:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    mv      x18, a2
    addi    a0, a0, 4
    bne     a0, a1, .Lsw_loop
    c.j     .Lcmd_loop
.Lcmd_zero_w:
    addi    a0, sp, 64
    .option push
    .option norvc
    lui     a1, 1
    .option pop
    .balign 4
.Lzw_loop:
    sw      zero, 0(a0)
    sw      zero, 4(a0)
    sw      zero, 8(a0)
    sw      zero, 12(a0)
    .option push
    .option norvc
    addi    a0, a0, 16
    .option pop
    bne     a0, a1, .Lzw_loop
    .option push
    .option norvc
    j       .Ldone
    .option pop
    .balign 4

.Lcmd_ntt:
    addi    gp, sp, 64
.Lntt_tw1:
    auipc   tp, %pcrel_hi(tw_flat)
    addi    tp, tp, %pcrel_lo(.Lntt_tw1)
    .option push
    .option norvc
    addi    tp, tp, 12
    .option pop
    .balign 4
.Lntt_p1:
    c.jal   load8_s128
    c.jal   ntt_r8_core
    c.jal   store8_s128
    addi    gp, gp, 4
    addi    t0, sp, 192
    bne     gp, t0, .Lntt_p1
    addi    gp, sp, 64
    addi    tp, sp, 8
    .balign 4
.Lntt_p2_blk:
    sub     t0, gp, sp
    addi    t0, t0, -64
    srli    t0, t0, 5
    .option push
    .option norvc
    jal     ra, gather_tw_p2
    .option pop
    .balign 4
.Lntt_p2_in:
    c.jal   load8_s16
    c.jal   ntt_r8_core
    c.jal   store8_s16
    addi    gp, gp, 4
    andi    t0, gp, 15
    bnez    t0, .Lntt_p2_in
    addi    gp, gp, 112
    .option push
    .option norvc
    lui     t0, 1
    .option pop
    bne     gp, t0, .Lntt_p2_blk
    .option push
    .option norvc
    addi    a4, sp, 64
    .option pop
.Lntt_tw3:
    auipc   tp, %pcrel_hi(tw_flat)
    addi    tp, tp, %pcrel_lo(.Lntt_tw3)
    lw      t0, 256(tp)
    .option push
    .option norvc
    sw      t0, 40(sp)
    .option pop
    lw      t0, 260(tp)
    sw      t0, 44(sp)
    mv      gp, tp
    lui     a5, 0x400
    lui     s0, 0xdb
    addi    s0, s0, 1389
    addi    s1, zero, 1753
    .balign 4
.Lntt_p3:
    lw      a0, 0(a4)
    lw      a1, 4(a4)
    lw      a2, 8(a4)
    lw      a3, 12(a4)
    lw      t1, 0(tp)
    .option push
    .option norvc
    lw      t2, 44(sp)
    .option pop
    mulh    t2, t1, t2
    .option push
    .option norvc
    lw      t0, 40(sp)
    .option pop
    mul     t0, t1, t0
    mul     t2, t2, x26
    sub     t0, t0, t2
    mv      t1, a2
    c.jal   mont_mul_t1_t0
    sub     a2, a0, t1
    .option push
    .option norvc
    add     a0, a0, t1
    .option pop
    mv      t1, a3
    c.jal   mont_mul_t1_t0
    sub     a3, a1, t1
    .option push
    .option norvc
    add     a1, a1, t1
    .option pop
    lw      t1, 0(gp)
    mulh    t2, t1, s0
    mul     t0, t1, s1
    mul     t2, t2, x26
    sub     t0, t0, t2
    mv      t1, a1
    c.jal   mont_mul_t1_t0
    sub     a1, a0, t1
    .option push
    .option norvc
    add     a0, a0, t1
    .option pop
    lw      t1, 4(gp)
    mulh    t2, t1, s0
    mul     t0, t1, s1
    mul     t2, t2, x26
    sub     t0, t0, t2
    mv      t1, a3
    c.jal   mont_mul_t1_t0
    sub     a3, a2, t1
    .option push
    .option norvc
    add     a2, a2, t1
    .option pop
    mv      t1, a0
    c.jal   canon_red_fn
    sw      t1, 0(a4)
    mv      t1, a1
    c.jal   canon_red_fn
    sw      t1, 4(a4)
    mv      t1, a2
    c.jal   canon_red_fn
    sw      t1, 8(a4)
    mv      t1, a3
    c.jal   canon_red_fn
    sw      t1, 12(a4)
    .option push
    .option norvc
    addi    a4, a4, 16
    .option pop
    addi    gp, gp, 8
    addi    tp, tp, 4
    addi    t0, sp, 576
    bne     a4, t0, .Lntt_p3_chk
    addi    gp, gp, -256
    lw      s1, 264(gp)
    lw      s0, 268(gp)
.Lntt_p3_chk:
    .option push
    .option norvc
    lui     t0, 1
    .option pop
    bne     a4, t0, .Lntt_p3
    c.j     .Ldone
.Lcmd_intt:
    lw      a2, 32(sp)
    .option push
    .option norvc
    lui     a3, 0x4
    .option pop
    addi    a3, a3, -2
    c.beqz  a2, .Lintt_scale_set
    addi    a0, sp, 64
    lui     a1, 1
    lui     a5, 0x400
    .balign 4
.Lintt_prered:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    add     a3, a2, a5
    .option push
    .option norvc
    srai    a3, a3, 23
    .option pop
    mul     a3, a3, x26
    .option push
    .option norvc
    sub     a2, a2, a3
    .option pop
    sw      a2, 0(a0)
    addi    a0, a0, 4
    bne     a0, a1, .Lintt_prered
    .option push
    .option norvc
    lui     a3, 0xa
    .option pop
    addi    a3, a3, 0x3fa
.Lintt_scale_set:
    sw      a3, 36(sp)
    addi    a4, sp, 64
.Lintt_tw1:
    auipc   tp, %pcrel_hi(tw_flat)
    addi    tp, tp, %pcrel_lo(.Lintt_tw1)
    lw      t0, 256(tp)
    .option push
    .option norvc
    sw      t0, 40(sp)
    .option pop
    lw      t0, 260(tp)
    .option push
    .option norvc
    sw      t0, 44(sp)
    .option pop
    lw      s1, 264(tp)
    lw      s0, 268(tp)
    addi    gp, tp, 248
    addi    tp, tp, 252
    .balign 4
.Lintt_p1:
    lw      a0, 0(a4)
    lw      a1, 4(a4)
    lw      a2, 8(a4)
    lw      a3, 12(a4)
    lw      t1, 4(gp)
    mulh    t2, t1, s0
    mul     t0, t1, s1
    mul     t2, t2, x26
    sub     t0, t0, t2
    sub     t1, a1, a0
    .option push
    .option norvc
    add     a0, a0, a1
    .option pop
    c.jal   mont_mul_t1_t0
    mv      a1, t1
    lw      t1, 0(gp)
    mulh    t2, t1, s0
    mul     t0, t1, s1
    mul     t2, t2, x26
    sub     t0, t0, t2
    sub     t1, a3, a2
    .option push
    .option norvc
    add     a2, a2, a3
    .option pop
    c.jal   mont_mul_t1_t0
    mv      a3, t1
    lw      t1, 0(tp)
    .option push
    .option norvc
    lw      t2, 44(sp)
    .option pop
    mulh    t2, t1, t2
    .option push
    .option norvc
    lw      t0, 40(sp)
    .option pop
    mul     t0, t1, t0
    mul     t2, t2, x26
    sub     t0, t0, t2
    sub     t1, a2, a0
    .option push
    .option norvc
    add     a0, a0, a2
    .option pop
    c.jal   mont_mul_t1_t0
    mv      a2, t1
    sub     t1, a3, a1
    add     a1, a1, a3
    c.jal   mont_mul_t1_t0
    mv      a3, t1
    sw      a0, 0(a4)
    sw      a1, 4(a4)
    sw      a2, 8(a4)
    sw      a3, 12(a4)
    addi    a4, a4, 16
    addi    gp, gp, -8
    addi    tp, tp, -4
    addi    t0, sp, 576
    bne     a4, t0, .Lintt_p1_chk
    addi    gp, gp, 256
    lui     s0, 0xdb
    addi    s0, s0, 1389
    addi    s1, zero, 1753
.Lintt_p1_chk:
    .option push
    .option norvc
    lui     t0, 1
    .option pop
    bne     a4, t0, .Lintt_p1
    addi    gp, sp, 64
    addi    tp, sp, 8
    .balign 4
.Lintt_p2_blk:
    sub     t0, gp, sp
    addi    t0, t0, -64
    srli    t0, t0, 5
    .option push
    .option norvc
    li      t1, 28
    .option pop
    sub     t0, t1, t0
    .option push
    .option norvc
    jal     ra, gather_tw_p2
    .option pop
    .balign 4
.Lintt_p2_in:
    c.jal   load8_s16
    c.jal   intt_r8_core
    c.jal   store8_s16
    addi    gp, gp, 4
    andi    t0, gp, 15
    bnez    t0, .Lintt_p2_in
    addi    gp, gp, 112
    .option push
    .option norvc
    lui     t0, 1
    .option pop
    bne     gp, t0, .Lintt_p2_blk
    addi    gp, sp, 64
.Lintt_tw3:
    auipc   tp, %pcrel_hi(tw_flat)
    addi    tp, tp, %pcrel_lo(.Lintt_tw3)
    .option push
    .option norvc
    addi    tp, tp, 12
    .option pop
    .balign 4
.Lintt_p3:
    c.jal   load8_s128
    c.jal   intt_r8_core
    .option push
    .option norvc
    lw      t0, 36(sp)
    .option pop
    mv      t1, s0
    c.jal   scale_modq_fn
    mv      s0, t1
    mv      t1, s1
    c.jal   scale_modq_fn
    mv      s1, t1
    mv      t1, a0
    c.jal   scale_modq_fn
    mv      a0, t1
    mv      t1, a1
    c.jal   scale_modq_fn
    mv      a1, t1
    mv      t1, a2
    c.jal   scale_modq_fn
    mv      a2, t1
    mv      t1, a3
    c.jal   scale_modq_fn
    mv      a3, t1
    mv      t1, a4
    c.jal   scale_modq_fn
    mv      a4, t1
    mv      t1, a5
    c.jal   scale_modq_fn
    mv      a5, t1
    c.jal   store8_s128
    addi    gp, gp, 4
    addi    t0, sp, 192
    bne     gp, t0, .Lintt_p3
    .option push
    .option norvc
    j       .Ldone
    .option pop
.Lcmd_rej_mac:
    lui     a5, 0x800
    addi    a5, a5, -1
    addi    s0, sp, 64
    lui     s1, 1
    li      tp, 0
    .balign 4
.Lrej_loop:
    mv      a4, x16
    addi    tp, tp, 1
    and     a0, a4, a5
    .option push
    .option norvc
    jal     ra, rej_mac_step
    .option pop
    beq     s0, s1, .Lrej_done
    .option push
    .option norvc
    mv      a3, x16
    .option pop
    addi    tp, tp, 1
    srli    a4, a4, 24
    slli    a0, a3, 8
    .option push
    .option norvc
    or      a0, a0, a4
    .option pop
    and     a0, a0, a5
    c.jal   rej_mac_step
    beq     s0, s1, .Lrej_done
    .option push
    .option norvc
    mv      a4, x16
    .option pop
    addi    tp, tp, 1
    srli    a3, a3, 16
    slli    a0, a4, 16
    .option push
    .option norvc
    or      a0, a0, a3
    .option pop
    and     a0, a0, a5
    c.jal   rej_mac_step
    beq     s0, s1, .Lrej_done
    srli    a0, a4, 8
    and     a0, a0, a5
    c.jal   rej_mac_step
    bne     s0, s1, .Lrej_loop
.Lrej_done:
    .option push
    .option norvc
    mv      a0, tp
    .option pop
    lw      a1, 32(sp)
    mv      a2, x31
    lw      a3, 28(sp)
    sub     a2, a2, a3
    slli    a2, a2, 2
    srli    a2, a2, 2
    mv      x19, a0
    mv      x19, a2
    bgeu    tp, a1, .Lcmd_loop
    .balign 4
.Lrej_drain:
    mv      a2, x16
    addi    tp, tp, 1
    bltu    tp, a1, .Lrej_drain
    .option push
    .option norvc
    j       .Lcmd_loop
    .option pop
    .balign 4
rej_mac_step:
    bgeu    a0, x26, .Lrms_skip
    .option push
    .option norvc
    mv      t0, x17
    .option pop
    mul     t1, a0, t0
    mulh    a1, a0, t0
    mul     t1, t1, x27
    mulh    a2, t1, x26
    lw      t2, 0(s0)
    .option push
    .option norvc
    add     t2, t2, a1
    .option pop
    sub     t2, t2, a2
    sw      t2, 0(s0)
    addi    s0, s0, 4
.Lrms_skip:
    ret
.Lcmd_sub_mac:
    addi    s0, sp, 64
    lui     s1, 1
    .balign 4
.Lsm_loop:
    mv      t1, x16
    mv      t0, x17
    c.jal   mont_mul_t1_t0
    lw      a0, 0(s0)
    sub     a0, a0, t1
    sw      a0, 0(s0)
    addi    s0, s0, 4
    bne     s0, s1, .Lsm_loop
    c.j     .Ldone
.Lcmd_chk_norm:
    addi    s0, sp, 64
    lui     s1, 1
    lw      a1, 32(sp)
    lui     t0, 0x3ff
    slt     a0, zero, a1
    .balign 4
.Lchk_loop:
    .option push
    .option norvc
    lw      a2, 0(s0)
    .option pop
    sub     a3, t0, a2
    .option push
    .option norvc
    srai    a3, a3, 31
    .option pop
    and     a3, a3, x26
    .option push
    .option norvc
    sub     a2, a2, a3
    .option pop
    srai    a3, a2, 31
    xor     a2, a2, a3
    sub     a2, a2, a3
    sltu    a2, a2, a1
    and     a0, a0, a2
    addi    s0, s0, 4
    bne     s0, s1, .Lchk_loop
    xori    a0, a0, 1
    c.j     .Ldone_ret
.Lcmd_use_hint_w1:
    lw      a2, 32(sp)
    c.bnez  a2, .Luh_cfg65
    lui     t2, 0x17
    addi    t2, t2, 0x3ff
    lui     a1, 0x58160
    addi    a1, a1, 0x582
    .option push
    .option norvc
    li      gp, 16
    .option pop
    addi    ra, zero, 44
    li      a2, 6
    c.j     .Luh_start
.Luh_cfg65:
    lui     t2, 0x40
    addi    t2, t2, -257
    lui     a1, 0x40100
    addi    a1, a1, 0x402
    .option push
    .option norvc
    li      gp, 17
    .option pop
    li      ra, 16
    li      a2, 4
.Luh_start:
    addi    t1, t2, 1
    .option push
    .option norvc
    slli    t1, t1, 1
    .option pop
    addi    a0, sp, 64
    sw      a0, 40(sp)
    li      t0, 0
    addi    tp, zero, -32
    .balign 4
.Luh_loop:
    andi    a4, a0, 127
    c.bnez  a4, .Luh_have_h
    mv      s1, x16
.Luh_have_h:
    .option push
    .option norvc
    lw      a3, 0(a0)
    .option pop
    add     s0, a3, t2
    mulh    s0, s0, a1
    srl     s0, s0, gp
    bne     s0, ra, .Luh_hb_ok
    .option push
    .option norvc
    li      s0, 0
    .option pop
.Luh_hb_ok:
    andi    a4, s1, 1
    srli    s1, s1, 1
    c.beqz  a4, .Luh_pack
    mul     a5, s0, t1
    .option push
    .option norvc
    sub     a3, a3, a5
    .option pop
    lui     a5, 0x3ff
    sub     a5, a5, a3
    srai    a5, a5, 31
    and     a5, a5, x26
    .option push
    .option norvc
    sub     a3, a3, a5
    .option pop
    ble     a3, zero, .Luh_dec
    .option push
    .option norvc
    addi    s0, s0, 1
    .option pop
    bne     s0, ra, .Luh_pack
    .option push
    .option norvc
    li      s0, 0
    .option pop
    c.j     .Luh_pack
.Luh_dec:
    c.bnez  s0, .Luh_dec_ok
    mv      s0, ra
.Luh_dec_ok:
    addi    s0, s0, -1
.Luh_pack:
    sll     a4, s0, tp
    or      t0, t0, a4
    .option push
    .option norvc
    add     tp, tp, a2
    .option pop
    bltz    tp, .Luh_nxt
    addi    a4, a2, -4
    c.bnez  a4, .Luh_buf44
    mv      x18, t0
    c.j     .Luh_carry
.Luh_buf44:
    lw      a5, 40(sp)
    sw      t0, 0(a5)
    addi    a5, a5, 4
    sw      a5, 40(sp)
.Luh_carry:
    sub     a4, a2, tp
    srl     t0, s0, a4
    .option push
    .option norvc
    addi    tp, tp, -32
    .option pop
.Luh_nxt:
    addi    a0, a0, 4
    lui     a5, 1
    bne     a0, a5, .Luh_loop
    addi    a4, a2, -4
    c.beqz  a4, .Ldone
    addi    a0, sp, 64
    lw      a5, 40(sp)
    .balign 4
.Luh_emit44:
    .option push
    .option norvc
    lw      a3, 0(a0)
    .option pop
    mv      x18, a3
    addi    a0, a0, 4
    bne     a0, a5, .Luh_emit44
    c.j     .Ldone
.Lcmd_add_s2_p2r:
    addi    a0, sp, 64
    .option push
    .option norvc
    lui     a1, 1
    .option pop
    lui     t0, 1
    addi    t0, t0, -1
    .balign 4
.Lp2r_loop:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    mv      a3, x16
    add     a2, a2, a3
    sub     a3, a2, x26
    srai    a4, a3, 31
    and     a4, a4, x26
    add     a2, a3, a4
    add     a3, a2, t0
    srai    a3, a3, 13
    mv      x18, a3
    slli    a3, a3, 13
    sub     a2, a2, a3
    sw      a2, 0(a0)
    addi    a0, a0, 4
    bne     a0, a1, .Lp2r_loop
    .option push
    .option norvc
    j       .Ldone
    .option pop
    .balign 4
    .option push
    .option norvc
    addi    zero, zero, 0
    .option pop
mont_mul_t1_t0:
    mul     t2, t1, t0
    mulh    t1, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     t1, t1, t2
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
scale_modq_fn:
    mul     t2, t1, t0
    mulh    t1, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     t1, t1, t2
    srai    t2, t1, 31
    and     t2, t2, x26
    add     t1, t1, t2
    ret
    .balign 4
canon_red_fn:
    add     t0, t1, a5
    srai    t0, t0, 23
    mul     t0, t0, x26
    sub     t1, t1, t0
    srai    t0, t1, 31
    and     t0, t0, x26
    add     t1, t1, t0
    ret
    .balign 4
gather_tw_p2:
.Lgtw_ref:
    auipc   a5, %pcrel_hi(tw_flat)
    addi    a5, a5, %pcrel_lo(.Lgtw_ref)
    add     t1, a5, t0
    lw      t2, 32(t1)
    sw      t2, -8(tp)
    .option push
    .option norvc
    add     t1, t1, t0
    .option pop
    lw      t2, 64(t1)
    sw      t2, -4(tp)
    lw      t2, 68(t1)
    sw      t2, 0(tp)
    add     t1, t1, t0
    add     t1, t1, t0
    lw      t2, 128(t1)
    sw      t2, 4(tp)
    lw      t2, 132(t1)
    sw      t2, 8(tp)
    lw      t2, 136(t1)
    sw      t2, 12(tp)
    lw      t2, 140(t1)
    sw      t2, 16(tp)
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
load8_s128:
    lw      s0, 0(gp)
    lw      s1, 128(gp)
    lw      a0, 256(gp)
    lw      a1, 384(gp)
    lw      a2, 512(gp)
    lw      a3, 640(gp)
    lw      a4, 768(gp)
    lw      a5, 896(gp)
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
store8_s128:
    sw      s0, 0(gp)
    sw      s1, 128(gp)
    sw      a0, 256(gp)
    sw      a1, 384(gp)
    sw      a2, 512(gp)
    sw      a3, 640(gp)
    sw      a4, 768(gp)
    sw      a5, 896(gp)
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
load8_s16:
    lw      s0, 0(gp)
    lw      s1, 16(gp)
    lw      a0, 32(gp)
    lw      a1, 48(gp)
    lw      a2, 64(gp)
    lw      a3, 80(gp)
    lw      a4, 96(gp)
    lw      a5, 112(gp)
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
store8_s16:
    sw      s0, 0(gp)
    sw      s1, 16(gp)
    sw      a0, 32(gp)
    sw      a1, 48(gp)
    sw      a2, 64(gp)
    sw      a3, 80(gp)
    sw      a4, 96(gp)
    sw      a5, 112(gp)
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
ntt_r8_core:
    lw      t0, -8(tp)
    mul     t1, a2, t0
    mulh    t2, a2, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a2, s0, t1
    .option push
    .option norvc
    add     s0, s0, t1
    .option pop
    mul     t1, a3, t0
    mulh    t2, a3, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a3, s1, t1
    .option push
    .option norvc
    add     s1, s1, t1
    .option pop
    mul     t1, a4, t0
    mulh    t2, a4, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a4, a0, t1
    .option push
    .option norvc
    add     a0, a0, t1
    .option pop
    mul     t1, a5, t0
    mulh    t2, a5, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a5, a1, t1
    .option push
    .option norvc
    add     a1, a1, t1
    .option pop
    lw      t0, -4(tp)
    mul     t1, a0, t0
    mulh    t2, a0, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a0, s0, t1
    .option push
    .option norvc
    add     s0, s0, t1
    .option pop
    mul     t1, a1, t0
    mulh    t2, a1, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a1, s1, t1
    .option push
    .option norvc
    add     s1, s1, t1
    .option pop
    lw      t0, 0(tp)
    mul     t1, a4, t0
    mulh    t2, a4, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a4, a2, t1
    .option push
    .option norvc
    add     a2, a2, t1
    .option pop
    mul     t1, a5, t0
    mulh    t2, a5, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a5, a3, t1
    .option push
    .option norvc
    add     a3, a3, t1
    .option pop
    lw      t0, 4(tp)
    mul     t1, s1, t0
    mulh    t2, s1, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     s1, s0, t1
    .option push
    .option norvc
    add     s0, s0, t1
    .option pop
    lw      t0, 8(tp)
    mul     t1, a1, t0
    mulh    t2, a1, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a1, a0, t1
    .option push
    .option norvc
    add     a0, a0, t1
    .option pop
    lw      t0, 12(tp)
    mul     t1, a3, t0
    mulh    t2, a3, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a3, a2, t1
    .option push
    .option norvc
    add     a2, a2, t1
    .option pop
    lw      t0, 16(tp)
    mul     t1, a5, t0
    mulh    t2, a5, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t1, t2, t1
    sub     a5, a4, t1
    add     a4, a4, t1
    ret
    .balign 4
intt_r8_core:
    lw      t0, 16(tp)
    sub     t1, s1, s0
    .option push
    .option norvc
    add     s0, s0, s1
    .option pop
    mul     t2, t1, t0
    mulh    s1, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     s1, s1, t2
    lw      t0, 12(tp)
    sub     t1, a1, a0
    .option push
    .option norvc
    add     a0, a0, a1
    .option pop
    mul     t2, t1, t0
    mulh    a1, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a1, a1, t2
    lw      t0, 8(tp)
    sub     t1, a3, a2
    .option push
    .option norvc
    add     a2, a2, a3
    .option pop
    mul     t2, t1, t0
    mulh    a3, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a3, a3, t2
    lw      t0, 4(tp)
    sub     t1, a5, a4
    .option push
    .option norvc
    add     a4, a4, a5
    .option pop
    mul     t2, t1, t0
    mulh    a5, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a5, a5, t2
    lw      t0, 0(tp)
    sub     t1, a0, s0
    .option push
    .option norvc
    add     s0, s0, a0
    .option pop
    mul     t2, t1, t0
    mulh    a0, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a0, a0, t2
    sub     t1, a1, s1
    .option push
    .option norvc
    add     s1, s1, a1
    .option pop
    mul     t2, t1, t0
    mulh    a1, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a1, a1, t2
    lw      t0, -4(tp)
    sub     t1, a4, a2
    .option push
    .option norvc
    add     a2, a2, a4
    .option pop
    mul     t2, t1, t0
    mulh    a4, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a4, a4, t2
    sub     t1, a5, a3
    .option push
    .option norvc
    add     a3, a3, a5
    .option pop
    mul     t2, t1, t0
    mulh    a5, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a5, a5, t2
    lw      t0, -8(tp)
    sub     t1, a2, s0
    .option push
    .option norvc
    add     s0, s0, a2
    .option pop
    mul     t2, t1, t0
    mulh    a2, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a2, a2, t2
    sub     t1, a3, s1
    .option push
    .option norvc
    add     s1, s1, a3
    .option pop
    mul     t2, t1, t0
    mulh    a3, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a3, a3, t2
    sub     t1, a4, a0
    .option push
    .option norvc
    add     a0, a0, a4
    .option pop
    mul     t2, t1, t0
    mulh    a4, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a4, a4, t2
    sub     t1, a5, a1
    .option push
    .option norvc
    add     a1, a1, a5
    .option pop
    mul     t2, t1, t0
    mulh    a5, t1, t0
    mul     t2, t2, x27
    mulh    t2, t2, x26
    sub     a5, a5, t2
    ret
    .section .rodata
    .balign 4

tw_flat:
    .word   0xffc01dff, 0x000064f7, 0xffd83102, 0xfff81503, 0x00039e44, 0xfff42118, 0xfff2a128, 0x00071e24
    .word   0x001bde2b, 0x0023e92b, 0xfffa84ad, 0xffe0147f, 0x002f9a75, 0xffd3fb09, 0x002f7a49, 0x0028e527
    .word   0x00299658, 0x000fa070, 0xffef85a4, 0x0036b788, 0xfff79d90, 0xffeeeaa0, 0x0027f968, 0xffdfd37b
    .word   0xffdfadd6, 0xffc51ae7, 0xffeaa4f7, 0xffcdfc98, 0x001ad035, 0xffffb422, 0x003d3201, 0x000445c5
    .word   0x00294a67, 0x00017620, 0x002ef4cd, 0x0035dec5, 0xffe6a503, 0xffc9302c, 0xffd947d4, 0x003bbeaf
    .word   0xffc51585, 0xffd18e7c, 0x00368a96, 0xffd43e41, 0x00360400, 0xfffb6a4d, 0x0023d69c, 0xfff7c55d
    .word   0xffe6123d, 0xffe6ead6, 0x00357e1e, 0xffc5af59, 0x0035843f, 0xffdf5617, 0xffe7945c, 0x0038738c
    .word   0x000c63a8, 0x00081b9a, 0x000e8f76, 0x003b3853, 0x003b8534, 0xffd8fc30, 0x001f9d54, 0xffd54f2d
    .word   0x002ee3f1, 0x5ddf591b, 0xffe73ac6, 0xce6926ad
