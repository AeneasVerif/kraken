/* W6-S2 4-Bio Uncached-A ML-DSA Engine (264B Mirrored + W1-23 Sparse UseHint + 0 mis32) — Core 3 */
    .text
    .option rvc
    .balign 4
    .globl _start
_start:
    .option push
    .option norvc
    lui     sp, 1
    addi    sp, sp, -2048
    addi    sp, sp, -24
    lui     x26, 0x7fe
    addi    x26, x26, 1
    .option pop
    .balign 4
.Lcmd_loop:
    c.jal   barrier_4core
    mv      a0, x19
    andi    a1, a0, 0xff
    .option push
    .option norvc
    srli    a0, a0, 8
    .option pop
    sw      a0, 4(sp)
    c.jal   barrier_4core
    sltiu   a2, a1, 12
    c.beqz  a2, .Lcmd_halt
    c.bnez  a1, .Ldp_0
    c.j     .Lcmd_ntt
.Ldp_0:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_1
    c.j     .Lcmd_intt
.Ldp_1:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_2
    c.j     .Lcmd_zero_w
.Ldp_2:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_3
    c.j     .Lcmd_bcast_y
.Ldp_3:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_4
    c.j     .Lcmd_rej_mac
.Ldp_4:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_5
    c.j     .Lcmd_scatter_w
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
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_9
    c.j     .Lcmd_add_s2_p2r
.Ldp_9:
    addi    a1, a1, -1
    c.bnez  a1, .Ldp_10
    c.j     .Lcmd_load
.Ldp_10:
    c.j     .Lcmd_store
    .balign 4
.Lcmd_halt:
    .word   0x00000000
    .balign 4

.Lcmd_ntt:
.Ltw_ntt_ref:
    auipc   a1, %pcrel_hi(.Ltwiddles)
    addi    a1, a1, %pcrel_lo(.Ltw_ntt_ref)
    lw      t0, 0(a1)
    c.jal   xcore_ct_32
    c.jal   barrier_4core
    lw      t0, 4(a1)
    c.jal   xcore_ct_32
    addi    a1, a1, 8
    .option push
    .option norvc
    li      a4, 0
    .option pop
    c.jal   loc_r4_passes
    li      a4, 1
    c.jal   reduce32_poly0
    c.j     .Lcmd_done
    .balign 4
.Lcmd_intt:
    .option push
    .option norvc
    li      a4, 0
    .option pop
    c.jal   reduce32_poly0
    c.jal   swap_poly0
.Ltw_intt_ref:
    auipc   a1, %pcrel_hi(.Ltwiddles)
    addi    a1, a1, %pcrel_lo(.Ltw_intt_ref)
    addi    a1, a1, 248
    .option push
    .option norvc
    li      a4, 1
    .option pop
    c.jal   loc_r4_passes
    c.jal   barrier_4core
    lw      t0, 8(a1)
    addi    a0, sp, 1816
    addi    s1, a0, 128
    .balign 4
.Lintt_l6:
    lw      a2, 0(a0)
    mv      x16, a2
    lw      a3, 128(a0)
    .option push
    .option norvc
    mv      a4, x17
    .option pop
    sub     t1, a4, a3
    add     a3, a3, a4
    c.jal   mont_mul_t1_t0
    mv      a4, t1
    mv      x16, a4
    sw      a3, 128(a0)
    .option push
    .option norvc
    mv      a2, x17
    .option pop
    sw      a2, 0(a0)
    addi    a0, a0, 4
    bne     a0, s1, .Lintt_l6
    .option push
    .option norvc
    jal     ra, barrier_4core
    .option pop
    lw      t0, 264(a1)
    addi    a0, sp, 1816
    .option push
    .option norvc
    lui     s1, 1
    .option pop
    .balign 4
.Lintt_l7:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    mv      x16, a2
    mv      a3, x17
    add     t1, a2, a3
    .option push
    .option norvc
    jal     ra, mont_mul_t1_t0
    .option pop
    srai    a2, t1, 31
    and     a2, a2, x26
    .option push
    .option norvc
    add     t1, t1, a2
    .option pop
    sw      t1, 0(a0)
    .option push
    .option norvc
    addi    a0, a0, 4
    .option pop
    bne     a0, s1, .Lintt_l7
    c.jal   barrier_4core
    c.jal   swap_poly0
    c.j     .Lcmd_done
.Lcmd_zero_w:
    addi    a0, sp, 24
    addi    a1, sp, 1048
    .balign 4
.Lzw_loop:
    sw      zero, 0(a0)
    .option push
    .option norvc
    addi    a0, a0, 4
    .option pop
    bne     a0, a1, .Lzw_loop
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
.Lcmd_bcast_y:
    addi    a0, sp, 1048
    .option push
    .option norvc
    lui     a1, 1
    .option pop
    .balign 4
.Lby_loop:
    .option push
    .option norvc
    mv      a2, x19
    .option pop
    sw      a2, 0(a0)
    addi    a0, a0, 4
    bne     a0, a1, .Lby_loop
    c.jal   barrier_4core
    c.j     .Lcmd_loop
.Lcmd_rej_mac:
    .option push
    .option norvc
    lw      a0, 4(sp)
    .option pop
    andi    a1, a0, 7
    .option push
    .option norvc
    li      a2, 3
    .option pop
    bgeu    a2, a1, .Lcmd_done
    srli    a0, a0, 8
    sw      a0, 16(sp)
    lui     a5, 0x800
    addi    a5, a5, -1
    addi    s0, sp, 24
    addi    s1, sp, 1048
    .option push
    .option norvc
    li      tp, 0
    .option pop
    .balign 4
.Lrej_loop:
    mv      a4, x19
    addi    tp, tp, 1
    and     a0, a4, a5
    .option push
    .option norvc
    jal     ra, rej_mac_step
    .option pop
    beq     s0, s1, .Lrej_drain_chk
    .option push
    .option norvc
    mv      a3, x19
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
    beq     s0, s1, .Lrej_drain_chk
    .option push
    .option norvc
    mv      a4, x19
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
    beq     s0, s1, .Lrej_drain_chk
    srli    a0, a4, 8
    and     a0, a0, a5
    c.jal   rej_mac_step
    bne     s0, s1, .Lrej_loop
.Lrej_drain_chk:
    .option push
    .option norvc
    lw      a1, 16(sp)
    .option pop
    bgeu    tp, a1, .Lcmd_done
    .balign 4
.Lrej_drain:
    mv      a0, x19
    addi    tp, tp, 1
    bltu    tp, a1, .Lrej_drain
    c.j     .Lcmd_done
.Lcmd_scatter_w:
    lw      s1, 4(sp)
    andi    a2, s1, 16
    .option push
    .option norvc
    beqz    a2, .Lsc_nocp
    .option pop
    addi    a0, sp, 1816
    addi    a1, sp, 1560
    .option push
    .option norvc
    lui     a2, 1
    .option pop
    c.jal   copy_words
.Lsc_nocp:
    andi    s1, s1, 3
    li      a2, 3
    sub     a2, a2, s1
    andi    a2, a2, 3
    c.beqz  a2, .Lsc_sender
    li      a0, 3
    sub     a0, a0, a2
    slli    a0, a0, 6
    c.beqz  a0, .Lsc_recv
    .balign 4
.Lsc_fwd:
    mv      a1, x19
    mv      x16, a1
    addi    a0, a0, -1
    c.bnez  a0, .Lsc_fwd
.Lsc_recv:
    addi    a0, sp, 1816
    .option push
    .option norvc
    lui     a1, 1
    .option pop
    .balign 4
.Lsc_rloop:
    .option push
    .option norvc
    mv      a2, x19
    .option pop
    sw      a2, 0(a0)
    addi    a0, a0, 4
    bne     a0, a1, .Lsc_rloop
    c.j     .Lcmd_done
.Lsc_sender:
    li      s0, 3
    .balign 4
.Lsc_souter:
    addi    a2, s0, 3
    andi    a2, a2, 3
    slli    a2, a2, 8
    addi    a0, sp, 24
    add     a0, a0, a2
    addi    a1, a0, 256
    .balign 4
.Lsc_sinner:
    .option push
    .option norvc
    lw      a3, 0(a0)
    .option pop
    mv      x16, a3
    addi    a0, a0, 4
    bne     a0, a1, .Lsc_sinner
    .option push
    .option norvc
    addi    s0, s0, -1
    .option pop
    c.bnez  s0, .Lsc_souter
    addi    a0, sp, 792
    addi    a1, sp, 1816
    addi    a2, a0, 256
    c.jal   copy_words
    c.j     .Lcmd_done
.Lcmd_sub_mac:
    addi    a0, sp, 1816
    addi    a1, sp, 1560
    .option push
    .option norvc
    lui     a2, 1
    .option pop
    .balign 4
.Lsm_loop:
    lw      t1, 0(a1)
    .option push
    .option norvc
    mv      t0, x19
    .option pop
    c.jal   mont_mul_t1_t0
    lw      a3, 0(a0)
    sub     a3, a3, t1
    .option push
    .option norvc
    sw      a3, 0(a0)
    .option pop
    addi    a0, a0, 4
    addi    a1, a1, 4
    bne     a0, a2, .Lsm_loop
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
.Lcmd_chk_norm:
    addi    a0, sp, 1816
    lui     a2, 1
    lw      a1, 4(sp)
    lui     t0, 0x3ff
    slt     s0, zero, a1
    .balign 4
.Lchk_loop:
    .option push
    .option norvc
    lw      a3, 0(a0)
    .option pop
    sub     a4, t0, a3
    .option push
    .option norvc
    srai    a4, a4, 31
    .option pop
    and     a4, a4, x26
    .option push
    .option norvc
    sub     a3, a3, a4
    .option pop
    srai    a4, a3, 31
    xor     a3, a3, a4
    sub     a3, a3, a4
    sltu    a3, a3, a1
    and     s0, s0, a3
    addi    a0, a0, 4
    bne     a0, a2, .Lchk_loop
    xori    s0, s0, 1
    .option push
    .option norvc
    mv      x19, s0
    .option pop
    c.j     .Lcmd_done_ret
.Lcmd_use_hint_w1:
    lw      a2, 4(sp)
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
    addi    a4, sp, 1048
    .option push
    .option norvc
    sw      a4, 12(sp)
    .option pop
    addi    a0, sp, 1816
    li      t0, 0
    addi    tp, zero, -32
    .balign 4
.Luh_loop:
    andi    a4, a0, 127
    c.bnez  a4, .Luh_have_h
    mv      s1, x19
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
    .option push
    .option norvc
    lw      a5, 12(sp)
    .option pop
    sw      t0, 0(a5)
    addi    a5, a5, 4
    sw      a5, 12(sp)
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
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
.Lcmd_add_s2_p2r:
    addi    a0, sp, 1816
    addi    a1, sp, 1560
    .option push
    .option norvc
    lui     a5, 1
    .option pop
    lui     t0, 1
    addi    t0, t0, -1
    .balign 4
.Lp2r_loop:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    mv      a3, x19
    add     a2, a2, a3
    sub     a3, a2, x26
    srai    a4, a3, 31
    and     a4, a4, x26
    add     a2, a3, a4
    add     a3, a2, t0
    .option push
    .option norvc
    srai    a3, a3, 13
    .option pop
    sw      a3, 0(a1)
    slli    a3, a3, 13
    sub     a2, a2, a3
    sw      a2, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    bne     a0, a5, .Lp2r_loop
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
    .balign 4
    .option push
    .option norvc
    addi    zero, zero, 0
    .option pop
.Lcmd_load:
    .option push
    .option norvc
    lw      a1, 4(sp)
    .option pop
    addi    a0, sp, 1816
    .option push
    .option norvc
    beqz    a1, .Lload_go
    .option pop
    addi    a0, sp, 1560
.Lload_go:
    addi    a2, a0, 256
    .balign 4
.Lload_loop:
    .option push
    .option norvc
    mv      a3, x19
    .option pop
    sw      a3, 0(a0)
    addi    a0, a0, 4
    bne     a0, a2, .Lload_loop
    c.jal   barrier_4core
    c.j     .Lcmd_loop
.Lcmd_store:
    .option push
    .option norvc
    lw      a3, 4(sp)
    .option pop
    andi    a1, a3, 3
    srli    a3, a3, 8
    slli    a3, a3, 2
    addi    a0, sp, 1816
    c.beqz  a1, .Lst_go
    addi    a1, a1, -1
    addi    a0, sp, 1560
    .option push
    .option norvc
    beqz    a1, .Lst_go
    .option pop
    addi    a0, sp, 1048
.Lst_go:
    add     a2, a0, a3
    .option push
    .option norvc
    jal     ra, barrier_4core
    .option pop
    c.jal   barrier_4core
    c.jal   barrier_4core
    .balign 4
.Lst_loop:
    .option push
    .option norvc
    lw      a1, 0(a0)
    .option pop
    mv      x18, a1
    addi    a0, a0, 4
    bne     a0, a2, .Lst_loop
    c.jal   barrier_4core
    c.j     .Lcmd_loop
.Lcmd_done_ret:
.Lcmd_done:
    c.jal   barrier_4core
    c.j     .Lcmd_loop
    .balign 4
xcore_ct_32:
    .option push
    .option norvc
    sw      ra, 12(sp)
    .option pop
    addi    a0, sp, 1816
    addi    s1, a0, 128
    .balign 4
.Lxct_loop:
    lw      a4, 128(a0)
    .option push
    .option norvc
    mv      x19, a4
    .option pop
    lw      a3, 0(a0)
    mv      a2, x18
    mv      t1, a3
    c.jal   mont_mul_t1_t0
    sub     a3, a2, t1
    add     a2, a2, t1
    mv      x19, a2
    sw      a3, 0(a0)
    mv      a4, x18
    sw      a4, 128(a0)
    .option push
    .option norvc
    addi    a0, a0, 4
    .option pop
    bne     a0, s1, .Lxct_loop
    lw      ra, 12(sp)
    ret
    .balign 4
loc_r4_passes:
    sw      ra, 0(sp)
    sw      a4, 4(sp)
    addi    gp, zero, 64
    c.beqz  a4, .Llr4_pass
    li      gp, 4
    .balign 4
.Llr4_pass:
    addi    a0, sp, 1816
    .balign 4
.Llr4_blk:
    lw      s0, 0(a1)
    lw      s1, 4(a1)
    lw      tp, 8(a1)
    add     a5, a0, gp
    .option push
    .option norvc
    lw      a4, 4(sp)
    .option pop
    c.bnez  a4, .Llr4_dec
    addi    a1, a1, 12
    sw      a5, 16(sp)
    c.j     .Llr4_in
.Llr4_dec:
    addi    a1, a1, -12
    sw      a5, 16(sp)
    .balign 4
.Llr4_in:
    c.jal   load4_stride
    lw      t0, 4(sp)
    bnez    t0, .Llr4_gs
    c.jal   ct_r4_core
    c.j     .Llr4_st
.Llr4_gs:
    c.jal   gs_r4_core
.Llr4_st:
    c.jal   store4_stride
    addi    a0, a0, 4
    lw      a5, 16(sp)
    bne     a0, a5, .Llr4_in
    slli    a5, gp, 1
    .option push
    .option norvc
    add     a0, a0, a5
    .option pop
    add     a0, a0, gp
    lui     a5, 1
    bne     a0, a5, .Llr4_blk
    lw      a4, 4(sp)
    c.bnez  a4, .Llr4_shl
    srli    gp, gp, 2
    .option push
    .option norvc
    li      a5, 1
    .option pop
    bne     gp, a5, .Llr4_pass
    c.j     .Llr4_done
.Llr4_shl:
    slli    gp, gp, 2
    addi    a5, zero, 256
    bne     gp, a5, .Llr4_pass
.Llr4_done:
    lw      ra, 0(sp)
    ret
    .balign 4
reduce32_poly0:
    addi    a0, sp, 1816
    .option push
    .option norvc
    lui     a1, 1
    .option pop
    lui     t2, 0x400
    .balign 4
.Lr32_loop:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    add     a3, a2, t2
    .option push
    .option norvc
    srai    a3, a3, 23
    .option pop
    mul     a3, a3, x26
    sub     a2, a2, a3
    c.beqz  a4, .Lr32_st
    srai    a3, a2, 31
    and     a3, a3, x26
    .option push
    .option norvc
    add     a2, a2, a3
    .option pop
.Lr32_st:
    sw      a2, 0(a0)
    addi    a0, a0, 4
    bne     a0, a1, .Lr32_loop
    .option push
    .option norvc
    ret
    .option pop
    .balign 4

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
load4_stride:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    mv      a5, a0
    add     a5, a5, gp
    lw      a3, 0(a5)
    add     a5, a5, gp
    lw      a4, 0(a5)
    add     a5, a5, gp
    lw      a5, 0(a5)
    ret
    .balign 4
store4_stride:
    .option push
    .option norvc
    sw      a2, 0(a0)
    .option pop
    mv      a2, a0
    add     a2, a2, gp
    sw      a3, 0(a2)
    add     a2, a2, gp
    sw      a4, 0(a2)
    add     a2, a2, gp
    sw      a5, 0(a2)
    ret
    .balign 4
ct_r4_core:
    sw      ra, 12(sp)
    mv      t1, a4
    mv      t0, s0
    c.jal   mont_mul_t1_t0
    sub     a4, a2, t1
    .option push
    .option norvc
    add     a2, a2, t1
    .option pop
    mv      t1, a5
    c.jal   mont_mul_t1_t0
    sub     a5, a3, t1
    add     a3, a3, t1
    mv      t1, a3
    mv      t0, s1
    c.jal   mont_mul_t1_t0
    sub     a3, a2, t1
    add     a2, a2, t1
    mv      t1, a5
    mv      t0, tp
    c.jal   mont_mul_t1_t0
    sub     a5, a4, t1
    .option push
    .option norvc
    add     a4, a4, t1
    .option pop
    lw      ra, 12(sp)
    ret
    .balign 4
gs_r4_core:
    .option push
    .option norvc
    sw      ra, 12(sp)
    .option pop
    sub     t1, a3, a2
    add     a2, a2, a3
    mv      t0, tp
    c.jal   mont_mul_t1_t0
    mv      a3, t1
    sub     t1, a5, a4
    add     a4, a4, a5
    mv      t0, s1
    c.jal   mont_mul_t1_t0
    mv      a5, t1
    sub     t1, a4, a2
    add     a2, a2, a4
    mv      t0, s0
    c.jal   mont_mul_t1_t0
    mv      a4, t1
    sub     t1, a5, a3
    .option push
    .option norvc
    add     a3, a3, a5
    .option pop
    c.jal   mont_mul_t1_t0
    mv      a5, t1
    lw      ra, 12(sp)
    ret
    .balign 4
rej_mac_step:
    bgeu    a0, x26, .Lrms_skip
    lw      a1, 1024(s0)
    mul     t1, a0, a1
    mulh    t2, a0, a1
    mul     t1, t1, x27
    mulh    t0, t1, x26
    lw      a2, 0(s0)
    add     a2, a2, t2
    sub     a2, a2, t0
    .option push
    .option norvc
    sw      a2, 0(s0)
    .option pop
    addi    s0, s0, 4
.Lrms_skip:
    ret
    .balign 4
copy_words:
    lw      a3, 0(a0)
    sw      a3, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    bne     a0, a2, copy_words
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
barrier_4core:
    addi    a5, zero, 64
    li      a4, 2
    mv      x27, a4
    mv      a4, x30
    li      a4, 4
    mv      x28, a4
    li      a4, 8
    mv      x27, a4
    mv      a4, x30
    addi    a4, zero, 32
    .option push
    .option norvc
    mv      x27, a4
    .option pop
    mv      a4, x30
    mv      x28, a5
    addi    a4, zero, 128
    mv      x27, a4
    mv      a4, x30
    .option push
    .option norvc
    lui     x27, 0x3802
    addi    x27, x27, 1
    .option pop
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
swap_poly0:
    addi    a0, sp, 1816
    .option push
    .option norvc
    lui     a3, 1
    .option pop
    .balign 4
.Lswap_loop:
    .option push
    .option norvc
    lw      a2, 0(a0)
    .option pop
    mv      x17, a2
    mv      a4, x16
    sw      a4, 0(a0)
    addi    a0, a0, 4
    bne     a0, a3, .Lswap_loop
    ret
    .section .rodata
    .balign 4

.Ltwiddles:
    .word   0x000064f7, 0xfff81503, 0x00071e24, 0x002f7a49
    .word   0x0028e527, 0x001ad035, 0x000c63a8, 0x00081b9a
    .word   0xffffb422, 0x000e8f76, 0x003b3853, 0x003d3201
    .word   0x003b8534, 0xffd8fc30, 0x000445c5, 0x001f9d54
    .word   0xffd54f2d, 0x0002e46c, 0xffd1a13c, 0x0035c539
    .word   0xffc9c808, 0x003b0115, 0x00041dc0, 0x003036c2
    .word   0x0021c4f7, 0xfff11bf4, 0xffe3bff6, 0x001a35e7
    .word   0x0007340e, 0xffdb3c93, 0xfff97d45, 0x001a4cd0
    .word   0xfffd4ae0, 0xffe47cae, 0x001d2668, 0x00141305
    .word   0xffe68e98, 0xffef2633, 0x00147792, 0xfffc05da
    .word   0xffc57fdb, 0x00139e25, 0xffd32764, 0xffdde1af
    .word   0xffe7d0e0, 0xfff993dd, 0xffdd1d09, 0xfff39944
    .word   0x0002cc93, 0xfff11805, 0xffea0802, 0x00189c2a
    .word   0xffc9e5a9, 0xffd1eea2, 0xfff78a50, 0x003bcf2c
    .word   0xffc4c79c, 0xffff434e, 0xffeb36df, 0xffc8a057
    .word   0x003c15ca, 0x00155e68, 0x003a97d9, 0xfff316b6
    .word   0x001e29ce, 0x0000a3fa
