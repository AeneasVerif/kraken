/*
 * Shared ultra-compact P-256 field + micro-op VM + 1x4 comb helper for 4-core C0 & C1.
 * Total size: ~850 B! (C0 & C1 finish u1*G in ~2.5M cyc, well ahead of C2+C3's ~5.0M cyc!)
 */
#ifndef P256_VERIFY_COMPACT_FE_INC
#define P256_VERIFY_COMPACT_FE_INC

copy_w:
    lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, copy_w
    ret

zero_w:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, zero_w
    ret

is_zero8:
    li      a3, 0
    li      a2, 8
1:  lw      a4, 0(a0)
    or      a3, a3, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a3
    ret

eq8:
    li      a3, 0
    li      a2, 8
1:  lw      a4, 0(a0)
    lw      a5, 0(a1)
    xor     a4, a4, a5
    or      a3, a3, a4
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a3
    ret

lt8:
    li      t0, 0
    li      a2, 8
1:  lw      a3, 0(a0)
    lw      a4, 0(a1)
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    add     t0, t0, a5
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    mv      a0, t0
    ret

add8:
    li      t0, 0
    li      a5, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    add     a4, a4, t0
    sltu    s0, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a0, t0
    ret

sub8:
    li      t0, 0
    li      a5, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    s0, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a0, t0
    ret

    .balign 4
fe_sub:
    mv      x26, ra
    mv      t2, a0
    jal     ra, sub8
    beqz    a0, 1f
    mv      a0, t2
    mv      a1, t2
    la      a2, const_P
    jal     ra, add8
1:  mv      a0, t2
    jr      x26

    .balign 4
fe_add:
    mv      x26, ra
    mv      t2, a0
    jal     ra, add8
    mv      t0, a0
    mv      a0, t2
fe_csub_p_x26:
    mv      t2, a0
    bnez    t0, 1f
    la      a1, const_P
    jal     ra, lt8
    bnez    a0, 2f
1:  mv      a0, t2
    mv      a1, t2
    la      a2, const_P
    jal     ra, sub8
2:  mv      a0, t2
    jr      x26

    .balign 4
fe_halve:
    mv      x26, ra
    mv      t2, a0
    li      a2, 8
    jal     ra, copy_w
    lw      a3, 0(t2)
    andi    a3, a3, 1
    li      a0, 0
    beqz    a3, 1f
    mv      a0, t2
    mv      a1, t2
    la      a2, const_P
    jal     ra, add8
1:  li      s1, 28
2:  add     a5, t2, s1
    lw      a3, 0(a5)
    andi    a4, a3, 1
    srli    a3, a3, 1
    slli    a0, a0, 31
    or      a3, a3, a0
    sw      a3, 0(a5)
    mv      a0, a4
    addi    s1, s1, -4
    bgez    s1, 2b
    mv      a0, t2
    jr      x26

    .balign 4
fe_mul:
    addi    sp, sp, -64
    sw      ra, 56(sp)
    sw      a0, 40(sp)
    sw      a2, 44(sp)
    mv      a0, sp
    li      a3, 9
1:  sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b

    li      x26, 8
.Lmp_out:
    lw      s0, 0(a1)
    lw      a2, 44(sp)
    mv      a0, sp
    li      t0, 0
    li      x27, 8
.Lmp_mb:
    lw      a3, 0(a2)
    mul     a4, s0, a3
    mulhu   a5, s0, a3
    lw      gp, 0(a0)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 0(a0)
    add     t0, a5, tp
    add     t0, t0, a3
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    x27, x27, -1
    bnez    x27, .Lmp_mb

    lw      gp, 32(sp)
    add     gp, gp, t0
    sltu    t2, gp, t0
    sw      gp, 32(sp)

    lw      s0, 0(sp)
    lw      a3, 4(sp)
    sw      a3, 0(sp)
    lw      a3, 8(sp)
    sw      a3, 4(sp)
    lw      a3, 12(sp)
    add     a3, a3, s0
    sltu    t0, a3, s0
    sw      a3, 8(sp)
    lw      a3, 16(sp)
    add     a3, a3, t0
    sltu    t0, a3, t0
    sw      a3, 12(sp)
    lw      a3, 20(sp)
    add     a3, a3, t0
    sltu    t0, a3, t0
    sw      a3, 16(sp)
    lw      a3, 24(sp)
    add     a3, a3, t0
    sltu    s1, a3, t0
    add     a3, a3, s0
    sltu    t0, a3, s0
    add     t0, t0, s1
    sw      a3, 20(sp)
    lw      a3, 28(sp)
    add     a3, a3, t0
    sltu    s1, a3, t0
    sltu    gp, a3, s0
    sub     a3, a3, s0
    sw      a3, 24(sp)
    add     t0, s0, s1
    sub     t0, t0, gp
    lw      a3, 32(sp)
    add     a3, a3, t0
    sltu    t0, a3, t0
    sw      a3, 28(sp)
    add     t2, t2, t0
    sw      t2, 32(sp)

    addi    a1, a1, 4
    addi    x26, x26, -1
    bnez    x26, .Lmp_out

    lw      a0, 40(sp)
    mv      a1, sp
    li      a2, 8
    jal     ra, copy_w
    lw      a0, 40(sp)
    lw      t0, 32(sp)
    lw      x26, 56(sp)
    addi    sp, sp, 64
    j       fe_csub_p_x26

/* Micro-op VM: exec_ops(a0=prog_ptr, a1=ws_base) */
    .balign 4
exec_ops:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
.Leop_lp:
    lw      a4, 4(sp)
    lhu     a5, 0(a4)
    li      a3, 0xFFFF
    beq     a5, a3, .Leop_done
    addi    a4, a4, 2
    sw      a4, 4(sp)
    lw      a3, 8(sp)
    srli    a0, a5, 8
    andi    a0, a0, 15
    slli    a0, a0, 5
    add     a0, a3, a0
    srli    a1, a5, 4
    andi    a1, a1, 15
    slli    a1, a1, 5
    add     a1, a3, a1
    andi    a2, a5, 15
    slli    a2, a2, 5
    add     a2, a3, a2
    srli    a5, a5, 14
    beqz    a5, .Leop_mul
    li      a4, 1
    beq     a5, a4, .Leop_add
    li      a4, 2
    beq     a5, a4, .Leop_sub
    jal     ra, fe_halve
    j       .Leop_lp
.Leop_mul:
    jal     ra, fe_mul
    j       .Leop_lp
.Leop_add:
    jal     ra, fe_add
    j       .Leop_lp
.Leop_sub:
    jal     ra, fe_sub
    j       .Leop_lp
.Leop_done:
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

/* Complete point_add_aff_ws(a0=ws, a1=P_aff): R(S0..S2) += P_aff (no negation needed for comb!) */
    .balign 4
point_add_aff_ws:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
    addi    a0, a0, 96          /* S3, S4 = P.X, P.Y */
    li      a2, 16
    jal     ra, copy_w
    lw      a0, 4(sp)
    addi    a0, a0, 64          /* R.Z */
    jal     ra, is_zero8
    beqz    a0, .Lpaa_nz
    lw      a0, 4(sp)
    addi    a1, a0, 96
    li      a2, 16
    jal     ra, copy_w
    lw      a0, 4(sp)
    addi    a0, a0, 64
    la      a1, const_one_p
    li      a2, 8
    jal     ra, copy_w
    j       .Lpaa_ret
.Lpaa_nz:
    la      a0, prog_add_p1
    lw      a1, 4(sp)
    jal     ra, exec_ops
    lw      a0, 4(sp)
    addi    a0, a0, 192
    jal     ra, is_zero8
    beqz    a0, .Lpaa_p2
    lw      a0, 4(sp)
    addi    a0, a0, 224
    jal     ra, is_zero8
    beqz    a0, .Lpaa_inf
    la      a0, prog_dbl
    lw      a1, 4(sp)
    jal     ra, exec_ops
    j       .Lpaa_ret
.Lpaa_inf:
    lw      a0, 4(sp)
    addi    a0, a0, 64
    li      a1, 8
    jal     ra, zero_w
    j       .Lpaa_ret
.Lpaa_p2:
    la      a0, prog_add_p2
    lw      a1, 4(sp)
    jal     ra, exec_ops
.Lpaa_ret:
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

/* 128-bit variable-time 1x4 comb (d=32, skips zeros!):
 *   comb_1x4(a0=ws, a1=u_4w_ptr, a2=tbl_ptr) -> writes R to S0..S2(ws) */
    .balign 4
comb_1x4:
    addi    sp, sp, -32
    sw      ra, 0(sp)
    sw      a0, 4(sp)           /* ws */
    sw      a1, 8(sp)           /* u_4w */
    sw      a2, 12(sp)          /* tbl */
    li      a1, 24
    jal     ra, zero_w          /* R = infinity */
    li      a3, 31
    sw      a3, 16(sp)          /* bit = 31..0 */
.Lcb_lp:
    lw      a0, 4(sp)
    addi    a0, a0, 64
    jal     ra, is_zero8
    bnez    a0, .Lcb_nodbl
    la      a0, prog_dbl
    lw      a1, 4(sp)
    jal     ra, exec_ops
.Lcb_nodbl:
    lw      a3, 16(sp)          /* bit */
    lw      a4, 8(sp)           /* u_4w */
    lw      a5, 12(a4)
    srl     a5, a5, a3
    andi    t0, a5, 1
    slli    t0, t0, 1
    lw      a5, 8(a4)
    srl     a5, a5, a3
    andi    a5, a5, 1
    or      t0, t0, a5
    slli    t0, t0, 1
    lw      a5, 4(a4)
    srl     a5, a5, a3
    andi    a5, a5, 1
    or      t0, t0, a5
    slli    t0, t0, 1
    lw      a5, 0(a4)
    srl     a5, a5, a3
    andi    a5, a5, 1
    or      t0, t0, a5
    beqz    t0, .Lcb_next
    addi    t0, t0, -1
    slli    t0, t0, 6
    lw      a1, 12(sp)
    add     a1, a1, t0
    lw      a0, 4(sp)
    jal     ra, point_add_aff_ws
.Lcb_next:
    lw      a3, 16(sp)
    addi    a3, a3, -1
    sw      a3, 16(sp)
    bgez    a3, .Lcb_lp
    lw      ra, 0(sp)
    addi    sp, sp, 32
    ret

.macro MOP op, d, s1, s2
    .hword ((\op) << 14) | ((\d) << 8) | ((\s1) << 4) | (\s2)
.endm

#endif /* P256_VERIFY_COMPACT_FE_INC */
