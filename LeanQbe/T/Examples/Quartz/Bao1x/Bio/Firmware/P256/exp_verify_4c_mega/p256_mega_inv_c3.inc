/*
 * Spin-off E18 Core 3 Unified Inverter + Compact CIOS mod N + Compact fe_mul_2c_slave
 *   - Compact looped sparse-N CIOS fe_mul_mod_n (~240 B, ~6k cyc)
 *   - Unified E8 vt_dynde inv_var_unified(a0=out, a1=in, a2=mod_sel):
 *       mod_sel=0: out = in^(-1) * R mod P256_N (Montgomery form mod N!)
 *       mod_sel=1: out = d in [0, P256_P), returns a0 = batches in [17..20]
 *                  s.t. d * in == 2^(30*batches) mod P256_P!
 *   - Compact 2x-looped Pass 1 + looped Pass 2 fe_mul_2c_slave (~560 B vs 1,120 B, 0 wall-clock loss!)
 *
 * Strict compliance: 0 std errata (BUG1/BUG2), 0 ext errata, 0 OOB, never touches x21..x25, x30.
 */

#ifndef P256_MEGA_INV_C3_INC
#define P256_MEGA_INV_C3_INC

    .balign 4
c3_copy_w:                      /* a0=dst, a1=src, a2=n_words */
    lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, c3_copy_w
    ret

    .balign 4
c3_sub8:                        /* a0=dst, a1=x, a2=y -> a0=borrow */
    li      t0, 0
    li      t1, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, a5
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t1, t1, -1
    bnez    t1, 1b
    mv      a0, t0
    ret

/* ============================================================================
 * Compact Looped CIOS fe_mul_mod_n(a0=out, a1=a, a2=b) -> a*b*R^-1 mod N in [0, N)
 *   Only ~184 B! Called 3 times in Phase 0 (~7k cyc/call).
 *   Stack frame: 64 B (0..35=t[0..8], 36=ra, 40=out, 44=a_ptr, 48=b_ptr, 56=i)
 * ============================================================================ */
    .balign 4
c3_red_once:                    /* s0=ptr, a2=mod_ptr -> if *s0 >= *a2: *s0 -= *a2; preserves s0 */
    li      t1, 28
1:  add     a3, s0, t1
    add     a4, a2, t1
    lw      a3, 0(a3)
    lw      a4, 0(a4)
    bltu    a3, a4, 2f
    bgtu    a3, a4, 3f
    addi    t1, t1, -4
    bgez    t1, 1b
3:  mv      a0, s0
    mv      a1, s0
    j       c3_sub8
2:  ret

    .balign 4
fe_mul_mod_n:
    addi    sp, sp, -64
    sw      ra, 36(sp)
    sw      a0, 40(sp)
    sw      a1, 44(sp)
    sw      a2, 48(sp)
    mv      a3, sp
    li      a4, 9
1:  sw      zero, 0(a3)
    addi    a3, a3, 4
    addi    a4, a4, -1
    bnez    a4, 1b
    li      s1, 8
    sw      s1, 56(sp)

.Lcmn_outer:
    lw      a1, 44(sp)
    lw      s0, 0(a1)
    addi    a1, a1, 4
    sw      a1, 44(sp)
    lw      a2, 48(sp)
    mv      a0, sp
    li      t0, 0
    li      t2, 8
.Lcmn_mul:
    lw      a4, 0(a2)
    lw      a3, 0(a0)
    mul     a5, s0, a4
    mulhu   a4, s0, a4
    add     a3, a3, a5
    sltu    a5, a3, a5
    add     a3, a3, t0
    sw      a3, 0(a0)
    sltu    t0, a3, t0
    add     t0, t0, a4
    add     t0, t0, a5
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    t2, t2, -1
    bnez    t2, .Lcmn_mul

    lw      a3, 32(sp)
    add     a3, a3, t0
    sltu    t1, a3, t0
    sw      a3, 32(sp)

    /* Generic 8-limb CIOS reduction mod N: m = t[0] * N0INV_N */
    la      a1, const_N
    lw      a3, 0(sp)
    la      a4, const_N0INV_N
    lw      a4, 0(a4)
    mul     s0, a3, a4
    lw      a4, 0(a1)
    mul     a5, s0, a4
    mulhu   t0, s0, a4
    add     a3, a3, a5
    sltu    a5, a3, a5
    add     t0, t0, a5
    mv      a0, sp
    addi    a1, a1, 4
    li      t2, 7
.Lcmn_red:
    lw      a4, 0(a1)
    lw      a3, 4(a0)
    mul     a5, s0, a4
    mulhu   a4, s0, a4
    add     a3, a3, a5
    sltu    a5, a3, a5
    add     a3, a3, t0
    sw      a3, 0(a0)
    sltu    t0, a3, t0
    add     t0, t0, a4
    add     t0, t0, a5
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    t2, t2, -1
    bnez    t2, .Lcmn_red

    lw      a3, 32(sp)
    add     a3, a3, t0
    sw      a3, 28(sp)
    sltu    t0, a3, t0
    add     t0, t0, t1
    sw      t0, 32(sp)

    lw      s1, 56(sp)
    addi    s1, s1, -1
    sw      s1, 56(sp)
    bnez    s1, .Lcmn_outer

    lw      a3, 32(sp)
    mv      s0, sp
    la      a2, const_N
    bnez    a3, 1f
    jal     ra, c3_red_once
    j       2f
1:  mv      a0, sp
    mv      a1, sp
    jal     ra, c3_sub8
2:  lw      a0, 40(sp)
    mv      a1, sp
    li      a2, 8
    jal     ra, c3_copy_w
    lw      ra, 36(sp)
    addi    sp, sp, 64
    ret

/* ============================================================================
 * Unified E8 vt_dynde: inv_var_unified(a0=out[8], a1=in[8], a2=mod_sel)
 *   mod_sel == 0: out = in^(-1) * R mod P256_N (Montgomery form mod N!)
 *   mod_sel == 1: out = d in [0, P256_P), returns a0 = batches in [17..20]
 *   Stack frame: 288 B (all offsets avoid %32 == 20: 208, 216, 220..268!)
 * ============================================================================ */
    .balign 4
inv_var_unified:
    addi    sp, sp, -288
    sw      ra, 208(sp)
    sw      a0, 216(sp)
    sw      a2, 268(sp)         /* mod_sel: 0=N, 1=P */
    la      a3, const_N
    beqz    a2, 1f
    la      a3, const_P
1:  sw      a3, 264(sp)         /* mod_ptr */

    mv      a0, sp
    li      a2, 8
    jal     ra, c3_copy_w
    sw      zero, 32(sp)        /* g[8] = 0 */

    addi    a0, sp, 36
    lw      a1, 264(sp)         /* f = const_N or const_P */
    li      a2, 8
    jal     ra, c3_copy_w
    sw      zero, 68(sp)        /* f[8] = 0 */

    addi    a3, sp, 36
    sw      a3, 224(sp)         /* pf_cur */
    addi    a3, sp, 72
    sw      a3, 228(sp)         /* pf_alt */
    addi    a3, sp, 108
    sw      a3, 232(sp)         /* pd_cur */
    addi    a3, sp, 140
    sw      a3, 236(sp)         /* pd_alt */

    li      a3, -1
    sw      a3, 220(sp)         /* eta = -1 */
    li      a3, 8
    sw      a3, 240(sp)         /* n_fg = 8 */
    sw      zero, 248(sp)       /* batches = 0 */
    li      a3, 1
    sw      a3, 260(sp)         /* n_de = 1 */

.Liv_loop:
    lw      a0, 220(sp)
    lw      a3, 224(sp)
    lw      a1, 0(a3)
    lw      a2, 0(sp)
    jal     ra, divsteps_30_vt
    sw      a0, 220(sp)
    sw      t0, 252(sp)
    sw      t1, 256(sp)

    lw      a0, 228(sp)
    lw      a1, 224(sp)
    mv      a2, sp
    lw      t1, 240(sp)
    jal     ra, iv_update_fg

    mv      x26, s0
    mv      x27, s1
    lw      s0, 252(sp)
    lw      s1, 256(sp)
    mv      a0, sp
    lw      a1, 224(sp)
    mv      a2, sp
    lw      t1, 240(sp)
    jal     ra, iv_update_fg
    bnez    a4, .Liv_gnz
    lw      a2, 240(sp)
    mv      a3, sp
1:  lw      a5, 0(a3)
    or      a4, a4, a5
    addi    a3, a3, 4
    addi    a2, a2, -1
    bnez    a2, 1b
.Liv_gnz:
    lw      a1, 224(sp)
    lw      a2, 228(sp)
    sw      a2, 224(sp)
    sw      a1, 228(sp)

    lw      a3, 248(sp)
    addi    a3, a3, 1
    sw      a3, 248(sp)

    mv      s0, x26
    mv      s1, x27
    mv      x27, a4

    li      a4, 1
    bne     a3, a4, .Liv_not_b1
    lw      a0, 236(sp)
    sw      s1, 0(a0)
    beqz    x27, .Liv_unred_early_done
    lw      a1, 256(sp)
    sw      a1, 172(sp)
    lw      a1, 232(sp)
    sw      a0, 232(sp)
    sw      a1, 236(sp)
    j       .Liv_trim_fg

.Liv_not_b1:
    lw      t1, 260(sp)
    beqz    t1, .Liv_mod_de

    lw      a0, 236(sp)
    lw      a1, 232(sp)
    addi    a2, sp, 172
    jal     ra, de_update_unred
    beqz    x27, .Liv_unred_early_done
    srai    a5, a5, 31
    xor     x27, a4, a5

    lw      s0, 252(sp)
    lw      s1, 256(sp)
    addi    a0, sp, 172
    lw      a1, 232(sp)
    addi    a2, sp, 172
    lw      t1, 260(sp)
    jal     ra, de_update_unred
    srai    a5, a5, 31
    xor     a4, a4, a5
    or      x27, x27, a4

    lw      a1, 232(sp)
    lw      a2, 236(sp)
    sw      a2, 232(sp)
    sw      a1, 236(sp)

    beqz    x27, .Liv_trim_fg
    lw      t0, 260(sp)
    addi    t0, t0, 1
    li      a3, 7
    blt     t0, a3, .Liv_store_nde

    lw      a0, 232(sp)
    li      a1, 7
    lw      a2, 264(sp)
    jal     ra, promote_signed_to_mod
    addi    a0, sp, 172
    li      a1, 7
    lw      a2, 264(sp)
    jal     ra, promote_signed_to_mod
    li      t0, 0
.Liv_store_nde:
    sw      t0, 260(sp)
    j       .Liv_trim_fg

.Liv_mod_de:
    lw      a0, 236(sp)
    lw      a1, 232(sp)
    addi    a2, sp, 172
    lw      t2, 268(sp)
    jal     ra, iv_update_de
    beqz    x27, .Liv_mod_early_done

    lw      s0, 252(sp)
    lw      s1, 256(sp)
    addi    a0, sp, 172
    lw      a1, 232(sp)
    addi    a2, sp, 172
    lw      t2, 268(sp)
    jal     ra, iv_update_de

    lw      a1, 232(sp)
    lw      a2, 236(sp)
    sw      a2, 232(sp)
    sw      a1, 236(sp)

.Liv_trim_fg:
    lw      t0, 240(sp)
    lw      a1, 224(sp)
.Liv_trim:
    li      a3, 1
    ble     t0, a3, .Liv_trim_done
    slli    a2, t0, 2
    add     a3, a1, a2
    lw      a4, 0(a3)
    lw      a5, -4(a3)
    srai    t1, a5, 31
    bne     a4, t1, .Liv_trim_done
    srai    t1, a5, 15
    srai    t1, t1, 15
    bne     a4, t1, .Liv_trim_done
    add     a3, sp, a2
    lw      a4, 0(a3)
    lw      a5, -4(a3)
    srai    t1, a5, 31
    bne     a4, t1, .Liv_trim_done
    srai    t1, a5, 15
    srai    t1, t1, 15
    bne     a4, t1, .Liv_trim_done
    addi    t0, t0, -1
    j       .Liv_trim
.Liv_trim_done:
    sw      t0, 240(sp)
    j       .Liv_loop

.Liv_unred_early_done:
    lw      a0, 236(sp)
    lw      a1, 260(sp)
    addi    a1, a1, 1
    lw      a2, 264(sp)
    jal     ra, promote_signed_to_mod
    lw      a0, 236(sp)
    j       .Liv_sign_and_scale

.Liv_mod_early_done:
    lw      s0, 236(sp)
    lw      a2, 264(sp)
    jal     ra, c3_red_once
    mv      a0, s0

.Liv_sign_and_scale:
    mv      s0, a0
    lw      a3, 224(sp)
    lw      a3, 0(a3)
    bgez    a3, .Liv_shift_to_20
    mv      a0, s0
    lw      a1, 264(sp)
    mv      a2, s0
    jal     ra, c3_sub8

.Liv_shift_to_20:
    /* Shift d left by 30 mod M until batches == 20 (avg 1.8 shifts, saves 96B rodata on C3 & C0!) */
    lw      t0, 248(sp)
    li      a3, 20
    bge     t0, a3, .Liv_finish_scale
    sub     s1, a3, t0
.Liv_sh30:
    mv      a0, s0
    lw      t2, 268(sp)
    jal     ra, shift_left_30_mod
    addi    s1, s1, -1
    bnez    s1, .Liv_sh30
    lw      a2, 264(sp)
    jal     ra, c3_red_once

.Liv_finish_scale:
    lw      a3, 268(sp)
    bnez    a3, .Liv_ret_mod_p
    /* mod N: multiply by const_INV2_N_R2_20 -> s^(-1) * R mod N! */
    lw      a0, 216(sp)
    mv      a1, s0
    la      a2, const_INV2_N_R2_20
    jal     ra, fe_mul_mod_n
    j       .Liv_exit

.Liv_ret_mod_p:
    /* mod P: copy d (strictly in [0, P), scaled by 2^600!) -> out */
    lw      a0, 216(sp)
    mv      a1, s0
    li      a2, 8
    jal     ra, c3_copy_w
.Liv_exit:
    lw      ra, 208(sp)
    addi    sp, sp, 288
    ret

#ifndef USE_E12_DIVSTEPS
/* 0-mul branching 1-bit divsteps_30_vt (~1,000 cyc/batch, 116 B!) */
    .balign 4
divsteps_30_vt:
    li      s0, 1
    li      s1, 0
    li      t0, 0
    li      t1, 1
    li      t2, 30
    .balign 4
.Ldv_lp:
    andi    a3, a2, 1
    beqz    a3, .Ldv_even
    bltz    a0, .Ldv_swap
.Ldv_odd_pos:
    add     a2, a2, a1
    srli    a2, a2, 1
    add     t0, t0, s0
    add     t1, t1, s1
    slli    s0, s0, 1
    slli    s1, s1, 1
    addi    a0, a0, -1
    addi    t2, t2, -1
    bnez    t2, .Ldv_lp
    ret
    .balign 4
.Ldv_even:
    srli    a2, a2, 1
    slli    s0, s0, 1
    slli    s1, s1, 1
    addi    a0, a0, -1
    addi    t2, t2, -1
    beqz    t2, .Ldv_ret
    andi    a3, a2, 1
    beqz    a3, .Ldv_even
    bltz    a0, .Ldv_swap
    j       .Ldv_odd_pos
.Ldv_ret:
    ret
    .balign 4
.Ldv_swap:
    not     a0, a0
    addi    a0, a0, -1
    mv      a4, a2
    sub     a2, a2, a1
    mv      a1, a4
    srli    a2, a2, 1
    sub     a4, t0, s0
    slli    s0, t0, 1
    mv      t0, a4
    sub     a5, t1, s1
    slli    s1, t1, 1
    mv      t1, a5
    addi    t2, t2, -1
    bnez    t2, .Ldv_lp
    ret
#endif /* USE_E12_DIVSTEPS */

    .balign 4
de_update_unred:
    li      t0, 0
    addi    t1, t1, -1
    .balign 4
.Ldu_lp:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    .option norvc
    beqz    t1, .Ldu_last_h
    .option rvc
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
.Ldu_join:
    add     a5, a5, a3
    add     gp, gp, tp
    sltu    a3, a5, a3
    add     a5, a5, t0
    sw      a5, 0(a0)
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    .option norvc
    addi    t1, t1, -1
    .option rvc
    bgez    t1, .Ldu_lp
    sw      t0, 0(a0)
    mv      a4, t0
    ret
.Ldu_last_h:
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    j       .Ldu_join

/* promote_signed_to_mod(a0=ptr, a1=n_limbs, a2=mod_ptr) */
    .balign 4
promote_signed_to_mod:
    slli    a3, a1, 2
    add     a4, a0, a3
    lw      a5, -4(a4)
    srai    a5, a5, 31
    li      t0, 8
    sub     t0, t0, a1
    beqz    t0, 2f
1:  sw      a5, 0(a4)
    addi    a4, a4, 4
    addi    t0, t0, -1
    bnez    t0, 1b
2:  beqz    a5, 3f
    li      t0, 0
    li      t1, 8
4:  lw      a3, 0(a0)
    lw      a4, 0(a2)
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, a5
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    t1, t1, -1
    bnez    t1, 4b
3:  ret

    .balign 4
iv_update_fg:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     t2, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     t2, t2, a3
    addi    a1, a1, 4
    sltu    a3, t2, a3
    addi    a2, a2, 4
    addi    t1, t1, -1
    add     t0, gp, tp
    .option norvc
    add     t0, t0, a3
    .option rvc
    beqz    t1, .Livfg_last_limb
    .balign 4
.Livfg_loop:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    addi    a1, a1, 4
    sltu    a3, a5, a3
    add     a5, a5, t0
    addi    a2, a2, 4
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     gp, gp, tp
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    srli    t2, t2, 15
    srli    t2, t2, 15
    slli    a3, a5, 2
    or      t2, t2, a3
    sw      t2, 0(a0)
    mv      t2, a5
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Livfg_loop
.Livfg_last_limb:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    add     a5, a5, a3
    sltu    a3, a5, a3
    add     a5, a5, t0
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     gp, gp, tp
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    srli    t2, t2, 15
    srli    t2, t2, 15
    slli    a3, a5, 2
    or      t2, t2, a3
    sw      t2, 0(a0)
    srli    a5, a5, 15
    srli    a5, a5, 15
    .option norvc
    slli    t0, t0, 2
    .option rvc
    or      a5, a5, t0
    sw      a5, 4(a0)
    mv      a4, a5
    ret

/* Compact 1x-looped iv_update_de(a0=dst, a1=src1, a2=src2, t2=mod_sel) */
    .balign 4
iv_update_de:
    li      t0, 0
    li      t1, 8
.Liv_mac1:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    add     gp, gp, tp
    sltu    a3, a5, a3
    add     a5, a5, t0
    sw      a5, 0(a0)
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Liv_mac1
    addi    a0, a0, -32
    bnez    t2, .Liv_do_p_fold
    jal     x26, .Liv_n_fold
    la      a2, const_N
    jal     x26, .Liv_fold1
    ret
.Liv_do_p_fold:
    jal     x26, .Liv_p_fold
    la      a2, const_P
    jal     x26, .Liv_fold1
    ret

/* Compact looped .Liv_n_fold: fold signed t0 * (2^256 - N) into 0..28(a0), new t0 in {-1,0,1} */
    .balign 4
.Liv_n_fold:
    la      a1, const_KN
    mv      a2, a0
    li      t1, 0
    li      a3, 4
1:  lw      a4, 0(a1)
    mul     a5, t0, a4
    mulhsu  gp, t0, a4
    srai    tp, t1, 31
    lw      a4, 0(a2)
    add     a4, a4, a5
    sltu    a5, a4, a5
    add     a4, a4, t1
    sw      a4, 0(a2)
    sltu    t1, a4, t1
    add     t1, t1, tp
    add     t1, t1, gp
    add     t1, t1, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    /* Limbs 4, 5: + t1 only */
    li      a3, 2
2:  srai    tp, t1, 31
    lw      a4, 0(a2)
    add     a4, a4, t1
    sltu    t1, a4, t1
    add     t1, t1, tp
    sw      a4, 0(a2)
    addi    a2, a2, 4
    addi    a3, a3, -1
    bnez    a3, 2b
    /* Limb 6: + t1 - t0; Limb 7: + t1 + t0 */
    neg     a5, t0
    srai    tp, a5, 31
    srai    gp, t1, 31
    lw      a4, 0(a2)
    add     a4, a4, t1
    sltu    t1, a4, t1
    add     t1, t1, gp
    add     a4, a4, a5
    sltu    a5, a4, a5
    add     t1, t1, tp
    add     t1, t1, a5
    sw      a4, 0(a2)
    srai    gp, t0, 31
    srai    tp, t1, 31
    lw      a4, 4(a2)
    add     a4, a4, t1
    sltu    t1, a4, t1
    add     t1, t1, tp
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     t1, t1, gp
    add     t0, t1, a5
    sw      a4, 4(a2)
    jr      x26

/* Compact 0-mul .Liv_p_fold: fold signed t0 * (1 - 2^96 - 2^192 + 2^224) into 0..28(a0) (~84 B vs 168 B!) */
    .balign 4
.Liv_p_fold:
    /* Use 8-limb loop with tiny mask: +t0 on k in {0,7} (0x81), -t0 on k in {3,6} (0x48)! */
    mv      a2, a0
    li      t1, 0               /* signed carry */
    li      gp, 0x81            /* +t0 mask */
    li      tp, 0x48            /* -t0 mask */
    li      a3, 8
1:  li      a5, 0
    andi    a4, gp, 1
    beqz    a4, 2f
    mv      a5, t0
2:  andi    a4, tp, 1
    beqz    a4, 3f
    neg     a5, t0
3:  srai    a1, t1, 31
    lw      a4, 0(a2)
    add     a4, a4, t1
    sltu    t1, a4, t1
    add     t1, t1, a1
    srai    a1, a5, 31
    add     a4, a4, a5
    sltu    a5, a4, a5
    add     t1, t1, a1
    add     t1, t1, a5
    sw      a4, 0(a2)
    srli    gp, gp, 1
    srli    tp, tp, 1
    addi    a2, a2, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    mv      t0, t1
    jr      x26

/* .Liv_fold1(a0=ptr, a2=mod_ptr, t0 in {-1, 0, +1}) */
    .balign 4
.Liv_fold1:
    beqz    t0, .Liv_f1_done
    mv      a1, a0
    li      t1, 0
    li      a3, 8
    bgtz    t0, .Liv_f1_pos
1:  lw      a4, 0(a1)
    lw      a5, 0(a2)
    add     a5, a5, t1
    sltu    gp, a5, t1
    add     a4, a4, a5
    sltu    t1, a4, a5
    sw      a4, 0(a1)
    add     t1, t1, gp
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    jr      x26
.Liv_f1_pos:
1:  lw      a4, 0(a1)
    lw      a5, 0(a2)
    sltu    gp, a4, t1
    sub     a4, a4, t1
    sltu    t1, a4, a5
    sub     a4, a4, a5
    sw      a4, 0(a1)
    add     t1, t1, gp
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a3, a3, -1
    bnez    a3, 1b
.Liv_f1_done:
    jr      x26

/* shift_left_30_mod(a0=ptr, t2=mod_sel) */
    .balign 4
shift_left_30_mod:
    lw      a5, 28(a0)
    srli    t0, a5, 2
    li      t1, 28
1:  add     a3, a0, t1
    lw      a5, 0(a3)
    slli    a5, a5, 15
    slli    a5, a5, 15
    lw      a4, -4(a3)
    srli    a4, a4, 2
    or      a5, a5, a4
    sw      a5, 0(a3)
    addi    t1, t1, -4
    bnez    t1, 1b
    lw      a4, 0(a0)
    slli    a4, a4, 15
    slli    a4, a4, 15
    sw      a4, 0(a0)
    bnez    t2, 2f
    jal     x26, .Liv_n_fold
    la      a2, const_N
    jal     x26, .Liv_fold1
    ret
2:  jal     x26, .Liv_p_fold
    la      a2, const_P
    jal     x26, .Liv_fold1
    ret

/* ============================================================================
 * Compact Looped fe_mul_2c_slave / fe_mul_2c_nodisp_slave for Core 3 (DIST_FIFO = x17)
 *   Protocol 100% identical to p256_dist_mul.inc fe_mul_2c_slave (streams P_hi[0..12] -> x17)!
 *   Size: ~460 B (saves ~660 B vs unrolled 1,120 B, < 80 cyc extra -> 0 wall-clock loss behind C2!)
 * ============================================================================ */
#ifdef NEED_COMPACT_MUL2C_SLAVE
#include "p256_mega_mul_slave.inc"
#endif /* NEED_COMPACT_MUL2C_SLAVE */

#endif /* P256_MEGA_INV_C3_INC */
