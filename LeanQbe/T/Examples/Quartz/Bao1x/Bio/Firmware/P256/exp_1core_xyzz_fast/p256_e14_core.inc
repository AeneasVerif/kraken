/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) Spin-off E14 Core Library
 * Ultra-Compact High-Speed 1-FIFO (x16) Lazy Montgomery Field + SafeGCD
 *
 * Exclusively uses x16 for field ops (plus optional x18 in fe_mul when E14_MUL_USE_X18
 * is defined). SafeGCD touches ZERO FIFOs and uses ZERO callee stack!
 *
 * Multiplier modes (all 1-FIFO x16, lazy [0, 2^256), preserves a0, alias-safe):
 *   E14_MUL_SEP_1X    - Separate-Pass 1x looped CIOS (0 zero-fill! 608 B, 3,531 cyc)
 *   E14_MUL_SH_4X_NP  - Shared-Pass 4x looped CIOS w/ direct pop + ldnext (~710 B, ~3,310 cyc)
 *   E14_MUL_SH_4X     - Shared-Pass peeled j=0 + 4x CIOS w/ direct pop + ldnext (~810 B, ~3,240 cyc)
 *   E14_MUL_SEP_4X_NP - Separate-Pass 4x looped CIOS (0 zero-fill! 1,176 B, 3,285 cyc)
 *   E14_MUL_SEP_4X    - Separate-Pass peeled j=0 + 4x CIOS (0 zero-fill! 1,300 B, 3,161 cyc)
 *   (default)         - Same as E14_MUL_SEP_4X
 *
 * Other knobs:
 *   E14_MUL_USE_X18   - stash [A_ptr, 0, out_ptr, ra] in x18 -> 0 B stack for fe_mul!
 *   E14_FAST_ADD      - register-resident fe_add (188 B, 426 cyc) vs compact 1-FIFO (64 B, 626 cyc)
 *   E14_FAST_SUB      - register-resident fe_sub (260 B, 426 cyc) vs compact 1-FIFO (98 B, 700 cyc)
 *   E14_INCLUDE_SUB2U - include single-pass fe_sub_2u(out, r2, Hcub_or_0, u2) (~70 B, saves ~90k cyc!)
 *   E14_TINY_CNEG     - compact 56 B looped fe_cneg_p vs 84 B unrolled (191 cyc)
 *   E14_SG_NOSWAR     - 112 B non-SWAR divsteps_n vs 172 B SWAR
 *   E14_SG_INLINE_MAC - inline MAC in sg_update_fg / .Le14_de_mac
 *   E14_SG_FAST_PFOLD - unrolled sparse P/N fold in SafeGCD
 *   E14_NEED_MOD_N    - include sg_update_de_n, csub_n, cneg_n, fe_mac_mod_n
 */

#ifndef E14_SAFEGCD_ONLY
/* ============================================================================
 * Shared lazy add-fold helper (.Llazy_fold_add_reg): 72 B, 0 B stack, 0-mis32
 * ============================================================================ */
    .balign 4
.Llazy_fold_add_reg:
    .option rvc
    add     s0, s0, a5
    sw      s0,  0(a0)
    .option norvc
    sltu    a4, s0, a5
    .option rvc
    add     s1, s1, a4
    sw      s1,  4(a0)
    .option norvc
    sltu    a4, s1, a4
    add     gp, gp, a4
    sltu    a4, gp, a4
    sub     a4, a5, a4
    sw      gp,  8(a0)
    sub     a3, tp, a4
    sltu    a4, tp, a4
    sw      a3, 12(a0)
    sub     a3, x26, a4
    sltu    a4, x26, a4
    sw      a3, 16(a0)
    sub     a3, x27, a4
    sltu    a4, x27, a4
    .option rvc
    sw      a3, 20(a0)
    add     a4, a5, a4
    .option norvc
    sub     a3, a1, a4
    sltu    a4, a1, a4
    sw      a3, 24(a0)
    sub     a5, a5, a4
    .option rvc
    add     a2, a2, a5
    sw      a2, 28(a0)
    .option norvc
    ret
    .option rvc

#ifdef E14_FAST_SUB
    .balign 4
.Llazy_fold_sub_reg:
    .option norvc
    sltu    a4, s0, a5
    .option rvc
    sub     s0, s0, a5
    sw      s0,  0(a0)
    .option norvc
    sltu    a3, s1, a4
    .option rvc
    sub     s1, s1, a4
    sw      s1,  4(a0)
    .option norvc
    sltu    a4, gp, a3
    sub     gp, gp, a3
    sub     a4, a5, a4
    sw      gp,  8(a0)
    add     a3, tp, a4
    sltu    a4, a3, a4
    sw      a3, 12(a0)
    add     a3, x26, a4
    sltu    a4, a3, a4
    sw      a3, 16(a0)
    add     a3, x27, a4
    sltu    a4, a3, a4
    .option rvc
    sw      a3, 20(a0)
    add     a4, a5, a4
    .option norvc
    add     a3, a1, a4
    sltu    a4, a3, a4
    sw      a3, 24(a0)
    sub     a4, a4, a5
    .option rvc
    add     a2, a2, a4
    sw      a2, 28(a0)
    .option norvc
    ret
    .option rvc
#endif

/* ============================================================================
 * Separate-Pass 1-FIFO (x16) 2x(4-Limb CIOS) Lazy Montgomery Multiplier
 *   - ZERO x16 zero-fill & ZERO x16 pops on Pass 1! (-165 cyc/mul vs shared-pass!)
 *   - Direct ALU-FIFO pop `add a4, a3, x16` on Pass 2 + paired `c.lw a0, next_off(a2)`!
 *   - Shared 4-limb P-256 MontRed4 with w8_prev in x27 (0 stack via x18 or 12 B stack)!
 * ============================================================================ */
.macro E14_WMAC_A0 ai, w_dst, c_in, c_out
    .option norvc
    mul     a3, \ai, a0
    mulhu   \c_out, \ai, a0
    .option rvc
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    .option rvc
    add     \c_out, \c_out, a5
    add     \c_out, \c_out, a3
.endm

.macro E14_WMAC_LDNEXT ai, w_dst, c_in, c_out, next_off
    .option norvc
    mul     a3, \ai, a0
    mulhu   \c_out, \ai, a0
    .option rvc
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    add     \c_out, \c_out, a5
    .option rvc
    add     \c_out, \c_out, a3
    lw      a0, \next_off(a2)   /* 2B c.lw paired! 0 mis32, 0 BUG2 even on off=20! */
.endm

/* Pass 1 step (a0 ALREADY loaded with b[j]; NO x16 pop!) */
.macro E14_P1_STEP w0, w1, w2, w3, next_off
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0
    mv      x16, a3             /* push S[j] */
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    E14_WMAC_A0 s1, \w1, ra, a4
    E14_WMAC_A0 gp, \w2, a4, ra
    .if \next_off >= 0
    E14_WMAC_LDNEXT tp, \w3, ra, \w0, \next_off
    .else
    E14_WMAC_A0 tp, \w3, ra, \w0
    .endif
.endm

/* Pass 2 step (a0 ALREADY loaded with b[j]; direct ALU-FIFO pop `add a4, a3, x16`!) */
.macro E14_P2_STEP w0, w1, w2, w3, next_off
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x16         /* DIRECT ALU-FIFO POP W[j] + lo! */
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, \w0
    mv      x16, a4             /* push S'[j] */
    .option norvc
    sltu    a3, a4, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    E14_WMAC_A0 s1, \w1, ra, a4
    E14_WMAC_A0 gp, \w2, a4, ra
    .if \next_off >= 0
    E14_WMAC_LDNEXT tp, \w3, ra, \w0, \next_off
    .else
    E14_WMAC_A0 tp, \w3, ra, \w0
    .endif
.endm

.macro E14_P2_SH_STEP next_off
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x16
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, t0
    mv      x16, a4
    .option norvc
    sltu    a3, a4, t0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    .option norvc
    mul     a3, s1, a0
    mulhu   a4, s1, a0
    add     a3, a3, ra
    sltu    a5, a3, ra
    add     t0, t1, a3
    sltu    a3, t0, a3
    .option rvc
    add     a4, a4, a5
    add     a4, a4, a3
    .option norvc
    mul     a3, gp, a0
    mulhu   ra, gp, a0
    add     a3, a3, a4
    sltu    a5, a3, a4
    add     t1, t2, a3
    sltu    a3, t1, a3
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    .option norvc
    mul     a3, tp, a0
    mulhu   a4, tp, a0
    add     a3, a3, ra
    sltu    a5, a3, ra
    add     t2, x26, a3
    sltu    a3, t2, a3
    add     x26, a4, a5
    .if \next_off >= 0
    .option rvc
    add     x26, x26, a3
    lw      a0, \next_off(a2)
    .else
    .option norvc
    add     x26, x26, a3
    .endif
.endm

    .balign 4
fe_sqr:
    .option rvc
    mv      a2, a1
    j       fe_mul
fe_sqr_ip:
    mv      a2, a0
fe_mul_ip:
    mv      a1, a0
fe_mul:
    .option rvc
#ifdef E14_MUL_USE_X18
    mv      x18, a1
    mv      x18, zero
    mv      x18, a0
    mv      x18, ra
#else
    addi    sp, sp, -12
    sw      ra,  0(sp)
    sw      a0,  4(sp)
    sw      a1,  8(sp)
#endif
#if defined(E14_MUL_SH_4X) || defined(E14_MUL_SH_4X_NP) || defined(E14_MUL_SH_2X_J0) || defined(E14_MUL_SH_1X_J0)
    li      a3, 0
    mv      x16, a3
    mv      x16, a3
    mv      x16, a3
    mv      x16, a3
    mv      x16, a3
    mv      x16, a3
    mv      x16, a3
    mv      x16, a3
    li      x27, 0              /* w8_prev = 0 */
    .balign 4
.Le14_sh_pass:
    .option rvc
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    .option norvc
    lw      a0,  0(a2)          /* preload B0 (4B -> 0 c.nop!) */
    lw      gp,  8(a1)
    lw      tp, 12(a1)
#if defined(E14_MUL_SH_2X_J0) || defined(E14_MUL_SH_1X_J0)
    /* Peeled j=0 into (t0, t1, t2, x26) */
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x16
    sltu    a5, a4, a3
    .option rvc
    mv      x16, a4
    add     ra, ra, a5
    .option norvc
    mul     t0, s1, a0
    mulhu   a4, s1, a0
    add     t0, t0, ra
    sltu    a5, t0, ra
    mul     t1, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t1, t1, a4
    .option norvc
    sltu    a5, t1, a4
    mul     t2, tp, a0
    mulhu   x26, tp, a0
    .option rvc
    add     ra, ra, a5
    add     t2, t2, ra
    .option norvc
    sltu    a5, t2, ra
    .option rvc
    add     x26, x26, a5
    lw      a0,  4(a2)
#if defined(E14_MUL_SH_2X_J0)
    li      a1, 4
    j       .Le14_sh2_mid
    .balign 4
.Le14_sh2_lp:
    E14_P2_SH_STEP 4
    .balign 4
.Le14_sh2_mid:
    E14_P2_SH_STEP -1
    .option rvc
    addi    a2, a2, 8
    addi    a1, a1, -1
    .option norvc
    beqz    a1, .Le14_sh_done32
    .option rvc
    lw      a0, 0(a2)
    j       .Le14_sh2_lp
#else
    addi    a2, a2, 4
    li      a1, 7
    .balign 4
.Le14_sh1_lp:
    E14_P2_SH_STEP -1
    .option rvc
    addi    a2, a2, 4
    addi    a1, a1, -1
    .option norvc
    beqz    a1, .Le14_sh_done32
    .option rvc
    lw      a0, 0(a2)
    j       .Le14_sh1_lp
#endif
    .balign 4
.Le14_sh_done32:
    .option norvc
    addi    a2, a2, -32
#elif defined(E14_MUL_SH_4X_NP)
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      a1, 2
    c.nop
    .balign 4
.Le14_sh_4xnp:
    E14_P2_STEP t0,  t1,  t2,  x26,  4
    E14_P2_STEP t1,  t2,  x26, t0,   8
    E14_P2_STEP t2,  x26, t0,  t1,  12
    E14_P2_STEP x26, t0,  t1,  t2,  -1
    .option rvc
    addi    a2, a2, 16
    addi    a1, a1, -1
    .option norvc
    beqz    a1, .Le14_sh_done32
    .option rvc
    lw      a0, 0(a2)
    j       .Le14_sh_4xnp
    .balign 4
.Le14_sh_done32:
    .option norvc
    addi    a2, a2, -32
#else
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x16
    sltu    a5, a4, a3
    .option rvc
    mv      x16, a4
    add     ra, ra, a5
    .option norvc
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    .option rvc
    add     t0, t0, a5
    lw      a0,  4(a2)
    .option norvc
    li      a1, 2
    .balign 4
.Le14_sh_4xp:
    E14_P2_STEP t1,  t2,  x26, t0,   8
    E14_P2_STEP t2,  x26, t0,  t1,  12
    E14_P2_STEP x26, t0,  t1,  t2,  -1
    .option rvc
    addi    a1, a1, -1
    beqz    a1, .Le14_sh_done16
    lw      a0, 16(a2)
    addi    a2, a2, 16
    E14_P2_STEP t0,  t1,  t2,  x26,  4
    .option norvc
    j       .Le14_sh_4xp
    .balign 4
.Le14_sh_done16:
    .option norvc
    addi    a2, a2, -16
#endif
#else
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      a0,  0(a2)          /* preload B0 */
    li      x27, 0              /* w8_prev = 0 */
    .option norvc
    lw      gp,  8(a1)
    lw      tp, 12(a1)

    /* ==================== PASS 1: S = A[0..3] * B[0..7] (0 x16 pops!) ==================== */
#if defined(E14_MUL_SEP_1X)
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      a1, 8
    c.nop
    .balign 4
.Le14_p1_1x:
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, t0
    mv      x16, a3
    .option norvc
    sltu    a5, a3, t0
    add     ra, ra, a5
    mul     a3, s1, a0
    mulhu   a4, s1, a0
    add     a3, a3, ra
    sltu    a5, a3, ra
    add     t0, t1, a3
    sltu    a3, t0, a3
    .option rvc
    add     a4, a4, a5
    add     a4, a4, a3
    .option norvc
    mul     a3, gp, a0
    mulhu   ra, gp, a0
    add     a3, a3, a4
    sltu    a5, a3, a4
    add     t1, t2, a3
    sltu    a3, t1, a3
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    .option norvc
    mul     a3, tp, a0
    mulhu   a4, tp, a0
    add     a3, a3, ra
    sltu    a5, a3, ra
    add     t2, x26, a3
    sltu    a3, t2, a3
    add     x26, a4, a5
    .option rvc
    add     x26, x26, a3
    addi    a2, a2, 4
    addi    a1, a1, -1
    .option norvc
    beqz    a1, .Le14_p1_done
    .option rvc
    lw      a0, 0(a2)
    j       .Le14_p1_1x
    .balign 4
.Le14_p1_done:
    .option norvc
    addi    a2, a2, -32
#elif defined(E14_MUL_SEP_4X_NP)
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      a1, 2
    c.nop
    .balign 4
.Le14_p1_4x:
    E14_P1_STEP t0,  t1,  t2,  x26,  4
    E14_P1_STEP t1,  t2,  x26, t0,   8
    E14_P1_STEP t2,  x26, t0,  t1,  12
    E14_P1_STEP x26, t0,  t1,  t2,  -1
    .option rvc
    addi    a2, a2, 16
    addi    a1, a1, -1
    .option norvc
    beqz    a1, .Le14_p1_done
    .option rvc
    lw      a0, 0(a2)
    j       .Le14_p1_4x
    .balign 4
.Le14_p1_done:
    .option norvc
    addi    a2, a2, -32
#else
    /* Peeled j=0 + 4-step loop (E14_MUL_SEP_4X, default!) */
    mul     x16, s0, a0         /* S[0] DIRECTLY TO x16! */
    mulhu   ra, s0, a0
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    .option rvc
    add     t0, t0, a5
    lw      a0,  4(a2)
    li      a1, 2
    c.nop
    .balign 4
.Le14_p1_lp:
    E14_P1_STEP t1,  t2,  x26, t0,   8
    E14_P1_STEP t2,  x26, t0,  t1,  12
    E14_P1_STEP x26, t0,  t1,  t2,  -1
    .option norvc
    addi    a1, a1, -1
    beqz    a1, .Le14_p1_done
    .option rvc
    lw      a0, 16(a2)
    addi    a2, a2, 16
    E14_P1_STEP t0,  t1,  t2,  x26,  4
    .option norvc
    j       .Le14_p1_lp
    .balign 4
.Le14_p1_done:
    .option norvc
    addi    a2, a2, -16
#endif
#endif /* !SH_4X */

    /* ==================== SHARED 4-LIMB P-256 MONTRED4 ==================== */
    .balign 4
.Le14_mont_red4:
    .option rvc
    mv      s0, x16             /* q0 */
    mv      s1, x16             /* q1 */
    .option norvc
    mv      gp, x16             /* q2 */
    add     tp, s0, x16         /* q3 = S3 + q0 */
    sltu    ra, tp, s0
    /* L4: W0 = S4 + q1 + rc -> x16 */
    add     a3, s1, x16
    sltu    a4, a3, s1
    .option rvc
    add     a3, a3, ra
    mv      x16, a3
    .option norvc
    sltu    ra, a3, ra
    add     ra, ra, a4
    /* L5: W1 = S5 + q2 + rc -> x16 */
    add     a3, gp, x16
    sltu    a4, a3, gp
    .option rvc
    add     a3, a3, ra
    mv      x16, a3
    .option norvc
    sltu    ra, a3, ra
    add     ra, ra, a4
    /* L6: W2 = S6 + q3 + q0 + rc -> x16 */
    add     a3, tp, x16
    sltu    a4, a3, tp
    add     a3, a3, s0
    sltu    a5, a3, s0
    .option rvc
    add     a4, a4, a5
    add     a3, a3, ra
    .option norvc
    sltu    ra, a3, ra
    .option rvc
    mv      x16, a3
    add     ra, ra, a4
    .option norvc
    /* L7: W3 = S7 - q0 + 2^32 + q1 + rc -> x16 (uses a0, preserves x27=w8_prev!) */
    mv      a3, x16
    sub     a0, a3, s0
    sltu    a5, a3, s0
    xori    a5, a5, 1
    add     a0, a0, s1
    sltu    a4, a0, s1
    .option rvc
    add     a5, a5, a4
    add     a0, a0, ra
    .option norvc
    sltu    ra, a0, ra
    not     a3, s1
    .option rvc
    add     ra, ra, a5
    add     ra, ra, x27
    mv      x16, a0
    add     t0, t0, ra
    /* L8: W4 = t0 + rc + ~q1 + q2 + q0 -> x16 */
    .option norvc
    sltu    ra, t0, ra
    add     t0, t0, a3
    sltu    a4, t0, a3
    .option rvc
    add     ra, ra, a4
    add     t0, t0, gp
    .option norvc
    sltu    a4, t0, gp
    .option rvc
    add     ra, ra, a4
    add     t0, t0, s0
    .option norvc
    sltu    a4, t0, s0
    not     a3, gp
    .option rvc
    add     ra, ra, a4
    add     t1, t1, ra
    /* L9: W5 = t1 + rc + ~q2 + q3 + q1 -> x16 */
    .option norvc
    sltu    ra, t1, ra
    .option rvc
    mv      x16, t0
    add     t1, t1, a3
    .option norvc
    sltu    a4, t1, a3
    .option rvc
    add     ra, ra, a4
    add     t1, t1, tp
    .option norvc
    sltu    a4, t1, tp
    .option rvc
    add     ra, ra, a4
    add     t1, t1, s1
    .option norvc
    sltu    a4, t1, s1
    not     a3, tp
    .option rvc
    add     ra, ra, a4
    add     t2, t2, ra
    /* L10: W6 = t2 + rc + ~q3 + q2 -> x16 */
    .option norvc
    sltu    ra, t2, ra
    .option rvc
    mv      x16, t1
    add     t2, t2, a3
    .option norvc
    sltu    a4, t2, a3
    .option rvc
    add     ra, ra, a4
    add     t2, t2, gp
    .option norvc
    sltu    a4, t2, gp
    .option rvc
    add     ra, ra, a4
    add     x26, x26, ra
    /* L11: W7 = x26 + rc + q3 - 1 -> x16, w8/c8 -> x27! */
    .option norvc
    sltu    ra, x26, ra
    .option rvc
    mv      x16, t2
    add     x26, x26, tp
    .option norvc
    sltu    a4, x26, tp
    sltiu   a5, x26, 1
    .option rvc
    add     ra, ra, a4
    addi    x26, x26, -1
    mv      x16, x26
#ifdef E14_MUL_USE_X18
    mv      a1, x18
    .option norvc
    sub     x27, ra, a5
    beqz    a1, .Le14_done
#else
    lw      a1,  8(sp)
    .option norvc
    sub     x27, ra, a5
    beqz    a1, .Le14_done
    .option rvc
    sw      zero, 8(sp)
#endif

#if defined(E14_MUL_SH_4X) || defined(E14_MUL_SH_4X_NP) || defined(E14_MUL_SH_2X_J0) || defined(E14_MUL_SH_1X_J0)
    .option rvc
    addi    a1, a1, 16
    j       .Le14_sh_pass
#else
    /* ==================== PASS 2: S' = W[0..7](x16) + A[4..7]*B[0..7] ==================== */
    .option rvc
    lw      s0, 16(a1)
    lw      s1, 20(a1)          /* 2B c.lw avoids BUG2! */
    lw      a0,  0(a2)
    c.nop
    .option norvc
    lw      gp, 24(a1)
    lw      tp, 28(a1)
#if defined(E14_MUL_SEP_1X)
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      a1, 8
    c.nop
    .balign 4
.Le14_p2_1x:
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x16         /* direct ALU-FIFO pop! */
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, t0
    mv      x16, a4
    .option norvc
    sltu    a3, a4, t0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    .option norvc
    mul     a3, s1, a0
    mulhu   a4, s1, a0
    add     a3, a3, ra
    sltu    a5, a3, ra
    add     t0, t1, a3
    sltu    a3, t0, a3
    .option rvc
    add     a4, a4, a5
    add     a4, a4, a3
    .option norvc
    mul     a3, gp, a0
    mulhu   ra, gp, a0
    add     a3, a3, a4
    sltu    a5, a3, a4
    add     t1, t2, a3
    sltu    a3, t1, a3
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    .option norvc
    mul     a3, tp, a0
    mulhu   a4, tp, a0
    add     a3, a3, ra
    sltu    a5, a3, ra
    add     t2, x26, a3
    sltu    a3, t2, a3
    add     x26, a4, a5
    .option rvc
    add     x26, x26, a3
    addi    a2, a2, 4
    addi    a1, a1, -1
    .option norvc
    beqz    a1, .Le14_mont_red4
    .option rvc
    lw      a0, 0(a2)
    j       .Le14_p2_1x
#elif defined(E14_MUL_SEP_4X_NP)
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      a1, 2
    c.nop
    .balign 4
.Le14_p2_4x:
    E14_P2_STEP t0,  t1,  t2,  x26,  4
    E14_P2_STEP t1,  t2,  x26, t0,   8
    E14_P2_STEP t2,  x26, t0,  t1,  12
    E14_P2_STEP x26, t0,  t1,  t2,  -1
    .option rvc
    addi    a2, a2, 16
    addi    a1, a1, -1
    .option norvc
    beqz    a1, .Le14_mont_red4
    .option rvc
    lw      a0, 0(a2)
    j       .Le14_p2_4x
#else
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x16
    sltu    a5, a4, a3
    .option rvc
    mv      x16, a4
    add     ra, ra, a5
    .option norvc
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    .option rvc
    add     t0, t0, a5
    lw      a0,  4(a2)
    li      a1, 2
    c.nop
    .balign 4
.Le14_p2_lp:
    E14_P2_STEP t1,  t2,  x26, t0,   8
    E14_P2_STEP t2,  x26, t0,  t1,  12
    E14_P2_STEP x26, t0,  t1,  t2,  -1
    .option norvc
    addi    a1, a1, -1
    beqz    a1, .Le14_mont_red4
    .option rvc
    lw      a0, 16(a2)
    addi    a2, a2, 16
    E14_P2_STEP t0,  t1,  t2,  x26,  4
    .option norvc
    j       .Le14_p2_lp
#endif
#endif /* !SH_4X */

    .balign 4
.Le14_done:
    .option rvc
    mv      a5, x27
    mv      s0, x16
    mv      s1, x16
    mv      gp, x16
    mv      tp, x16
    mv      x26, x16
    mv      x27, x16
    mv      a1, x16
    mv      a2, x16
#ifdef E14_MUL_USE_X18
    mv      a0, x18
    mv      ra, x18
    j       .Llazy_fold_add_reg
#else
    lw      ra,  0(sp)
    lw      a0,  4(sp)
    addi    sp, sp, 12
    j       .Llazy_fold_add_reg
#endif

/* ============================================================================
 * Lazy fe_add: compact 1-FIFO (64 B) or E14_FAST_ADD (188 B, 426 cyc)
 * ============================================================================ */
    .balign 4
fe_add:
#ifdef E14_FAST_ADD
    .option rvc
    lw      a3,  0(a1)
    lw      a4,  0(a2)
    .option norvc
    add     s0, a3, a4
    sltu    t0, s0, a4
    .macro E14_ADD_R reg, off
    .option rvc
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    .option norvc
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     \reg, a3, a4
    sltu    t0, \reg, a4
    add     t0, t0, a5
    .endm
    E14_ADD_R s1,   4
    E14_ADD_R gp,   8
    E14_ADD_R tp,  12
    E14_ADD_R x26, 16
    E14_ADD_R x27, 20
    .option rvc
    lw      a3, 24(a1)
    lw      a4, 24(a2)
    .option norvc
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     t1, a3, a4
    sltu    t0, t1, a4
    add     t0, t0, a5
    .option rvc
    lw      a1, 28(a1)
    lw      a2, 28(a2)
    .option norvc
    add     a2, a2, t0
    sltu    a5, a2, t0
    add     a2, a1, a2
    sltu    t0, a2, a1
    .option rvc
    mv      a1, t1
    add     t0, t0, a5
    .option norvc
    add     a4, a2, t0
    sltu    a5, a4, t0
    add     a5, a5, t0
    j       .Llazy_fold_add_reg
#else
    .option rvc
    li      s0, 0
    li      s1, 8
    .balign 4
.Le14_add_lp:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    .option norvc
    add     a4, a4, s0
    sltu    a5, a4, s0
    add     a3, a3, a4
    sltu    s0, a3, a4
    .option rvc
    mv      x16, a3
    add     s0, s0, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    s1, s1, -1
    bnez    s1, .Le14_add_lp
    .option norvc
    add     a4, a3, s0
    sltu    a5, a4, s0
    .option rvc
    add     a5, a5, s0
    mv      s0, x16
    mv      s1, x16
    mv      gp, x16
    mv      tp, x16
    mv      x26, x16
    mv      x27, x16
    mv      a1, x16
    mv      a2, x16
    j       .Llazy_fold_add_reg
#endif

/* ============================================================================
 * Lazy fe_sub & Single-Pass fe_sub_2u(a0=out, a1=r2, a2=Hcub_or_0, a3=u2)
 * ============================================================================ */
    .balign 4
fe_sub:
#ifdef E14_FAST_SUB
    .option rvc
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    .option norvc
    sltu    t0, a3, a4
    sub     s0, a3, a4
    .macro E14_SUB_R reg, off
    .option rvc
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    .option norvc
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     \reg, a3, a4
    add     t0, t0, a5
    .endm
    E14_SUB_R s1,   4
    E14_SUB_R gp,   8
    E14_SUB_R tp,  12
    E14_SUB_R x26, 16
    E14_SUB_R x27, 20
    .option rvc
    lw      a3, 24(a1)
    lw      a4, 24(a2)
    .option norvc
    sltu    t1, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a5, a3, a4
    add     t0, t0, t1
    .option rvc
    lw      a1, 28(a1)
    lw      a2, 28(a2)
    .option norvc
    sltu    a4, a1, t0
    sub     a1, a1, t0
    sltu    t0, a1, a2
    sub     a2, a1, a2
    add     t0, t0, a4
    sltu    a4, a2, t0
    .option rvc
    mv      a1, a5
    add     t0, t0, a4
    mv      a5, t0
    j       .Llazy_fold_sub_reg
#elif defined(E14_SUB_2X)
    /* 0-mis32 2x-loop 1-FIFO (x16) lazy fe_sub (~152 B, ~540 cyc) */
    .option rvc
    li      s0, 0
    li      s1, 4
    .balign 4
.Le14_sub2_lp:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    .option norvc
    sltu    a5, a3, s0
    sub     a3, a3, s0
    sltu    s0, a3, a4
    sub     a3, a3, a4
    .option rvc
    mv      x16, a3
    add     s0, s0, a5
    lw      a3, 4(a1)
    lw      a4, 4(a2)
    .option norvc
    sltu    a5, a3, s0
    sub     a3, a3, s0
    sltu    s0, a3, a4
    sub     a3, a3, a4
    .option rvc
    mv      x16, a3
    add     s0, s0, a5
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    s1, s1, -1
    .option norvc
    bnez    s1, .Le14_sub2_lp
    sltu    a5, a3, s0
    .option rvc
    add     a5, a5, s0
.Le14_sub_fold_x16:
    mv      s0, x16
    mv      s1, x16
    mv      gp, x16
    mv      tp, x16
    mv      x26, x16
    mv      x27, x16
    mv      a1, x16
    mv      a2, x16
    .option norvc
    sltu    a4, s0, a5
    .option rvc
    sub     s0, s0, a5
    sw      s0,  0(a0)
    .option norvc
    sltu    a3, s1, a4
    .option rvc
    sub     s1, s1, a4
    sw      s1,  4(a0)
    .option norvc
    sltu    a4, gp, a3
    sub     gp, gp, a3
    sub     a4, a5, a4
    sw      gp,  8(a0)
    add     a3, tp, a4
    sltu    a4, a3, a4
    sw      a3, 12(a0)
    add     a3, x26, a4
    sltu    a4, a3, a4
    sw      a3, 16(a0)
    add     a3, x27, a4
    sltu    a4, a3, a4
    .option rvc
    sw      a3, 20(a0)
    add     a4, a5, a4
    .option norvc
    add     a3, a1, a4
    sltu    a4, a3, a4
    sw      a3, 24(a0)
    sub     a4, a4, a5
    .option rvc
    add     a2, a2, a4
    sw      a2, 28(a0)
    ret
#else
    .option rvc
    li      s0, 0
    li      s1, 8
.Le14_sub_lp:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    a5, a3, s0
    sub     a3, a3, s0
    sltu    s0, a3, a4
    sub     a3, a3, a4
    mv      x16, a3
    add     s0, s0, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    s1, s1, -1
    bnez    s1, .Le14_sub_lp
    sltu    a5, a3, s0
    add     a5, a5, s0
.Le14_sub_fold_x16:
    mv      a1, a0
    mv      s0, a5
    li      s1, 3
1:  mv      a3, x16
    sltu    a4, a3, s0
    sub     a3, a3, s0
    mv      s0, a4
    sw      a3, 0(a1)
    addi    a1, a1, 4
    addi    s1, s1, -1
    bnez    s1, 1b
    sub     s0, a5, s0
    li      s1, 3
2:  mv      a3, x16
    add     a3, a3, s0
    sltu    s0, a3, s0
    sw      a3, 0(a1)
    addi    a1, a1, 4
    addi    s1, s1, -1
    bnez    s1, 2b
    add     s0, s0, a5
    mv      a3, x16
    add     a3, a3, s0
    sltu    s0, a3, s0
    sw      a3, 0(a1)
    mv      a3, x16
    add     a3, a3, s0
    sub     a3, a3, a5
    sw      a3, 4(a1)
    ret
#endif

#ifdef E14_INCLUDE_SUB2U
/* fe_sub_2u(a0=out, a1=r2, a2=Hcub, a3=u2): out = (r2 - Hcub - 2*u2) mod P256_P!
 *   Replaces 3 fe_sub calls in xyzz_madd in 1 pass (~70 B, saves ~65k cyc!) */
    .balign 4
fe_sub_2u:
    .option rvc
    li      t0, 0
    li      t1, 0
    li      s1, 8
.Ls2u_lp:
    lw      a4, 0(a1)
    lw      a5, 0(a2)
    .option norvc
    sltu    t2, a4, t0
    sub     a4, a4, t0
    sltu    t0, a4, a5
    sub     a4, a4, a5
    .option rvc
    add     t0, t0, t2
    lw      a5, 0(a3)
    .option norvc
    srli    t2, a5, 31
    slli    a5, a5, 1
    or      a5, a5, t1
    sltu    t1, a4, a5
    sub     gp, a4, a5
    .option rvc
    mv      x16, gp
    add     t0, t0, t1
    mv      t1, t2
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a3, a3, 4
    addi    s1, s1, -1
    bnez    s1, .Ls2u_lp
    add     t0, t0, t1
    .option norvc
    sltu    a4, gp, t0
    .option rvc
    add     a5, t0, a4
#ifdef E14_FAST_SUB
    mv      s0, x16
    mv      s1, x16
    mv      gp, x16
    mv      tp, x16
    mv      x26, x16
    mv      x27, x16
    mv      a1, x16
    mv      a2, x16
    j       .Llazy_fold_sub_reg
#else
    j       .Le14_sub_fold_x16
#endif
#endif

/* ============================================================================
 * fe_cneg_p & fe_freeze (or unified cneg_M + csub_M when E14_UNIFIED_MOD defined!)
 * ============================================================================ */
#ifdef E14_UNIFIED_MOD
    .balign 4
fe_cneg_p:
    .option rvc
    neg     s1, a2
    .option norvc
    lui     a2, %hi(const_P)
    addi    a2, a2, %lo(const_P)
    .option rvc
    j       .Lcneg_M
#ifdef E14_NEED_MOD_N
cneg_n:
    .option norvc
    lui     a2, %hi(const_N)
    addi    a2, a2, %lo(const_N)
    .option rvc
#endif
.Lcneg_M:
    mv      a5, a0
    li      s0, 0
    li      t1, 8
1:  lw      a4, 0(a2)
    lw      a3, 0(a1)
    addi    a2, a2, 4
    addi    a1, a1, 4
    sltu    t0, a4, s0
    sub     a4, a4, s0
    sltu    s0, a4, a3
    sub     a4, a4, a3
    add     s0, s0, t0
    xor     a4, a4, a3
    and     a4, a4, s1
    xor     a3, a3, a4
    sw      a3, 0(a5)
    addi    a5, a5, 4
    addi    t1, t1, -1
    bnez    t1, 1b
    ret

    .balign 4
fe_freeze:
    .option rvc
    li      a4, 0
    .option norvc
    lui     a2, %hi(const_P)
    addi    a2, a2, %lo(const_P)
    .option rvc
    j       .Lcsub_M
#ifdef E14_NEED_MOD_N
csub_n:
    .option norvc
    lui     a2, %hi(const_N)
    addi    a2, a2, %lo(const_N)
    .option rvc
#endif
.Lcsub_M:
    mv      t0, a4
    mv      a5, a1
    li      s0, 0
    li      s1, 8
1:  lw      a3, 0(a5)
    lw      a4, 0(a2)
    sltu    gp, a3, s0
    sub     a3, a3, s0
    sltu    s0, a3, a4
    sub     a3, a3, a4
    mv      x16, a3
    add     s0, s0, gp
    addi    a5, a5, 4
    addi    a2, a2, 4
    addi    s1, s1, -1
    bnez    s1, 1b
    sub     s0, t0, s0
    srai    s0, s0, 31
    not     s0, s0
    mv      a5, a0
    li      s1, 8
2:  lw      a3, 0(a1)
    mv      a4, x16
    xor     a4, a4, a3
    and     a4, a4, s0
    xor     a3, a3, a4
    sw      a3, 0(a5)
    addi    a1, a1, 4
    addi    a5, a5, 4
    addi    s1, s1, -1
    bnez    s1, 2b
    ret
#else
    .balign 4
fe_cneg_p:
#ifdef E14_TINY_CNEG
    .option rvc
    neg     a2, a2
    mv      t0, a0
    li      s1, 0x87
    li      s0, 0x40
    li      a5, 0
1:  andi    a3, s1, 1
    neg     a3, a3
    andi    a4, s0, 1
    or      a3, a3, a4
    lw      a4, 0(a1)
    sltu    t1, a3, a5
    sub     a3, a3, a5
    sltu    a5, a3, a4
    sub     a3, a3, a4
    add     a5, a5, t1
    xor     a3, a3, a4
    and     a3, a3, a2
    xor     a4, a4, a3
    sw      a4, 0(t0)
    srli    s0, s0, 1
    addi    a1, a1, 4
    addi    t0, t0, 4
    srli    s1, s1, 1
    bnez    s1, 1b
    ret
#else
    .option norvc
    neg     s0, a2
    .option rvc
    lw      a3,  0(a1)
    xor     a3, a3, s0
    sw      a3,  0(a0)
    lw      a3,  4(a1)
    xor     a3, a3, s0
    sw      a3,  4(a0)
    lw      a3,  8(a1)
    xor     a3, a3, s0
    sw      a3,  8(a0)
    lw      a3, 12(a1)
    xor     a3, a3, s0
    add     a3, a3, a2
    sw      a3, 12(a0)
    lw      a5, 16(a1)
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    xor     a5, a5, s0
    add     a5, a5, a4
    sw      a5, 16(a0)
    lw      a3, 20(a1)
    .option norvc
    sltu    a4, a5, a4
    .option rvc
    xor     a3, a3, s0
    add     a3, a3, a4
    sw      a3, 20(a0)
    lw      a5, 24(a1)
    .option norvc
    sltu    a4, a3, a4
    .option rvc
    add     a4, a4, a2
    xor     a5, a5, s0
    add     a5, a5, a4
    sw      a5, 24(a0)
    .option norvc
    sltu    a4, a5, a4
    .option rvc
    lw      a3, 28(a1)
    sub     a2, a2, a4
    xor     a3, a3, s0
    sub     a3, a3, a2
    sw      a3, 28(a0)
    ret
#endif

/* ============================================================================
 * Compact RVC fe_freeze(a0=out, a1=x): [0, 2^256) -> [0, P), ~72 B, preserves a0!
 * ============================================================================ */
    .balign 4
fe_freeze:
    .option rvc
    mv      a2, a1
    li      t0, 0
    li      s1, 0x87
    li      s0, 0x40
.Lfrz_lp:
    andi    a4, s1, 1
    neg     a4, a4
    andi    a5, s0, 1
    or      a4, a4, a5
    lw      a3, 0(a2)
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    mv      x16, a3
    add     t0, t0, a5
    srli    s0, s0, 1
    addi    a2, a2, 4
    srli    s1, s1, 1
    bnez    s1, .Lfrz_lp
    neg     s0, t0
    mv      a2, a0
    li      s1, 8
.Lfrz_mux:
    lw      a3, 0(a1)
    mv      a4, x16
    xor     a3, a3, a4
    and     a3, a3, s0
    xor     a3, a4, a3
    sw      a3, 0(a2)
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    s1, s1, -1
    bnez    s1, .Lfrz_mux
    ret
#endif /* E14_UNIFIED_MOD */

#endif /* !E14_SAFEGCD_ONLY */

#ifndef E14_FIELD_ONLY
/* ============================================================================
 * Ultra-Compact Fixed-Frame 600-Step CT SafeGCD (0 B stack, 0 FIFOs touched!)
 * ============================================================================ */
#ifdef E14_SG_NOSWAR
    .balign 4
divsteps_n:
    .option rvc
    li      s0, 1
    li      s1, 0
    li      t0, 0
    li      t1, 1
    li      t2, 30
.Lds1_lp:
    slli    a3, a2, 31
    srai    a4, a0, 31
    srai    a3, a3, 31
    and     a4, a4, a3
    xor     a0, a0, a4
    addi    a0, a0, -1
    and     a5, a1, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     gp, a1, a2
    and     gp, gp, a4
    xor     a1, a1, gp
    add     a2, a2, a5
    srai    a2, a2, 1
    and     a5, s0, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     gp, s0, t0
    and     gp, gp, a4
    xor     s0, s0, gp
    add     t0, t0, a5
    slli    s0, s0, 1
    and     a5, s1, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     a3, s1, t1
    and     a3, a3, a4
    xor     s1, s1, a3
    add     t1, t1, a5
    slli    s1, s1, 1
    addi    t2, t2, -1
    bnez    t2, .Lds1_lp
    ret
#else
    .balign 4
divsteps_swar_half:
    .option rvc
    li      s0, 1
    lui     gp, 16
    li      tp, 15
    c.nop
    .balign 4
.Le14_ds1:
    .option norvc
    slli    a3, a2, 31
    srai    a4, a0, 31
    .option rvc
    srai    a3, a3, 31
    and     a4, a4, a3
    xor     a0, a0, a4
    addi    a0, a0, -1
    .option norvc
    and     a5, s0, a3
    .option rvc
    and     a3, a3, a1
    xor     a3, a3, a4
    sub     a3, a3, a4
    xor     a5, a5, a4
    .option norvc
    xor     s1, a1, a2
    .option rvc
    and     s1, s1, a4
    xor     a1, a1, s1
    add     a2, a2, a3
    srai    a2, a2, 1
    .option norvc
    sub     a5, a5, a4
    xor     a3, s0, gp
    .option rvc
    and     a3, a3, a4
    xor     s0, s0, a3
    add     gp, gp, a5
    slli    s0, s0, 1
    .option norvc
    addi    tp, tp, -1
    bnez    tp, .Le14_ds1
    lui     a5, 0x60000
    lui     a4, 6
    add     a3, s0, a4
    .option rvc
    slli    a3, a3, 16
    srli    a3, a3, 16
    sub     a3, a3, a4
    sub     s0, s0, a3
    add     s0, s0, a5
    srli    s0, s0, 16
    sub     s0, s0, a4
    mv      a5, gp
    slli    a5, a5, 16
    srai    a5, a5, 16
    .option norvc
    sub     s1, gp, a5
    .option rvc
    srai    s1, s1, 16
    jr      t2

    .balign 4
divsteps_n:
    .option norvc
    jal     t2, divsteps_swar_half
    .option rvc
    mv      x26, a3
    mv      x27, s0
    mv      t0, a5
    mv      t1, s1
    .option norvc
    jal     t2, divsteps_swar_half
    mul     a4, a3, x26
    mul     gp, s0, t0
    mul     tp, a3, x27
    mul     a1, s0, t1
    .option rvc
    add     a4, a4, gp
    add     tp, tp, a1
    .option norvc
    mul     gp, a5, x27
    mul     t1, s1, t1
    mul     a1, a5, x26
    mul     t0, s1, t0
    .option rvc
    add     t1, t1, gp
    add     t0, t0, a1
    mv      s0, a4
    mv      s1, tp
    ret
#endif

#ifndef E14_SG_INLINE_MAC
.Lsg_mac_step:
    .option rvc
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
.Lsg_mac_acc:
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
    jr      x26
#endif

    .balign 4
sg_update_fg:
    .option rvc
    addi    a1, sp, 36
    mv      a2, sp
    li      t0, 0
#ifdef E14_SG_INLINE_MAC
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     t2, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     t2, t2, a3
    sltu    a3, t2, a3
    add     t0, gp, tp
    add     t0, t0, a3
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t1, t1, -1
    .balign 4
.Le14_fg_lp:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    beqz    t1, .Le14_fg_hi
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    j       .Le14_fg_join
.Le14_fg_hi:
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
.Le14_fg_join:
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
    srli    t2, t2, 16
    srli    t2, t2, 14          /* BLEP-001: avoid srli ..., 30 phantom-x30! */
    slli    a3, a5, 2
    or      t2, t2, a3
    sw      t2, 0(a0)
    mv      t2, a5
    addi    a0, a0, 4
    addi    t1, t1, -1
    bgez    t1, .Le14_fg_lp
    srli    a5, t2, 16
    srli    a5, a5, 14          /* BLEP-001: avoid srli ..., 30 phantom-x30! */
    slli    t0, t0, 2
    or      a5, a5, t0
    sw      a5, 0(a0)
    ret
#else
    jal     x26, .Lsg_mac_step
    mv      t2, a5
    addi    t1, t1, -1
.Le14_fg_lp:
    beqz    t1, .Le14_fg_hi
    jal     x26, .Lsg_mac_step
    j       .Le14_fg_sh
.Le14_fg_hi:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    jal     x26, .Lsg_mac_acc
.Le14_fg_sh:
    addi    t1, t1, -1
    srli    a3, t2, 16
    srli    a3, a3, 14          /* BLEP-001: avoid srli ..., 30 phantom-x30! */
    slli    a4, a5, 2
    or      a3, a3, a4
    sw      a3, 0(a0)
    mv      t2, a5
    addi    a0, a0, 4
    bgez    t1, .Le14_fg_lp
    srli    a5, t2, 16
    srli    a5, a5, 14          /* BLEP-001: avoid srli ..., 30 phantom-x30! */
    slli    a3, t0, 2
    or      a5, a5, a3
    sw      a5, 0(a0)
    ret
#endif

.Le14_de_mac:
    .option rvc
    addi    a1, sp, 108
    addi    a2, sp, 140
    li      t0, 0
    li      t1, 8
    mv      x27, a0
.Le14_dem_lp:
#ifdef E14_SG_INLINE_MAC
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
#else
    jal     x26, .Lsg_mac_step
#endif
    sw      a5, 0(x27)
    addi    x27, x27, 4
    addi    t1, t1, -1
    bnez    t1, .Le14_dem_lp
    jr      t2

    .balign 4
sg_update_de_p:
    .option norvc
    jal     t2, .Le14_de_mac
    jal     t2, .Lde_p_fold
    jal     t2, .Lde_p_fold
    .option rvc
    ret

#ifdef E14_SG_FAST_PFOLD
.macro E14_PF_PROP off
    .option rvc
    srai    s0, t1, 31
    lw      a3, \off(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, s0, a4
    sw      a3, \off(a0)
.endm

    .balign 4
.Lde_p_fold:
    .option rvc
    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    lw      a3, 0(a0)
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, gp, a4
    sw      a3, 0(a0)
    E14_PF_PROP 4
    E14_PF_PROP 8
    srai    s0, t1, 31
    lw      a3, 12(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, s0, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     t1, t1, tp
    add     t1, t1, a4
    sw      a3, 12(a0)
    E14_PF_PROP 16
    E14_PF_PROP 20
    srai    s0, t1, 31
    lw      a3, 24(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, s0, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     t1, t1, tp
    add     t1, t1, a4
    sw      a3, 24(a0)
    srai    s0, t1, 31
    lw      a3, 28(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, s0, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, t1, gp
    sw      a3, 28(a0)
    add     t0, t1, a4
    jr      t2
#else
.Lde_p_fold:
    .option rvc
    li      a1, 0xc9
    li      a2, 0x48
    li      s1, 0
    mv      x26, a0
.Ldpf_l:
    andi    a3, a2, 1
    neg     a3, a3
    xor     a4, t0, a3
    sub     a4, a4, a3
    andi    a3, a1, 1
    neg     a3, a3
    and     a4, a4, a3
    srai    gp, a4, 31
    lw      a3, 0(a0)
    srai    tp, s1, 31
    add     a3, a3, s1
    sltu    x27, a3, s1
    add     s1, tp, x27
    add     a3, a3, a4
    sltu    a4, a3, a4
    add     s1, s1, gp
    add     s1, s1, a4
    sw      a3, 0(a0)
    srli    a2, a2, 1
    addi    a0, a0, 4
    srli    a1, a1, 1
    bnez    a1, .Ldpf_l
    mv      a0, x26
    mv      t0, s1
    jr      t2
#endif

/* ============================================================================
 * Ultra-Compact Mod-N Primitives for Full ECDSA Sign (E14_NEED_MOD_N)
 * ============================================================================ */
#ifdef E14_NEED_MOD_N
    .balign 4
sg_update_de_n:
    .option norvc
    jal     t2, .Le14_de_mac
    jal     t2, .Lde_n_fold
    jal     t2, .Lde_n_fold
    .option rvc
    ret

.Lde_n_fold:
    .option norvc
    lui     a1, %hi(const_KN_lo4)
    addi    a1, a1, %lo(const_KN_lo4)
    .option rvc
    mv      x26, a0
    li      s1, 0
    li      s0, 4
.Ldnf_lo:
    lw      a4, 0(a1)
    mul     a5, t0, a4
    mulhsu  gp, t0, a4
    srai    tp, s1, 31
    lw      a3, 0(a0)
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     a3, a3, s1
    sw      a3, 0(a0)
    sltu    a5, a3, s1
    add     s1, tp, gp
    add     s1, s1, a4
    add     s1, s1, a5
    addi    a1, a1, 4
    addi    a0, a0, 4
    addi    s0, s0, -1
    bnez    s0, .Ldnf_lo
#ifdef E14_SG_FAST_PFOLD
    mv      t1, s1
    .option norvc
    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    .option rvc
    E14_PF_PROP 0
    E14_PF_PROP 4
    .option norvc
    srai    s0, t1, 31
    .option rvc
    lw      a3, 8(a0)
    add     a3, a3, t1
    .option norvc
    sltu    a4, a3, t1
    add     t1, s0, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t1, t1, tp
    add     t1, t1, a4
    sw      a3, 8(a0)
    .option norvc
    srai    s0, t1, 31
    .option rvc
    lw      a3, 12(a0)
    add     a3, a3, t1
    .option norvc
    sltu    a4, a3, t1
    add     t1, s0, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    .option rvc
    add     t1, t1, gp
    sw      a3, 12(a0)
    add     t0, t1, a4
    mv      a0, x26
    jr      t2
#else
    li      a1, 0x0c
    li      a2, 0x04
    j       .Ldpf_l
#endif

#ifndef E14_UNIFIED_MOD
    .balign 4
csub_n:
    .option norvc
    lui     a2, %hi(const_N)
    addi    a2, a2, %lo(const_N)
    .option rvc
    mv      a5, a1
    li      s0, 0
    li      s1, 8
1:  lw      a3, 0(a5)
    lw      t0, 0(a2)
    sltu    gp, a3, s0
    sub     a3, a3, s0
    sltu    s0, a3, t0
    sub     a3, a3, t0
    mv      x16, a3
    add     s0, s0, gp
    addi    a5, a5, 4
    addi    a2, a2, 4
    addi    s1, s1, -1
    bnez    s1, 1b
    sub     s0, a4, s0
    srai    s0, s0, 31
    not     s0, s0
    mv      a5, a0
    li      s1, 8
4:  lw      a3, 0(a1)
    mv      a4, x16
    xor     a4, a4, a3
    and     a4, a4, s0
    xor     a3, a3, a4
    sw      a3, 0(a5)
    addi    a1, a1, 4
    addi    a5, a5, 4
    addi    s1, s1, -1
    bnez    s1, 4b
    ret

    .balign 4
cneg_n:
    .option norvc
    lui     a2, %hi(const_N)
    addi    a2, a2, %lo(const_N)
    .option rvc
    mv      a5, a0
    li      s0, 0
    li      t1, 8
1:  lw      t0, 0(a2)
    lw      a3, 0(a1)
    addi    a2, a2, 4
    addi    a1, a1, 4
    sltu    a4, t0, s0
    sub     t0, t0, s0
    sltu    s0, t0, a3
    sub     t0, t0, a3
    add     s0, s0, a4
    xor     t0, t0, a3
    and     t0, t0, s1
    xor     a3, a3, t0
    sw      a3, 0(a5)
    addi    a5, a5, 4
    addi    t1, t1, -1
    bnez    t1, 1b
    ret
#endif /* !E14_UNIFIED_MOD */

.Lmn_mac8:
    .option rvc
    li      t0, 0
    li      x27, 8
1:  lw      a3, 0(a2)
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
    bnez    x27, 1b
    jr      x26

    .balign 4
fe_mac_mod_n:
    .option rvc
    addi    sp, sp, -64
    sw      a0, 36(sp)
    sw      a2, 40(sp)
    sw      ra, 44(sp)
    .option norvc
    lui     a4, 0xee00c
    addi    a4, a4, -0x3b1
    .option rvc
    sw      a4, 48(sp)
    sw      a1, 60(sp)
    mv      a0, sp
    beqz    a3, 1f
    mv      a1, a3
    jal     ra, copy_w8
    j       2f
1:  jal     ra, zero_w8
2:  sw      zero, 32(sp)
    li      s1, 8
.Lmn_outer:
    lw      a1, 60(sp)
    lw      s0, 0(a1)
    addi    a1, a1, 4
    sw      a1, 60(sp)
    lw      a2, 40(sp)
    mv      a0, sp
    jal     x26, .Lmn_mac8
    lw      gp, 32(sp)
    add     gp, gp, t0
    sltu    t2, gp, t0
    sw      gp, 32(sp)
    lw      a3, 0(sp)
    lw      a4, 48(sp)
    mul     s0, a3, a4
    .option norvc
    lui     a2, %hi(const_N)
    addi    a2, a2, %lo(const_N)
    .option rvc
    mv      a0, sp
    jal     x26, .Lmn_mac8
    lw      gp, 32(sp)
    add     gp, gp, t0
    sltu    a3, gp, t0
    add     t2, t2, a3
    sw      gp, 32(sp)
    mv      a0, sp
    addi    a1, sp, 4
    jal     ra, copy_w8
    sw      t2, 32(sp)
    addi    s1, s1, -1
    bnez    s1, .Lmn_outer
    lw      a0, 36(sp)
    mv      a1, sp
    lw      a4, 32(sp)
    jal     ra, csub_n
    lw      ra, 44(sp)
    addi    sp, sp, 64
    ret
#endif /* E14_NEED_MOD_N */
#endif /* !E14_FIELD_ONLY */
