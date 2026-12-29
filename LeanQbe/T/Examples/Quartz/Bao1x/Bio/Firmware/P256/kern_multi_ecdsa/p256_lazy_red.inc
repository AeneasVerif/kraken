/*
 * Baochip-1x BIO (RV32IMC) Compact Lazy [0, 2^256) Montgomery Field Library for Multi-Core P-256
 *   Built on Workstream A1's proven lazy fold identities (exp_lazy_mont/p256_field_lazy.inc):
 *     - Delta = 2^256 - P256_P = [1, 0, 0, -1, -1, -1, -2, 0]
 *     - Add: h = ((U7 + c) < c), k = c + h -> (U + k * Delta) mod 2^256 in [0, 2^256)
 *     - Sub: z = (U7 < b),       k = b + z -> (U - k * Delta) mod 2^256 in [0, 2^256)
 *     - Mul: .Lmont_red8_lazy -> c8 in {0, 1} -> (U + c8 * Delta) mod 2^256 in [0, 2^256)
 *   Total base (compact lazy add/sub + folds + .Lmont_red8_lazy): ~748 B (-96 B vs strict!)
 *   Optional defines:
 *     FE_LAZY_FAST_ADDSUB - unrolled 290-cyc lazy fe_add & fe_sub (+252 B)
 *     NEED_FE_FREEZE      - canonical fe_freeze(a0=out, a1=x): [0, 2^256) -> [0, P) (88 B, C0 only!)
 *     FE_MUL_4X           - 4x-unrolled peeled fe_mul (596 B, ~3,522 cyc)
 *     FE_MUL_4X_NOPEEL    - 4x-unrolled no-peel fe_mul (520 B, ~3,655 cyc)
 *     (else FE_MUL_2X / FE_MUL_SLIM in p256_multi_common.inc jumps to .Lmont_red8!)
 */

#ifndef P256_LAZY_RED_INC
#define P256_LAZY_RED_INC

/* ============================================================================
 * Shared 0-mis32 lazy fold helpers (.Llazy_fold_add_reg / .Llazy_fold_sub_reg)
 *   Inputs:  U[0..7] in (s0, s1, gp, tp, x26, x27, a1, a2), k in a5 (0..4)
 *   Outputs: stores to 0..28(a0), preserves a0, 0 B stack, returns!
 * ============================================================================ */
#if !defined(FE_MUL_E10_COMPACT) && !defined(FE_MUL_C1C_4X_CR) && !defined(FE_MUL_C1C_2X_J0) && !defined(FE_MUL_C1C_2X_NOJ0)
    .balign 4
.Llazy_fold_add_reg:
    .option rvc
    add     s0, s0, a5
    sw      s0,  0(a0)
    sltu    a4, s0, a5
    add     s1, s1, a4
    sw      s1,  4(a0)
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
    sw      a3, 20(a0)          /* 2B c.sw avoids BUG2 on off=20 */
    add     a4, a5, a4
    sub     a3, a1, a4
    sltu    a4, a1, a4
    sw      a3, 24(a0)
    sub     a5, a5, a4
    add     a2, a2, a5
    sw      a2, 28(a0)
    ret
#endif

    .balign 4
.Llazy_fold_sub_reg:
    .option rvc
    sltu    a4, s0, a5
    sub     s0, s0, a5
    sw      s0,  0(a0)
    sltu    a3, s1, a4
    sub     s1, s1, a4
    sw      s1,  4(a0)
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
    sw      a3, 20(a0)          /* 2B c.sw avoids BUG2 on off=20 */
    add     a4, a5, a4
    add     a3, a1, a4
    sltu    a4, a3, a4
    sw      a3, 24(a0)
    sub     a4, a4, a5
    add     a2, a2, a4
    sw      a2, 28(a0)
    ret

#if !defined(FE_LAZY_FAST_ADD) || !defined(FE_LAZY_FAST_SUB) || defined(NEED_FE_FREEZE)
/* Compact shared 8-limb loader (.Llazy_load8): loads 0..28(a0) into (s0,s1,gp,tp,x26,x27,a1,a2), link t2 */
    .balign 2
.Llazy_load8:
    .option rvc
    lw      s0,  0(a0)
    lw      s1,  4(a0)
    .option norvc
    lw      gp,  8(a0)
    lw      tp, 12(a0)
    .option rvc
    lw      a3, 20(a0)          /* 2B c.lw avoids BUG2 on off=20 */
    mv      x27, a3
    .option norvc
    lw      x26, 16(a0)
    .option rvc
    lw      a1, 24(a0)
    lw      a2, 28(a0)
    jr      t2
#endif

/* ============================================================================
 * fe_add(a0=out, a1=x, a2=y): Lazy [0, 2^256) addition mod P256_P, preserves a0
 * ============================================================================ */
#ifdef FE_LAZY_FAST_ADD
.macro LAZY_ADD_REG reg, off
    .option rvc
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     \reg, a3, a4
    sltu    t0, \reg, a4
    add     t0, t0, a5
.endm

    .balign 4
fe_add:
    .option rvc
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    add     s0, a3, a4
    sltu    t0, s0, a4
    LAZY_ADD_REG s1,   4
    LAZY_ADD_REG gp,   8
    LAZY_ADD_REG tp,  12
    LAZY_ADD_REG x26, 16
    LAZY_ADD_REG x27, 20
    lw      a3, 24(a1)
    lw      a4, 24(a2)
    add     a4, a4, t0
    sltu    t1, a4, t0
    add     a5, a3, a4
    sltu    t0, a5, a4
    add     t0, t0, t1
    lw      a1, 28(a1)
    lw      a2, 28(a2)
    add     a2, a2, t0
    sltu    t1, a2, t0
    add     a2, a1, a2
    sltu    t0, a2, a1
    add     t0, t0, t1
    add     a3, a2, t0
    sltu    a4, a3, t0
    mv      a1, a5
    add     t0, t0, a4
    mv      a5, t0
    j       .Llazy_fold_add_reg
#else
    .balign 2
fe_add:
    .option rvc
    li      t0, 0
#ifdef FE_LAZY_ADD_2X
    li      a4, 4               /* compressed a4 saves 4 B on addi/bnez! */
    .balign 4
.Lla_lp:
    .irp off, 0, 4
    lw      a3, \off(a1)
    lw      a5, \off(a2)
    add     a5, a5, t0
    sltu    s0, a5, t0
    add     a3, a3, a5
    sltu    t0, a3, a5
    sw      a3, \off(a0)
    add     t0, t0, s0
    .endr
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    a0, a0, 8
    addi    a4, a4, -1
    bnez    a4, .Lla_lp
#else
    li      a4, 8
    .balign 2
.Lla_lp:
    lw      a3, 0(a1)
    lw      a5, 0(a2)
    add     a5, a5, t0
    sltu    s0, a5, t0
    add     a3, a3, a5
    sltu    t0, a3, a5
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a0, a0, 4
    addi    a4, a4, -1
    bnez    a4, .Lla_lp
#endif
    addi    a0, a0, -32
    jal     t2, .Llazy_load8
    add     a3, a2, t0
    sltu    a4, a3, t0
    add     a5, t0, a4
    j       .Llazy_fold_add_reg
#endif

/* ============================================================================
 * fe_sub(a0=out, a1=x, a2=y): Lazy [0, 2^256) subtraction mod P256_P, preserves a0
 *   Define FE_LAZY_FAST_SUB for 290-cyc unrolled register-resident fe_sub (+120 B, -64k..-87k cyc!)
 * ============================================================================ */
#ifdef FE_LAZY_FAST_SUB
.macro LAZY_SUB_REG reg, off
    .option rvc
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    sltu    t0, a3, a5
    sub     a3, a3, a5          /* 2B c.sub (a3, a5 both compressed -> saves 16 B!) */
    sltu    a5, a3, a4
    sub     \reg, a3, a4
    add     a5, a5, t0          /* 2B c.add! */
.endm

    .balign 4
fe_sub:
    .option rvc
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    a5, a3, a4
    sub     s0, a3, a4
    LAZY_SUB_REG s1,   4
    LAZY_SUB_REG gp,   8
    LAZY_SUB_REG tp,  12
    LAZY_SUB_REG x26, 16
    LAZY_SUB_REG x27, 20
    lw      a3, 24(a1)
    lw      a4, 24(a2)
    sltu    t0, a3, a5
    sub     a3, a3, a5
    sltu    a5, a3, a4
    sub     a3, a3, a4
    mv      t1, a3
    add     a5, a5, t0
    lw      a1, 28(a1)
    lw      a2, 28(a2)
    sltu    a4, a1, a5
    sub     a1, a1, a5
    sltu    a5, a1, a2
    sub     a2, a1, a2
    add     a5, a5, a4
    sltu    a4, a2, a5
    mv      a1, t1
    add     a5, a5, a4
    j       .Llazy_fold_sub_reg
#else
    .balign 4
fe_sub:
    .option rvc
    li      t0, 0
    li      gp, 8
    .balign 4
.Lls_lp:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    s0, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a0, a0, 4
    addi    gp, gp, -1
    bnez    gp, .Lls_lp
    addi    a0, a0, -32
    jal     t2, .Llazy_load8
    sltu    a4, a2, t0
    add     a5, t0, a4
    j       .Llazy_fold_sub_reg
#endif

/* ============================================================================
 * Fast 0-mis32 1-Pass 0-Mul Montgomery Reduction -> .Llazy_fold_add_reg!
 *   - If FE_LAZY_1FIFO (<x16|x17|x18|x19>) is defined: uses E9's 48 B stack 1-FIFO
 *     pipelined .Lmont_red8_1fifo_mid_lazy + fe_mul_1fifo (3,362 cyc 4x / ~3,520 cyc 2x!)
 *   - Otherwise: 80 B stack .Lmont_red8
 * ============================================================================ */
#if defined(FE_MUL_E10_COMPACT)
#define FE_MUL_FIFO FE_LAZY_1FIFO
#define FE_MUL_CIOS_COMPACT
#include "p256_mul_comba.inc"
#elif defined(FE_MUL_C1C_4X_CR) || defined(FE_MUL_C1C_2X_J0) || defined(FE_MUL_C1C_2X_NOJ0)
/* ============================================================================
 * B1-Opt Ultra-Compact 1-FIFO 2x-Unrolled CIOS Lazy Montgomery Mul (12 B stack!)
 *   - FE_MUL_C1C_2X_J0:   724 B incl. fold_add, 3,495 cyc (-228 B vs E10_cmp!)
 *   - FE_MUL_C1C_2X_NOJ0: 616 B incl. fold_add, ~3,560 cyc (-336 B vs E10_cmp! Ideal for C0!)
 *   Uses ONLY FE_LAZY_1FIFO (x16..x19), 0 std/ext errata, 0 OOB, 0-cyc CT delta.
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
    ret

.macro C1M2_WMAC ai, w_dst, c_in, c_out
    .option norvc
    mul     a3, \ai, x27
    mulhu   \c_out, \ai, x27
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

.macro C1M2_STEP b_off, w0, w1, w2, w3
    .option norvc
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a4, a3, FE_LAZY_1FIFO
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, \w0
    mv      FE_LAZY_1FIFO, a4
    .option norvc
    sltu    a3, a4, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    C1M2_WMAC s1, \w1, ra, a4
    C1M2_WMAC gp, \w2, a4, ra
    C1M2_WMAC tp, \w3, ra, \w0
.endm

    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -12
    sw      ra,  0(sp)
    sw      a0,  4(sp)
    sw      a1,  8(sp)
    li      a3, 0
    mv      FE_LAZY_1FIFO, a3
    mv      FE_LAZY_1FIFO, a3
    mv      FE_LAZY_1FIFO, a3
    mv      FE_LAZY_1FIFO, a3
    mv      FE_LAZY_1FIFO, a3
    mv      FE_LAZY_1FIFO, a3
    mv      FE_LAZY_1FIFO, a3
    mv      FE_LAZY_1FIFO, a3
    li      a0, 0
    .balign 4
.Lc1m2_pass:
    .option rvc
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    .option norvc
    lw      gp,  8(a1)
    lw      tp, 12(a1)
#ifdef FE_MUL_C1C_4X_CR
    lw      x27, 0(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a4, a3, FE_LAZY_1FIFO
    sltu    a5, a4, a3
    .option rvc
    mv      FE_LAZY_1FIFO, a4
    add     ra, ra, a5
    .option norvc
    mul     t1, s1, x27
    mulhu   a4, s1, x27
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, x27
    mulhu   ra, gp, x27
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, x27
    mulhu   t0, tp, x27
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    add     t0, t0, a5
    .option rvc
    li      a1, 2
    c.nop
    .balign 4
.Lc1m2_jloop:
    C1M2_STEP  4, t1,  t2,  x26, t0
    C1M2_STEP  8, t2,  x26, t0,  t1
    C1M2_STEP 12, x26, t0,  t1,  t2
    .option norvc
    addi    a1, a1, -1
    beqz    a1, .Lc1m2_jdone
    C1M2_STEP 16, t0,  t1,  t2,  x26
    .option rvc
    addi    a2, a2, 16
    j       .Lc1m2_jloop
    .balign 4
.Lc1m2_jdone:
    .option norvc
    addi    a2, a2, -16
#elif defined(FE_MUL_C1C_2X_J0)
    lw      x27, 0(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a4, a3, FE_LAZY_1FIFO
    sltu    a5, a4, a3
    .option rvc
    mv      FE_LAZY_1FIFO, a4
    add     ra, ra, a5
    .option norvc
    mul     x26, s1, x27
    mulhu   a4, s1, x27
    add     x26, x26, ra
    sltu    a5, x26, ra
    mul     t0, gp, x27
    mulhu   ra, gp, x27
    .option rvc
    add     a4, a4, a5
    add     t0, t0, a4
    .option norvc
    sltu    a5, t0, a4
    mul     t1, tp, x27
    mulhu   t2, tp, x27
    .option rvc
    add     ra, ra, a5
    add     t1, t1, ra
    .option norvc
    sltu    a5, t1, ra
    add     t2, t2, a5
    .option rvc
    addi    a2, a2, 4
    li      a1, 4
    .balign 4
.Lc1m2_jloop:
    C1M2_STEP  0, x26, t0,  t1,  t2
    .option rvc
    addi    a1, a1, -1
    beqz    a1, .Lc1m2_jdone
    C1M2_STEP  4, t0,  t1,  t2,  x26
    .option rvc
    mv      a3, x26
    mv      x26, t1
    mv      t1, a3
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    addi    a2, a2, 8
    j       .Lc1m2_jloop
    .balign 4
.Lc1m2_jdone:
    .option rvc
    addi    a2, a2, -28
#else
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      a1, 4
    c.nop
    .balign 4
.Lc1m2_jloop:
    C1M2_STEP  0, t0,  t1,  t2,  x26
    C1M2_STEP  4, t1,  t2,  x26, t0
    .option rvc
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    addi    a2, a2, 8
    addi    a1, a1, -1
    bnez    a1, .Lc1m2_jloop
    addi    a2, a2, -32
#endif
    /* Compact RVC 4-Limb P-256 MontRed4 */
    .option rvc
    mv      s0, FE_LAZY_1FIFO
    mv      s1, FE_LAZY_1FIFO
    mv      gp, FE_LAZY_1FIFO
    add     tp, s0, FE_LAZY_1FIFO
    sltu    ra, tp, s0
    add     a3, s1, FE_LAZY_1FIFO
    sltu    a4, a3, s1
    add     a3, a3, ra
    mv      FE_LAZY_1FIFO, a3
    sltu    ra, a3, ra
    add     ra, ra, a4
    add     a3, gp, FE_LAZY_1FIFO
    sltu    a4, a3, gp
    add     a3, a3, ra
    mv      FE_LAZY_1FIFO, a3
    sltu    ra, a3, ra
    add     ra, ra, a4
    add     a3, tp, FE_LAZY_1FIFO
    sltu    a4, a3, tp
    add     a3, a3, s0
    sltu    a5, a3, s0
    add     a4, a4, a5
    add     a3, a3, ra
    sltu    ra, a3, ra
    mv      FE_LAZY_1FIFO, a3
    add     ra, ra, a4
    mv      a3, FE_LAZY_1FIFO
    sub     x27, a3, s0
    sltu    a5, a3, s0
    xori    a5, a5, 1
    add     x27, x27, s1
    sltu    a4, x27, s1
    add     a5, a5, a4
    add     x27, x27, ra
    sltu    ra, x27, ra
    not     a3, s1
    mv      FE_LAZY_1FIFO, x27
    add     ra, ra, a5
    add     ra, ra, a0
    add     t0, t0, ra
    sltu    ra, t0, ra
    add     t0, t0, a3
    sltu    a4, t0, a3
    add     ra, ra, a4
    add     t0, t0, gp
    sltu    a4, t0, gp
    add     ra, ra, a4
    add     t0, t0, s0
    sltu    a4, t0, s0
    not     a3, gp
    mv      FE_LAZY_1FIFO, t0
    add     ra, ra, a4
    add     t1, t1, ra
    sltu    ra, t1, ra
    add     t1, t1, a3
    sltu    a4, t1, a3
    add     ra, ra, a4
    add     t1, t1, tp
    sltu    a4, t1, tp
    add     ra, ra, a4
    add     t1, t1, s1
    sltu    a4, t1, s1
    not     a3, tp
    mv      FE_LAZY_1FIFO, t1
    add     ra, ra, a4
    add     t2, t2, ra
    sltu    ra, t2, ra
    add     t2, t2, a3
    sltu    a4, t2, a3
    add     ra, ra, a4
    add     t2, t2, gp
    sltu    a4, t2, gp
    mv      FE_LAZY_1FIFO, t2
    add     ra, ra, a4
    add     x26, x26, ra
    sltu    ra, x26, ra
    add     x26, x26, tp
    sltu    a4, x26, tp
    sltiu   a5, x26, 1
    add     ra, ra, a4
    addi    x26, x26, -1
    mv      FE_LAZY_1FIFO, x26
    lw      a1,  8(sp)
    sub     a0, ra, a5
    beqz    a1, .Lc1m2_done
    addi    a1, a1, 16
    sw      zero, 8(sp)
    j       .Lc1m2_pass
.Lc1m2_done:
    mv      a5, a0
    mv      s0, FE_LAZY_1FIFO
    mv      s1, FE_LAZY_1FIFO
    mv      gp, FE_LAZY_1FIFO
    mv      tp, FE_LAZY_1FIFO
    mv      x26, FE_LAZY_1FIFO
    mv      x27, FE_LAZY_1FIFO
    mv      a1, FE_LAZY_1FIFO
    mv      a2, FE_LAZY_1FIFO
    lw      ra,  0(sp)
    lw      a0,  4(sp)
    addi    sp, sp, 12
    j       .Llazy_fold_add_reg
#elif defined(FE_MUL_E10_FAST)
#define FE_MUL_FIFO FE_LAZY_1FIFO
#include "p256_mul_comba.inc"
#elif defined(FE_LAZY_1FIFO)
    .balign 4
.Lmont_red8:
    .option rvc
    lw      s0,  0(sp)
    lw      s1,  4(sp)
    lw      gp,  8(sp)
    lw      a3, 12(sp)
    .option norvc
    add     tp, a3, s0
    sltu    t0, tp, s0
    add     x26, s1, FE_LAZY_1FIFO
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    add     t0, t0, a4
    add     x27, gp, FE_LAZY_1FIFO
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4
    add     a1, tp, FE_LAZY_1FIFO
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5
    add     a1, a1, t0
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4
    .option rvc
    mv      a3, FE_LAZY_1FIFO
    c.nop
    .option norvc
    sub     a2, a3, s0
    sltu    a5, a3, s0
    xori    a5, a5, 1
    add     a2, a2, x26
    sltu    a4, a2, x26
    .option rvc
    add     a5, a5, a4
    add     a2, a2, s1
    .option norvc
    sltu    a4, a2, s1
    .option rvc
    add     a5, a5, a4
    add     a2, a2, t0
    .option norvc
    sltu    t0, a2, t0
    add     t0, t0, a5
    /* L8 */
    not     a5, s1
    add     a3, t0, FE_LAZY_1FIFO
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     a3, a3, gp
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     t0, t0, a4
    add     s0, s0, a3
    .option norvc
    sltu    a4, s0, a3
    add     t0, t0, a4
    /* L9 */
    not     a5, gp
    add     a3, t0, FE_LAZY_1FIFO
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     a3, a3, tp
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     t0, t0, a4
    add     s1, s1, a3
    .option norvc
    sltu    a4, s1, a3
    add     t0, t0, a4
    /* L10 */
    not     a5, tp
    add     a3, t0, FE_LAZY_1FIFO
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x26
    .option norvc
    sltu    a4, a3, x26
    .option rvc
    add     t0, t0, a4
    add     gp, gp, a3
    .option norvc
    sltu    a4, gp, a3
    add     t0, t0, a4
    /* L11 */
    not     a5, x26
    add     a3, t0, FE_LAZY_1FIFO
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     tp, tp, a3
    .option norvc
    sltu    a4, tp, a3
    add     t0, t0, a4
    /* L12..L14 */
    not     a5, x27
    .option rvc
    lw      a3, 16(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     x26, x26, a3
    .option norvc
    sltu    a4, x26, a3
    add     t0, t0, a4
    /* L13 */
    not     a5, a1
    .option rvc
    lw      a3, 20(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     x27, x27, a3
    .option norvc
    sltu    a4, x27, a3
    add     t0, t0, a4
    /* L14 */
    not     a5, a2
    .option rvc
    lw      a3, 24(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, a3
    .option norvc
    sltu    a4, a1, a3
    add     t0, t0, a4
    /* L15 */
    add     a3, t2, t0
    sltu    t0, a3, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4
    addi    a2, a2, -1
    .option norvc
    sub     a5, t0, a5
    lw      ra, 32(sp)
    .option rvc
    lw      a0, 36(sp)
    addi    sp, sp, 48
    .option norvc
    j       .Llazy_fold_add_reg
    .option rvc

/* E9 1-FIFO Pipelined fe_mul (48 B stack! 4x = 3,362 cyc, 2x = ~3,520 cyc!) */
.macro L1F_WMAC_A0 ai, w_dst, c_in, c_out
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

.macro L1FC_STEP b_off, w0, w1, w2, w3
    .option norvc
    lw      a0, \b_off(a2)
    mul     a3, s0, a0
    mulhu   x27, s0, a0
    add     a4, a3, FE_LAZY_1FIFO
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, \w0
    mv      FE_LAZY_1FIFO, a4
    .option norvc
    sltu    a3, a4, \w0
    .option rvc
    add     x27, x27, a5
    add     x27, x27, a3
    L1F_WMAC_A0 s1, \w1, x27, a4
    L1F_WMAC_A0 gp, \w2, a4, x27
    L1F_WMAC_A0 tp, \w3, x27, \w0
.endm

    .balign 4
.Lm1fc_4x:
#ifdef FE_MUL_1FIFO_2X
    .option rvc
    li      a1, 2
    .balign 4
1:
    L1FC_STEP 0, t0,  t1,  t2,  x26
    L1FC_STEP 4, t1,  t2,  x26, t0
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    addi    a2, a2, 8
    addi    a1, a1, -1
    bnez    a1, 1b
    ret
#elif defined(FE_MUL_1FIFO_1X)
    .option rvc
    li      a1, 4
    .balign 4
1:
    L1FC_STEP 0, t0, t1, t2, x26
    mv      a3, t0
    mv      t0, t1
    mv      t1, t2
    mv      t2, x26
    mv      x26, a3
    addi    a2, a2, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret
#else
    L1FC_STEP  0, t0,  t1,  t2,  x26
    L1FC_STEP  4, t1,  t2,  x26, t0
    L1FC_STEP  8, t2,  x26, t0,  t1
    L1FC_STEP 12, x26, t0,  t1,  t2
    .option rvc
    addi    a2, a2, 16
    ret
#endif

    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -48
    sw      ra, 32(sp)
    sw      a0, 36(sp)
    sw      a1, 28(sp)
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    .option norvc
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    .option rvc
    mv      FE_LAZY_1FIFO, zero
    mv      FE_LAZY_1FIFO, zero
    mv      FE_LAZY_1FIFO, zero
    mv      FE_LAZY_1FIFO, zero
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    jal     ra, .Lm1fc_4x
    sw      FE_LAZY_1FIFO,  0(sp)
    sw      FE_LAZY_1FIFO,  4(sp)
    sw      FE_LAZY_1FIFO,  8(sp)
    sw      FE_LAZY_1FIFO, 12(sp)
    mv      FE_LAZY_1FIFO, zero
    mv      FE_LAZY_1FIFO, zero
    mv      FE_LAZY_1FIFO, zero
    mv      FE_LAZY_1FIFO, zero
    jal     ra, .Lm1fc_4x
    mv      FE_LAZY_1FIFO, t0
    mv      FE_LAZY_1FIFO, t1
    mv      FE_LAZY_1FIFO, t2
    mv      FE_LAZY_1FIFO, x26
    lw      a3, 28(sp)
    lw      s0, 16(a3)
    lw      s1, 20(a3)
    li      t0, 0
    .option norvc
    lw      gp, 24(a3)
    lw      tp, 28(a3)
    addi    a2, a2, -32
    .option rvc
    li      t1, 0
    li      t2, 0
    li      x26, 0
    jal     ra, .Lm1fc_4x
    jal     ra, .Lm1fc_4x
    sw      t0, 16(sp)
    sw      t1, 20(sp)
    sw      t2, 24(sp)
    mv      t2, x26
    j       .Lmont_red8
#else
/* ============================================================================
 * Fast 0-mis32 1-Pass 0-Mul .Lmont_red8 -> .Llazy_fold_add_reg! (NO-FIFO, 80 B stack)
 * ============================================================================ */
    .balign 4
.Lmont_red8:
    .option rvc
    lw      s0,  0(sp)
    lw      s1,  4(sp)
    lw      gp,  8(sp)
    lw      a3, 12(sp)
    .option norvc
    add     tp, a3, s0
    sltu    t0, tp, s0

    lw      a3, 16(sp)
    add     x26, a3, s1
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    .option rvc
    add     t0, t0, a4
    lw      a3, 20(sp)
    .option norvc
    add     x27, a3, gp
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4

    lw      a3, 24(sp)
    add     a1, a3, tp
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5
    add     a1, a1, t0
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4

    lw      a3, 28(sp)
    sub     a2, a3, s0
    sltu    a5, a3, s0
    li      a4, 1
    sub     a5, a4, a5
    add     a2, a2, x26
    sltu    a4, a2, x26
    .option rvc
    add     a5, a5, a4
    add     a2, a2, s1
    .option norvc
    sltu    a4, a2, s1
    .option rvc
    add     a5, a5, a4
    add     a2, a2, t0
    .option norvc
    sltu    t0, a2, t0
    add     t0, t0, a5

    /* L8 */
    not     a5, s1
    .option rvc
    lw      a3, 32(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     a3, a3, gp
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     t0, t0, a4
    add     s0, s0, a3
    .option norvc
    sltu    a4, s0, a3
    add     t0, t0, a4

    /* L9 */
    not     a5, gp
    .option rvc
    lw      a3, 36(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     a3, a3, tp
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     t0, t0, a4
    add     s1, s1, a3
    .option norvc
    sltu    a4, s1, a3
    add     t0, t0, a4

    /* L10 */
    not     a5, tp
    .option rvc
    lw      a3, 40(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x26
    .option norvc
    sltu    a4, a3, x26
    .option rvc
    add     t0, t0, a4
    add     gp, gp, a3
    .option norvc
    sltu    a4, gp, a3
    add     t0, t0, a4

    /* L11 */
    not     a5, x26
    .option rvc
    lw      a3, 44(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     tp, tp, a3
    .option norvc
    sltu    a4, tp, a3
    add     t0, t0, a4

    /* L12 */
    not     a5, x27
    .option rvc
    lw      a3, 48(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     x26, x26, a3
    .option norvc
    sltu    a4, x26, a3
    add     t0, t0, a4

    /* L13 */
    not     a5, a1
    .option rvc
    lw      a3, 52(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     x27, x27, a3
    .option norvc
    sltu    a4, x27, a3
    add     t0, t0, a4

    /* L14 */
    not     a5, a2
    .option rvc
    lw      a3, 56(sp)
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, a3
    .option norvc
    sltu    a4, a1, a3
    add     t0, t0, a4

    /* L15: c8 in a5 (0 or 1), tail-jump straight to .Llazy_fold_add_reg! */
    add     a3, t2, t0
    sltu    t0, a3, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4
    addi    a2, a2, -1
    .option norvc
    sub     a5, t0, a5
    lw      ra, 64(sp)
    .option rvc
    lw      a0, 68(sp)
    addi    sp, sp, 80
    .option norvc
    j       .Llazy_fold_add_reg
    .option rvc

/* Shared sliding-window MAC macros for fe_mul */
.macro P256_WMAC_PP ai, w_dst, c_in, c_out
    mul     a3, \ai, x27
    mulhu   \c_out, \ai, x27
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    add     \c_out, \c_out, a5
    add     \c_out, \c_out, a3
.endm

.macro P256_P2_STEP b_off, sp_off, w0, w1, w2, w3
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    lw      a4, \sp_off(a1)
    add     a3, a3, a4
    sltu    a5, a3, a4
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    sltu    a4, a3, \w0
    add     ra, ra, a5
    add     ra, ra, a4
    P256_WMAC_PP s1, \w1, ra, a4
    P256_WMAC_PP gp, \w2, a4, ra
    P256_WMAC_PP tp, \w3, ra, \w0
.endm

#ifdef FE_MUL_4X_NOPEEL
/* 4x-unrolled no-peel 4-limb sliding window fe_mul (520 B, ~3,655 cyc!) */
    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
    sw      a1, 72(sp)
    sw      zero,  0(sp)
    sw      zero,  4(sp)
    sw      zero,  8(sp)
    sw      zero, 12(sp)
    sw      zero, 16(sp)
    sw      zero, 20(sp)
    sw      zero, 24(sp)
    sw      zero, 28(sp)
    mv      a1, sp
.Lfm4_pass:
    lw      a3, 72(sp)
    lw      s0,  0(a3)
    lw      s1,  4(a3)
    .option norvc
    lw      gp,  8(a3)
    lw      tp, 12(a3)
    .option rvc
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      t0, 0
    li      a0, 2
    .balign 4
.Lfm4_j:
    P256_P2_STEP  0,  0, t1,  t2,  x26, t0
    P256_P2_STEP  4,  4, t2,  x26, t0,  t1
    P256_P2_STEP  8,  8, x26, t0,  t1,  t2
    P256_P2_STEP 12, 12, t0,  t1,  t2,  x26
    addi    a2, a2, 16
    addi    a1, a1, 16
    addi    a0, a0, -1
    bnez    a0, .Lfm4_j

    sw      t1,  0(a1)
    sw      t2,  4(a1)
    sw      x26, 8(a1)
    sw      t0, 12(a1)
    sub     a3, a1, sp
    addi    a3, a3, -48
    beqz    a3, .Lfm4_done
    lw      a3, 72(sp)
    addi    a3, a3, 16
    sw      a3, 72(sp)
    addi    a2, a2, -32
    addi    a1, sp, 16
    j       .Lfm4_pass
.Lfm4_done:
    mv      t2, t0
    j       .Lmont_red8
#endif

#ifdef FE_MUL_4X
/* Fast 4x-unrolled peeled 4-limb sliding window fe_mul (596 B, ~3,522 cyc!) */
    .balign 4
.Lmul_j0_tail:
    mul     t1, s1, x27
    mulhu   a4, s1, x27
    .option norvc
    add     t1, t1, ra
    .option rvc
    sltu    a5, t1, ra
    mul     t2, gp, x27
    mulhu   ra, gp, x27
    add     a4, a4, a5
    add     t2, t2, a4
    sltu    a5, t2, a4
    mul     x26, tp, x27
    mulhu   t0, tp, x27
    add     ra, ra, a5
    add     x26, x26, ra
    sltu    a5, x26, ra
    .option norvc
    add     t0, t0, a5
    .option rvc
    li      a0, 2
    jr      a3

    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
    sw      a1, 72(sp)
    sw      zero,  0(sp)
    sw      zero,  4(sp)
    sw      zero,  8(sp)
    sw      zero, 12(sp)
    sw      zero, 16(sp)
    sw      zero, 20(sp)
    sw      zero, 24(sp)
    sw      zero, 28(sp)
    mv      a0, a1
    mv      a1, sp
    .balign 4
.Lcmul_pass:
    lw      s0,  0(a0)
    lw      s1,  4(a0)
    .balign 4
    lw      gp,  8(a0)
    lw      tp, 12(a0)
    .balign 4
    lw      x27, 0(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    lw      a4, 0(a1)
    add     a3, a3, a4
    sltu    a5, a3, a4
    sw      a3, 0(a1)
    add     ra, ra, a5
    jal     a3, .Lmul_j0_tail
    .balign 4
.Lcmul_4b:
    P256_P2_STEP  4,  4, t1,  t2,  x26, t0
    P256_P2_STEP  8,  8, t2,  x26, t0,  t1
    P256_P2_STEP 12, 12, x26, t0,  t1,  t2
    addi    a0, a0, -1
    beqz    a0, .Lcmul_pdone
    P256_P2_STEP 16, 16, t0,  t1,  t2,  x26
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    j       .Lcmul_4b
    .option rvc
.Lcmul_pdone:
    sub     a3, a1, sp
    addi    a3, a3, -32
    beqz    a3, .Lcmul_done
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    lw      a0, 72(sp)
    addi    a0, a0, 16
    .option norvc
    addi    a2, a2, -16
    addi    a1, sp, 16
    j       .Lcmul_pass
    .option rvc
.Lcmul_done:
    sw      t0, 48(sp)
    sw      t1, 52(sp)
    sw      t2, 56(sp)
    mv      t2, x26
    .option norvc
    j       .Lmont_red8
    .option rvc
#endif
#endif /* FE_LAZY_1FIFO */

/* ============================================================================
 * Compact Canonical fe_freeze(a0=ptr): placed AFTER fe_mul so C0 calls use 2B c.jal (-8 B!)
 * ============================================================================ */
#ifdef NEED_FE_FREEZE
    .balign 2
fe_freeze:
    .option rvc
    jal     t2, .Llazy_load8
    mv      a3, s0
    and     a3, a3, s1
    and     a3, a3, gp
    addi    a3, a3, 1
    seqz    a5, a3
    or      a3, tp, x26
    or      a3, a3, x27
    or      a5, a5, a3
    snez    a5, a5
    add     a3, a1, a5
    sltu    a4, a3, a5
    li      a5, -2
    add     a3, a3, a5
    sltu    a5, a3, a5
    or      a5, a5, a4
    add     a3, a2, a5
    sltu    a5, a3, a5
    j       .Llazy_fold_add_reg
#endif

#endif /* P256_LAZY_RED_INC */
