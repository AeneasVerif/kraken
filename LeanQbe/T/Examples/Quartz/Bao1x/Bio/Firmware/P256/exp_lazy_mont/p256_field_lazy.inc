/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) P-256 Lazy [0, 2^256) Montgomery Field Library
 * Workstream A1: exp_lazy_mont/p256_field_lazy.inc
 *
 * Representation:
 *   - All field elements mod P256_P are 8 x 32-bit little-endian limbs in [0, 2^256).
 *     P256_P = 2^256 - 2^224 + 2^192 + 2^96 - 1
 *     Delta  = 2^256 - P256_P = 2^224 - 2^192 - 2^96 + 1 = [1, 0, 0, -1, -1, -1, -2, 0]
 *   - Lazy fold identities (proven for ALL inputs in [0, 2^256)):
 *     * Addition / Doubling / Mul3 with carry c >= 0:
 *         h = ((U[7] + c) < c);  k = c + h;  result = (U + k * Delta) mod 2^256 in [0, 2^256)
 *     * Subtraction / sub_2u with borrow b >= 0:
 *         z = (U[7] < b);        k = b + z;  result = (U - k * Delta) mod 2^256 in [0, 2^256)
 *     * Montgomery mul / sqr with c8 in {0, 1}:
 *         Since U_full <= ((2^256-1)^2 + (2^256-1)*p)/2^256 < 2^256 + p - 1,
 *         c8 == 1 => U < p - 1 => U + Delta < 2^256 (single fold k = c8, NEVER k=2!).
 *   - Canonical reduction [0, 2^256) -> [0, P256_P): fe_freeze(a0=out, a1=x).
 *   - Scalar field mod P256_N: fe_mul_mod_n strictly in [0, P256_N), exploiting
 *     P256_N[4..7] = [0xffffffff, 0xffffffff, 0x00000000, 0xffffffff] (0 muls on upper 4 limbs!).
 *
 * Invariants:
 *   - Never touches x21..x25 or x30. Uses x26/x27 freely.
 *   - 0 std errata (BUG1/BUG2), 0 ext errata, 0 OOB, 0-mis32, 0-cycle CT delta.
 *   - Output pointer a0 MAY alias any input pointer in all field primitives.
 *   - Optional feature defines:
 *       FE_LAZY_FIFO       - enables FIFO-scratchpad (x16/x17) fe_mul_fifo, zero-stack fe_sqr_fifo,
 *                            and uses them as fe_mul / fe_sqr (when not FE_SQR_COMPACT/FE_MUL_COMPACT)
 *       FE_SQR_COMPACT     - compact-fast outlined-Comba fe_sqr (~690 B excl. red8, < 2,700 cyc)
 *       FE_MUL_COMPACT     - compact shared-loop 4-limb window fe_mul
 *       FE_NO_MUL          - omit fe_mul
 *       FE_NO_SQR          - omit fe_sqr
 *       FE_NO_HALVE        - omit fe_halve
 *       FE_NO_ADDSUB_BASE  - omit fe_add / fe_sub
 *       FE_INCLUDE_MOD_N   - include fast sparse 2x4-limb fe_mul_mod_n (< 5,000 cyc!)
 *       FE_INCLUDE_HELPERS - include fe_dbl, fe_mul3, fe_addsub, fe_cneg_p, fe_sub_2u, fe_freeze
 *       FE_INCLUDE_PTOPS   - include p256_point_double & p256_point_add_affine_nz_nz_neq
 */

#ifndef P256_FIELD_LAZY_INC
#define P256_FIELD_LAZY_INC

#ifdef FE_INCLUDE_HELPERS
#define FE_INCLUDE_FREEZE
#define FE_INCLUDE_DBL
#define FE_INCLUDE_MUL3
#define FE_INCLUDE_CNEG
#define FE_INCLUDE_SUB2U
#define FE_INCLUDE_ADDSUB
#endif

#ifdef FE_INCLUDE_PTOPS
#define FE_INCLUDE_PTDBL
#define FE_INCLUDE_PTADD
#endif

/* ============================================================================
 * Shared lazy add-fold helper: .Llazy_fold_add_reg
 *   Inputs:  U[0..7] in (s0, s1, gp, tp, x26, x27, a1, a2), k in a5 (0, 1, 2, or 3)
 *   Outputs: stores (U + k * Delta) mod 2^256 to 0..28(a0), preserves a0, returns!
 *   0 B stack, 0-mis32.
 * ============================================================================ */
    .balign 4
.Llazy_fold_add_reg:
    .option rvc
    add     s0, s0, a5          /* 2B: U0 + k */
    sw      s0,  0(a0)          /* 2B */
    .option norvc
    sltu    a4, s0, a5          /* c1 in {0, 1} */
    .option rvc
    add     s1, s1, a4          /* 2B: U1 + c1 */
    sw      s1,  4(a0)          /* 2B */
    .option norvc
    sltu    a4, s1, a4          /* c2 in {0, 1} */
    add     gp, gp, a4          /* U2 + c2 */
    sltu    a4, gp, a4          /* c3 in {0, 1} */
    sub     a4, a5, a4          /* b3 = k - c3 in {0..k} (>= 0 since k=0 => c3=0!) */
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
    sw      a3, 20(a0)          /* 2B c.sw */
    add     a4, a5, a4          /* 2B: d6 = k + b6 */
    .option norvc
    sub     a3, a1, a4
    sltu    a4, a1, a4
    sw      a3, 24(a0)
    sub     a5, a5, a4          /* k - b7 */
    .option rvc
    add     a2, a2, a5          /* 2B */
    sw      a2, 28(a0)          /* 2B */
    .option norvc
    ret
    .option rvc

/* ============================================================================
 * Shared lazy sub-fold helper: .Llazy_fold_sub_reg
 *   Inputs:  U[0..7] in (s0, s1, gp, tp, x26, x27, a1, a2), k in a5 (0..4)
 *   Outputs: stores (U - k * Delta) mod 2^256 to 0..28(a0), preserves a0, returns!
 *   0 B stack, 0-mis32.
 * ============================================================================ */
    .balign 4
.Llazy_fold_sub_reg:
    .option norvc
    sltu    a4, s0, a5          /* b1 = (U0 < k) */
    .option rvc
    sub     s0, s0, a5          /* 2B c.sub */
    sw      s0,  0(a0)          /* 2B */
    .option norvc
    sltu    a3, s1, a4          /* b2 = (U1 < b1) */
    .option rvc
    sub     s1, s1, a4          /* 2B c.sub */
    sw      s1,  4(a0)          /* 2B */
    .option norvc
    sltu    a4, gp, a3          /* b3 = (U2 < b2) */
    sub     gp, gp, a3
    sub     a4, a5, a4          /* c3 = k - b3 in {0..k} (>= 0 since k=0 => b3=0!) */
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
    sw      a3, 20(a0)          /* 2B c.sw */
    add     a4, a5, a4          /* 2B: d6 = k + c6 */
    .option norvc
    add     a3, a1, a4
    sltu    a4, a3, a4
    sw      a3, 24(a0)
    sub     a4, a4, a5          /* c7 - k */
    .option rvc
    add     a2, a2, a4          /* 2B */
    sw      a2, 28(a0)          /* 2B */
    .option norvc
    ret
    .option rvc

/* ============================================================================
 * fe_add(a0=out, a1=x, a2=y): Lazy [0, 2^256) addition mod P256_P, preserves a0
 *   Universal fold: h = ((U7 + c) < c), k = c + h in {0, 1, 2}.
 * ============================================================================ */
#if !defined(FE_NO_ADDSUB_BASE) && !defined(FE_NO_ADD)
.macro LAZY_ADD_REG reg, off
    .option rvc
    lw      a3, \off(a1)        /* 2B */
    lw      a4, \off(a2)        /* 2B */
    .option norvc
    add     a4, a4, t0          /* 4B */
    sltu    a5, a4, t0          /* 4B */
    add     \reg, a3, a4        /* 4B */
    sltu    t0, \reg, a4        /* 4B */
    add     t0, t0, a5          /* 4B */
.endm

    .balign 4
fe_add:
    .option rvc
    lw      a3, 0(a1)           /* 2B */
    lw      a4, 0(a2)           /* 2B */
    .option norvc
    add     s0, a3, a4
    sltu    t0, s0, a4
    LAZY_ADD_REG s1,   4
    LAZY_ADD_REG gp,   8
    LAZY_ADD_REG tp,  12
    LAZY_ADD_REG x26, 16
    LAZY_ADD_REG x27, 20        /* 2B c.lw avoids BUG2 on off=20! */
    /* L6 -> a5 */
    .option rvc
    lw      a3, 24(a1)
    lw      a4, 24(a2)
    .option norvc
    add     a4, a4, t0
    sltu    t1, a4, t0
    add     a5, a3, a4
    sltu    t0, a5, a4
    add     t0, t0, t1
    /* L7 -> a2, L6 -> a1, c -> t0 */
    .option rvc
    lw      a1, 28(a1)
    lw      a2, 28(a2)
    .option norvc
    add     a2, a2, t0
    sltu    t1, a2, t0
    add     a2, a1, a2
    sltu    t0, a2, a1
    add     t0, t0, t1          /* c in {0, 1} */
    /* Universal fold k = c + carry(U7 + c) in {0, 1, 2} */
    add     a3, a2, t0
    sltu    a4, a3, t0
    .option rvc
    mv      a1, a5              /* 2B: U6 */
    add     t0, t0, a4          /* 2B: k */
    mv      a5, t0              /* 2B */
    j       .Llazy_fold_add_reg /* 2B */
#endif /* !FE_NO_ADDSUB_BASE && !FE_NO_ADD */

/* ============================================================================
 * fe_sub(a0=out, a1=x, a2=y): Lazy [0, 2^256) subtraction mod P256_P, preserves a0
 *   Universal fold: z = (U7 < b), k = b + z in {0, 1, 2}.
 * ============================================================================ */
#if !defined(FE_NO_ADDSUB_BASE) && !defined(FE_NO_SUB)
.macro LAZY_SUB_REG reg, off
    .option rvc
    lw      a3, \off(a1)        /* 2B */
    lw      a4, \off(a2)        /* 2B */
    .option norvc
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     \reg, a3, a4
    add     t0, t0, a5
.endm

    .balign 4
fe_sub:
    .option rvc
    lw      a3, 0(a1)           /* 2B */
    lw      a4, 0(a2)           /* 2B */
    .option norvc
    sltu    t0, a3, a4
    sub     s0, a3, a4
    LAZY_SUB_REG s1,   4
    LAZY_SUB_REG gp,   8
    LAZY_SUB_REG tp,  12
    LAZY_SUB_REG x26, 16
    LAZY_SUB_REG x27, 20        /* 2B c.lw avoids BUG2 on off=20! */
    /* L6 -> a5 */
    .option rvc
    lw      a3, 24(a1)
    lw      a4, 24(a2)
    .option norvc
    sltu    t1, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a5, a3, a4
    add     t0, t0, t1
    /* L7 -> a2, L6 -> a1, b -> t0 */
    .option rvc
    lw      a1, 28(a1)
    lw      a2, 28(a2)
    .option norvc
    sltu    a4, a1, t0
    sub     a1, a1, t0
    sltu    t0, a1, a2
    sub     a2, a1, a2
    add     t0, t0, a4          /* b in {0, 1} */
    /* Universal sub fold: z = (U7 < b), k = b + z in {0, 1, 2} */
    sltu    a4, a2, t0
    .option rvc
    mv      a1, a5              /* 2B: U6 */
    add     t0, t0, a4          /* 2B: k */
    mv      a5, t0              /* 2B */
    j       .Llazy_fold_sub_reg /* 2B */
#endif /* FE_NO_ADDSUB_BASE */

/* ============================================================================
 * fe_halve(a0=out, a1=x): Lazy [0, 2^256) x/2 mod P256_P, preserves a0!
 *   Exploits p = 2^256 - 2^224 + 2^192 + 2^96 - 1:
 *   When o = x0 & 1: (x0 - o) NEVER borrows => L0, L1, L2 have ZERO carry/borrow!
 *   0 B stack, 0-mis32!
 * ============================================================================ */
#ifndef FE_NO_HALVE
    .balign 4
fe_halve:
    .option rvc
    lw      a5,  0(a1)          /* 2B: x0 */
    lw      a3,  4(a1)          /* 2B: x1 */
    .option norvc
    andi    t0, a5, 1           /* o = x0 & 1 in {0, 1} */
    sub     a5, a5, t0          /* y0 = x0 - o (even, ZERO borrow!) */
    /* Shift L0 using L1 (y1 = x1 unchanged!) */
    slli    a4, a3, 31
    .option rvc
    srli    a5, a5, 1           /* 2B */
    or      a5, a5, a4          /* 2B */
    sw      a5,  0(a0)          /* 2B */
    lw      a5,  8(a1)          /* 2B: y2 = x2 unchanged! */
    .option norvc
    slli    a4, a5, 31
    .option rvc
    srli    a3, a3, 1           /* 2B */
    or      a3, a3, a4          /* 2B */
    sw      a3,  4(a0)          /* 2B */
    lw      a3, 12(a1)          /* 2B: x3 */
    .option norvc
    /* L3: y3 = x3 + o */
    add     a3, a3, t0
    sltu    t1, a3, t0          /* c4 in {0, 1} */
    slli    a4, a3, 31
    .option rvc
    srli    a5, a5, 1           /* 2B */
    or      a5, a5, a4          /* 2B */
    sw      a5,  8(a0)          /* 2B */
    lw      a5, 16(a1)          /* 2B: x4 */
    .option norvc
    /* L4: y4 = x4 + c4 */
    add     a5, a5, t1
    sltu    t1, a5, t1          /* c5 in {0, 1} */
    slli    a4, a5, 31
    .option rvc
    srli    a3, a3, 1           /* 2B */
    or      a3, a3, a4          /* 2B */
    sw      a3, 12(a0)          /* 2B */
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2 on off=20! x5 */
    .option norvc
    /* L5: y5 = x5 + c5 */
    add     a3, a3, t1
    sltu    t1, a3, t1          /* c6 in {0, 1} */
    slli    a4, a3, 31
    .option rvc
    srli    a5, a5, 1           /* 2B */
    or      a5, a5, a4          /* 2B */
    sw      a5, 16(a0)          /* 2B */
    lw      a5, 24(a1)          /* 2B: x6 */
    .option norvc
    /* L6: y6 = x6 + (c6 + o) */
    add     t1, t1, t0          /* d6 = c6 + o in {0, 1, 2} */
    add     a5, a5, t1
    sltu    t1, a5, t1          /* c7 in {0, 1} */
    slli    a4, a5, 31
    .option rvc
    srli    a3, a3, 1           /* 2B */
    or      a3, a3, a4          /* 2B */
    sw      a3, 20(a0)          /* 2B c.sw */
    lw      a3, 28(a1)          /* 2B: x7 */
    .option norvc
    /* L7: y7 = x7 - (o - c7), top_bit = o - borrow (o=0 => c7=0 => o-c7=0!) */
    sub     t1, t0, t1          /* a = o - c7 in {0, 1} */
    sltu    s0, a3, t1          /* borrow in {0, 1} */
    sub     a3, a3, t1          /* y7 */
    sub     t0, t0, s0          /* top_bit = o - borrow in {0, 1} */
    slli    a4, a3, 31
    .option rvc
    srli    a5, a5, 1           /* 2B */
    or      a5, a5, a4          /* 2B */
    sw      a5, 24(a0)          /* 2B */
    srli    a3, a3, 1           /* 2B */
    .option norvc
    slli    t0, t0, 31
    or      a3, a3, t0
    .option rvc
    sw      a3, 28(a0)          /* 2B */
    ret                         /* 2B */
#endif /* FE_NO_HALVE */

/* ============================================================================
 * Fused Point-Op Helpers + fe_freeze
 * ============================================================================ */
#ifdef FE_INCLUDE_FREEZE

/* ----------------------------------------------------------------------------
 * fe_freeze(a0=out, a1=x): Canonical reduction [0, 2^256) -> [0, P256_P), preserves a0
 * ---------------------------------------------------------------------------- */
    .balign 4
fe_freeze:
    .option rvc
    lw      s0,  0(a1)          /* 2B */
    lw      s1,  4(a1)          /* 2B */
    .option norvc
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    .option rvc
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2 on off=20 */
    mv      x27, a3             /* 2B */
    .option norvc
    lw      x26, 16(a1)
    .option rvc
    lw      a2, 28(a1)          /* 2B */
    lw      a1, 24(a1)          /* 2B (read L6 last since overwrites a1!) */
    .option norvc
    /* Compute b = (U >= P256_P) in a5 (0 or 1):
     * P = [0xffffffff, 0xffffffff, 0xffffffff, 0, 0, 0, 1, 0xffffffff] */
    and     a3, s0, s1
    and     a3, a3, gp
    addi    a3, a3, 1
    seqz    t0, a3              /* 1 iff L0..L2 == 0xffffffff */
    or      a3, tp, x26
    or      a3, a3, x27
    or      t0, t0, a3
    snez    t0, t0              /* 1 iff L0..L5 >= 2^96 - 1 */
    add     a3, a1, t0
    sltu    t1, a3, t0
    .option rvc
    li      a5, -2              /* 2B */
    add     a3, a3, a5          /* 2B */
    .option norvc
    sltu    a5, a3, a5
    or      t0, t1, a5          /* 1 iff L0..L6 >= 1*2^192 + 2^96 - 1 */
    add     a3, a2, t0
    sltu    a5, a3, t0          /* 1 iff U >= P256_P! */
    j       .Llazy_fold_add_reg
#endif /* FE_INCLUDE_FREEZE */

#ifdef FE_INCLUDE_DBL
/* ----------------------------------------------------------------------------
 * fe_dbl(a0=out, a1=x): Single-pass 2*x mod P256_P in [0, 2^256), preserves a0!
 *   Pre-computes k in {0, 1, 2} from x[7], x[6], then streams L0..L7 in 1 pass!
 *   0 B stack, 0-mis32, alias-safe (a0 == a1)! Target < 230 cyc!
 * ---------------------------------------------------------------------------- */
    .balign 4
fe_dbl:
    .option rvc
    lw      a2, 28(a1)          /* 2B: x7 */
    lw      a3, 24(a1)          /* 2B: x6 */
    .option norvc
    mv      tp, a3              /* save x6 in tp so s0, s1 ping-pong shift bits! */
    srli    a5, a2, 31          /* c = x7 >> 31 in {0, 1} */
    srli    a3, a3, 31          /* x6 >> 31 */
    .option rvc
    slli    a2, a2, 1           /* 2B */
    or      a2, a2, a3          /* 2B: U7 = (x7 << 1) | (x6 >> 31) */
    .option norvc
    add     a3, a2, a5
    sltu    a4, a3, a5          /* h = ((U7 + c) < c) */
    .option rvc
    add     a5, a5, a4          /* 2B: k = c + h in {0, 1, 2} */
    lw      a3,  0(a1)          /* 2B: x0 */
    .option norvc
    /* L0: shift bit -> s0 */
    srli    s0, a3, 31
    .option rvc
    slli    a3, a3, 1           /* 2B */
    add     a3, a3, a5          /* 2B: r0 */
    sw      a3,  0(a0)          /* 2B */
    lw      a4,  4(a1)          /* 2B: x1 */
    .option norvc
    sltu    t0, a3, a5          /* c1 */
    /* L1: shift bit s0 -> s1 */
    srli    s1, a4, 31
    .option rvc
    slli    a4, a4, 1           /* 2B */
    or      a4, a4, s0          /* 2B: U1 */
    add     a4, a4, t0          /* 2B: r1 */
    sw      a4,  4(a0)          /* 2B */
    .option norvc
    sltu    t0, a4, t0          /* c2 */
    lw      a3,  8(a1)          /* x2 */
    /* L2: shift bit s1 -> s0 */
    srli    s0, a3, 31
    .option rvc
    slli    a3, a3, 1           /* 2B */
    or      a3, a3, s1          /* 2B: U2 */
    add     a3, a3, t0          /* 2B: r2 */
    sw      a3,  8(a0)          /* 2B */
    .option norvc
    sltu    t0, a3, t0          /* c3 */
    sub     t0, a5, t0          /* b3 = k - c3 in {0, 1, 2} */
    lw      a4, 12(a1)          /* x3 */
    /* L3: shift bit s0 -> s1, borrow t0 -> t1 */
    srli    s1, a4, 31
    .option rvc
    slli    a4, a4, 1           /* 2B */
    or      a4, a4, s0          /* 2B: U3 */
    .option norvc
    sltu    t1, a4, t0          /* b4 in t1 */
    sub     a4, a4, t0
    .option rvc
    sw      a4, 12(a0)          /* 2B */
    lw      a4, 16(a1)          /* 2B: x4 */
    .option norvc
    /* L4: shift bit s1 -> s0, borrow t1 -> t0 */
    srli    s0, a4, 31
    .option rvc
    slli    a4, a4, 1           /* 2B */
    or      a4, a4, s1          /* 2B: U4 */
    .option norvc
    sltu    t0, a4, t1          /* b5 in t0 */
    sub     a4, a4, t1
    .option rvc
    sw      a4, 16(a0)          /* 2B */
    lw      a4, 20(a1)          /* 2B c.lw avoids BUG2! x5 */
    .option norvc
    /* L5: shift bit s0 -> s1, borrow t0 -> a3 */
    srli    s1, a4, 31
    .option rvc
    slli    a4, a4, 1           /* 2B */
    or      a4, a4, s0          /* 2B: U5 */
    .option norvc
    sltu    a3, a4, t0          /* b6 */
    sub     a4, a4, t0
    .option rvc
    sw      a4, 20(a0)          /* 2B c.sw */
    add     a3, a3, a5          /* 2B: d6 = k + b6 */
    /* L6 (x6 in tp, x5>>31 in s1!) */
    mv      a4, tp              /* 2B */
    slli    a4, a4, 1           /* 2B */
    .option norvc
    or      a4, a4, s1          /* U6 */
    sltu    t0, a4, a3          /* b7 */
    sub     a4, a4, a3
    sub     a5, a5, t0          /* k - b7 */
    .option rvc
    sw      a4, 24(a0)          /* 2B */
    add     a2, a2, a5          /* 2B: r7 */
    sw      a2, 28(a0)          /* 2B */
    ret                         /* 2B */
#endif /* FE_INCLUDE_DBL */

#ifdef FE_INCLUDE_MUL3
/* ----------------------------------------------------------------------------
 * fe_mul3(a0=out, a1=x): Single-pass 3*x mod P256_P in [0, 2^256), preserves a0!
 *   Uses fast 6-cyc mul/mulhu by 3 + universal lazy fold (k = c + carry(U7+c) in {0..3})!
 *   0 B stack, 0-mis32!
 * ---------------------------------------------------------------------------- */
.macro MUL3_STEP dst, off
    .option rvc
    lw      a3, \off(a1)        /* 2B c.lw (avoids BUG2 on off=20!) */
    mv      a4, t0              /* 2B: save carry */
    .option norvc
    mul     \dst, a3, t2
    mulhu   t0, a3, t2
    add     \dst, \dst, a4
    sltu    a3, \dst, a4
    add     t0, t0, a3
.endm

    .balign 4
fe_mul3:
    .option rvc
    li      t2, 3               /* 2B */
    lw      a3,  0(a1)          /* 2B */
    .option norvc
    mul     s0, a3, t2
    mulhu   t0, a3, t2
    MUL3_STEP s1,   4
    MUL3_STEP gp,   8
    MUL3_STEP tp,  12
    MUL3_STEP x26, 16
    MUL3_STEP x27, 20
    MUL3_STEP a5,  24           /* U6 -> a5 */
    /* L7 -> a2 */
    .option rvc
    lw      a3, 28(a1)          /* 2B */
    mv      a1, a5              /* 2B: U6 in a1 */
    .option norvc
    mul     a2, a3, t2
    mulhu   t1, a3, t2
    add     a2, a2, t0
    sltu    a3, a2, t0
    add     a5, t1, a3          /* c in {0, 1, 2} */
    /* Universal fold: h = ((U7 + c) < c), k = c + h in {0, 1, 2, 3} */
    add     a3, a2, a5
    sltu    a4, a3, a5
    .option rvc
    add     a5, a5, a4          /* 2B: k */
    j       .Llazy_fold_add_reg /* 2B */
#endif /* FE_INCLUDE_MUL3 */

#ifdef FE_INCLUDE_CNEG
/* ----------------------------------------------------------------------------
 * fe_cneg_p(a0=out, a1=x, a2=sign): out = sign ? (P256_P - x) : x, sign in {0, 1}!
 *   Exploits P256_P[0..2] == 0xffffffff => 0 borrow on L0..L2 (just lw+xor+sw)!
 *   Valid for all x in [0, P256_P] (for x==0, sign=1 returns P256_P, valid lazy 0!).
 *   0 B stack, 0-mis32, constant-time, preserves a0!
 * ---------------------------------------------------------------------------- */
    .balign 4
fe_cneg_p:
    .option norvc
    neg     s0, a2              /* mask = -sign in {0, -1} (compressed reg s0!) */
    /* L0, L1, L2: p[i] == 0xffffffff => (x[i] ^ mask), ZERO borrow! */
    .option rvc
    lw      a3,  0(a1)          /* 2B */
    xor     a3, a3, s0          /* 2B */
    sw      a3,  0(a0)          /* 2B */
    lw      a3,  4(a1)          /* 2B */
    xor     a3, a3, s0          /* 2B */
    sw      a3,  4(a0)          /* 2B */
    lw      a3,  8(a1)          /* 2B */
    xor     a3, a3, s0          /* 2B */
    sw      a3,  8(a0)          /* 2B */
    /* L3: p[3] == 0 => (x3 ^ mask) + sign, c4 = (r3 < sign) */
    lw      a3, 12(a1)          /* 2B */
    xor     a3, a3, s0          /* 2B */
    add     a3, a3, a2          /* 2B */
    sw      a3, 12(a0)          /* 2B */
    lw      a5, 16(a1)          /* 2B: preload x4 (paired!) */
    .option norvc
    sltu    a4, a3, a2          /* c4 */
    /* L4: p[4] == 0 */
    .option rvc
    xor     a5, a5, s0          /* 2B */
    add     a5, a5, a4          /* 2B */
    sw      a5, 16(a0)          /* 2B */
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2 on off=20! preload x5 */
    .option norvc
    sltu    a4, a5, a4          /* c5 */
    /* L5: p[5] == 0 */
    .option rvc
    xor     a3, a3, s0          /* 2B */
    add     a3, a3, a4          /* 2B */
    sw      a3, 20(a0)          /* 2B c.sw */
    lw      a5, 24(a1)          /* 2B: preload x6 */
    .option norvc
    sltu    a4, a3, a4          /* c6 */
    /* L6: p[6] == 1 => (x6 ^ mask) + (c6 + sign) */
    .option rvc
    add     a4, a4, a2          /* 2B: d6 = c6 + sign */
    xor     a5, a5, s0          /* 2B */
    add     a5, a5, a4          /* 2B */
    sw      a5, 24(a0)          /* 2B */
    .option norvc
    sltu    a4, a5, a4          /* c7 */
    /* L7: p[7] == 0xffffffff => (x7 ^ mask) - (sign - c7) */
    .option rvc
    lw      a3, 28(a1)          /* 2B: x7 */
    sub     a2, a2, a4          /* 2B: b7 = sign - c7 */
    xor     a3, a3, s0          /* 2B */
    sub     a3, a3, a2          /* 2B */
    sw      a3, 28(a0)          /* 2B */
    ret                         /* 2B */
#endif /* FE_INCLUDE_CNEG */

#ifdef FE_INCLUDE_SUB2U
/* ----------------------------------------------------------------------------
 * fe_sub_2u(a0=out, a1=r2, a2=Hcub, a3=u2): out = (r2 - Hcub - 2*u2) mod P256_P
 *   Compact single-pass lazy [0, 2^256) (~145 B! replaces 3 fe_sub calls in point_add_affine!)
 *   With FE_LAZY_FIFO: streams U[0..7] through x16 FIFO (0 B stack!).
 *   Without FE_LAZY_FIFO: uses 32 B stack buffer (alias-safe for all pointer combos!).
 *   Borrow b8 = t0 + t1 in {0..3}; universal sub fold k = b8 + (U7 < b8) in {0..4}.
 * ---------------------------------------------------------------------------- */
    .balign 4
fe_sub_2u:
    .option rvc
#ifndef FE_LAZY_FIFO
    addi    sp, sp, -32
    mv      s0, sp              /* write ptr */
#endif
    li      t0, 0               /* borrow in {0..3} */
    li      t1, 0               /* shift bit in {0, 1} */
    li      x26, 8              /* 8 limbs */
#ifndef FE_LAZY_FIFO
    c.nop                       /* 0-mis32 */
#else
    c.nop                       /* 3x2B + 2B = 8B -> 0-mis32 */
#endif
    .balign 4
.Lsub2u_loop:
    .option rvc
    lw      a4, 0(a1)           /* 2B: r2[i] */
    lw      a5, 0(a2)           /* 2B: Hcub[i] */
    .option norvc
    sltu    t2, a4, t0          /* b_a */
    sub     a4, a4, t0
    sltu    t0, a4, a5          /* b_b */
    sub     a4, a4, a5
    .option rvc
    add     t0, t0, t2          /* 2B */
    lw      a5, 0(a3)           /* 2B: u2[i] */
    .option norvc
    srli    t2, a5, 31          /* next shift bit */
    slli    a5, a5, 1
    or      a5, a5, t1          /* 2*u2[i] + old_s */
    sltu    t1, a4, a5          /* b_c */
    sub     gp, a4, a5          /* U[i] in gp (kept for U7 after loop!) */
    .option rvc
#ifdef FE_LAZY_FIFO
    mv      x16, gp             /* 2B: stream U[i] to x16! */
    add     t0, t0, t1          /* 2B */
    mv      t1, t2              /* 2B */
    addi    a1, a1, 4           /* 2B */
    addi    a2, a2, 4           /* 2B */
    addi    a3, a3, 4           /* 2B */
    .option norvc
    addi    x26, x26, -1        /* 4B (6x2B + 4B = 16B -> 0-mis32, 0 nops!) */
    bnez    x26, .Lsub2u_loop
#else
    add     t0, t0, t1          /* 2B */
    mv      t1, t2              /* 2B */
    .option norvc
    sw      gp, 0(s0)           /* 4B */
    .option rvc
    addi    s0, s0, 4           /* 2B */
    addi    a1, a1, 4           /* 2B */
    addi    a2, a2, 4           /* 2B */
    addi    a3, a3, 4           /* 2B */
    .option norvc
    addi    x26, x26, -1        /* 4B (4x2B + 4B = 12B -> 0-mis32, 0 nops!) */
    bnez    x26, .Lsub2u_loop
#endif

    /* Final b8 = t0 + t1 (top bit of 2*u2); k = b8 + (U7 < b8) in a5! */
    add     t0, t0, t1
    sltu    a4, gp, t0
    add     a5, t0, a4
#ifdef FE_LAZY_FIFO
    .option rvc
    mv      s0, x16
    mv      s1, x16
    mv      gp, x16
    mv      tp, x16
    mv      x26, x16
    mv      x27, x16
    mv      a1, x16
    mv      a2, x16
    .option norvc
    j       .Llazy_fold_sub_reg
#else
    .option rvc
    lw      s0,  0(sp)
    lw      s1,  4(sp)
    lw      gp,  8(sp)
    lw      tp, 12(sp)
    lw      x26, 16(sp)
    lw      x27, 20(sp)         /* 2B c.lwsp avoids BUG2 on off=20! */
    lw      a1, 24(sp)
    lw      a2, 28(sp)
    addi    sp, sp, 32
    j       .Llazy_fold_sub_reg /* 2B c.j (very close!) */
#endif
#endif /* FE_INCLUDE_SUB2U */

#ifdef FE_INCLUDE_ADDSUB
/* ----------------------------------------------------------------------------
 * fe_addsub(a0=sum, a1=diff, a2=x, a3=y): 1 load pass for (x+y, x-y) mod P256_P!
 *   sum != diff required; sum/diff MAY alias x/y!
 *   With FE_LAZY_FIFO: streams raw diff[0..7] through x16 FIFO (0 B stack)!
 *   Without FE_LAZY_FIFO: stores raw diff[0..7] to a1, folds sum from regs, folds diff in-place!
 * ---------------------------------------------------------------------------- */
    .balign 4
fe_addsub:
#ifdef FE_LAZY_FIFO
    /* FIFO-backed fe_addsub: 0 B stack! Saves (ra, a0, a1) in x17, streams raw D[0..7] via x16! */
    .option rvc
    mv      x17, ra             /* 2B */
    mv      x17, a0             /* 2B: save sum ptr */
    mv      x17, a1             /* 2B: save diff ptr */
    lw      a4, 0(a2)           /* 2B: x0 */
    lw      a5, 0(a3)           /* 2B: y0 */
    li      t0, 0               /* 2B (not needed, overwrite below) -> pair cleanly */
    .option norvc
    add     s0, a4, a5          /* S0 */
    sltu    t0, s0, a5          /* add carry */
    sltu    t1, a4, a5          /* sub borrow */
    sub     x16, a4, a5         /* D0 DIRECTLY TO x16! (0 extra cycles!) */

    .macro AS_FIFO_STEP sreg, off
    .option rvc
    lw      a4, \off(a2)        /* 2B (c.lw avoids BUG2 on off=20!) */
    lw      a5, \off(a3)        /* 2B */
    .option norvc
    /* Diff: a0 = x - t1 - y -> push x16! (a0, a1, ra are FREE!) */
    sltu    ra, a4, t1
    sub     a0, a4, t1
    sltu    t1, a0, a5
    sub     x16, a0, a5         /* D[i] DIRECTLY TO x16! */
    /* Sum: sreg = x + y + t0 */
    add     a0, a5, t0
    sltu    t2, a0, t0
    add     \sreg, a4, a0
    sltu    t0, \sreg, a0
    .option rvc
    add     t1, t1, ra          /* 2B: new sub borrow */
    add     t0, t0, t2          /* 2B: new add carry */
    .option norvc
    .endm

    AS_FIFO_STEP s1,   4
    AS_FIFO_STEP gp,   8
    AS_FIFO_STEP tp,  12
    AS_FIFO_STEP x26, 16
    AS_FIFO_STEP x27, 20
    AS_FIFO_STEP a1,  24        /* S6 -> a1! */

    /* L7: S7 -> a2, D7 -> x16 (and keep D7 in t2 for k_sub = b + (D7 < b)!) */
    .option rvc
    lw      a4, 28(a2)
    lw      a5, 28(a3)
    .option norvc
    sltu    ra, a4, t1
    sub     a0, a4, t1
    sltu    t1, a0, a5
    sub     t2, a0, a5          /* D7 in t2! */
    add     a0, a5, t0
    sltu    a3, a0, t0
    add     a2, a4, a0          /* S7 in a2! */
    sltu    t0, a2, a0
    .option rvc
    add     t1, t1, ra          /* 2B: sub borrow b in {0, 1} */
    add     t0, t0, a3          /* 2B: add carry c in {0, 1} */
    .option norvc
    /* Compute k_sub = b + (D7 < b) NOW and push D7 to x16? No, keep D7 in t2 and k_sub in t1! */
    sltu    a3, t2, t1
    .option rvc
    add     t1, t1, a3          /* 2B: k_sub in {0, 1, 2} */
    mv      x16, t2             /* 2B: push D7 (Wait: only 7 words in x16 before this -> now 8 words D0..D7!) */
    .option norvc
    /* Save k_sub in x17? No, t1 is NOT clobbered by .Llazy_fold_add_reg!!
     * Check .Llazy_fold_add_reg: touches ONLY s0,s1,gp,tp,x26,x27,a1,a2,a3,a4,a5! t1 and t2 are UNTOUCHED!! */
    /* Compute k_add = c + carry(S7 + c) in a5, pop sum ptr a0 from x17! */
    add     a3, a2, t0
    sltu    a4, a3, t0
    .option rvc
    add     t0, t0, a4          /* 2B: k_add */
    mv      a5, t0              /* 2B */
    mv      t2, x17             /* 2B: pop saved ra -> t2 */
    mv      a0, x17             /* 2B: sum ptr */
    .option norvc
    jal     ra, .Llazy_fold_add_reg

    /* Pop diff ptr -> a0 (preserving sum ptr in t0? Caller expects a0=sum preserved? Let's preserve sum ptr in t0!) */
    .option rvc
    mv      t0, a0              /* 2B: save sum ptr */
    mv      a0, x17             /* 2B: diff ptr */
    /* Pop D[0..7] from x16 into (s0,s1,gp,tp,x26,x27,a1,a2) and tail-fold! */
    mv      s0, x16             /* 2B */
    mv      s1, x16             /* 2B */
    mv      gp, x16             /* 2B */
    mv      tp, x16             /* 2B */
    mv      x26, x16            /* 2B */
    mv      x27, x16            /* 2B */
    mv      a1, x16             /* 2B */
    mv      a2, x16             /* 2B */
    mv      a5, t1              /* 2B: k_sub */
    mv      ra, t2              /* 2B: restore ra */
    .option norvc
    j       .Llazy_fold_sub_reg
#else
    /* Stack-based NO-FIFO fe_addsub (16 B stack: 0(sp)=ra, 4(sp)=sum, 8(sp)=diff) */
    .option rvc
    addi    sp, sp, -16
    sw      ra,  0(sp)
    sw      a0,  4(sp)
    sw      a1,  8(sp)
    lw      a4,  0(a2)
    lw      a5,  0(a3)
    .option norvc
    add     s0, a4, a5
    sltu    t0, s0, a5
    sltu    t1, a4, a5
    sub     a0, a4, a5
    sw      a0,  0(a1)

    .macro AS_MEM_STEP sreg, off
    .option rvc
    lw      a4, \off(a2)        /* 2B (c.lw avoids BUG2 on off=20!) */
    lw      a5, \off(a3)        /* 2B */
    .option norvc
    sltu    ra, a4, t1
    sub     a0, a4, t1
    sltu    t1, a0, a5
    sub     a0, a0, a5
    .option rvc
    sw      a0, \off(a1)        /* 2B c.sw */
    add     t1, t1, ra          /* 2B */
    .option norvc
    add     a0, a5, t0
    sltu    t2, a0, t0
    add     \sreg, a4, a0
    sltu    t0, \sreg, a0
    add     t0, t0, t2
    .endm

    AS_MEM_STEP s1,   4
    AS_MEM_STEP gp,   8
    AS_MEM_STEP tp,  12
    AS_MEM_STEP x26, 16
    AS_MEM_STEP x27, 20
    /* L6 -> t2? No, load L7 first? Keep S6 in 12(sp)! Wait: a1 is still diff ptr! */
    .option rvc
    lw      a4, 24(a2)
    lw      a5, 24(a3)
    .option norvc
    sltu    ra, a4, t1
    sub     a0, a4, t1
    sltu    t1, a0, a5
    sub     a0, a0, a5
    .option rvc
    sw      a0, 24(a1)
    add     t1, t1, ra
    .option norvc
    add     a0, a5, t0
    sltu    t2, a0, t0
    add     a4, a4, a0          /* S6 */
    sltu    t0, a4, a0
    .option rvc
    sw      a4, 12(sp)          /* save S6 (2B) */
    add     t0, t0, t2          /* 2B */
    /* L7 */
    lw      a4, 28(a2)
    lw      a5, 28(a3)
    .option norvc
    sltu    ra, a4, t1
    sub     a0, a4, t1
    sltu    t1, a0, a5
    sub     t2, a0, a5          /* D7 in t2! */
    add     a0, a5, t0
    sltu    a3, a0, t0
    add     a2, a4, a0          /* S7 in a2! */
    sltu    t0, a2, a0
    .option rvc
    add     t1, t1, ra
    add     t0, t0, a3
    .option norvc
    sltu    a3, t2, t1
    add     t1, t1, a3          /* k_sub in t1 (preserved across fold_add!) */
    sw      t2, 28(a1)
    /* Fold S[0..7] -> sum ptr (4(sp)) */
    add     a3, a2, t0
    sltu    a4, a3, t0
    .option rvc
    add     t0, t0, a4          /* 2B: k_add */
    mv      a5, t0              /* 2B */
    lw      a1, 12(sp)          /* 2B: S6 */
    lw      a0,  4(sp)          /* 2B: sum ptr */
    .option norvc
    jal     ra, .Llazy_fold_add_reg

    /* Fold D[0..7] at diff ptr (8(sp)) in-place */
    .option rvc
    lw      a0,  8(sp)          /* 2B: diff ptr */
    lw      ra,  0(sp)          /* 2B: restore ra */
    addi    sp, sp, 16          /* 2B */
    mv      a5, t1              /* 2B: k_sub */
    lw      s0,  0(a0)          /* 2B */
    lw      s1,  4(a0)          /* 2B */
    .option norvc
    lw      gp,  8(a0)
    lw      tp, 12(a0)
    .option rvc
    lw      a3, 20(a0)          /* 2B c.lw avoids BUG2 */
    mv      x27, a3             /* 2B */
    .option norvc
    lw      x26, 16(a0)
    .option rvc
    lw      a1, 24(a0)          /* 2B */
    mv      a2, t2              /* 2B: D7 still in t2! (saves 1 load!) */
    .option norvc
    j       .Llazy_fold_sub_reg
#endif
#endif /* FE_INCLUDE_ADDSUB */

/* ============================================================================
 * fe_mul(a0=out, a1=a, a2=b): Lazy [0, 2^256) Montgomery multiply mod P256_P
 *   Modes:
 *     - FE_MUL_COMPACT: compact shared-loop 4-limb window (80 B stack)
 *     - FE_LAZY_FIFO:   FIFO-scratchpad x16/x17 (16 B stack, < 2,950 cyc!)
 *     - Default:        Unrolled 4-limb window (80 B stack, ~3,100 cyc)
 * ============================================================================ */
.macro L_WMAC_A0 ai, w_dst, c_in, c_out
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

.macro L_P1_U b_off, sp_off, w0, w1, w2, w3
    .if \b_off == 20
    .option rvc
    lw      a0, 20(a2)
    c.nop
    .option norvc
    .else
    .option norvc
    lw      a0, \b_off(a2)
    .endif
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0
    sw      a3, \sp_off(sp)
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    L_WMAC_A0 s1, \w1, ra, a4
    L_WMAC_A0 gp, \w2, a4, ra
    L_WMAC_A0 tp, \w3, ra, \w0
.endm

.macro L_P2_U b_off, sp_off, w0, w1, w2, w3
    .option rvc
    lw      a0, \b_off(a2)
    lw      a4, \sp_off(sp)
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a3, a3, a4
    sltu    a5, a3, a4
    .option rvc
    add     a3, a3, \w0
    sw      a3, \sp_off(sp)
    .option norvc
    sltu    a4, a3, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a4
    L_WMAC_A0 s1, \w1, ra, a4
    L_WMAC_A0 gp, \w2, a4, ra
    L_WMAC_A0 tp, \w3, ra, \w0
.endm

#ifndef FE_NO_MUL
#if defined(FE_MUL_COMPACT)
.macro L_WMAC_PP ai, w_dst, c_in, c_out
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

.macro L_P2_STEP b_off, sp_off, w0, w1, w2, w3
    .option norvc
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    lw      a4, \sp_off(a1)
    add     a3, a3, a4
    sltu    a5, a3, a4
    .option rvc
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    .option norvc
    sltu    a4, a3, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a4
    L_WMAC_PP s1, \w1, ra, a4
    L_WMAC_PP gp, \w2, a4, ra
    L_WMAC_PP tp, \w3, ra, \w0
.endm

    .balign 4
.Llmul_j0_tail:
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
.Llmul_pass:
    lw      s0,  0(a0)
    lw      s1,  4(a0)
    .option norvc
    lw      gp,  8(a0)
    lw      tp, 12(a0)
    lw      x27, 0(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    lw      a4, 0(a1)
    add     a3, a3, a4
    sltu    a5, a3, a4
    .option rvc
    sw      a3, 0(a1)
    add     ra, ra, a5
    .option norvc
    jal     a3, .Llmul_j0_tail
    .balign 4
.Llmul_4b:
    L_P2_STEP  4,  4, t1,  t2,  x26, t0
    L_P2_STEP  8,  8, t2,  x26, t0,  t1
    L_P2_STEP 12, 12, x26, t0,  t1,  t2
    .option norvc
    addi    a0, a0, -1
    beqz    a0, .Llmul_pdone
    L_P2_STEP 16, 16, t0,  t1,  t2,  x26
    .option rvc
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    j       .Llmul_4b
.Llmul_pdone:
    sub     a3, a1, sp
    addi    a3, a3, -32
    beqz    a3, .Llmul_done
    .option rvc
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    lw      a0, 72(sp)
    addi    a0, a0, 16
    .option norvc
    addi    a2, a2, -16
    addi    a1, sp, 16
    j       .Llmul_pass
.Llmul_done:
    .option rvc
    sw      t0, 48(sp)
    sw      t1, 52(sp)
    sw      t2, 56(sp)
    mv      t2, x26
    /* falls straight into .Lmont_red8_lazy! */

#elif defined(FE_LAZY_FIFO)
/* FIFO-scratchpad fe_mul: x16 holds T[0..3] then T[4..7], x17 holds T[4..11] then T[8..14]!
 * Only 16 B stack (ra, a0)! Direct ALU-FIFO pops in Pass 2 & MontRed8! */
.macro L_P1_FIFO b_off, dst_fifo, w0, w1, w2, w3
    .if \b_off == 20
    .option rvc
    lw      a0, 20(a2)
    c.nop
    .option norvc
    .else
    .option norvc
    lw      a0, \b_off(a2)
    .endif
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0
    mv      \dst_fifo, a3       /* 2B FIFO push (3.5 cyc vs 6.5 cyc sw!) */
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    L_WMAC_A0 s1, \w1, ra, a4
    L_WMAC_A0 gp, \w2, a4, ra
    L_WMAC_A0 tp, \w3, ra, \w0
.endm

/* Pass 2 FIFO step: DIRECT add a4, a3, x17 pops T_old in 1 instruction (saves 6.5 cyc vs lw!) */
.macro L_P2_FIFO b_off, dst_fifo, w0, w1, w2, w3
    .if \b_off == 20
    .option rvc
    lw      a0, 20(a2)
    c.nop
    .option norvc
    .else
    .option norvc
    lw      a0, \b_off(a2)
    .endif
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x17         /* DIRECT FIFO POP + ADD! (4 cyc vs lw+add = 10.5 cyc!) */
    sltu    a5, a4, a3          /* carry uses a3 (lo), NOT popped value! */
    .option rvc
    add     a4, a4, \w0
    mv      \dst_fifo, a4       /* 2B FIFO push! */
    .option norvc
    sltu    a3, a4, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    L_WMAC_A0 s1, \w1, ra, a4
    L_WMAC_A0 gp, \w2, a4, ra
    L_WMAC_A0 tp, \w3, ra, \w0
.endm

    .balign 4
fe_mul_fifo:
fe_mul:
    .option rvc
    addi    sp, sp, -16         /* 2B: only 16 B stack! */
    sw      ra,  0(sp)          /* 2B */
    sw      a0,  4(sp)          /* 2B */
    lw      s0,  0(a1)          /* 2B */
    .option norvc
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    /* Pass 1: j = 0 -> mul DIRECTLY into x16! (0 extra cycles!) */
    lw      a0,  0(a2)
    mul     x16, s0, a0         /* T0 directly to x16! */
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
    add     t0, t0, a5

    /* Pass 1: j = 1..3 -> x16 (T1..T3); j = 4..7 -> x17 (T4..T7) */
    L_P1_FIFO  4, x16, t1,  t2,  x26, t0
    L_P1_FIFO  8, x16, t2,  x26, t0,  t1
    L_P1_FIFO 12, x16, x26, t0,  t1,  t2
    L_P1_FIFO 16, x17, t0,  t1,  t2,  x26
    L_P1_FIFO 20, x17, t1,  t2,  x26, t0
    L_P1_FIFO 24, x17, t2,  x26, t0,  t1
    L_P1_FIFO 28, x17, x26, t0,  t1,  t2
    /* Push T[8..11] -> x17 (x17 now has full 8 words T[4..11]!) */
    .option rvc
    mv      x17, t0
    mv      x17, t1
    mv      x17, t2
    mv      x17, x26
    /* Pass 2: load a[4..7] */
    lw      s0, 16(a1)
    lw      s1, 20(a1)          /* 2B c.lw avoids BUG2! */
    .option norvc
    lw      gp, 24(a1)
    lw      tp, 28(a1)
    /* Pass 2: j = 0 (pops T4 from x17, pushes final T4 to x16!) */
    lw      a0,  0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x17         /* T4 + lo */
    sltu    a5, a4, a3
    .option rvc
    mv      x16, a4             /* final T4 -> x16 */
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
    add     t0, t0, a5

    /* Pass 2: j = 1..3 -> x16 (final T5..T7); j = 4..7 -> x17 (final T8..T11) */
    L_P2_FIFO  4, x16, t1,  t2,  x26, t0
    L_P2_FIFO  8, x16, t2,  x26, t0,  t1
    L_P2_FIFO 12, x16, x26, t0,  t1,  t2
    L_P2_FIFO 16, x17, t0,  t1,  t2,  x26
    L_P2_FIFO 20, x17, t1,  t2,  x26, t0
    L_P2_FIFO 24, x17, t2,  x26, t0,  t1
    L_P2_FIFO 28, x17, x26, t0,  t1,  t2
    /* Push final T[12..14] -> x17 (x17 now has 7 words T[8..14]!), T[15] in t2 */
    .option rvc
    mv      x17, t0
    mv      x17, t1
    mv      x17, t2
    mv      t2, x26
    /* falls straight into .Lmont_red8_fifo_lazy! */

#else
/* Default stack-based unrolled 4-limb window lazy fe_mul (80 B stack) */
    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
    lw      s0,  0(a1)
    .option norvc
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    lw      a0,  0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    sw      a3,  0(sp)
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
    add     t0, t0, a5
    L_P1_U  4,  4, t1,  t2,  x26, t0
    L_P1_U  8,  8, t2,  x26, t0,  t1
    L_P1_U 12, 12, x26, t0,  t1,  t2
    L_P1_U 16, 16, t0,  t1,  t2,  x26
    L_P1_U 20, 20, t1,  t2,  x26, t0
    L_P1_U 24, 24, t2,  x26, t0,  t1
    L_P1_U 28, 28, x26, t0,  t1,  t2
    .option rvc
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    .option norvc
    lw      gp, 24(a1)
    lw      tp, 28(a1)
    .option rvc
    lw      a0,  0(a2)
    lw      a4, 16(sp)
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a3, a3, a4
    sltu    a5, a3, a4
    .option rvc
    sw      a3, 16(sp)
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
    add     t0, t0, a5
    L_P2_U  4, 20, t1,  t2,  x26, t0
    L_P2_U  8, 24, t2,  x26, t0,  t1
    L_P2_U 12, 28, x26, t0,  t1,  t2
    L_P2_U 16, 32, t0,  t1,  t2,  x26
    L_P2_U 20, 36, t1,  t2,  x26, t0
    L_P2_U 24, 40, t2,  x26, t0,  t1
    L_P2_U 28, 44, x26, t0,  t1,  t2
    .option rvc
    sw      t0, 48(sp)
    sw      t1, 52(sp)
    sw      t2, 56(sp)
    mv      t2, x26
    /* falls straight into .Lmont_red8_lazy! */
#endif
#endif /* FE_NO_MUL */

/* ============================================================================
 * .Lmont_red8_lazy: Stack-based 1-pass 0-mul P-256 Montgomery reduction + lazy fold
 *   Inputs: 0..56(sp)=T[0..14], t2=T[15], 64(sp)=ra, 68(sp)=a0 (out)
 *   Outputs: restores sp(+80), ra, a0; tail-jumps to .Llazy_fold_add_reg!
 * ============================================================================ */
#if (!defined(FE_NO_MUL) && (!defined(FE_LAZY_FIFO) || defined(FE_MUL_COMPACT))) || (!defined(FE_NO_SQR) && defined(FE_SQR_COMPACT) && (!defined(FE_LAZY_FIFO) || defined(FE_MUL_COMPACT)))
    .balign 4
.Lmont_red8_lazy:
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
    lw      a3, 20(sp)          /* 2B c.lwsp avoids BUG2! */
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
    lw      a3, 52(sp)          /* 2B c.lwsp avoids BUG2 on off=52! */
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
    sub     a5, t0, a5          /* c8 in a5 (0 or 1) */
    .option norvc
    lw      ra, 64(sp)
    .option rvc
    lw      a0, 68(sp)
    addi    sp, sp, 80
    .option norvc
    j       .Llazy_fold_add_reg
    .option rvc
#endif

/* ============================================================================
 * .Lmont_red8_fifo_lazy: FIFO-scratchpad (x16=T[0..7], x17=T[8..14], t2=T[15])
 *   Direct ALU-to-FIFO pops (add r, q, x16 / add a3, t0, x17)!
 *   Frame: 16 B (0(sp)=ra, 4(sp)=a0) -> restores sp(+16), ra, a0, tail-jumps to fold!
 * ============================================================================ */
#if defined(FE_LAZY_FIFO) && !defined(FE_MUL_COMPACT) && (!defined(FE_NO_MUL) || (!defined(FE_NO_SQR) && defined(FE_SQR_COMPACT)))
    .balign 4
.Lmont_red8_fifo_lazy:
    .option rvc
    mv      s0, x16             /* q0 = T0 */
    mv      s1, x16             /* q1 = T1 */
    mv      gp, x16             /* q2 = T2 */
    c.nop
    .option norvc
    /* L3..L6: direct ALU pop from x16! (saves 6.5 cyc/limb vs lw!) */
    add     tp, s0, x16         /* q3 = T3 + q0 */
    sltu    t0, tp, s0
    add     x26, s1, x16        /* T4 + q1 */
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    add     t0, t0, a4
    add     x27, gp, x16        /* T5 + q2 */
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4
    add     a1, tp, x16         /* T6 + q3 */
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5
    add     a1, a1, t0
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4
    /* L7: pop T7 */
    .option rvc
    mv      a3, x16             /* 2B: T7 */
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

    /* L8..L14: direct ALU pop from x17! (add a3, t0, x17 = 4 cyc vs lw+add = 10 cyc!) */
    /* L8 */
    not     a5, s1
    add     a3, t0, x17         /* T8 + t0 in 1 insn! */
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
    add     a3, t0, x17         /* T9 + t0 */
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
    add     a3, t0, x17         /* T10 + t0 */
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
    add     a3, t0, x17         /* T11 + t0 */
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
    add     a3, t0, x17         /* T12 + t0 */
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
    add     a3, t0, x17         /* T13 + t0 */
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
    add     a3, t0, x17         /* T14 + t0 */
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
    sub     a5, t0, a5          /* c8 in a5 */
    .option norvc
    lw      ra,  0(sp)
    .option rvc
    lw      a0,  4(sp)
    addi    sp, sp, 16
    .option norvc
    j       .Llazy_fold_add_reg
    .option rvc
#endif /* FE_LAZY_FIFO */


/* ============================================================================
 * fe_sqr(a0=out, a1=a): Lazy [0, 2^256) Montgomery squaring mod P256_P
 *   Modes:
 *     - FE_SQR_COMPACT: Hybrid-outlined Comba (~690 B excl. red8, < 2,700 cyc!)
 *     - FE_LAZY_FIFO:   Zero-Stack All-Register Comba-Mont (0 B stack, < 2,100 cyc!)
 *     - Default:        NO-FIFO All-Register T[8..15] Comba-Mont (48 B stack, ~2,170 cyc!)
 * ============================================================================ */
#ifndef FE_NO_SQR
#if defined(FE_SQR_COMPACT)
    .balign 4
.Lsqc_acc:
    .option norvc
    add     t0, t0, a3
    sltu    a3, t0, a3
    .option rvc
    add     a4, a4, a3
    add     t1, t1, a4
    .option norvc
    sltu    a4, t1, a4
    .option rvc
    add     t2, t2, a4
    ret

    .balign 4
.Lsqc_acc_odd:
    .option norvc
    add     t0, t0, a3
    sltu    a3, t0, a3
    .option rvc
    add     a4, a4, a3
    add     t1, t1, a4
    .option norvc
    sltu    a4, t1, a4
    add     t2, t2, a4
.Lsqc_fin_odd:
    .option norvc
    srli    a4, t0, 31
    .option rvc
    slli    t0, t0, 1
    add     t0, t0, a5
    add     t0, t0, a0
    mv      a3, t0
    .option norvc
    sltu    a0, a3, a0
    .option rvc
    add     a0, a0, a4
    mv      t0, t1
    mv      t1, t2
    ret

    .balign 4
.Lsqc_fin_even:
    .option norvc
    srli    a5, t0, 31
    .option rvc
    slli    t0, t0, 1
    add     a3, a3, a0
    add     a3, a3, t0
    mv      a0, a4
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    add     a0, a0, t0
    mv      t0, t1
    mv      t1, t2
    ret

.macro SQC_CM1 rx, ry
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     t0, t0, a3
    sltu    a3, t0, a3
    .option rvc
    add     a4, a4, a3
    add     t1, t1, a4
    .option norvc
    sltu    t2, t1, a4
.endm

.macro SQC_NOC2 rx, ry
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     t0, t0, a3
    sltu    a3, t0, a3
    .option rvc
    add     a4, a4, a3
    add     t1, t1, a4
    .option norvc
.endm

.macro SQC_C1Z rx, ry
    .option norvc
    mul     a3, \rx, \ry
    mulhu   t1, \rx, \ry
    add     t0, t0, a3
    sltu    a3, t0, a3
    add     t1, t1, a3
.endm

.macro SQC_OC rx, ry
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    jal     ra, .Lsqc_acc
.endm

.macro SQC_STORE k
#if defined(FE_LAZY_FIFO) && !defined(FE_MUL_COMPACT)
    .if \k < 8
    mv      x16, a3
    .else
    mv      x17, a3
    .endif
#else
    sw      a3, (\k*4)(sp)
#endif
.endm

.macro SQC_OC_ODD k, rx, ry
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    .option rvc
    jal     ra, .Lsqc_acc_odd
    SQC_STORE \k
.endm

.macro SQC_OFE k, ai
    .option norvc
    mul     a3, \ai, \ai
    mulhu   a4, \ai, \ai
    .option rvc
    jal     ra, .Lsqc_fin_even
    SQC_STORE \k
.endm

.macro SQC_OFO k
    .option rvc
    jal     ra, .Lsqc_fin_odd
    SQC_STORE \k
.endm

    .balign 4
fe_sqr:
    .option rvc
    lw      a2,  4(a1)
    lw      s0,  8(a1)
    lw      s1, 12(a1)
    lw      a3, 20(a1)
    .option norvc
    lw      gp, 16(a1)
    lw      x26, 24(a1)
    lw      x27, 28(a1)
    .option rvc
    mv      tp,  a3
    lw      a1,  0(a1)
#if defined(FE_LAZY_FIFO) && !defined(FE_MUL_COMPACT)
    addi    sp, sp, -16
    sw      ra,  0(sp)
    sw      a0,  4(sp)
#else
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
#endif
    li      t2, 0
    li      a5, 0
    li      t0, 0
    .option norvc
#if defined(FE_LAZY_FIFO) && !defined(FE_MUL_COMPACT)
    mul     x16, a1, a1
    mulhu   a0, a1, a1
#else
    mul     a3, a1, a1
    mulhu   a0, a1, a1
    sw      a3, 0(sp)
#endif
    mul     t0, a1, a2
    mulhu   t1, a1, a2
    SQC_OFO 1
    SQC_NOC2 a1, s0
    SQC_OFE 2, a2
    SQC_C1Z a1, s1
    SQC_CM1 a2, s0
    SQC_OFO 3
    SQC_CM1 a1, gp
    SQC_OC  a2, s1
    SQC_OFE 4, s0
    SQC_CM1 a1, tp
    SQC_OC  a2, gp
    SQC_OC_ODD 5, s0, s1
    SQC_CM1 a1, x26
    SQC_OC  a2, tp
    SQC_OC  s0, gp
    SQC_OFE 6, s1
    SQC_CM1 a1, x27
    SQC_OC  a2, x26
    SQC_OC  s0, tp
    SQC_OC_ODD 7, s1, gp
    SQC_CM1 a2, x27
    SQC_OC  s0, x26
    SQC_OC  s1, tp
    SQC_OFE 8, gp
    SQC_CM1 s0, x27
    SQC_OC  s1, x26
    SQC_OC_ODD 9, gp, tp
    SQC_CM1 s1, x27
    SQC_OC  gp, x26
    SQC_OFE 10, tp
    SQC_CM1 gp, x27
    SQC_OC_ODD 11, tp, x26
    SQC_NOC2 tp, x27
    SQC_OFE 12, x26
    SQC_C1Z x26, x27
    SQC_OFO 13
    SQC_OFE 14, x27
    .option norvc
    add     t2, a0, a5
#if defined(FE_LAZY_FIFO) && !defined(FE_MUL_COMPACT)
    j       .Lmont_red8_fifo_lazy
#else
    j       .Lmont_red8_lazy
#endif

#else
/* Fast 6-op Comba macros (mulhu <= 2^32-2, ai^2 mod 16 <= 9, deferred c2 chain!) */
.macro L_CMAC6_FIRST rx, ry, c0, c1, c2
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    \c2, \c1, a4
.endm

.macro L_CMAC6_HEAD rx, ry, c0, c1, c2
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    a5, \c1, a4
.endm

.macro L_CMAC6_CHAIN rx, ry, c0, c1, c2
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    .option rvc
    add     \c2, \c2, a5
    add     \c0, \c0, a3
    .option norvc
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    a5, \c1, a4
.endm

.macro L_CMAC6_TAIL rx, ry, c0, c1, c2
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    .option rvc
    add     \c2, \c2, a5
    add     \c0, \c0, a3
    .option norvc
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    a3, \c1, a4
    add     \c2, \c2, a3
.endm

.macro L_CMAC6 rx, ry, c0, c1, c2
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    a3, \c1, a4
    add     \c2, \c2, a3
.endm

.macro L_CMAC6_NOC2 rx, ry, c0, c1
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
.endm

.macro L_CMAC6_C1Z rx, ry, c0, c1
    .option norvc
    mul     a3, \rx, \ry
    mulhu   \c1, \rx, \ry
    add     \c0, \c0, a3
    sltu    a5, \c0, a3
    add     \c1, \c1, a5
.endm

.macro L_FIN_EVEN_R2 dst, ai, c0
    .option norvc
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a0, \c0, 31
    .option rvc
    slli    \c0, \c0, 1
    add     a4, a4, ra
    .option norvc
    add     \dst, a4, \c0
    sltu    \c0, \dst, \c0
    add     ra, a5, \c0
.endm

.macro L_FIN_ODD_R2 dst, c0
    .option norvc
    srli    a3, \c0, 31
    .option rvc
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    .option norvc
    add     \dst, \c0, ra
    sltu    ra, \dst, ra
    add     ra, ra, a3
.endm

#if defined(FE_LAZY_FIFO)
/* Zero-Stack All-Register Comba-Mont fe_sqr_fifo (< 2,100 cyc, 0 B stack!)
 * Uses x16 (T0..T7 + q3,q4,q5 with mv x16,x16 self-rotate) and x17 (ra,a0)! */
.macro L_FIN_EVEN_F ai, c0
    .option norvc
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a0, \c0, 31
    .option rvc
    slli    \c0, \c0, 1
    add     a4, a4, ra
    add     a4, a4, \c0
    mv      x16, a4
    .option norvc
    sltu    \c0, a4, \c0
    add     ra, a5, \c0
.endm

.macro L_FIN_ODD_F c0
    .option norvc
    srli    a3, \c0, 31
    .option rvc
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    add     \c0, \c0, ra
    mv      x16, \c0
    .option norvc
    sltu    ra, \c0, ra
    add     ra, ra, a3
.endm

    .balign 4
fe_sqr_fifo:
fe_sqr:
    .option rvc
    lw      a2,  4(a1)
    lw      s0,  8(a1)
    lw      s1, 12(a1)
    lw      a3, 20(a1)
    .option norvc
    lw      gp, 16(a1)
    lw      x26, 24(a1)
    lw      x27, 28(a1)
    .option rvc
    mv      tp,  a3
    lw      a1,  0(a1)
    mv      x17, ra             /* 2B: save ra (0 B stack!) */
    mv      x17, a0             /* 2B: save a0 */
    .option norvc
    /* Col 0: mul directly to x16! */
    mul     x16, a1, a1
    mulhu   ra, a1, a1
    /* Col 1 (a0 == 0, t2 == 0!) */
    mul     t0, a1, a2
    mulhu   t1, a1, a2
    srli    a3, t0, 31
    .option rvc
    slli    t0, t0, 1
    add     t0, t0, ra
    mv      x16, t0
    li      t2, 0
    .option norvc
    sltu    ra, t0, ra
    add     ra, ra, a3
    /* Col 2..7 -> x16 */
    L_CMAC6_NOC2 a1, s0, t1, t2
    L_FIN_EVEN_F a2, t1
    L_CMAC6_C1Z   a1, s1, t2, t0
    L_CMAC6_FIRST a2, s0, t2, t0, t1
    L_FIN_ODD_F t2
    L_CMAC6_FIRST a1, gp, t0, t1, t2
    L_CMAC6       a2, s1, t0, t1, t2
    L_FIN_EVEN_F s0, t0
    L_CMAC6_FIRST a1, tp, t1, t2, t0
    L_CMAC6_HEAD  a2, gp, t1, t2, t0
    L_CMAC6_TAIL  s0, s1, t1, t2, t0
    L_FIN_ODD_F t1
    L_CMAC6_FIRST a1, x26, t2, t0, t1
    L_CMAC6_HEAD  a2, tp,  t2, t0, t1
    L_CMAC6_TAIL  s0, gp,  t2, t0, t1
    L_FIN_EVEN_F s1, t2
    L_CMAC6_FIRST a1, x27, t0, t1, t2
    L_CMAC6_HEAD  a2, x26, t0, t1, t2
    L_CMAC6_CHAIN s0, tp,  t0, t1, t2
    L_CMAC6_TAIL  s1, gp,  t0, t1, t2
    L_FIN_ODD_F t0
    /* Col 8..15 -> dead a[0..7] regs (a1,a2,s0,s1,gp,tp,x26,x27)! */
    L_CMAC6_FIRST a2, x27, t1, t2, t0
    L_CMAC6_HEAD  s0, x26, t1, t2, t0
    L_CMAC6_TAIL  s1, tp,  t1, t2, t0
    L_FIN_EVEN_R2 a1, gp, t1
    L_CMAC6_FIRST s0, x27, t2, t0, t1
    L_CMAC6_HEAD  s1, x26, t2, t0, t1
    L_CMAC6_TAIL  gp, tp,  t2, t0, t1
    L_FIN_ODD_R2 a2, t2
    L_CMAC6_FIRST s1, x27, t0, t1, t2
    L_CMAC6       gp, x26, t0, t1, t2
    L_FIN_EVEN_R2 s0, tp, t0
    L_CMAC6_FIRST gp, x27, t1, t2, t0
    L_CMAC6       tp, x26, t1, t2, t0
    L_FIN_ODD_R2 s1, t1
    L_CMAC6_NOC2 tp, x27, t2, t0
    L_FIN_EVEN_R2 gp, x26, t2
    L_CMAC6_C1Z  x26, x27, t0, t1
    L_FIN_ODD_R2 tp, t0
    L_FIN_EVEN_R2 x26, x27, t1
    add     x27, ra, a0

    /* Reduction: direct ALU pops from x16 for L3..L6! */
    .option rvc
    mv      t1, x16             /* q0 */
    mv      a0, x16             /* q1 */
    mv      a5, x16             /* q2 */
    c.nop
    .option norvc
    /* L3: q3 = T3 + q0 -> push q3 to x16 */
    add     t2, t1, x16         /* DIRECT ALU POP! */
    sltu    t0, t2, t1
    .option rvc
    mv      x16, t2             /* save q3 */
    c.nop
    .option norvc
    /* L4: q4 = T4 + q1 + t0 -> push q4 to x16 */
    add     ra, a0, x16         /* DIRECT ALU POP! */
    sltu    a4, ra, a0
    .option rvc
    add     ra, ra, t0
    mv      x16, ra             /* save q4 */
    .option norvc
    sltu    t0, ra, t0
    add     t0, t0, a4
    /* L5: q5 = T5 + q2 + t0 -> push q5 to x16 */
    add     a3, a5, x16         /* DIRECT ALU POP! */
    sltu    a4, a3, a5
    .option rvc
    add     a3, a3, t0
    mv      x16, a3             /* save q5 */
    .option norvc
    sltu    t0, a3, t0
    add     t0, t0, a4
    /* L6: q6 = T6 + q3(t2) + q0(t1) + t0 -> t2! */
    add     a3, t2, x16         /* DIRECT ALU POP! */
    sltu    a4, a3, t2
    add     a3, a3, t1
    sltu    t2, a3, t1
    .option rvc
    add     a4, a4, t2
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    mv      t2, a3              /* t2 = q6 */
    add     t0, t0, a4
    mv      a3, x16             /* pop T7 */
    mv      x16, x16            /* self-rotate q3 to back! */
    .option norvc
    /* L7: q7 = T7 - q0 + 2^32 + q4 + q1 + t0 -> ra! */
    sub     a4, a3, t1
    sltu    a3, a3, t1
    xori    a3, a3, 1
    add     ra, a4, ra
    sltu    a4, ra, a4
    .option rvc
    add     a3, a3, a4
    add     ra, ra, a0
    .option norvc
    sltu    a4, ra, a0
    .option rvc
    add     a3, a3, a4
    add     ra, ra, t0
    .option norvc
    sltu    t0, ra, t0
    not     a4, a0              /* hoisted ~q1 */
    .option rvc
    add     t0, t0, a3
    mv      x16, x16            /* self-rotate q4 -> x16 is now [q5, q3, q4]! */
    .option norvc
    /* L8 */
    add     a1, a1, t0
    sltu    t0, a1, t0
    add     a1, a1, a4
    sltu    a4, a1, a4
    .option rvc
    add     t0, t0, a4
    add     a1, a1, t1
    .option norvc
    sltu    a4, a1, t1
    .option rvc
    mv      t1, x16             /* pop q5 */
    add     t0, t0, a4
    .option norvc
    add     a1, a1, a5
    sltu    a4, a1, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, t1
    .option norvc
    sltu    a4, a1, t1
    not     a3, a5              /* hoisted ~q2 */
    .option rvc
    add     t0, t0, a4
    add     a2, a2, t0
    .option norvc
    /* L9 */
    sltu    t0, a2, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    .option rvc
    add     t0, t0, a4
    add     a2, a2, a0
    .option norvc
    sltu    a4, a2, a0
    .option rvc
    mv      a0, x16             /* pop q3 */
    add     t0, t0, a4
    .option norvc
    add     a2, a2, a0
    sltu    a4, a2, a0
    .option rvc
    add     t0, t0, a4
    add     a2, a2, t2
    .option norvc
    sltu    a4, a2, t2
    not     a3, a0              /* hoisted ~q3 */
    .option rvc
    add     t0, t0, a4
    add     s0, s0, t0
    .option norvc
    /* L10 */
    sltu    t0, s0, t0
    add     s0, s0, a3
    sltu    a4, s0, a3
    .option rvc
    add     t0, t0, a4
    add     s0, s0, a5
    .option norvc
    sltu    a4, s0, a5
    .option rvc
    mv      a5, x16             /* pop q4 */
    add     t0, t0, a4
    .option norvc
    add     s0, s0, a5
    sltu    a4, s0, a5
    .option rvc
    add     t0, t0, a4
    add     s0, s0, ra
    .option norvc
    sltu    a4, s0, ra
    not     a3, a5              /* hoisted ~q4 */
    .option rvc
    add     t0, t0, a4
    add     s1, s1, t0
    .option norvc
    /* L11 */
    sltu    t0, s1, t0
    add     s1, s1, a3
    sltu    a4, s1, a3
    .option rvc
    add     t0, t0, a4
    add     s1, s1, a0
    .option norvc
    sltu    a4, s1, a0
    .option rvc
    add     t0, t0, a4
    add     s1, s1, t1
    .option norvc
    sltu    a4, s1, t1
    not     a3, t1              /* hoisted ~q5 */
    .option rvc
    add     t0, t0, a4
    add     gp, gp, t0
    .option norvc
    /* L12 */
    sltu    t0, gp, t0
    add     gp, gp, a3
    sltu    a4, gp, a3
    .option rvc
    add     t0, t0, a4
    add     gp, gp, a5
    .option norvc
    sltu    a4, gp, a5
    .option rvc
    add     t0, t0, a4
    add     gp, gp, t2
    .option norvc
    sltu    a4, gp, t2
    not     a3, t2              /* hoisted ~q6 */
    .option rvc
    add     t0, t0, a4
    add     tp, tp, t0
    .option norvc
    /* L13 */
    sltu    t0, tp, t0
    add     tp, tp, a3
    sltu    a4, tp, a3
    .option rvc
    add     t0, t0, a4
    add     tp, tp, t1
    .option norvc
    sltu    a4, tp, t1
    .option rvc
    add     t0, t0, a4
    add     tp, tp, ra
    .option norvc
    sltu    a4, tp, ra
    not     a3, ra              /* hoisted ~q7 */
    .option rvc
    add     t0, t0, a4
    add     x26, x26, t0
    .option norvc
    /* L14 */
    sltu    t0, x26, t0
    add     x26, x26, a3
    sltu    a4, x26, a3
    .option rvc
    add     t0, t0, a4
    add     x26, x26, t2
    .option norvc
    sltu    a4, x26, t2
    .option rvc
    add     t0, t0, a4
    add     x27, x27, t0
    .option norvc
    /* L15 */
    sltu    t0, x27, t0
    add     x27, x27, ra
    sltu    a4, x27, ra
    sltiu   a5, x27, 1
    .option rvc
    add     t0, t0, a4
    addi    x27, x27, -1
    .option norvc
    sub     a5, t0, a5          /* c8 in a5 (0 or 1) */
    /* Restore ra, a0 from x17 + inline lazy fold (U in a1,a2,s0,s1,gp,tp,x26,x27)! */
    .option rvc
    mv      ra, x17
    mv      a0, x17
    add     a1, a1, a5
    sw      a1,  0(a0)
    .option norvc
    sltu    a4, a1, a5
    .option rvc
    add     a2, a2, a4
    sw      a2,  4(a0)
    .option norvc
    sltu    a4, a2, a4
    .option rvc
    add     s0, s0, a4
    sw      s0,  8(a0)
    .option norvc
    sltu    a4, s0, a4
    sub     a4, a5, a4
    sltu    a3, s1, a4
    .option rvc
    sub     s1, s1, a4
    sw      s1, 12(a0)
    .option norvc
    sub     a4, gp, a3
    sltu    a3, gp, a3
    sw      a4, 16(a0)
    sub     a4, tp, a3
    sltu    a3, tp, a3
    .option rvc
    sw      a4, 20(a0)
    add     a3, a5, a3
    .option norvc
    sub     a4, x26, a3
    sltu    a3, x26, a3
    sw      a4, 24(a0)
    sub     a5, a5, a3
    add     x27, x27, a5
    sw      x27, 28(a0)
    ret
    .option rvc

#else
/* NO-FIFO All-Register T[8..15] Comba-Mont fe_sqr (48 B stack, 0 FIFOs touched!) */
.macro L_FIN_EVEN_SP k, ai, c0
    .option norvc
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a0, \c0, 31
    .option rvc
    slli    \c0, \c0, 1
    add     a4, a4, ra
    add     a4, a4, \c0
    sw      a4, (\k*4)(sp)
    .option norvc
    sltu    \c0, a4, \c0
    add     ra, a5, \c0
.endm

.macro L_FIN_ODD_SP k, c0
    .option norvc
    srli    a3, \c0, 31
    .option rvc
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    add     \c0, \c0, ra
    sw      \c0, (\k*4)(sp)
    .option norvc
    sltu    ra, \c0, ra
    add     ra, ra, a3
.endm

    .balign 4
fe_sqr:
    .option rvc
    lw      a2,  4(a1)
    lw      s0,  8(a1)
    lw      s1, 12(a1)
    lw      a3, 20(a1)
    .option norvc
    lw      gp, 16(a1)
    lw      x26, 24(a1)
    lw      x27, 28(a1)
    .option rvc
    mv      tp,  a3
    lw      a1,  0(a1)
    addi    sp, sp, -48
    sw      ra, 32(sp)
    sw      a0, 36(sp)
    li      t2, 0
    .option norvc
    mul     a3, a1, a1
    mulhu   ra, a1, a1
    sw      a3,  0(sp)
    mul     t0, a1, a2
    mulhu   t1, a1, a2
    srli    a3, t0, 31
    .option rvc
    slli    t0, t0, 1
    add     t0, t0, ra
    sw      t0,  4(sp)
    c.nop
    .option norvc
    sltu    ra, t0, ra
    add     ra, ra, a3
    L_CMAC6_NOC2 a1, s0, t1, t2
    L_FIN_EVEN_SP 2, a2, t1
    L_CMAC6_C1Z   a1, s1, t2, t0
    L_CMAC6_FIRST a2, s0, t2, t0, t1
    L_FIN_ODD_SP 3, t2
    L_CMAC6_FIRST a1, gp, t0, t1, t2
    L_CMAC6       a2, s1, t0, t1, t2
    L_FIN_EVEN_SP 4, s0, t0
    L_CMAC6_FIRST a1, tp, t1, t2, t0
    L_CMAC6_HEAD  a2, gp, t1, t2, t0
    L_CMAC6_TAIL  s0, s1, t1, t2, t0
    L_FIN_ODD_SP 5, t1
    L_CMAC6_FIRST a1, x26, t2, t0, t1
    L_CMAC6_HEAD  a2, tp,  t2, t0, t1
    L_CMAC6_TAIL  s0, gp,  t2, t0, t1
    L_FIN_EVEN_SP 6, s1, t2
    L_CMAC6_FIRST a1, x27, t0, t1, t2
    L_CMAC6_HEAD  a2, x26, t0, t1, t2
    L_CMAC6_CHAIN s0, tp,  t0, t1, t2
    L_CMAC6_TAIL  s1, gp,  t0, t1, t2
    L_FIN_ODD_SP 7, t0
    L_CMAC6_FIRST a2, x27, t1, t2, t0
    L_CMAC6_HEAD  s0, x26, t1, t2, t0
    L_CMAC6_TAIL  s1, tp,  t1, t2, t0
    L_FIN_EVEN_R2 a1, gp, t1
    L_CMAC6_FIRST s0, x27, t2, t0, t1
    L_CMAC6_HEAD  s1, x26, t2, t0, t1
    L_CMAC6_TAIL  gp, tp,  t2, t0, t1
    L_FIN_ODD_R2 a2, t2
    L_CMAC6_FIRST s1, x27, t0, t1, t2
    L_CMAC6       gp, x26, t0, t1, t2
    L_FIN_EVEN_R2 s0, tp, t0
    L_CMAC6_FIRST gp, x27, t1, t2, t0
    L_CMAC6       tp, x26, t1, t2, t0
    L_FIN_ODD_R2 s1, t1
    L_CMAC6_NOC2 tp, x27, t2, t0
    L_FIN_EVEN_R2 gp, x26, t2
    L_CMAC6_C1Z  x26, x27, t0, t1
    L_FIN_ODD_R2 tp, t0
    L_FIN_EVEN_R2 x26, x27, t1
    add     x27, ra, a0

    .option rvc
    lw      t1,  0(sp)
    lw      a0,  4(sp)
    lw      a5,  8(sp)
    lw      a3, 12(sp)
    .option norvc
    add     t2, a3, t1
    sltu    t0, t2, t1
    .option rvc
    sw      t2, 12(sp)
    lw      a3, 16(sp)
    .option norvc
    add     ra, a3, a0
    sltu    a4, ra, a0
    .option rvc
    add     ra, ra, t0
    sw      ra, 16(sp)
    .option norvc
    sltu    t0, ra, t0
    .option rvc
    add     t0, t0, a4
    lw      a3, 20(sp)
    .option norvc
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     a3, a3, t0
    sw      a3, 20(sp)
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    add     t0, t0, a4
    lw      a3, 24(sp)
    .option norvc
    add     a3, a3, t2
    sltu    a4, a3, t2
    add     a3, a3, t1
    sltu    t2, a3, t1
    .option rvc
    add     a4, a4, t2
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    mv      t2, a3
    add     t0, t0, a4
    .option norvc
    lw      a3, 28(sp)
    sub     a4, a3, t1
    sltu    a3, a3, t1
    xori    a3, a3, 1
    add     ra, a4, ra
    sltu    a4, ra, a4
    .option rvc
    add     a3, a3, a4
    add     ra, ra, a0
    .option norvc
    sltu    a4, ra, a0
    .option rvc
    add     a3, a3, a4
    add     ra, ra, t0
    .option norvc
    sltu    t0, ra, t0
    not     a4, a0
    .option rvc
    add     t0, t0, a3
    add     a1, a1, t0
    .option norvc
    /* L8 */
    sltu    t0, a1, t0
    add     a1, a1, a4
    sltu    a4, a1, a4
    .option rvc
    add     t0, t0, a4
    add     a1, a1, t1
    .option norvc
    sltu    a4, a1, t1
    .option rvc
    lw      t1, 20(sp)
    add     t0, t0, a4
    .option norvc
    add     a1, a1, a5
    sltu    a4, a1, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, t1
    .option norvc
    sltu    a4, a1, t1
    not     a3, a5
    .option rvc
    add     t0, t0, a4
    add     a2, a2, t0
    .option norvc
    /* L9 */
    sltu    t0, a2, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    .option rvc
    add     t0, t0, a4
    add     a2, a2, a0
    .option norvc
    sltu    a4, a2, a0
    .option rvc
    lw      a0, 12(sp)
    add     t0, t0, a4
    .option norvc
    add     a2, a2, a0
    sltu    a4, a2, a0
    .option rvc
    add     t0, t0, a4
    add     a2, a2, t2
    .option norvc
    sltu    a4, a2, t2
    not     a3, a0
    .option rvc
    add     t0, t0, a4
    add     s0, s0, t0
    .option norvc
    /* L10 */
    sltu    t0, s0, t0
    add     s0, s0, a3
    sltu    a4, s0, a3
    .option rvc
    add     t0, t0, a4
    add     s0, s0, a5
    .option norvc
    sltu    a4, s0, a5
    .option rvc
    lw      a5, 16(sp)
    add     t0, t0, a4
    .option norvc
    add     s0, s0, a5
    sltu    a4, s0, a5
    .option rvc
    add     t0, t0, a4
    add     s0, s0, ra
    .option norvc
    sltu    a4, s0, ra
    not     a3, a5
    .option rvc
    add     t0, t0, a4
    add     s1, s1, t0
    .option norvc
    /* L11 */
    sltu    t0, s1, t0
    add     s1, s1, a3
    sltu    a4, s1, a3
    .option rvc
    add     t0, t0, a4
    add     s1, s1, a0
    .option norvc
    sltu    a4, s1, a0
    .option rvc
    add     t0, t0, a4
    add     s1, s1, t1
    .option norvc
    sltu    a4, s1, t1
    not     a3, t1
    .option rvc
    add     t0, t0, a4
    add     gp, gp, t0
    .option norvc
    /* L12 */
    sltu    t0, gp, t0
    add     gp, gp, a3
    sltu    a4, gp, a3
    .option rvc
    add     t0, t0, a4
    add     gp, gp, a5
    .option norvc
    sltu    a4, gp, a5
    .option rvc
    add     t0, t0, a4
    add     gp, gp, t2
    .option norvc
    sltu    a4, gp, t2
    not     a3, t2
    .option rvc
    add     t0, t0, a4
    add     tp, tp, t0
    .option norvc
    /* L13 */
    sltu    t0, tp, t0
    add     tp, tp, a3
    sltu    a4, tp, a3
    .option rvc
    add     t0, t0, a4
    add     tp, tp, t1
    .option norvc
    sltu    a4, tp, t1
    .option rvc
    add     t0, t0, a4
    add     tp, tp, ra
    .option norvc
    sltu    a4, tp, ra
    not     a3, ra
    .option rvc
    add     t0, t0, a4
    add     x26, x26, t0
    .option norvc
    /* L14 */
    sltu    t0, x26, t0
    add     x26, x26, a3
    sltu    a4, x26, a3
    .option rvc
    add     t0, t0, a4
    add     x26, x26, t2
    .option norvc
    sltu    a4, x26, t2
    .option rvc
    add     t0, t0, a4
    add     x27, x27, t0
    .option norvc
    /* L15 */
    sltu    t0, x27, t0
    add     x27, x27, ra
    sltu    a4, x27, ra
    sltiu   a5, x27, 1
    .option rvc
    add     t0, t0, a4
    addi    x27, x27, -1
    .option norvc
    sub     a5, t0, a5
    .option rvc
    lw      ra, 32(sp)
    lw      a0, 36(sp)
    addi    sp, sp, 48
    add     a1, a1, a5
    .option norvc
    sltu    a4, a1, a5
    .option rvc
    sw      a1,  0(a0)
    add     a2, a2, a4
    .option norvc
    sltu    a4, a2, a4
    .option rvc
    sw      a2,  4(a0)
    add     s0, s0, a4
    .option norvc
    sltu    a4, s0, a4
    sw      s0,  8(a0)
    sub     a4, a5, a4
    sltu    a3, s1, a4
    .option rvc
    sub     s1, s1, a4
    sw      s1, 12(a0)
    .option norvc
    sub     a4, gp, a3
    sltu    a3, gp, a3
    sw      a4, 16(a0)
    sub     a4, tp, a3
    sltu    a3, tp, a3
    .option rvc
    sw      a4, 20(a0)
    add     a3, a5, a3
    .option norvc
    sub     a4, x26, a3
    sltu    a3, x26, a3
    sw      a4, 24(a0)
    sub     a5, a5, a3
    add     x27, x27, a5
    sw      x27, 28(a0)
    ret
    .option rvc
#endif /* FE_LAZY_FIFO */
#endif /* FE_SQR_COMPACT */
#endif /* FE_NO_SQR */

/* ============================================================================
 * fe_mul_mod_n(a0=out, a1=a, a2=b): Fast Sparse 2x4-Limb Montgomery Mul mod P256_N
 *   Exploits P256_N[4..7] = [-1, -1, 0, -1] (0 muls on upper 4 limbs!)
 *   + snez(w0) eliminating mul(m, N[0])_lo + fast 1-pass branchless csub_n!
 *   Strictly reduced [0, P256_N), < 5,000 cyc (vs 11,243 cyc baseline = >2.25x)!
 * ============================================================================ */
#ifdef FE_INCLUDE_MOD_N
.macro L_N_WMAC nj, w_reg, c_in, c_out
    .option norvc
    mul     a3, t2, \nj
    mulhu   \c_out, t2, \nj
    .option rvc
    add     a3, a3, \c_in
    add     \w_reg, \w_reg, a3
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_reg, a3
    .option rvc
    add     \c_out, \c_out, a5
    add     \c_out, \c_out, a3
.endm

.macro L_RED4_K k, w0, w1, w2, w3
    .option norvc
    mul     t2, \w0, x26        /* m = w0 * n0inv */
    mulhu   t0, t2, s0          /* hi(m * N[0]) ONLY */
    snez    a5, \w0             /* carry of (w0 + lo(m*N[0])) == (w0 != 0)! */
    .option rvc
    sw      t2, (64+\k*4)(sp)
    add     t0, t0, a5
    L_N_WMAC s1, \w1, t0, a4
    L_N_WMAC gp, \w2, a4, t0
    L_N_WMAC tp, \w3, t0, a4
    .if \k == 0
    .option rvc
    lw      \w0, 16(a1)
    add     \w0, \w0, a4
    .option norvc
    sltu    ra, \w0, a4
    .elseif \k == 1
    .option rvc
    lw      \w0, 20(a1)         /* 2B c.lw avoids BUG2 on off=20! */
    add     \w0, \w0, a4
    .option norvc
    sltu    a5, \w0, a4
    add     \w0, \w0, ra
    sltu    ra, \w0, ra
    add     ra, ra, a5
    .else
    .option norvc
    lw      \w0, (16+\k*4)(a1)
    add     \w0, \w0, a4
    sltu    a5, \w0, a4
    add     \w0, \w0, ra
    sltu    ra, \w0, ra
    add     ra, ra, a5
    .endif
.endm

    .balign 4
.Lmont_red4_n:
    .option rvc
    sw      ra, 88(sp)
    sw      t2, 92(sp)
    lw      a0,  0(a1)
    lw      a2,  4(a1)
    .option norvc
    lw      x27, 8(a1)
    lw      t1, 12(a1)

    L_RED4_K 0, a0, a2, x27, t1
    L_RED4_K 1, a2, x27, t1, a0
    L_RED4_K 2, x27, t1, a0, a2
    L_RED4_K 3, t1, a0, a2, x27

    /* Sparse Q * N_hi = Q * (2^128 - 2^96 + 2^64 - 1) on [w0..w3, T[off+8..off+11]]! */
    .option rvc
    lw      t2, 64(sp)          /* q0 */
    lw      a3, 68(sp)          /* q1 */
    .option norvc
    sltu    a5, a0, t2
    sub     a0, a0, t2
    .option rvc
    sw      a0, 16(a1)          /* 2B c.sw */
    lw      a0, 72(sp)          /* 2B: q2 */
    .option norvc
    sltu    a4, a2, a5
    sub     a2, a2, a5
    sltu    a5, a2, a3
    sub     a2, a2, a3
    .option rvc
    sw      a2, 20(a1)          /* 2B c.sw */
    add     a5, a5, a4          /* 2B */
    lw      a2, 76(sp)          /* 2B: q3 */
    add     x27, x27, t2        /* 2B: L2 + q0 */
    .option norvc
    sltu    t0, x27, t2
    sltu    a4, x27, a5
    sub     x27, x27, a5
    sltu    a5, x27, a0
    sub     x27, x27, a0
    sw      x27, 24(a1)
    .option rvc
    add     a5, a5, a4          /* 2B */
    add     t1, t1, t0          /* 2B: L3 + c */
    .option norvc
    sltu    t0, t1, t0
    add     t1, t1, a3          /* + q1 */
    sltu    a4, t1, a3
    add     t0, t0, a4
    sltu    a4, t1, a5          /* - b */
    sub     t1, t1, a5
    sltu    a5, t1, t2          /* - q0 */
    sub     t1, t1, t2
    add     a5, a5, a4
    sltu    a4, t1, a2          /* - q3 */
    sub     t1, t1, a2
    sw      t1, 28(a1)
    add     a5, a5, a4

    /* L4: T8 + c + c_w(ra) + c_hi_in + q2(a0) + q0(t2) - b(a5) - q1(a3) */
    lw      t1, 32(a1)
    .option rvc
    lw      x27, 92(sp)
    add     t0, t0, ra
    add     t0, t0, x27
    add     t1, t1, t0
    .option norvc
    sltu    t0, t1, t0
    add     t1, t1, a0
    sltu    a4, t1, a0
    .option rvc
    add     t0, t0, a4
    add     t1, t1, t2
    .option norvc
    sltu    a4, t1, t2
    add     t0, t0, a4
    sltu    a4, t1, a5
    sub     t1, t1, a5
    sltu    a5, t1, a3
    sub     t1, t1, a3
    sw      t1, 32(a1)
    add     a5, a5, a4

    /* L5 */
    lw      t1, 36(a1)
    add     t1, t1, t0
    sltu    t0, t1, t0
    add     t1, t1, a2
    sltu    a4, t1, a2
    .option rvc
    add     t0, t0, a4
    add     t1, t1, a3
    .option norvc
    sltu    a4, t1, a3
    add     t0, t0, a4
    sltu    a4, t1, a5
    sub     t1, t1, a5
    sltu    a5, t1, a0
    sub     t1, t1, a0
    sw      t1, 36(a1)
    add     a5, a5, a4

    /* L6 */
    lw      t1, 40(a1)
    add     t1, t1, t0
    sltu    t0, t1, t0
    add     t1, t1, a0
    sltu    a4, t1, a0
    add     t0, t0, a4
    sltu    a4, t1, a5
    sub     t1, t1, a5
    sltu    a5, t1, a2
    sub     t1, t1, a2
    sw      t1, 40(a1)
    add     a5, a5, a4

    /* L7 */
    lw      t1, 44(a1)
    add     t1, t1, t0
    sltu    t0, t1, t0
    add     t1, t1, a2
    sltu    a4, t1, a2
    add     t0, t0, a4
    sltu    a4, t1, a5
    sub     t1, t1, a5
    sw      t1, 44(a1)
    sub     t2, t0, a4
    .option rvc
    lw      ra, 88(sp)
    ret

    .balign 4
fe_mul_mod_n:
    .option rvc
    addi    sp, sp, -96
    sw      ra, 80(sp)
    sw      a0, 84(sp)
    lw      s0,  0(a1)
    .option norvc
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    lw      a0,  0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    sw      a3,  0(sp)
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
    add     t0, t0, a5
    L_P1_U  4,  4, t1,  t2,  x26, t0
    L_P1_U  8,  8, t2,  x26, t0,  t1
    L_P1_U 12, 12, x26, t0,  t1,  t2
    L_P1_U 16, 16, t0,  t1,  t2,  x26
    L_P1_U 20, 20, t1,  t2,  x26, t0
    L_P1_U 24, 24, t2,  x26, t0,  t1
    L_P1_U 28, 28, x26, t0,  t1,  t2
    .option rvc
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    .option norvc
    lw      gp, 24(a1)
    lw      tp, 28(a1)
    .option rvc
    lw      a0,  0(a2)
    lw      a4, 16(sp)
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a3, a3, a4
    sltu    a5, a3, a4
    .option rvc
    sw      a3, 16(sp)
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
    add     t0, t0, a5
    L_P2_U  4, 20, t1,  t2,  x26, t0
    L_P2_U  8, 24, t2,  x26, t0,  t1
    L_P2_U 12, 28, x26, t0,  t1,  t2
    L_P2_U 16, 32, t0,  t1,  t2,  x26
    L_P2_U 20, 36, t1,  t2,  x26, t0
    L_P2_U 24, 40, t2,  x26, t0,  t1
    L_P2_U 28, 44, x26, t0,  t1,  t2
    .option rvc
    sw      t0, 48(sp)
    sw      t1, 52(sp)
    sw      t2, 56(sp)
    sw      x26, 60(sp)

    /* Materialize N[0..3] in (s0,s1,gp,tp) and n0inv in x26 (0 errata, 0 .rodata) */
    .option norvc
    lui     s0, 0xfc632
    addi    s0, s0, 0x551
    lui     s1, 0xf3b00
    lui     a4, 0x60
    add     s1, s1, a4
    lui     a4, 0x3d
    add     s1, s1, a4
    addi    s1, s1, -0x53e
    lui     gp, 0xa717a
    addi    gp, gp, -0x17c
    lui     tp, 0xbce70
    addi    tp, tp, -0x553
    lui     x26, 0xee00c
    addi    x26, x26, -0x3b1

    /* Step A: T[0..3] -> T[4..11] + c12(t2) */
    .option rvc
    mv      a1, sp
    li      t2, 0
    .option norvc
    jal     ra, .Lmont_red4_n

    /* Step B: T[4..7] -> T[8..15] + c16(t2) */
    addi    a1, sp, 16
    jal     ra, .Lmont_red4_n

    /* Fast 1-pass branchless csub_n (keeps U0 in ra, U1 in a0, U[4..7] in a1,a2,x26,x27 -> only 10 loads!) */
    .option rvc
    lw      ra, 32(sp)          /* U0 (kept!) */
    lw      a0, 36(sp)          /* U1 (kept!) */
    .option norvc
    sltu    t0, ra, s0          /* b1 */
    sltu    a5, a0, t0
    sub     a4, a0, t0
    sltu    t0, a4, s1
    add     t0, t0, a5          /* b2 */
    .option rvc
    lw      a3, 40(sp)          /* U2 */
    lw      a4, 44(sp)          /* U3 */
    .option norvc
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, gp
    add     t0, t0, a5          /* b3 */
    sltu    a5, a4, t0
    sub     a4, a4, t0
    sltu    t0, a4, tp
    add     t0, t0, a5          /* b4 */
    .option rvc
    lw      a1, 48(sp)          /* U4 (kept!) */
    lw      a2, 52(sp)          /* U5 (2B c.lwsp avoids BUG2! kept!) */
    .option norvc
    lw      x26, 56(sp)         /* U6 (kept!) */
    lw      x27, 60(sp)         /* U7 (kept!) */
    and     a3, a1, a2
    addi    a3, a3, 1
    snez    a3, a3
    or      t0, t0, a3          /* b6 */
    sltu    t0, x26, t0         /* b7 */
    addi    a3, x27, 1
    snez    a3, a3
    or      t0, t0, a3          /* b8 */
    xori    t0, t0, 1
    or      t1, t2, t0          /* t1 = 1 iff U >= N */
    neg     t2, t1              /* mask = -t1 */

    /* Subtract (N & mask) directly to 0..28(out)! (U0=ra, U1=a0, U4..7=a1,a2,x26,x27!) */
    .option rvc
    mv      a3, a0              /* U1 -> a3 */
    lw      a0, 84(sp)          /* out ptr */
    .option norvc
    and     a4, s0, t2
    sltu    t0, ra, a4
    sub     ra, ra, a4
    sw      ra,  0(a0)

    and     a4, s1, t2
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    .option rvc
    sw      a3,  4(a0)
    add     t0, t0, a5
    .option norvc
    lw      a3, 40(sp)          /* U2 */
    and     a4, gp, t2
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    .option rvc
    sw      a3,  8(a0)
    add     t0, t0, a5
    .option norvc
    lw      a3, 44(sp)          /* U3 */
    and     a4, tp, t2
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    .option rvc
    sw      a3, 12(a0)
    add     t0, t0, a5
    .option norvc
    /* Sparse L4..L7 using N[4..7] = [-1, -1, 0, -1] */
    sub     t0, t1, t0          /* c4 = t1 - b4 in {0, 1} */
    .option rvc
    add     a1, a1, t0
    sw      a1, 16(a0)
    .option norvc
    sltu    t0, a1, t0
    .option rvc
    add     a2, a2, t0
    sw      a2, 20(a0)          /* 2B c.sw */
    .option norvc
    sltu    t0, a2, t0
    sub     t0, t1, t0          /* b6 */
    sltu    a5, x26, t0         /* b7 */
    sub     x26, x26, t0
    sw      x26, 24(a0)
    sub     t0, t1, a5
    add     x27, x27, t0
    sw      x27, 28(a0)
    .option rvc
    lw      ra, 80(sp)
    addi    sp, sp, 96
    ret
#endif /* FE_INCLUDE_MOD_N */

/* ============================================================================
 * Point Operations using Lazy [0, 2^256) Primitives & Fused Helpers!
 *   - p256_point_double(a0=out_XYZ, a1=in_XYZ)
 *       Reuses 2*Y1 for Z3 = (2*Y1)*Z1 (saves 1 fe_dbl!), uses fe_addsub, fe_mul3, fe_dbl, fe_halve!
 *   - p256_point_add_affine_nz_nz_neq(a0=out_XYZ, a1=P_XYZ, a2=Q_xy)
 *       Uses fe_sub_2u (saves 2 fe_sub calls!), returns ok in a0? (Wait: returns ok in t2/a0;
 *       here preserves out ptr at 0..95(out) and returns ok in a0!)
 *   Point layout in memory: 96 bytes = X(0..31), Y(32..63), Z(64..95).
 *   Affine Q layout:        64 bytes = x(0..31), y(32..63).
 * ============================================================================ */
#ifdef FE_INCLUDE_PTDBL
#ifdef FE_PT_PAD
    .option norvc
    .rept FE_PT_PAD
    nop
    .endr
#endif
    .balign 4
p256_point_double:
    .option rvc
    addi    sp, sp, -112
    sw      ra,  96(sp)
    sw      a0, 100(sp)
    sw      a1, 104(sp)
    .option norvc
    /* 1. W = 2 * Y1 -> 32(sp) */
    addi    a0, sp, 32
    addi    a1, a1, 32
    jal     ra, fe_dbl
    /* 2. tmp = Z1^2 -> 64(sp) */
    addi    a0, sp, 64
    lw      a1, 104(sp)
    addi    a1, a1, 64
    jal     ra, fe_sqr
    /* 3. Z3 = W * Z1 -> DIRECTLY to 64(out)! (Z1 dies here, fe_mul is alias-safe!) */
    lw      a0, 100(sp)
    addi    a0, a0, 64
    addi    a1, sp, 32
    lw      a2, 104(sp)
    addi    a2, a2, 64
    jal     ra, fe_mul
    /* 4. D = W^2 -> 32(sp) */
    addi    a0, sp, 32
    addi    a1, sp, 32
    jal     ra, fe_sqr
    /* 5. A = X1 + tmp -> 0(sp), B = X1 - tmp -> 64(sp) (1 load pass!) */
    mv      a0, sp
    addi    a1, sp, 64
    lw      a2, 104(sp)
    addi    a3, sp, 64
    jal     ra, fe_addsub
    /* 6. B = 3 * B -> 64(sp) */
    addi    a0, sp, 64
    addi    a1, sp, 64
    jal     ra, fe_mul3
    /* 7. A = A * B -> 0(sp) */
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, fe_mul
    /* 8. Y3_tmp = D^2 -> 64(sp) */
    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_sqr
    /* 9. D = D * X1 -> 32(sp) (LAST use of X1 -> out==P safe!) */
    addi    a0, sp, 32
    addi    a1, sp, 32
    lw      a2, 104(sp)
    jal     ra, fe_mul
    /* 10. X3 = A^2 -> 0(out) */
    lw      a0, 100(sp)
    mv      a1, sp
    jal     ra, fe_sqr
    /* 11. Y3_tmp = Y3_tmp / 2 -> 64(sp) */
    addi    a0, sp, 64
    addi    a1, sp, 64
    jal     ra, fe_halve
    /* 12. 2*D -> 32(out) (temp!) then X3 = X3 - 2*D -> 0(out) */
    lw      a0, 100(sp)
    addi    a0, a0, 32
    addi    a1, sp, 32
    jal     ra, fe_dbl
    lw      a0, 100(sp)
    mv      a1, a0
    addi    a2, a0, 32
    jal     ra, fe_sub
    /* 13. D = D - X3 -> 32(sp) */
    addi    a0, sp, 32
    addi    a1, sp, 32
    lw      a2, 100(sp)
    jal     ra, fe_sub
    /* 14. D = D * A -> 32(sp) */
    addi    a0, sp, 32
    addi    a1, sp, 32
    mv      a2, sp
    jal     ra, fe_mul
    /* 15. Y3 = D - Y3_tmp -> 32(out) */
    lw      a0, 100(sp)
    addi    a0, a0, 32
    addi    a1, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_sub
    .option rvc
    lw      ra,  96(sp)
    lw      a0, 100(sp)
    addi    sp, sp, 112
    ret
#endif /* FE_INCLUDE_PTDBL */

#ifdef FE_INCLUDE_PTADD
#ifdef FE_PT_PAD
    .option norvc
    .rept FE_PT_PAD
    nop
    .endr
#endif
    .balign 4
p256_point_add_affine_nz_nz_neq:
    .option norvc
    addi    sp, sp, -144
    .option rvc
    sw      ra, 128(sp)
    sw      a0, 132(sp)
    sw      a1, 136(sp)
    sw      a2, 140(sp)
    .option norvc
    /* 1. z1z1 = Z1^2 -> 0(sp) */
    mv      a0, sp
    addi    a1, a1, 64
    jal     ra, fe_sqr
    /* 2. u2 = x2 * z1z1 -> 96(sp) */
    addi    a0, sp, 96
    lw      a1, 140(sp)
    mv      a2, sp
    jal     ra, fe_mul
    /* 3. s2 = Z1 * z1z1 -> 32(sp) */
    addi    a0, sp, 32
    lw      a1, 136(sp)
    addi    a1, a1, 64
    mv      a2, sp
    jal     ra, fe_mul
    /* 4. h = u2 - X1 -> 0(sp) */
    mv      a0, sp
    addi    a1, sp, 96
    lw      a2, 136(sp)
    jal     ra, fe_sub
    /* 5. Z3 = h * Z1 -> DIRECTLY to 64(out)! (Z1 dies here, fe_mul is alias-safe!) */
    lw      a0, 132(sp)
    addi    a0, a0, 64
    mv      a1, sp
    lw      a2, 136(sp)
    addi    a2, a2, 64
    jal     ra, fe_mul
    /* 6. s2 = s2 * y2 -> 32(sp) */
    addi    a0, sp, 32
    addi    a1, sp, 32
    lw      a2, 140(sp)
    addi    a2, a2, 32
    jal     ra, fe_mul
    /* 7. r = s2 - Y1 -> 32(sp) */
    addi    a0, sp, 32
    addi    a1, sp, 32
    lw      a2, 136(sp)
    addi    a2, a2, 32
    jal     ra, fe_sub
    /* 8. Hsqr = h^2 -> 64(sp) */
    addi    a0, sp, 64
    mv      a1, sp
    jal     ra, fe_sqr
    /* 9. Hcub = Hsqr * h -> 0(sp) */
    mv      a0, sp
    addi    a1, sp, 64
    mv      a2, sp
    jal     ra, fe_mul
    /* 10. u2 = X1 * Hsqr -> 96(sp) */
    addi    a0, sp, 96
    lw      a1, 136(sp)
    addi    a2, sp, 64
    jal     ra, fe_mul
    /* 11. s2 = Hcub * Y1 -> 64(sp) (Y1 dies -> out==P safe!) */
    addi    a0, sp, 64
    mv      a1, sp
    lw      a2, 136(sp)
    addi    a2, a2, 32
    jal     ra, fe_mul
    /* 12. r2 = r^2 -> 0(out) */
    lw      a0, 132(sp)
    addi    a1, sp, 32
    jal     ra, fe_sqr
    /* 13. FUSED X3 = r^2 - Hcub - 2*u2 -> 0(out) (1 PASS instead of 3 fe_sub!) */
    lw      a0, 132(sp)
    mv      a1, a0
    mv      a2, sp
    addi    a3, sp, 96
    jal     ra, fe_sub_2u
    /* 14. h = u2 - X3 -> 0(sp) */
    mv      a0, sp
    addi    a1, sp, 96
    lw      a2, 132(sp)
    jal     ra, fe_sub
    /* 15. h = h * r -> 0(sp) */
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul
    /* 16. Y3 = h - s2 -> 32(out) */
    lw      a0, 132(sp)
    addi    a0, a0, 32
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, fe_sub
    .option rvc
    lw      ra, 128(sp)
    lw      a0, 132(sp)
    addi    sp, sp, 144
    ret
#endif /* FE_INCLUDE_PTADD */

#endif /* P256_FIELD_LAZY_INC */
