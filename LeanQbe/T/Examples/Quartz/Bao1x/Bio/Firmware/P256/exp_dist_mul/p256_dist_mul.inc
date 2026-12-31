/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) Distributed Sub-Field P-256 Montgomery Primitives (v2: Pipelined & Load-Balanced!)
 *
 * Implements:
 *   1. 2-Core Asymmetric 3+5 Pipelined Split-Row fe_mul_2c (< 2,000 cyc!):
 *      - Core 0: 3 rows a[0..2]*b[0..7] (24 muls) + fused .Lmont_red8_fifo3 + .Lcsub_p_reg
 *      - Core 1: 5 rows a[3..7]*b[0..7] (32+8=40 muls), streaming P_hi[0..3] early & P_hi[4..12] pipelined!
 *   2. 2-Core Asymmetric 12+24 Pipelined Split-Column fe_sqr_2c (< 1,600 cyc!):
 *      - Core 0: Cols 0..5 (12 prods) + fused .Lmont_red8_sqr6 + .Lcsub_p_reg
 *      - Core 1: Cols 6..14 (24 prods), streaming H[6..15] pipelined!
 *   3. 3-Core Pipelined Karatsuba + Split-MontRed128 fe_mul_3c (< 1,500 cyc!):
 *      - Core 1: P0 = A_lo*B_lo (16 muls) + Stage-1 MontRed128(P0) - P0 -> streams W[0..8] (9w) -> K_C1_FIFO
 *      - Core 2: P1 = (A_lo+A_hi)*(B_lo+B_hi) (16 muls + carry adj) -> streams P1[0..8] (9w) -> K_C2_FIFO
 *      - Core 0: P2 = A_hi*B_hi (16 muls) + D2 = P2*(2^128-1) + fused Stage-2 MontRed128(D2+W+P1) + .Lcsub_p_reg!
 *
 * Strict compliance:
 *   - 0 std errata (BUG1/BUG2), 0 ext errata, 0 OOB, 0-mis32 hot paths
 *   - Never touches x21..x25 or x30; uses x26/x27 freely.
 *   - Constant-time (0-cycle x31 delta across all inputs).
 */

#ifndef P256_DIST_MUL_INC
#define P256_DIST_MUL_INC

#ifndef DIST_FIFO
#define DIST_FIFO x16
#endif

/* ============================================================================
 * Core 0-mis32 MAC & Comba building blocks (self-contained so slaves omit p256_field_common.inc!)
 * ============================================================================ */
.macro DWMAC_A0 ai, w_dst, c_in, c_out
    .option norvc
    mul     a3, \ai, a0
    mulhu   \c_out, \ai, a0
    .option rvc
    add     a3, a3, \c_in       /* 2B */
    add     \w_dst, \w_dst, a3  /* 2B */
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    .option rvc
    add     \c_out, \c_out, a5  /* 2B */
    add     \c_out, \c_out, a3  /* 2B */
.endm

/* 4-limb sliding window step (writes result limb to sp_off(sp)) */
.macro DP1_U b_off, sp_off, w0, w1, w2, w3
    .if \b_off == 20
    .option rvc
    lw      a0, 20(a2)          /* 2B c.lw avoids BUG2 on off=20 */
    c.nop                       /* 2B -> 0-mis32 */
    .option norvc
    .else
    .option norvc
    lw      a0, \b_off(a2)
    .endif
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0         /* 2B */
    sw      a3, \sp_off(sp)     /* 2B */
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    DWMAC_A0 s1, \w1, ra, a4
    DWMAC_A0 gp, \w2, a4, ra
    DWMAC_A0 tp, \w3, ra, \w0
.endm

/* 3-limb sliding window step (s0, s1, gp * b[j] -> sp_off(sp), 3-reg rotation w0, w1, w2) */
.macro DP1_3W b_off, sp_off, w0, w1, w2
    .if \b_off == 20
    .option rvc
    lw      a0, 20(a2)          /* 2B c.lw avoids BUG2 on off=20 */
    c.nop                       /* 2B -> 0-mis32 */
    .option norvc
    .else
    .option norvc
    lw      a0, \b_off(a2)
    .endif
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0         /* 2B */
    sw      a3, \sp_off(sp)     /* 2B */
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    DWMAC_A0 s1, \w1, ra, a4
    DWMAC_A0 gp, \w2, a4, \w0
.endm

/* 4-limb sliding window step streaming to FIFO */
.macro DP1_U_FIFO_REG fifo, b_off, w0, w1, w2, w3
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
    add     a3, a3, \w0         /* 2B */
    mv      \fifo, a3           /* 2B c.mv */
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    DWMAC_A0 s1, \w1, ra, a4
    DWMAC_A0 gp, \w2, a4, ra
    DWMAC_A0 tp, \w3, ra, \w0
.endm

.macro DCMAC rx, ry, c0, c1, c2
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    add     \c1, \c1, a4
    sltu    a5, \c0, a3
    sltu    a3, \c1, a4
    add     \c1, \c1, a5
    add     \c2, \c2, a3
    sltu    a4, \c1, a5
    .option norvc
    add     \c2, \c2, a4
    .option rvc
.endm

.macro DCMAC_FIRST rx, ry, c0, c1, c2
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    add     \c1, \c1, a4
    sltu    a5, \c0, a3
    sltu    a3, \c1, a4
    .option norvc
    add     \c1, \c1, a5
    .option rvc
    sltu    a4, \c1, a5
    add     \c2, a3, a4
.endm

.macro DCMAC_NOC2 rx, ry, c0, c1
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    add     \c1, \c1, a4
    sltu    a5, \c0, a3
    .option norvc
    add     \c1, \c1, a5
    .option rvc
.endm

.macro DCMAC_C1Z rx, ry, c0, c1
    mul     a3, \rx, \ry
    mulhu   \c1, \rx, \ry
    .option norvc
    add     \c0, \c0, a3
    .option rvc
    sltu    a5, \c0, a3
    .option norvc
    add     \c1, \c1, a5
    .option rvc
.endm

.macro DFIN_EVEN k, ai, c0
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     a4, a4, ra
    sltu    a3, a4, ra
    add     a4, a4, \c0
    sw      a4, (\k*4)(sp)
    sltu    \c0, a4, \c0
    add     ra, a5, a3
    .option norvc
    add     ra, ra, \c0
    .option rvc
.endm

.macro DFIN_ODD k, c0
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     \c0, \c0, ra
    sltu    ra, \c0, ra
    .option norvc
    sw      \c0, (\k*4)(sp)
    .option rvc
.endm

/* ============================================================================
 * Direct-FIFO push/pop helpers (0 BUG2!)
 * ============================================================================ */
.macro DIST_PUSH8 fifo, base
    .option norvc
    lw      \fifo,  0(\base)
    lw      \fifo,  4(\base)
    lw      \fifo,  8(\base)
    lw      \fifo, 12(\base)
    lw      \fifo, 16(\base)
    .option rvc
    lw      a3,    20(\base)    /* 2B c.lw avoids BUG2 on off=20! */
    mv      \fifo, a3           /* 2B c.mv */
    .option norvc
    lw      \fifo, 24(\base)
    lw      \fifo, 28(\base)
    .option rvc
.endm

.macro DIST_PUSH_HI5 fifo, base
    .option norvc
    lw      \fifo, 12(\base)
    lw      \fifo, 16(\base)
    .option rvc
    lw      a3,    20(\base)    /* 2B c.lw avoids BUG2 on off=20! */
    mv      \fifo, a3           /* 2B c.mv */
    .option norvc
    lw      \fifo, 24(\base)
    lw      \fifo, 28(\base)
    .option rvc
.endm

.macro DIST_PUSH_HI4 fifo, base
    .option norvc
    lw      \fifo, 16(\base)
    .option rvc
    lw      a3,    20(\base)
    mv      \fifo, a3
    .option norvc
    lw      \fifo, 24(\base)
    lw      \fifo, 28(\base)
    .option rvc
.endm

.macro DIST_POP8 fifo, base
    .option norvc
    sw      \fifo,  0(\base)
    sw      \fifo,  4(\base)
    sw      \fifo,  8(\base)
    sw      \fifo, 12(\base)
    sw      \fifo, 16(\base)
    sw      \fifo, 20(\base)
    sw      \fifo, 24(\base)
    sw      \fifo, 28(\base)
    .option rvc
.endm

/* ============================================================================
 * 1. 2-CORE ASYMMETRIC 3+5 PIPELINED fe_mul_2c MASTER (< 1,900 cyc!)
 *    - Core 0: a[0..2] * b[0..7] (24 muls) -> P_lo[0..10] at 0..40(sp)
 *    - Core 1: a[3..7] * b[0..7] (40 muls) -> streams P_hi[0..12] (13w) -> DIST_FIFO
 *    - Core 0: fused .Lmont_red8_fifo3 (T[3..15] = P_lo[3..10] + P_hi[0..12]) -> .Lcsub_p_reg!
 * ============================================================================ */
#ifdef NEED_MUL2C_MASTER

/* Load P_lo[k] from sp_off(sp), add carry t1 + pop(DIST_FIFO) -> a3, update t1 (2B-paired, 0-mis32!) */
.macro FUSE_ADD3_MEM sp_off
    .option rvc
    lw      a4, \sp_off(sp)     /* 2B c.lwsp (safe for ALL sp_off including 20, 52!) */
    add     a4, a4, t1          /* 2B -> genuine 2B+2B pair! */
    .option norvc
    sltu    ra, a4, t1
    add     a3, a4, DIST_FIFO
    sltu    t1, a3, a4
    add     t1, t1, ra          /* 4B -> stays 0-mis32! */
.endm

    .balign 4
#ifndef MUL2C_NODISP_ONLY
fe_mul_2c_master:
    /* Dispatch a[3..7] (5w) + b[0..7] (8w) = 13w -> DIST_FIFO */
    DIST_PUSH_HI5 DIST_FIFO, a1
    DIST_PUSH8    DIST_FIFO, a2
#endif
fe_mul_2c_nodisp_master:
#ifdef NEED_MUL2C_MUL3
    .option rvc
    li      t0, 0               /* 2B: normal reduction -> [0, p) */
    j       .Lmul2c_common      /* 2B */
    .balign 4
fe_mul_2c_nodisp_mul3_master:
    .option rvc
    li      t0, 1               /* 2B: fused *3 reduction -> [0, 2^256) */
    j       .Lmul2c_common      /* 2B */
    .balign 4
fe_mul_2c_nodisp_subfifo_master:
    .option rvc
    li      t0, 2               /* 2B: fused (out - pop(DIST_FIFO)) mod p -> [0, p)! */
    .balign 4
.Lmul2c_common:
    .option rvc
    addi    sp, sp, -64         /* 2B: 0..43=P_lo[0..10], 44=ra, 48=a0, 56=mode */
    sw      t0, 56(sp)          /* 2B */
    sw      ra, 44(sp)          /* 2B */
    sw      a0, 48(sp)          /* 2B -> 4x2B = 8B, 0-mis32! */
    .option norvc
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      gp,  8(a1)
#else
    .option rvc
    addi    sp, sp, -64         /* 2B: 0..43=P_lo[0..10], 44=ra, 48=a0 */
    sw      ra, 44(sp)          /* 2B */
    sw      a0, 48(sp)          /* 2B */
    lw      s0,  0(a1)          /* 2B */
    .option norvc
    lw      s1,  4(a1)
    lw      gp,  8(a1)
#endif

    /* 3x8 multiply: a[0..2] * b[0..7] -> P_lo[0..7] at 0..28(sp), P_lo[8..10] in (t0, t1, t2) */
    lw      a0,  0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    sw      a3,  0(sp)
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   t0, gp, a0
    .option rvc
    add     a4, a4, a5          /* 2B */
    add     t2, t2, a4          /* 2B */
    .option norvc
    sltu    a5, t2, a4
    add     t0, t0, a5

    /* j = 1..7 (3-register rotation: t1,t2,t0 -> t2,t0,t1 -> t0,t1,t2 ...) */
    DP1_3W  4,  4, t1, t2, t0
    DP1_3W  8,  8, t2, t0, t1
    DP1_3W 12, 12, t0, t1, t2
    DP1_3W 16, 16, t1, t2, t0
    DP1_3W 20, 20, t2, t0, t1
    DP1_3W 24, 24, t0, t1, t2
    DP1_3W 28, 28, t1, t2, t0
    /* After j=7, remaining 3 limbs P_lo[8..10] are in (t2, t0, t1)! */
    .option norvc
    sw      t2, 32(sp)          /* P_lo[8] */
    sw      t0, 36(sp)          /* P_lo[9] */
    sw      t1, 40(sp)          /* P_lo[10] */

    /* .Lmont_red8_fifo3: Fuses T[3..15] = P_lo[3..10] + P_hi[0..12] (from DIST_FIFO) into MontRed8! */
    .balign 4
.Lmont_red8_fifo3:
    .option rvc
    lw      s0,  0(sp)          /* 2B: q0 = T0 */
    lw      s1,  4(sp)          /* 2B: q1 = T1 */
    lw      gp,  8(sp)          /* 2B: q2 = T2 */
    lw      a4, 12(sp)          /* 2B: P_lo[3] */
    .option norvc
    /* L3: T3 = P_lo[3] + P_hi[0] (carry -> t1) */
    add     a3, a4, DIST_FIFO
    sltu    t1, a3, a4
    add     tp, a3, s0          /* q3 = T3 + q0 */
    sltu    t0, tp, s0

    /* L4: T4 = P_lo[4] + P_hi[1] + t1 */
    FUSE_ADD3_MEM 16
    add     x26, a3, s1
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    add     t0, t0, a4

    /* L5: T5 = P_lo[5] + P_hi[2] + t1 */
    FUSE_ADD3_MEM 20
    add     x27, a3, gp
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4

    /* L6: T6 = P_lo[6] + P_hi[3] + t1 */
    FUSE_ADD3_MEM 24
    add     a1, a3, tp
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5          /* 2B */
    add     a1, a1, t0          /* 2B */
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4

    /* L7: T7 = P_lo[7] + P_hi[4] + t1 */
    FUSE_ADD3_MEM 28
    sub     a2, a3, s0
    sltu    a5, a3, s0
    li      a4, 1
    sub     a5, a4, a5
    add     a2, a2, x26
    sltu    a4, a2, x26
    .option rvc
    add     a5, a5, a4          /* 2B */
    add     a2, a2, s1          /* 2B */
    .option norvc
    sltu    a4, a2, s1
    .option rvc
    add     a5, a5, a4          /* 2B */
    add     a2, a2, t0          /* 2B */
    .option norvc
    sltu    t0, a2, t0
    add     t0, t0, a5

    /* L8: T8 = P_lo[8] + P_hi[5] + t1 -> U0 in s0 */
    FUSE_ADD3_MEM 32
    not     a5, s1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, x27         /* 2B */
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, gp          /* 2B */
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     s0, s0, a3          /* 2B */
    .option norvc
    sltu    a4, s0, a3
    add     t0, t0, a4

    /* L9: T9 = P_lo[9] + P_hi[6] + t1 -> U1 in s1 */
    FUSE_ADD3_MEM 36
    not     a5, gp
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a1          /* 2B */
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, tp          /* 2B */
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     s1, s1, a3          /* 2B */
    .option norvc
    sltu    a4, s1, a3
    add     t0, t0, a4

    /* L10: T10 = P_lo[10] + P_hi[7] + t1 -> U2 in gp */
    FUSE_ADD3_MEM 40
    not     a5, tp
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a2          /* 2B */
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, x26         /* 2B */
    .option norvc
    sltu    a4, a3, x26
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     gp, gp, a3          /* 2B */
    .option norvc
    sltu    a4, gp, a3
    add     t0, t0, a4

    /* L11: T11 = P_hi[8] + t1 -> U3 in tp (NO stack load!) */
    .balign 4
.Lmont_red8_fifo_tail11:
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, x26
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, x27         /* 2B */
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     tp, tp, a3          /* 2B */
    .option norvc
    sltu    a4, tp, a3
    add     t0, t0, a4

    /* L12: T12 = P_hi[9] + t1 -> U4 in x26 */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, x27
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a1          /* 2B */
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     x26, x26, a3        /* 2B */
    .option norvc
    sltu    a4, x26, a3
    add     t0, t0, a4

    /* L13: T13 = P_hi[10] + t1 -> U5 in x27 */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, a1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a2          /* 2B */
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     x27, x27, a3        /* 2B */
    .option norvc
    sltu    a4, x27, a3
    add     t0, t0, a4

    /* L14: T14 = P_hi[11] + t1 -> U6 in a1 */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, a2
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a1, a1, a3          /* 2B */
    .option norvc
    sltu    a4, a1, a3
    add     t0, t0, a4

    /* L15: T15 = P_hi[12] + t1 -> U7 in a2, U8 in a4 */
    add     a3, t1, DIST_FIFO
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4          /* 2B */
    addi    a2, a2, -1          /* 2B */
    .option norvc
    sub     a4, t0, a5

    .option rvc
    lw      ra, 44(sp)          /* 2B */
    lw      a0, 48(sp)          /* 2B */
#ifdef NEED_MUL2C_MUL3
    lw      a5, 56(sp)          /* 2B: mode (0=normal, 1=mul3, 2=subfifo) */
    addi    sp, sp, 64          /* 2B -> 4x2B = 8B! */
    beqz    a5, .Lcsub_p_reg    /* 2B */
    addi    a5, a5, -1          /* 2B -> 2x2B = 4B! */
    .option norvc
    beqz    a5, .Lmul3_from_2p  /* 4B -> 0-mis32 landing for Mode 2! */

    /* Mode 2: 0-mis32 Fused (MontRed(a*b) - pop(DIST_FIFO)) mod P -> 0..28(a0)! */
    and     a3, s0, s1
    and     a3, a3, gp
    addi    a3, a3, 1
    seqz    t0, a3
    or      a3, tp, x26
    or      a3, a3, x27
    or      t0, t0, a3
    snez    t0, t0
    add     a3, a1, t0
    sltu    t1, a3, t0
    .option rvc
    li      a5, -2              /* 2B */
    add     a3, a3, a5          /* 2B */
    .option norvc
    sltu    a5, a3, a5
    or      t0, t1, a5
    add     a3, a2, t0
    sltu    t0, a3, t0
    or      t0, t0, a4

    /* Subtract t0 * P in registers (no stores!, 2B-paired!) */
    add     s0, s0, t0
    sltu    t1, s0, t0
    add     s1, s1, t1
    sltu    t1, s1, t1
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1
    sltu    a3, tp, t1
    sub     tp, tp, t1
    sltu    a4, x26, a3
    sub     x26, x26, a3
    sltu    a3, x27, a4
    sub     x27, x27, a4
    add     t1, t0, a3
    sltu    a3, a1, t1
    sub     a1, a1, t1
    sub     t0, t0, a3
    .option rvc
    add     a2, a2, t0          /* 2B */
    mv      a4, DIST_FIFO       /* 2B: pop Y0h[0] -> 2B+2B pair! */
    .option norvc

    /* Subtract Y0h[0..7] popped directly from DIST_FIFO (0-mis32, 2B-paired!) -> .Lfe_sub_cadd_p */
    sltu    t0, s0, a4
    sub     s0, s0, a4
    mv      a4, DIST_FIFO       /* 4B: pop Y0h[1] */
    .irp reg, s1, gp, tp, x26, x27, a1
    sltu    a5, \reg, t0
    sub     \reg, \reg, t0
    sltu    t0, \reg, a4
    sub     \reg, \reg, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    mv      a4, DIST_FIFO       /* 2B: pop next Y0h -> genuine 2B+2B pair! */
    .option norvc
    .endr
    /* Final limb a2 */
    sltu    a5, a2, t0
    sub     a2, a2, t0
    sltu    t0, a2, a4
    sub     a2, a2, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    j       .Lfe_sub_cadd_p     /* 2B -> genuine 2B+2B pair! */

    /* Mode 1: Fused 3 * U mod P in [0, 2^256) from U[0..7]=(s0..a2), U8=a4 in {0,1} (NO pre-reduction!) */
    .balign 4
.Lmul3_from_2p:
    .option norvc
    mv      t2, a4              /* preserve U8 across DSTR_MUL3_STEP (which uses a4)! */
    li      a5, 3
    mul     a3, s0, a5
    mulhu   t0, s0, a5
    mv      s0, a3
    DSTR_MUL3_STEP s1
    DSTR_MUL3_STEP gp
    DSTR_MUL3_STEP tp
    DSTR_MUL3_STEP x26
    DSTR_MUL3_STEP x27
    DSTR_MUL3_STEP a1
    DSTR_MUL3_STEP a2
    /* k = c(t0) + 3*t2 in {0..5} -> t0 */
    slli    a3, t2, 1
    add     a3, a3, t2
    add     t0, t0, a3
    /* t' = t_lo + k * (2^256 - P) -> u8 in t0 ({0, 1}), then .Lcsub_p_sub_only! */
    add     s0, s0, t0
    sltu    t1, s0, t0
    add     s1, s1, t1
    sltu    t1, s1, t1
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1          /* b = k - car in {0..5} */
    sltu    a3, tp, t1
    sub     tp, tp, t1
    sltu    a4, x26, a3
    sub     x26, x26, a3
    sltu    a3, x27, a4
    sub     x27, x27, a4
    add     t1, t0, a3          /* sub6 = k + b in {0..6} */
    sltu    a3, a1, t1
    sub     a1, a1, t1
    sub     t1, t0, a3          /* add7 = k - b in {0..5} */
    add     a2, a2, t1
    sltu    t0, a2, t1          /* u8 in {0, 1} */
    .option rvc
    j       .Lcsub_p_sub_only
#else
    addi    sp, sp, 64          /* 2B */
    j       .Lcsub_p_reg        /* 2B */
#endif
#endif /* NEED_MUL2C_MASTER */

/* ============================================================================
 * 1B. 2-CORE ASYMMETRIC 3+5 PIPELINED fe_mul_2c SLAVE (40 muls: a[3..7] * b[0..7])
 *     Streams P_hi[0..3] early (j=0..3 of Pass 1), then P_hi[4..12] during Pass 2 (a[7]*b[0..7])!
 * ============================================================================ */
#ifdef NEED_MUL2C_SLAVE

/* Single-limb MAC step for Pass 2: s0 (a[7]) * b[j] + P_a_mem[sp_off] + carry(ra) -> DIST_FIFO */
.macro ROW7_MEM b_off, pa_off
    .if \b_off == 20
    .option rvc
    lw      a0, 20(a2)          /* 2B c.lw avoids BUG2 */
    lw      a4, \pa_off(sp)     /* 2B c.lwsp */
    .option norvc
    .else
    .option norvc
    lw      a0, \b_off(a2)
    lw      a4, \pa_off(sp)
    .endif
    mul     a3, s0, a0
    mulhu   a5, s0, a0
    add     a3, a3, a4
    sltu    a4, a3, a4
    add     a3, a3, ra
    sltu    ra, a3, ra
    .option rvc
    mv      DIST_FIFO, a3       /* 2B */
    add     a5, a5, a4          /* 2B */
    .option norvc
    add     ra, a5, ra
.endm

/* Single-limb MAC step for Pass 2 with P_a in register (no sp load!) */
.macro ROW7_REG b_off, pa_reg
    .if \b_off == 20
    .option rvc
    lw      a0, 20(a2)          /* 2B c.lw avoids BUG2 */
    c.nop                       /* 2B */
    .option norvc
    .else
    .option norvc
    lw      a0, \b_off(a2)
    .endif
    mul     a3, s0, a0
    mulhu   a5, s0, a0
    add     a3, a3, \pa_reg
    sltu    a4, a3, \pa_reg
    add     a3, a3, ra
    sltu    ra, a3, ra
    .option rvc
    mv      DIST_FIFO, a3       /* 2B */
    add     a5, a5, a4          /* 2B */
    .option norvc
    add     ra, a5, ra
.endm

    /* Dispatch slave: pops a[3..7] (5w) + b[0..7] (8w) = 13w from DIST_FIFO */
    .balign 4
fe_mul_2c_slave:
    /* Stack frame: 64 B: 0..31=b[0..7], 32..47=P_a[4..7], 48=a[7], 52=ra */
    .option rvc
    addi    sp, sp, -64         /* 2B */
    sw      ra, 52(sp)          /* 2B */
    mv      s0, DIST_FIFO       /* 2B: a[3] */
    mv      s1, DIST_FIFO       /* 2B: a[4] */
    mv      gp, DIST_FIFO       /* 2B: a[5] */
    mv      tp, DIST_FIFO       /* 2B: a[6] */
    .option norvc
    sw      DIST_FIFO, 48(sp)   /* a[7] */
    DIST_POP8 DIST_FIFO, sp
    .option rvc
    mv      a2, sp              /* 2B */
    j       .Lmul2c_s5_body     /* 2B */

    /* Preloaded slave: a1=&a[0..7], a2=&b[0..7] */
    .balign 4
fe_mul_2c_nodisp_slave:
    .option rvc
    addi    sp, sp, -64         /* 2B */
    sw      ra, 52(sp)          /* 2B */
    lw      s0, 12(a1)          /* 2B: a[3] */
    lw      s1, 16(a1)          /* 2B: a[4] */
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2: a[5] */
    mv      gp, a3              /* 2B */
    .option norvc
    lw      tp, 24(a1)          /* a[6] */
    lw      a3, 28(a1)          /* a[7] */
    sw      a3, 48(sp)
    .balign 4
.Lmul2c_s5_body:
    /* Pass 1: a[3..6] * b[0..7] -> stream P_hi[0..3] at j=0..3; store P_a[4..7] at 32..44(sp) */
    .option norvc
    lw      a0,  0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    mv      DIST_FIFO, a3       /* 2B: P_hi[0] (early!) */
    c.nop                       /* 2B */
    .option norvc
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5          /* 2B */
    add     t2, t2, a4          /* 2B */
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5          /* 2B */
    add     x26, x26, ra        /* 2B */
    .option norvc
    sltu    a5, x26, ra
    add     t0, t0, a5

    /* j = 1..3: stream P_hi[1..3] early -> DIST_FIFO! */
    DP1_U_FIFO_REG DIST_FIFO,  4, t1,  t2,  x26, t0
    DP1_U_FIFO_REG DIST_FIFO,  8, t2,  x26, t0,  t1
    DP1_U_FIFO_REG DIST_FIFO, 12, x26, t0,  t1,  t2

    /* j = 4..7: store P_a[4..7] -> 32..44(sp); leave P_a[8..11] in (t0, t1, t2, x26)! */
    DP1_U 16, 32, t0,  t1,  t2,  x26
    DP1_U 20, 36, t1,  t2,  x26, t0
    DP1_U 24, 40, t2,  x26, t0,  t1
    DP1_U 28, 44, x26, t0,  t1,  t2

    /* Pass 2: a[7] * b[0..7] + P_a[4..11] -> stream P_hi[4..12] to DIST_FIFO! */
    .option norvc
    lw      s0, 48(sp)          /* a[7] */
    /* j = 0 (carry_in == 0!) */
    lw      a0,  0(a2)
    lw      a4, 32(sp)          /* P_a[4] */
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a3, a3, a4
    sltu    a4, a3, a4
    .option rvc
    mv      DIST_FIFO, a3       /* 2B: P_hi[4] */
    add     ra, ra, a4          /* 2B */
    .option norvc

    ROW7_MEM  4, 36             /* P_hi[5] */
    ROW7_MEM  8, 40             /* P_hi[6] */
    ROW7_MEM 12, 44             /* P_hi[7] */
    ROW7_REG 16, t0             /* P_hi[8] */
    ROW7_REG 20, t1             /* P_hi[9] */
    ROW7_REG 24, t2             /* P_hi[10] */
    ROW7_REG 28, x26            /* P_hi[11] */

    .option rvc
    mv      DIST_FIFO, ra       /* 2B: P_hi[12] */
    lw      ra, 52(sp)          /* 2B */
    addi    sp, sp, 64          /* 2B */
    ret                         /* 2B */
#endif /* NEED_MUL2C_SLAVE */

/* ============================================================================
 * 2. 2-CORE ASYMMETRIC 12+24 PIPELINED fe_sqr_2c MASTER (< 1,500 cyc!)
 *    - Core 0: Cols 0..5 (12 prods) -> T[0..5] + (L6_lo, L7_lo<=6) -> fused .Lmont_red8_sqr6!
 *    - Core 1: Cols 6..14 (24 prods) -> streams H[6..15] (10w) -> DIST_FIFO!
 * ============================================================================ */
#ifdef NEED_SQR2C_MASTER
    .balign 4
fe_sqr_2c_master:
    /* Dispatch a[0..7] (8w) -> DIST_FIFO (Col 6 on slave needs a[0]*a[6]!) */
    DIST_PUSH8 DIST_FIFO, a1
fe_sqr_2c_nodisp_master:
    /* Core 0 only needs a[0..5] (6 limbs!) */
    .option rvc
    lw      a2,  4(a1)
    lw      s0,  8(a1)
    lw      s1, 12(a1)
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2 */
    .balign 4
    lw      gp, 16(a1)
    mv      tp,  a3
    lw      a1,  0(a1)

    .option rvc
    addi    sp, sp, -64         /* 2B: 0..23=T[0..5], 24=L6_lo, 28=L7_lo, 44=ra, 48=a0, 56=0 */
#ifdef NEED_MUL2C_MUL3
    sw      zero, 56(sp)        /* 2B: ensure shared tail11 does normal .Lcsub_p_reg! */
    sw      ra, 44(sp)          /* 2B */
    sw      a0, 48(sp)          /* 2B */
    .option norvc
    li      a0, 0               /* 4B -> 0-mis32! */
#else
    sw      ra, 44(sp)          /* 2B */
    sw      a0, 48(sp)          /* 2B */
    li      a0, 0               /* 2B -> 0-mis32 */
#endif

    /* Col 0: a0^2 (1 prod) */
    .option norvc
    mul     a3, a1, a1
    mulhu   ra, a1, a1
    .option rvc
    sw      a3, 0(sp)           /* 2B */
    li      t2, 0               /* 2B */
    /* Col 1: 2*a0*a1 (1 prod) */
    .option norvc
    mul     t0, a1, a2
    mulhu   t1, a1, a2
    srli    a3, t0, 31
    .option rvc
    slli    t0, t0, 1           /* 2B */
    mv      a0, a3              /* 2B */
    .option norvc
    add     t0, t0, ra
    sltu    ra, t0, ra
    sw      t0, 4(sp)
    .option rvc

    /* Col 2 (2 prods) */
    DCMAC_NOC2 a1, s0, t1, t2
    DFIN_EVEN 2, a2, t1

    /* Col 3 (2 prods) */
    DCMAC_C1Z   a1, s1, t2, t0
    DCMAC_FIRST a2, s0, t2, t0, t1
    DFIN_ODD 3, t2

    /* Col 4 (3 prods) */
    DCMAC_FIRST a1, gp, t0, t1, t2
    DCMAC       a2, s1, t0, t1, t2
    DFIN_EVEN 4, s0, t0

    /* Col 5 (3 prods -> total 12 prods on Core 0!) */
    DCMAC_FIRST a1, tp, t1, t2, t0
    DCMAC       a2, gp, t1, t2, t0
    DCMAC       s0, s1, t1, t2, t0
    DFIN_ODD 5, t1

    /* Finalize L6_lo (from t2) and L7_lo (from t0 <= 2, so L7_lo <= 6!) */
    .option norvc
    srli    a3, t2, 31
    slli    t2, t2, 1
    add     t2, t2, a0
    mv      a0, a3
    add     t2, t2, ra
    sltu    ra, t2, ra
    sw      t2, 24(sp)          /* L6_lo */

    slli    t0, t0, 1
    add     t0, t0, a0
    add     t0, t0, ra
    sw      t0, 28(sp)          /* L7_lo (<= 6!) */

    /* .Lmont_red8_sqr6: L0..L5 from 0..20(sp) (NO FIFO!), L6..L15 fused with H[6..15] <- DIST_FIFO! */
    .balign 4
.Lmont_red8_sqr6:
    .option rvc
    lw      s0,  0(sp)          /* 2B: q0 = T0 */
    lw      s1,  4(sp)          /* 2B: q1 = T1 */
    lw      gp,  8(sp)          /* 2B: q2 = T2 */
    lw      a3, 12(sp)          /* 2B: T3 */
    .option norvc
    add     tp, a3, s0          /* q3 = T3 + q0 */
    sltu    t0, tp, s0

    lw      a3, 16(sp)          /* T4 */
    add     x26, a3, s1
    sltu    a4, x26, s1
    add     x26, x26, t0        /* q4 */
    sltu    t0, x26, t0
    .option rvc
    add     t0, t0, a4          /* 2B */
    lw      a3, 20(sp)          /* 2B c.lwsp avoids BUG2! T5 */
    .option norvc
    add     x27, a3, gp
    sltu    a4, x27, gp
    add     x27, x27, t0        /* q5 */
    sltu    t0, x27, t0
    add     t0, t0, a4

    /* L6: T6 = L6_lo + H[6] (carry -> t1) */
    lw      a4, 24(sp)
    add     a3, a4, DIST_FIFO
    sltu    t1, a3, a4
    add     a1, a3, tp
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5          /* 2B */
    add     a1, a1, t0          /* 2B: q6 */
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4

    /* L7: T7 = (L7_lo + t1) + H[7] (L7_lo <= 6 -> L7_lo + t1 <= 7, no overflow!) */
    lw      a4, 28(sp)
    add     a4, a4, t1
    add     a3, a4, DIST_FIFO
    sltu    t1, a3, a4
    sub     a2, a3, s0
    sltu    a5, a3, s0
    li      a4, 1
    sub     a5, a4, a5
    add     a2, a2, x26
    sltu    a4, a2, x26
    .option rvc
    add     a5, a5, a4          /* 2B */
    add     a2, a2, s1          /* 2B */
    .option norvc
    sltu    a4, a2, s1
    .option rvc
    add     a5, a5, a4          /* 2B */
    add     a2, a2, t0          /* 2B: q7 */
    .option norvc
    sltu    t0, a2, t0
    add     t0, t0, a5

    /* L8: T8 = H[8] + t1 -> U0 in s0 (NO stack load!) */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, s1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, x27         /* 2B */
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, gp          /* 2B */
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     s0, s0, a3          /* 2B */
    .option norvc
    sltu    a4, s0, a3
    add     t0, t0, a4

    /* L9: T9 = H[9] + t1 -> U1 in s1 */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, gp
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a1          /* 2B */
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, tp          /* 2B */
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     s1, s1, a3          /* 2B */
    .option norvc
    sltu    a4, s1, a3
    add     t0, t0, a4

    /* L10: T10 = H[10] + t1 -> U2 in gp */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, tp
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a2          /* 2B */
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, x26         /* 2B */
    .option norvc
    sltu    a4, a3, x26
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     gp, gp, a3          /* 2B */
    .option norvc
    sltu    a4, gp, a3
    add     t0, t0, a4

    /* L11..L15: identical to .Lmont_red8_fifo_tail11! Share code when NEED_MUL2C_MASTER is defined! */
#ifdef NEED_MUL2C_MASTER
    .option rvc
    j       .Lmont_red8_fifo_tail11
    .option norvc
#else
    /* L11: T11 = H[11] + t1 -> U3 in tp */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, x26
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, x27         /* 2B */
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     tp, tp, a3          /* 2B */
    .option norvc
    sltu    a4, tp, a3
    add     t0, t0, a4

    /* L12: T12 = H[12] + t1 -> U4 in x26 */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, x27
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a1          /* 2B */
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     x26, x26, a3        /* 2B */
    .option norvc
    sltu    a4, x26, a3
    add     t0, t0, a4

    /* L13: T13 = H[13] + t1 -> U5 in x27 */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, a1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, a2          /* 2B */
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     x27, x27, a3        /* 2B */
    .option norvc
    sltu    a4, x27, a3
    add     t0, t0, a4

    /* L14: T14 = H[14] + t1 -> U6 in a1 */
    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, a2
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a1, a1, a3          /* 2B */
    .option norvc
    sltu    a4, a1, a3
    add     t0, t0, a4

    /* L15: T15 = H[15] + t1 -> U7 in a2, U8 in a4 */
    add     a3, t1, DIST_FIFO
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4          /* 2B */
    addi    a2, a2, -1          /* 2B */
    .option norvc
    sub     a4, t0, a5

    .option rvc
    lw      ra, 44(sp)          /* 2B */
    lw      a0, 48(sp)          /* 2B */
#ifdef NEED_MUL2C_MUL3
    lw      a5, 56(sp)          /* 2B: mode (0=normal, 1=mul3, 2=subfifo) */
    addi    sp, sp, 64          /* 2B -> 4x2B = 8B! */
    beqz    a5, .Lcsub_p_reg    /* 2B */
    addi    a5, a5, -1          /* 2B -> 2x2B = 4B! */
    .option norvc
    beqz    a5, .Lmul3_from_2p  /* 4B -> 0-mis32 landing for Mode 2! */

    /* Mode 2: 0-mis32 Fused (MontRed(a*b) - pop(DIST_FIFO)) mod P -> 0..28(a0)! */
    and     a3, s0, s1
    and     a3, a3, gp
    addi    a3, a3, 1
    seqz    t0, a3
    or      a3, tp, x26
    or      a3, a3, x27
    or      t0, t0, a3
    snez    t0, t0
    add     a3, a1, t0
    sltu    t1, a3, t0
    .option rvc
    li      a5, -2              /* 2B */
    add     a3, a3, a5          /* 2B */
    .option norvc
    sltu    a5, a3, a5
    or      t0, t1, a5
    add     a3, a2, t0
    sltu    t0, a3, t0
    or      t0, t0, a4

    /* Subtract t0 * P in registers (no stores!, 2B-paired!) */
    add     s0, s0, t0
    sltu    t1, s0, t0
    add     s1, s1, t1
    sltu    t1, s1, t1
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1
    sltu    a3, tp, t1
    sub     tp, tp, t1
    sltu    a4, x26, a3
    sub     x26, x26, a3
    sltu    a3, x27, a4
    sub     x27, x27, a4
    add     t1, t0, a3
    sltu    a3, a1, t1
    sub     a1, a1, t1
    sub     t0, t0, a3
    .option rvc
    add     a2, a2, t0          /* 2B */
    mv      a4, DIST_FIFO       /* 2B: pop Y0h[0] -> 2B+2B pair! */
    .option norvc

    /* Subtract Y0h[0..7] popped directly from DIST_FIFO (0-mis32, 2B-paired!) -> .Lfe_sub_cadd_p */
    sltu    t0, s0, a4
    sub     s0, s0, a4
    mv      a4, DIST_FIFO       /* 4B: pop Y0h[1] */
    .irp reg, s1, gp, tp, x26, x27, a1
    sltu    a5, \reg, t0
    sub     \reg, \reg, t0
    sltu    t0, \reg, a4
    sub     \reg, \reg, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    mv      a4, DIST_FIFO       /* 2B: pop next Y0h -> genuine 2B+2B pair! */
    .option norvc
    .endr
    /* Final limb a2 */
    sltu    a5, a2, t0
    sub     a2, a2, t0
    sltu    t0, a2, a4
    sub     a2, a2, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    j       .Lfe_sub_cadd_p     /* 2B -> genuine 2B+2B pair! */

    /* Mode 1: Fused 3 * U mod P in [0, 2^256) from U[0..7]=(s0..a2), U8=a4 in {0,1} (NO pre-reduction!) */
    .balign 4
.Lmul3_from_2p:
    .option norvc
    mv      t2, a4              /* preserve U8 across DSTR_MUL3_STEP (which uses a4)! */
    li      a5, 3
    mul     a3, s0, a5
    mulhu   t0, s0, a5
    mv      s0, a3
    DSTR_MUL3_STEP s1
    DSTR_MUL3_STEP gp
    DSTR_MUL3_STEP tp
    DSTR_MUL3_STEP x26
    DSTR_MUL3_STEP x27
    DSTR_MUL3_STEP a1
    DSTR_MUL3_STEP a2
    /* k = c(t0) + 3*t2 in {0..5} -> t0 */
    slli    a3, t2, 1
    add     a3, a3, t2
    add     t0, t0, a3
    /* t' = t_lo + k * (2^256 - P) -> u8 in t0 ({0, 1}), then .Lcsub_p_sub_only! */
    add     s0, s0, t0
    sltu    t1, s0, t0
    add     s1, s1, t1
    sltu    t1, s1, t1
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1          /* b = k - car in {0..5} */
    sltu    a3, tp, t1
    sub     tp, tp, t1
    sltu    a4, x26, a3
    sub     x26, x26, a3
    sltu    a3, x27, a4
    sub     x27, x27, a4
    add     t1, t0, a3          /* sub6 = k + b in {0..6} */
    sltu    a3, a1, t1
    sub     a1, a1, t1
    sub     t1, t0, a3          /* add7 = k - b in {0..5} */
    add     a2, a2, t1
    sltu    t0, a2, t1          /* u8 in {0, 1} */
    .option rvc
    j       .Lcsub_p_sub_only
#else
    addi    sp, sp, 64          /* 2B */
    j       .Lcsub_p_reg        /* 2B */
#endif
#endif
#endif /* NEED_SQR2C_MASTER */

/* ============================================================================
 * 2B. 2-CORE ASYMMETRIC 12+24 PIPELINED fe_sqr_2c SLAVE (Cols 6..14 = 24 prods -> H[6..15])
 * ============================================================================ */
#ifdef NEED_SQR2C_SLAVE

.macro FIN_EVEN_FIFO ai, c0
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     a4, a4, ra
    sltu    a3, a4, ra
    add     a4, a4, \c0
    mv      DIST_FIFO, a4       /* 2B c.mv! */
    sltu    \c0, a4, \c0
    add     ra, a5, a3
    .option norvc
    add     ra, ra, \c0
    .option rvc
.endm

.macro FIN_ODD_FIFO c0
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     \c0, \c0, ra
    sltu    ra, \c0, ra
    .option norvc
    mv      DIST_FIFO, \c0
    .option rvc
.endm

    /* Dispatch slave: pops a[0..7] (8w) directly into regs -> computes Cols 6..15 -> H[6..15] */
    .balign 4
fe_sqr_2c_slave:
    .option rvc
    addi    sp, sp, -16         /* 2B */
    sw      ra, 0(sp)           /* 2B */
    mv      a1,  DIST_FIFO      /* a[0] */
    mv      a2,  DIST_FIFO      /* a[1] */
    mv      s0,  DIST_FIFO      /* a[2] */
    mv      s1,  DIST_FIFO      /* a[3] */
    mv      gp,  DIST_FIFO      /* a[4] */
    mv      tp,  DIST_FIFO      /* a[5] */
    mv      x26, DIST_FIFO      /* a[6] */
    mv      x27, DIST_FIFO      /* a[7] */
    j       .Lsqr2c_s24_body

    /* Preloaded slave: a1=&a[0..7] */
    .balign 4
fe_sqr_2c_nodisp_slave:
    .option rvc
    addi    sp, sp, -16         /* 2B */
    sw      ra, 0(sp)           /* 2B */
    lw      a2,  4(a1)
    lw      s0,  8(a1)
    lw      s1, 12(a1)
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2 */
    .balign 4
    lw      gp, 16(a1)
    lw      x26, 24(a1)
    lw      x27, 28(a1)
    mv      tp,  a3
    lw      a1,  0(a1)
    .balign 4
.Lsqr2c_s24_body:
    /* Col 6 (4 prods: a0*a6 + a1*a5 + a2*a4 + a3^2; a0_dbl=0, ra=0 initially!) */
    .option norvc
    mul     t2, a1, x26
    mulhu   t0, a1, x26
    .option rvc
    DCMAC_FIRST a2, tp, t2, t0, t1
    DCMAC       s0, gp, t2, t0, t1
    .option rvc
    li      a0, 0               /* 2B */
    li      ra, 0               /* 2B */
    FIN_EVEN_FIFO s1, t2        /* pushes H[6] */

    /* Col 7 (4 prods) */
    DCMAC_FIRST a1, x27, t0, t1, t2
    DCMAC       a2, x26, t0, t1, t2
    DCMAC       s0, tp,  t0, t1, t2
    DCMAC       s1, gp,  t0, t1, t2
    FIN_ODD_FIFO t0             /* pushes H[7] */

    /* Col 8 (4 prods) */
    DCMAC_FIRST a2, x27, t1, t2, t0
    DCMAC       s0, x26, t1, t2, t0
    DCMAC       s1, tp,  t1, t2, t0
    FIN_EVEN_FIFO gp, t1        /* pushes H[8] */

    /* Col 9 (3 prods) */
    DCMAC_FIRST s0, x27, t2, t0, t1
    DCMAC       s1, x26, t2, t0, t1
    DCMAC       gp, tp,  t2, t0, t1
    FIN_ODD_FIFO t2             /* pushes H[9] */

    /* Col 10 (3 prods) */
    DCMAC_FIRST s1, x27, t0, t1, t2
    DCMAC       gp, x26, t0, t1, t2
    FIN_EVEN_FIFO tp, t0        /* pushes H[10] */

    /* Col 11 (2 prods) */
    DCMAC_FIRST gp, x27, t1, t2, t0
    DCMAC       tp, x26, t1, t2, t0
    FIN_ODD_FIFO t1             /* pushes H[11] */

    /* Col 12 (2 prods) */
    DCMAC_NOC2 tp, x27, t2, t0
    FIN_EVEN_FIFO x26, t2       /* pushes H[12] */

    /* Col 13 (1 prod) */
    DCMAC_C1Z  x26, x27, t0, t1
    FIN_ODD_FIFO t0             /* pushes H[13] */

    /* Col 14 (1 prod -> total 24 prods!) */
    FIN_EVEN_FIFO x27, t1       /* pushes H[14] */

    /* Col 15 */
    .option norvc
    add     DIST_FIFO, ra, a0   /* pushes H[15] */
    .option rvc
    lw      ra, 0(sp)           /* 2B */
    addi    sp, sp, 16          /* 2B */
    ret                         /* 2B */
#endif /* NEED_SQR2C_SLAVE */

/* ============================================================================
 * 3. 3-CORE PARALLEL-SA/SB PIPELINED KARATSUBA + SPLIT-MONTRED128 fe_mul_3c (< 1,500 cyc!)
 *    - Core 1: SA=A_lo+A_hi -> K_C1_FIFO (5w) || P0=A_lo*B_lo (16 muls) + W=MontRed128(P0)-P0 -> K_C1_FIFO (9w)
 *    - Core 2: SB=B_lo+B_hi (parallel with C1's SA!) + P1=SA*SB + S=P1+W -> K_C2_FIFO (9w)
 *    - Core 0: P2=A_hi*B_hi (16 muls) + D2=P2*(2^128-1) (100% hidden!)
 *              + 0-spill fused Stage-2 MontRed128(D2+S) + rotated .Lcsub_p_rot!
 * ============================================================================ */
#ifndef K_C1_FIFO
#define K_C1_FIFO x17
#endif
#ifndef K_C2_FIFO
#define K_C2_FIFO x18
#endif

/* ---- Core 1: SA=A_lo+A_hi -> K_C1_FIFO (5w), then P0=A_lo*B_lo + W=MontRed128(P0)-P0 -> K_C1_FIFO (9w) ---- */
#ifdef NEED_MUL3C_C1
    .balign 4
fe_mul_3c_c1:
    /* Inputs: a1 = &a[0..7], a2 = &b[0..3]. Streams SA[0..3], ca (5w) then W[0..8] (9w) -> K_C1_FIFO. */
    .option rvc
    addi    sp, sp, -32         /* 2B: 0..15=P0[0..3], 16=ra */
    sw      ra, 16(sp)          /* 2B */

    /* Phase 0 (t=0..90, parallel with C2's SB!): SA[0..3] = a[0..3] + a[4..7] -> stream to K_C1_FIFO!
     * Keep a[0..3] in (s0, s1, gp, tp) so P0 doesn't even reload them!! */
    lw      s0,  0(a1)          /* 2B: a[0] */
    lw      a4, 16(a1)          /* 2B: a[4] */
    .option norvc
    add     a3, s0, a4
    sltu    t0, a3, a4
    .option rvc
    mv      K_C1_FIFO, a3       /* 2B: SA[0] */
    lw      s1,  4(a1)          /* 2B: a[1] */
    lw      a4, 20(a1)          /* 2B c.lw avoids BUG2: a[5] */
    add     a4, a4, t0          /* 2B */
    .option norvc
    sltu    a5, a4, t0
    add     a3, s1, a4
    sltu    t0, a3, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    mv      K_C1_FIFO, a3       /* 2B: SA[1] */
    .option norvc
    lw      gp,  8(a1)          /* a[2] */
    lw      a4, 24(a1)          /* a[6] */
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     a3, gp, a4
    sltu    t0, a3, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    mv      K_C1_FIFO, a3       /* 2B: SA[2] */
    .option norvc
    lw      tp, 12(a1)          /* a[3] */
    lw      a4, 28(a1)          /* a[7] */
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     a3, tp, a4
    sltu    t0, a3, a4
    .option rvc
    add     t0, t0, a5          /* 2B: ca */
    mv      K_C1_FIFO, a3       /* 2B: SA[3] */
    mv      K_C1_FIFO, t0       /* 2B: ca */
    c.nop                       /* 2B -> 0-mis32 */
    .option norvc

    /* Phase 1: 4x4 P0 = A_lo * B_lo (a[0..3] ALREADY in s0,s1,gp,tp!) -> P0[0..3] at 0..12(sp), P0[4..7] in (t0,t1,t2,x26) */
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
    add     a4, a4, a5          /* 2B */
    add     t2, t2, a4          /* 2B */
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5          /* 2B */
    add     x26, x26, ra        /* 2B */
    .option norvc
    sltu    a5, x26, ra
    add     t0, t0, a5

    DP1_U  4,  4, t1,  t2,  x26, t0
    DP1_U  8,  8, t2,  x26, t0,  t1
    DP1_U 12, 12, x26, t0,  t1,  t2

    /* Phase 2: Stage-1 MontRed128(P0) - P0 -> stream W[0..8] to K_C1_FIFO! */
    .option rvc
    lw      s0,  0(sp)          /* 2B: q0 = P0[0] */
    lw      s1,  4(sp)          /* 2B: q1 = P0[1] */
    lw      gp,  8(sp)          /* 2B: q2 = P0[2] */
    lw      a2, 12(sp)          /* 2B: P0[3] */
    .option norvc
    add     tp, a2, s0          /* q3 = P0[3] + q0 */
    sltu    a0, tp, s0          /* c_mr */

    /* W[0] = (P0[4] + q1 + c_mr) - P0[0] */
    add     a3, t0, s1
    sltu    a4, a3, s1
    .option rvc
    add     a3, a3, a0          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    a0, a3, a0
    add     a0, a0, a4
    sltu    a1, a3, s0
    sub     K_C1_FIFO, a3, s0   /* push W[0] */

    /* W[1] */
    add     a3, t1, gp
    sltu    a4, a3, gp
    .option rvc
    add     a3, a3, a0          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    a0, a3, a0
    add     a0, a0, a4
    sltu    a5, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, s1
    sub     K_C1_FIFO, a3, s1   /* push W[1] */
    add     a1, a1, a5

    /* W[2] */
    add     a3, t2, tp
    sltu    a4, a3, tp
    add     a3, a3, s0
    sltu    a5, a3, s0
    .option rvc
    add     a4, a4, a5          /* 2B */
    add     a3, a3, a0          /* 2B */
    .option norvc
    sltu    a0, a3, a0
    add     a0, a0, a4
    sltu    a5, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, gp
    sub     K_C1_FIFO, a3, gp   /* push W[2] */
    add     a1, a1, a5

    /* W[3] */
    sub     a3, x26, s0
    sltu    a5, x26, s0
    li      a4, 1
    sub     a5, a4, a5
    add     a3, a3, s1
    sltu    a4, a3, s1
    .option rvc
    add     a5, a5, a4          /* 2B */
    add     a3, a3, a0          /* 2B */
    .option norvc
    sltu    a0, a3, a0
    add     a0, a0, a5
    sltu    a5, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, a2
    sub     K_C1_FIFO, a3, a2   /* push W[3] */
    add     a1, a1, a5

    /* W[4] */
    not     a5, s1
    add     a3, a5, a0
    sltu    a0, a3, a0
    add     a3, a3, gp
    sltu    a4, a3, gp
    .option rvc
    add     a0, a0, a4          /* 2B */
    add     a3, a3, s0          /* 2B */
    .option norvc
    sltu    a4, a3, s0
    add     a0, a0, a4
    sltu    a5, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, t0
    sub     K_C1_FIFO, a3, t0   /* push W[4] */
    add     a1, a1, a5

    /* W[5] */
    not     a5, gp
    add     a3, a5, a0
    sltu    a0, a3, a0
    add     a3, a3, tp
    sltu    a4, a3, tp
    .option rvc
    add     a0, a0, a4          /* 2B */
    add     a3, a3, s1          /* 2B */
    .option norvc
    sltu    a4, a3, s1
    add     a0, a0, a4
    sltu    a5, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, t1
    sub     K_C1_FIFO, a3, t1   /* push W[5] */
    add     a1, a1, a5

    /* W[6] */
    not     a5, tp
    add     a3, a5, a0
    sltu    a0, a3, a0
    add     a3, a3, gp
    sltu    a4, a3, gp
    add     a0, a0, a4
    sltu    a5, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, t2
    sub     K_C1_FIFO, a3, t2   /* push W[6] */
    add     a1, a1, a5

    /* W[7], W[8] */
    add     a3, tp, a0
    sltu    a0, a3, a0
    sltiu   a4, a3, 1
    .option rvc
    addi    a3, a3, -1          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sub     a0, a0, a4
    sltu    a5, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, x26
    sub     K_C1_FIFO, a3, x26  /* push W[7] */
    add     a1, a1, a5
    sub     K_C1_FIFO, a0, a1   /* push W[8] in {-1, 0, 1} */

    .option rvc
    lw      ra, 16(sp)          /* 2B */
    addi    sp, sp, 32          /* 2B */
    ret                         /* 2B */
#endif /* NEED_MUL3C_C1 */

/* ---- Core 2: SB=B_lo+B_hi (parallel with C1's SA!), pops SA <- K_C1_FIFO, P1=SA*SB, S=P1+W -> K_C2_FIFO ---- */
#ifdef NEED_MUL3C_C2
    .balign 4
fe_mul_3c_c2:
    /* Input: a2 = &b[0..7] ONLY! Pops SA[0..3], ca (5w) then W[0..8] (9w) <- K_C1_FIFO; pushes S[0..8] -> K_C2_FIFO. */
    .option rvc
    addi    sp, sp, -48         /* 2B: 0..15=sb[0..3], 16..31=P1[0..3], 32=ca, 36=cb, 40=ra */
    sw      ra, 40(sp)          /* 2B */

    /* Phase 0 (t=0..90, parallel with C1's SA!): SB[0..3] = b[0..3] + b[4..7] -> 0..12(sp), cb -> 36(sp) */
    lw      a3,  0(a2)          /* 2B */
    lw      a4, 16(a2)          /* 2B */
    .option norvc
    add     a3, a3, a4
    sltu    t0, a3, a4
    .option rvc
    sw      a3,  0(sp)          /* 2B */
    lw      a3,  4(a2)          /* 2B */
    lw      a4, 20(a2)          /* 2B c.lw avoids BUG2 */
    add     a4, a4, t0          /* 2B */
    .option norvc
    sltu    a5, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    sw      a3,  4(sp)          /* 2B */
    lw      a3,  8(a2)          /* 2B */
    lw      a4, 24(a2)          /* 2B */
    .option norvc
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    sw      a3,  8(sp)          /* 2B */
    lw      a3, 12(a2)          /* 2B */
    lw      a4, 28(a2)          /* 2B */
    .option norvc
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    .option rvc
    add     t0, t0, a5          /* 2B: cb */
    sw      a3, 12(sp)          /* 2B */
    sw      t0, 36(sp)          /* 2B: cb */

    /* Pop SA[0..3] directly into (s0,s1,gp,tp) and ca -> 32(sp) (ALREADY sitting in K_C1_FIFO!) */
    mv      s0, K_C1_FIFO       /* 2B */
    mv      s1, K_C1_FIFO       /* 2B */
    mv      gp, K_C1_FIFO       /* 2B */
    mv      tp, K_C1_FIFO       /* 2B */
    mv      a3, K_C1_FIFO       /* 2B: ca */
    sw      a3, 32(sp)          /* 2B */
    mv      a2, sp              /* 2B -> 10x2B = 20B, 0-mis32! */

    /* Phase 1: 4x4 SA*SB -> store P1[0..3] at 16..28(sp) (finishes at t ~ 700, right when W[0] arrives!) */
    .option norvc
    lw      a0,  0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    sw      a3, 16(sp)
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5          /* 2B */
    add     t2, t2, a4          /* 2B */
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5          /* 2B */
    add     x26, x26, ra        /* 2B */
    .option norvc
    sltu    a5, x26, ra
    add     t0, t0, a5

    DP1_U  4, 20, t1,  t2,  x26, t0
    DP1_U  8, 24, t2,  x26, t0,  t1
    DP1_U 12, 28, x26, t0,  t1,  t2

    /* Phase 2: Stream S[0..3] = P1[0..3] + W[0..3] -> K_C2_FIFO! */
    .option norvc
    lw      a4, 16(sp)
    add     a3, a4, K_C1_FIFO
    sltu    x27, a3, a4
    .option rvc
    mv      K_C2_FIFO, a3       /* 2B: S[0] */
    lw      a4, 20(sp)          /* 2B c.lwsp avoids BUG2! */
    add     a4, a4, x27         /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    a5, a4, x27
    add     a3, a4, K_C1_FIFO
    sltu    x27, a3, a4
    .option rvc
    add     x27, x27, a5        /* 2B */
    mv      K_C2_FIFO, a3       /* 2B: S[1] */
    lw      a4, 24(sp)          /* 2B */
    add     a4, a4, x27         /* 2B */
    .option norvc
    sltu    a5, a4, x27
    add     a3, a4, K_C1_FIFO
    sltu    x27, a3, a4
    .option rvc
    add     x27, x27, a5        /* 2B */
    mv      K_C2_FIFO, a3       /* 2B: S[2] */
    lw      a4, 28(sp)          /* 2B */
    add     a4, a4, x27         /* 2B */
    .option norvc
    sltu    a5, a4, x27
    add     a3, a4, K_C1_FIFO
    sltu    x27, a3, a4
    .option rvc
    add     x27, x27, a5        /* 2B */
    mv      K_C2_FIFO, a3       /* 2B: S[3] */

    /* Phase 3: Fused S[4..8] = p1_raw[4..7] + (ca?SB:0) + (cb?SA:0) + W[4..8] -> K_C2_FIFO! */
    lw      a1, 32(sp)          /* 2B: ca */
    lw      a2, 36(sp)          /* 2B: cb */
    .option norvc
    and     ra, a1, a2
    neg     a1, a1
    neg     a2, a2
    .option rvc
    mv      a0, x27             /* 2B */
    lw      a3,  0(sp)          /* 2B */
    .option norvc
    and     a3, a3, a1
    and     a4, s0, a2
    add     t0, t0, a0
    sltu    a5, t0, a0
    add     t0, t0, a3
    sltu    a0, t0, a3
    .option rvc
    add     a5, a5, a0          /* 2B */
    add     t0, t0, a4          /* 2B */
    .option norvc
    sltu    a0, t0, a4
    add     a5, a5, a0
    add     a3, t0, K_C1_FIFO
    sltu    a0, a3, t0
    .option rvc
    add     a0, a0, a5          /* 2B */
    mv      K_C2_FIFO, a3       /* 2B: S[4] */
    lw      a3,  4(sp)          /* 2B */
    c.nop                       /* 2B */
    .option norvc

    and     a3, a3, a1
    and     a4, s1, a2
    add     t1, t1, a0
    sltu    a5, t1, a0
    add     t1, t1, a3
    sltu    a0, t1, a3
    .option rvc
    add     a5, a5, a0          /* 2B */
    add     t1, t1, a4          /* 2B */
    .option norvc
    sltu    a0, t1, a4
    add     a5, a5, a0
    add     a3, t1, K_C1_FIFO
    sltu    a0, a3, t1
    .option rvc
    add     a0, a0, a5          /* 2B */
    mv      K_C2_FIFO, a3       /* 2B: S[5] */
    lw      a3,  8(sp)          /* 2B */
    c.nop                       /* 2B */
    .option norvc

    and     a3, a3, a1
    and     a4, gp, a2
    add     t2, t2, a0
    sltu    a5, t2, a0
    add     t2, t2, a3
    sltu    a0, t2, a3
    .option rvc
    add     a5, a5, a0          /* 2B */
    add     t2, t2, a4          /* 2B */
    .option norvc
    sltu    a0, t2, a4
    add     a5, a5, a0
    add     a3, t2, K_C1_FIFO
    sltu    a0, a3, t2
    .option rvc
    add     a0, a0, a5          /* 2B */
    mv      K_C2_FIFO, a3       /* 2B: S[6] */
    lw      a3, 12(sp)          /* 2B */
    c.nop                       /* 2B */
    .option norvc

    and     a3, a3, a1
    and     a4, tp, a2
    add     x26, x26, a0
    sltu    a5, x26, a0
    add     x26, x26, a3
    sltu    a0, x26, a3
    .option rvc
    add     a5, a5, a0          /* 2B */
    add     x26, x26, a4        /* 2B */
    .option norvc
    sltu    a0, x26, a4
    add     a5, a5, a0
    add     a3, x26, K_C1_FIFO
    sltu    a0, a3, x26
    .option rvc
    add     a0, a0, a5          /* 2B */
    mv      K_C2_FIFO, a3       /* 2B: S[7] */
    add     a3, ra, a0          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    add     K_C2_FIFO, a3, K_C1_FIFO /* S[8] */

    .option rvc
    lw      ra, 40(sp)          /* 2B */
    addi    sp, sp, 48          /* 2B */
    ret                         /* 2B */
#endif /* NEED_MUL3C_C2 */

/* ---- Core 0: P2 + D2 (hidden!) + 0-spill Stage-2 MontRed128(D2+S) + rotated .Lcsub_p_rot! ---- */
#ifdef NEED_MUL3C_C0

/* 2B-optimized D2[k] + S[k] + t1 -> a3, update t1 (ends 4B-aligned!) */
.macro FUSE_D2S_2B sp_off
    .option rvc
    lw      a4, \sp_off(sp)     /* 2B c.lwsp (safe for ALL sp_off including 20, 52!) */
    add     a4, a4, t1          /* 2B */
    .option norvc
    sltu    ra, a4, t1
    add     a3, a4, K_C2_FIFO
    sltu    t1, a3, a4
    .option rvc
    add     t1, t1, ra          /* 2B */
    .option norvc
.endm

    .balign 4
fe_mul_3c_c0:
    /* Inputs: a0 = &out, a1 = &a[4..7], a2 = &b[4..7]. Pops S[0..8] <- K_C2_FIFO. */
    /* Stack 80 B: 0..15=P2_lo, 16..63=D2[0..11], 64=ra, 68=a0 */
    .option rvc
    addi    sp, sp, -80         /* 2B */
    sw      ra, 64(sp)          /* 2B */
    sw      a0, 68(sp)          /* 2B */
    lw      s0,  0(a1)          /* 2B: a[4] -> 4x2B = 8B, 0-mis32! */
    .option norvc
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)

    /* 4x4 P2 = A_hi * B_hi (t=0..593) */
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
    add     a4, a4, a5          /* 2B */
    add     t2, t2, a4          /* 2B */
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5          /* 2B */
    add     x26, x26, ra        /* 2B */
    .option norvc
    sltu    a5, x26, ra
    add     t0, t0, a5

    DP1_U  4,  4, t1,  t2,  x26, t0
    DP1_U  8,  8, t2,  x26, t0,  t1
    DP1_U 12, 12, x26, t0,  t1,  t2

    /* Precompute ONLY 4 limbs: P2_dm1[0..3] = P2_lo[0..3] - P2_hi[0..3] - 1 -> 16..28(sp), borrow bd -> 48(sp)
     * Save P2_hi[0..3] -> 32..44(sp). Only ~26 insns (~95 cyc vs 250 cyc for full D2!) */
    .option rvc
    sw      t0, 32(sp)          /* 2B: P2_hi[0] */
    sw      t1, 36(sp)          /* 2B: P2_hi[1] */
    sw      t2, 40(sp)          /* 2B: P2_hi[2] */
    sw      x26, 44(sp)         /* 2B: P2_hi[3] */
    lw      a3,  0(sp)          /* 2B: P2_lo[0] */
    c.nop                       /* 2B */
    .option norvc
    /* i=0: P2_lo[0] - 1 - P2_hi[0] (borrow bd in {0, 1} ALWAYS!) */
    sltiu   a4, a3, 1
    addi    a3, a3, -1
    sltu    a1, a3, t0
    sub     a3, a3, t0
    .option rvc
    add     a1, a1, a4          /* 2B */
    sw      a3, 16(sp)          /* 2B: P2_dm1[0] */
    lw      a3,  4(sp)          /* 2B: P2_lo[1] */
    c.nop                       /* 2B */
    .option norvc
    /* i=1 */
    sltu    a4, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, t1
    sub     a3, a3, t1
    .option rvc
    add     a1, a1, a4          /* 2B */
    sw      a3, 20(sp)          /* 2B: P2_dm1[1] */
    lw      a3,  8(sp)          /* 2B: P2_lo[2] */
    c.nop                       /* 2B */
    .option norvc
    /* i=2 */
    sltu    a4, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, t2
    sub     a3, a3, t2
    .option rvc
    add     a1, a1, a4          /* 2B */
    sw      a3, 24(sp)          /* 2B: P2_dm1[2] */
    lw      a3, 12(sp)          /* 2B: P2_lo[3] */
    c.nop                       /* 2B */
    .option norvc
    /* i=3 */
    sltu    a4, a3, a1
    sub     a3, a3, a1
    sltu    a1, a3, x26
    sub     a3, a3, x26
    .option rvc
    add     a1, a1, a4          /* 2B: bd in {0, 1} */
    sw      a3, 28(sp)          /* 2B: P2_dm1[3] */
    sw      a1, 48(sp)          /* 2B: save bd */
    lw      a5,  0(sp)          /* 2B: P2_lo[0] for L0! */

    /* ========================================================================
     * 0-SPILL Fused Stage-2 MontRed128(T1 = S - P2_lo + (P2_dm1 + 1 - bor3)*2^128 + (P2_hi - bd)*2^256):
     *   q4..q7 in (s0, s1, gp, tp)
     *   U0..U3 DIRECTLY in registers (x26, x27, a1, a2) — ZERO STACK SPILLS!
     *   U4..U7 overwrite DEAD (s0, s1, gp, tp) -> rotated .Lcsub_p_rot!
     * ======================================================================== */

    /* L0: q4 = S[0] - P2_lo[0] -> s0, bor in t1 */
    mv      a4, K_C2_FIFO       /* 2B: S[0] */
    c.nop                       /* 2B */
    .option norvc
    sltu    t1, a4, a5
    sub     s0, a4, a5          /* q4 */

    /* L1: q5 = S[1] - P2_lo[1] - bor -> s1 */
    .option rvc
    lw      a5,  4(sp)          /* 2B */
    mv      a4, K_C2_FIFO       /* 2B: S[1] */
    .option norvc
    sltu    ra, a4, t1
    sub     a4, a4, t1
    sltu    t1, a4, a5
    sub     s1, a4, a5          /* q5 */
    .option rvc
    add     t1, t1, ra          /* 2B */
    lw      a5,  8(sp)          /* 2B: start L2 */

    /* L2: q6 = S[2] - P2_lo[2] - bor -> gp */
    mv      a4, K_C2_FIFO       /* 2B: S[2] */
    c.nop                       /* 2B */
    .option norvc
    sltu    ra, a4, t1
    sub     a4, a4, t1
    sltu    t1, a4, a5
    sub     gp, a4, a5          /* q6 */
    .option rvc
    add     t1, t1, ra          /* 2B */
    lw      a5, 12(sp)          /* 2B: start L3 */

    /* L3: T1[3] = S[3] - P2_lo[3] - bor -> q7 = T1[3] + q4 in tp, c_mr -> t0 */
    mv      a4, K_C2_FIFO       /* 2B: S[3] */
    c.nop                       /* 2B */
    .option norvc
    sltu    ra, a4, t1
    sub     a4, a4, t1
    sltu    t1, a4, a5
    sub     a3, a4, a5          /* T1[3] */
    add     t1, t1, ra          /* bor3 in {0, 1} */
    add     tp, a3, s0          /* q7 = T1[3] + q4 */
    sltu    t0, tp, s0          /* c_mr */

    /* Set unsigned carry t1 = 1 - bor3 in {0, 1} for L4..L7 (adds P2_dm1[0..3] + S[4..7] + t1)! */
    .option rvc
    li      a4, 1               /* 2B */
    lw      a5, 16(sp)          /* 2B: P2_dm1[0] */
    .option norvc
    sub     t1, a4, t1          /* t1 = 1 - bor3 in {0, 1} */

    /* L4: U0 = (P2_dm1[0] + t1 + S[4]) + q5 + c_mr -> x26 */
    add     a4, a5, t1
    sltu    ra, a4, t1
    add     a3, a4, K_C2_FIFO
    sltu    t1, a3, a4
    .option rvc
    add     t1, t1, ra          /* 2B */
    add     a3, a3, s1          /* 2B */
    .option norvc
    sltu    a4, a3, s1
    .option rvc
    add     a3, a3, t0          /* 2B */
    mv      x26, a3             /* 2B: U0 */
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    add     t0, t0, a4          /* 2B */
    lw      a4, 20(sp)          /* 2B c.lwsp avoids BUG2: P2_dm1[1] */

    /* L5: U1 = (P2_dm1[1] + t1 + S[5]) + q6 + c_mr -> x27 */
    add     a4, a4, t1          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    ra, a4, t1
    add     a3, a4, K_C2_FIFO
    sltu    t1, a3, a4
    .option rvc
    add     t1, t1, ra          /* 2B */
    add     a3, a3, gp          /* 2B */
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     a3, a3, t0          /* 2B */
    mv      x27, a3             /* 2B: U1 */
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    add     t0, t0, a4          /* 2B */
    lw      a4, 24(sp)          /* 2B: P2_dm1[2] */

    /* L6: U2 = (P2_dm1[2] + t1 + S[6]) + q7 + q4 + c_mr -> a1 */
    add     a4, a4, t1          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    ra, a4, t1
    add     a3, a4, K_C2_FIFO
    sltu    t1, a3, a4
    .option rvc
    add     t1, t1, ra          /* 2B */
    add     a3, a3, tp          /* 2B */
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     a3, a3, s0          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    a5, a3, s0
    .option rvc
    add     a4, a4, a5          /* 2B */
    add     a3, a3, t0          /* 2B */
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    add     t0, t0, a4          /* 2B */
    mv      a1, a3              /* 2B: U2 */

    /* L7: U3 = (P2_dm1[3] + t1 + S[7]) - q4 + 2^32 + q5 + c_mr -> a2 */
    FUSE_D2S_2B 28              /* P2_dm1[3], ends with 2B! */
    .option rvc
    li      ra, 1               /* 2B -> 0-mis32 pair! */
    .option norvc
    sub     a2, a3, s0
    sltu    a5, a3, s0
    sub     a5, ra, a5
    .option rvc
    add     a2, a2, s1          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    a3, a2, s1
    .option rvc
    add     a5, a5, a3          /* 2B */
    add     a2, a2, t0          /* 2B: U3 */
    .option norvc
    sltu    t0, a2, t0
    .option rvc
    add     t0, t0, a5          /* 2B */
    lw      a4, 48(sp)          /* 2B: bd in {0, 1} */

    /* L8: adj = S[8] + t1 - bd (in {-2..6}), s_ext = adj >> 31 in a0; T1[8] = P2_hi[0] + adj -> U4 in s0! */
    .option norvc
    add     a5, t1, K_C2_FIFO   /* S[8] + t1 */
    sub     a5, a5, a4          /* adj = S[8] + t1 - bd in {-2..6} */
    srai    a0, a5, 31          /* s_ext in {-1, 0} */
    lw      a4, 32(sp)          /* P2_hi[0] */
    add     a3, a4, a5          /* T1[8] */
    sltu    t1, a3, a5          /* carry into L9 */
    not     a5, s1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, gp          /* 2B */
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     s0, s0, a3          /* 2B: U4 overwrites q4 (s0)! */
    .option norvc
    sltu    a4, s0, a3
    .option rvc
    add     t0, t0, a4          /* 2B */
    lw      a4, 36(sp)          /* 2B: P2_hi[1] */

    /* L9: T1[9] = P2_hi[1] + s_ext(a0) + t1; U5 overwrites dead s1 (q5)! */
    add     a4, a4, t1          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    ra, a4, t1
    add     a3, a4, a0
    sltu    t1, a3, a4
    .option rvc
    add     t1, t1, ra          /* 2B */
    add     a3, a3, t0          /* 2B */
    .option norvc
    sltu    t0, a3, t0
    not     a5, gp
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     a3, a3, tp          /* 2B */
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     s1, s1, a3          /* 2B: U5 overwrites q5 (s1)! */
    .option norvc
    sltu    a4, s1, a3
    .option rvc
    add     t0, t0, a4          /* 2B */
    lw      a4, 40(sp)          /* 2B: P2_hi[2] */

    /* L10: T1[10] = P2_hi[2] + s_ext(a0) + t1; U6 overwrites dead gp (q6)! */
    add     a4, a4, t1          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    ra, a4, t1
    add     a3, a4, a0
    sltu    t1, a3, a4
    .option rvc
    add     t1, t1, ra          /* 2B */
    add     a3, a3, t0          /* 2B */
    .option norvc
    sltu    t0, a3, t0
    not     a5, tp
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     gp, gp, a3          /* 2B: U6 overwrites q6 (gp)! */
    .option norvc
    sltu    a4, gp, a3
    .option rvc
    add     t0, t0, a4          /* 2B */
    lw      a4, 44(sp)          /* 2B: P2_hi[3] */

    /* L11: T1[11] = P2_hi[3] + s_ext(a0) + t1; U7 overwrites dead tp (q7), U8 in a4! */
    add     a4, a4, t1          /* 2B */
    add     a4, a4, a0          /* 2B -> 0-mis32 pair! */
    .option norvc
    add     a3, a4, t0
    sltu    t0, a3, t0
    .option rvc
    add     tp, tp, a3          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sltu    a4, tp, a3
    sltiu   a5, tp, 1
    .option rvc
    add     t0, t0, a4          /* 2B */
    addi    tp, tp, -1          /* 2B: U7 in tp! */
    .option norvc
    sub     a4, t0, a5          /* U8 in a4! */

    .option rvc
    lw      ra, 64(sp)          /* 2B */
    lw      a0, 68(sp)          /* 2B */
    addi    sp, sp, 80          /* 2B */
    c.nop                       /* 2B -> 0-mis32 */

    /* .Lcsub_p_rot: Exact .Lcsub_p_reg for rotated regs U[0..7]=(x26,x27,a1,a2,s0,s1,gp,tp), U8=a4! */
    .option norvc
    and     a3, x26, x27
    and     a3, a3, a1
    addi    a3, a3, 1
    seqz    t0, a3
    or      a3, a2, s0
    or      a3, a3, s1
    or      t0, t0, a3
    snez    t0, t0
    add     a3, gp, t0
    sltu    t1, a3, t0
    .option rvc
    li      a5, -2              /* 2B */
    add     a3, a3, a5          /* 2B */
    .option norvc
    sltu    a5, a3, a5
    or      t0, t1, a5
    add     a3, tp, t0
    sltu    t0, a3, t0
    or      t0, t0, a4

    add     x26, x26, t0
    sltu    t1, x26, t0
    sw      x26, 0(a0)
    add     x27, x27, t1
    sltu    t1, x27, t1
    sw      x27, 4(a0)
    .option rvc
    add     a1, a1, t1          /* 2B */
    sw      a1, 8(a0)           /* 2B */
    .option norvc
    sltu    t1, a1, t1
    sub     t1, t0, t1
    sub     a3, a2, t1
    sltu    t1, a2, t1
    sw      a3, 12(a0)
    sub     a3, s0, t1
    sltu    t1, s0, t1
    sw      a3, 16(a0)
    sub     a3, s1, t1
    sltu    t1, s1, t1
    .option rvc
    sw      a3, 20(a0)          /* 2B c.sw */
    add     t1, t0, t1          /* 2B */
    .option norvc
    sub     a3, gp, t1
    sltu    t1, gp, t1
    sw      a3, 24(a0)
    sub     t0, t0, t1
    .option rvc
    add     tp, tp, t0          /* 2B */
    c.nop                       /* 2B */
    .option norvc
    sw      tp, 28(a0)
    ret
#endif /* NEED_MUL3C_C0 */

#endif /* P256_DIST_MUL_INC */
