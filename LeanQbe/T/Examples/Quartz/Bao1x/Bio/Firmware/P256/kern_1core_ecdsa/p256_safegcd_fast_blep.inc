/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) Ultra-Fast Constant-Time P-256 SafeGCD Primitives
 * Supports BOTH P256_P and P256_N (600 steps = 20 * 30 = 20 identical 15+15 iterations).
 *
 * Key optimizations over baseline p256_safegcd.inc:
 *   1. DIVSTEP2_SWAR_OPT (s1 <-> gp swap + c.and/c.xor/c.add pairing): -30 cyc/call (-600 cyc), -20 B.
 *      Optional #define DIVSTEPS_UNROLL15 eliminates loop overhead (-72 cyc/iter = -1,440 cyc).
 *   2. ~90-cyc sg_limb0 fast-path: computes f_new[0] & g_new[0] in ~185 cyc total to wake divsteps_n master early.
 *   3. Shrinking-limb sg_update_fg: caller passes n_unsigned = min(8, (rem >> 1) + 3) (verified bound for P-256),
 *      plus optional fused sg_update_fg_pair (reads f[i], g[i] ONCE for both f_new and g_new, 0 spill!).
 *   4. 0-mul Fold 2 in sg_update_de_n: since |Q_0 * K_N| < 2^254, Fold 1 carry Q_1 is strictly in {-1, 0, +1},
 *      so Fold 2 adds Q_1 * K_N with ZERO multiplies + c.lw K_N[0..3] from .rodata via zero-errata auipc.
 *   5. Direct-FIFO macros SG_FIFO_POP_8 / SG_FIFO_PUSH_8 (sw/lw avoiding off=20 BUG2).
 *   6. Self-contained sg_finalize_p / sg_finalize_n (0 final multiplies when seeded with e0 = INV2_600_MOD_M).
 *
 * Errata & Hardware Rules:
 *   - 0 std errata, 0 ext errata, 0 OOB, 0 hot mis32.
 *   - Never touches x20 or x21..x25.
 */

#ifndef P256_SAFEGCD_FAST_INC
#define P256_SAFEGCD_FAST_INC

#ifndef SAFEGCD_SELECTIVE
#define NEED_SAFEGCD_DIVSTEPS
#define NEED_SAFEGCD_LIMB0
#define NEED_SAFEGCD_FG
#define NEED_SAFEGCD_FG_PAIR
#define NEED_SAFEGCD_DE_P
#define NEED_SAFEGCD_DE_N
#define NEED_SAFEGCD_FINALIZE_P
#define NEED_SAFEGCD_FINALIZE_N
#endif

#ifdef NEED_SAFEGCD_DE
#define NEED_SAFEGCD_DE_P
#define NEED_SAFEGCD_DE_N
#endif

/* Direct-FIFO 8-word pop/push macros (0-errata, avoids lw off=20 BUG2!) */
.macro SG_FIFO_POP_8 fifo_reg, ptr
    .option norvc
    sw      \fifo_reg,  0(\ptr)
    sw      \fifo_reg,  4(\ptr)
    sw      \fifo_reg,  8(\ptr)
    sw      \fifo_reg, 12(\ptr)
    sw      \fifo_reg, 16(\ptr)
    sw      \fifo_reg, 20(\ptr)
    sw      \fifo_reg, 24(\ptr)
    sw      \fifo_reg, 28(\ptr)
    .option rvc
.endm

.macro SG_FIFO_PUSH_8 fifo_reg, ptr, tmp_ptr
    .option norvc
    lw      \fifo_reg,  0(\ptr)
    lw      \fifo_reg,  4(\ptr)
    lw      \fifo_reg,  8(\ptr)
    lw      \fifo_reg, 12(\ptr)
    lw      \fifo_reg, 16(\ptr)
    addi    \tmp_ptr, \ptr, 16
    lw      \fifo_reg,  4(\tmp_ptr)
    lw      \fifo_reg,  8(\tmp_ptr)
    lw      \fifo_reg, 12(\tmp_ptr)
    .option rvc
.endm

#ifdef NEED_SAFEGCD_DIVSTEPS
/*
 * DIVSTEP2_SWAR_OPT: 1-step SWAR divstep2 (56 B/step, 8 paired 2B RVC pairs, 0 mis32).
 * State: a0=m, a1=f0, a2=g0, s0=(v<<16)+u (biased), gp=(r<<16)+q (signed).
 * Clobbers: a3, a4, a5, s1.
 */
.macro DIVSTEP2_SWAR_OPT
    .option norvc
    slli    a3, a2, 31          /* 4B (0->0) */
    srai    a4, a0, 31          /* 4B (0->0) */
    .option rvc
    srai    a3, a3, 31          /* 2B (0->2) pair 1 */
    and     a4, a4, a3          /* 2B (2->0) */
    xor     a0, a0, a4          /* 2B (0->2) pair 2 */
    addi    a0, a0, -1          /* 2B (2->0) */

    .option norvc
    and     a5, s0, a3          /* 4B (0->0) */
    .option rvc
    and     a3, a3, a1          /* 2B (0->2) pair 3 */
    xor     a3, a3, a4          /* 2B (2->0) */
    sub     a3, a3, a4          /* 2B (0->2) pair 4 */
    xor     a5, a5, a4          /* 2B (2->0) */

    .option norvc
    xor     s1, a1, a2          /* 4B (0->0) */
    .option rvc
    and     s1, s1, a4          /* 2B (0->2) pair 5 */
    xor     a1, a1, s1          /* 2B (2->0) */
    add     a2, a2, a3          /* 2B (0->2) pair 6 */
    srai    a2, a2, 1           /* 2B (2->0) */
    .option norvc
    sub     a5, a5, a4          /* 4B (0->0) */

    xor     a3, s0, gp          /* 4B (0->0) */
    .option rvc
    and     a3, a3, a4          /* 2B (0->2) pair 7 */
    xor     s0, s0, a3          /* 2B (2->0) */
    add     gp, gp, a5          /* 2B (0->2) pair 8 */
    slli    s0, s0, 1           /* 2B (2->0) */
.endm

#ifndef DIVSTEPS_INLINE2
/* divsteps_swar_half(a0=m, a1=f0, a2=g0, [t2=3 unless DIVSTEPS_UNROLL15])
 * Outputs: a0=m', a1=f0', a2=g0', a3=u, s0=v, a5=q, s1=r
 * Preserves: sp, t0, t1, t2, x21..x27.
 */
    .balign 4
divsteps_swar_half:
    .option rvc
    li      s0, 1               /* 2B (0->2) */
    lui     gp, 16              /* 2B (2->0) */
#ifdef DIVSTEPS_UNROLL15
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
#else
    .option norvc
    mv      tp, t2              /* 4B (0->0) */
    .option rvc
.Lds5_loop_opt:
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    .option norvc
    addi    tp, tp, -1          /* 4B (0->0) */
    .option rvc
    bnez    tp, .Lds5_loop_opt  /* 4B (0->0) */
#endif
    lui     a5, 0x60000         /* 4B (0->0) */
    .option norvc
    lui     a4, 6               /* 4B (0->0) */
    add     a3, s0, a4          /* 4B (0->0) */
    .option rvc
    slli    a3, a3, 16          /* 2B (0->2) */
    srli    a3, a3, 16          /* 2B (2->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sub     s0, s0, a3          /* 2B (2->0) */
    add     s0, s0, a5          /* 2B (0->2) */
    srli    s0, s0, 16          /* 2B (2->0) */
    sub     s0, s0, a4          /* 2B (0->2) */

    mv      a5, gp              /* 2B (2->0) */
    slli    a5, a5, 16          /* 2B (0->2) */
    srai    a5, a5, 16          /* 2B (2->0) */
    .option norvc
    sub     s1, gp, a5          /* 4B (0->0) */
    .option rvc
    srai    s1, s1, 16          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif /* !DIVSTEPS_INLINE2 */

/* divsteps_n(a0=m, a1=f0, a2=g0, [t2=3]) -> a0=m', s0=u, s1=v, t0=q, t1=r
 * Preserves: sp, t2, x21..x25. CLOBBERS: x26, x27. Stack: 0 B if DIVSTEPS_INLINE2 else 16 B.
 */
#ifdef DIVSTEPS_INLINE2
.macro DIVSTEPS_HALF_INLINE
    .option rvc
    li      s0, 1               /* 2B (0->2) */
    lui     gp, 16              /* 2B (2->0) */
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    DIVSTEP2_SWAR_OPT
    lui     a5, 0x60000         /* 4B (0->0) */
    .option norvc
    lui     a4, 6               /* 4B (0->0) */
    add     a3, s0, a4          /* 4B (0->0) */
    .option rvc
    slli    a3, a3, 16          /* 2B (0->2) */
    srli    a3, a3, 16          /* 2B (2->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sub     s0, s0, a3          /* 2B (2->0) */
    add     s0, s0, a5          /* 2B (0->2) */
    srli    s0, s0, 16          /* 2B (2->0) */
    sub     s0, s0, a4          /* 2B (0->2) */
    mv      a5, gp              /* 2B (2->0) */
    slli    a5, a5, 16          /* 2B (0->2) */
    srai    a5, a5, 16          /* 2B (2->0) */
    .option norvc
    sub     s1, gp, a5          /* 4B (0->0) */
    .option rvc
    srai    s1, s1, 16          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
.endm

.macro DIVSTEPS_N_EXEC
    DIVSTEPS_HALF_INLINE
    .option rvc
    mv      x26, a3             /* 2B (0->2) u1 */
    mv      x27, s0             /* 2B (2->0) v1 */
    mv      t0, a5              /* 2B (0->2) q1 */
    mv      t1, s1              /* 2B (2->0) r1 */
    DIVSTEPS_HALF_INLINE
    .option norvc
    mul     a4, a3, x26         /* 4B (0) u2*u1 */
    mul     gp, s0, t0          /* 4B (0) v2*q1 */
    mul     tp, a3, x27         /* 4B (0) u2*v1 */
    mul     a1, s0, t1          /* 4B (0) v2*r1 */
    .option rvc
    add     a4, a4, gp          /* 2B (0->2) u */
    add     tp, tp, a1          /* 2B (2->0) v */
    .option norvc
    mul     gp, a5, x27         /* 4B (0) q2*v1 */
    mul     t1, s1, t1          /* 4B (0) r2*r1 */
    mul     a1, a5, x26         /* 4B (0) q2*u1 */
    mul     t0, s1, t0          /* 4B (0) r2*q1 */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) r */
    add     t0, t0, a1          /* 2B (2->0) q */
    mv      s0, a4              /* 2B (0->2) s0 = u */
    mv      s1, tp              /* 2B (2->0) s1 = v */
.endm

#ifndef DIVSTEPS_OMIT_FN
    .balign 4
divsteps_n:
    DIVSTEPS_N_EXEC
    .option rvc
    ret                         /* 2B (0->2) */
#endif
#else
    .balign 4
divsteps_n:
    .option rvc
    addi    sp, sp, -16         /* 2B (0->2) */
    sw      ra, 0(sp)           /* 2B (2->0) */
    jal     ra, divsteps_swar_half
    .option rvc
    mv      x26, a3             /* 2B (0->2) u1 */
    mv      x27, s0             /* 2B (2->0) v1 */
    mv      t0, a5              /* 2B (0->2) q1 */
    mv      t1, s1              /* 2B (2->0) r1 */
    jal     ra, divsteps_swar_half
    .option norvc
    mul     a4, a3, x26         /* 4B (0) u2*u1 */
    mul     gp, s0, t0          /* 4B (0) v2*q1 */
    mul     tp, a3, x27         /* 4B (0) u2*v1 */
    mul     a1, s0, t1          /* 4B (0) v2*r1 */
    .option rvc
    add     a4, a4, gp          /* 2B (0->2) u */
    add     tp, tp, a1          /* 2B (2->0) v */
    .option norvc
    mul     gp, a5, x27         /* 4B (0) q2*v1 */
    mul     t1, s1, t1          /* 4B (0) r2*r1 */
    mul     a1, a5, x26         /* 4B (0) q2*u1 */
    mul     t0, s1, t0          /* 4B (0) r2*q1 */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) r */
    add     t0, t0, a1          /* 2B (2->0) q */
    mv      s0, a4              /* 2B (0->2) s0 = u */
    mv      s1, tp              /* 2B (2->0) s1 = v */
    lw      ra, 0(sp)           /* 2B (0->2) */
    addi    sp, sp, 16          /* 2B (2->0) */
    ret                         /* 2B (0->2) */
#endif /* DIVSTEPS_INLINE2 */
#endif /* NEED_SAFEGCD_DIVSTEPS */

#ifdef NEED_SAFEGCD_LIMB0
/* sg_limb0(a1=f, a2=g, s0=u, s1=v) -> a3 = ((u*f + v*g) >> 30)[0]
 * Stack: 0 B. Preserves: a0, a1, a2, s0, s1, t0, t1, t2, x21..x27.
 */
    .balign 4
sg_limb0:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B (0) */
    srli    a5, a5, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    a5, a5, 14
    .option rvc
    add     gp, gp, a3          /* 2B (0->2) */
    lw      a3, 4(a1)           /* 2B (2->0) */
    .option norvc
    mul     a3, s0, a3          /* 4B (0) */
    .option rvc
    lw      a4, 4(a2)           /* 2B (0->2) */
    add     a3, a3, gp          /* 2B (2->0) */
    .option norvc
    mul     a4, s1, a4          /* 4B (0) */
    .option rvc
    add     a3, a3, a4          /* 2B (0->2) */
    slli    a3, a3, 2           /* 2B (2->0) */
    or      a3, a3, a5          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif /* NEED_SAFEGCD_LIMB0 */

#ifdef NEED_SAFEGCD_FG
/* sg_update_fg(a0=out, a1=f, a2=g, s0=u, s1=v, t1=n_unsigned) -> a5 = out[n]
 *   out = (u*f + v*g) >> 30 ((n+1)-limb two's complement; a0 MAY alias a1 or a2).
 *   For P-256 shrinking limbs: n_unsigned = min(8, (rem >> 1) + 3) for rem=19..1, n=2 for rem=0.
 *   Stack: 0 B. Preserves: s0, s1, x21..x27.
 */
    .balign 4
sg_update_fg:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     t2, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     t2, t2, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    sltu    a3, t2, a3          /* 4B (0) */
    .option rvc
    addi    a2, a2, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    .option norvc
    add     t0, gp, tp          /* 4B (0) */
    add     t0, t0, a3          /* 4B (0) */
    .option rvc
.Lfg_loop:
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    beqz    t1, .Lfg_last_h     /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
.Lfg_join:
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B (0) */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    sltu    a4, a5, t0          /* 4B (0) */
    srai    t0, t0, 31          /* 4B (0) */
    .option rvc
    add     gp, gp, tp          /* 2B (0->2) */
    add     t0, t0, gp          /* 2B (2->0) */
    add     t0, t0, a3          /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
    .option norvc
    srli    t2, t2, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    t2, t2, 14
    slli    a3, a5, 2           /* 4B (0) */
    or      t2, t2, a3          /* 4B (0) */
    sw      t2, 0(a0)           /* 4B (0) */
    .option rvc
    mv      t2, a5              /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    .option norvc
    addi    t1, t1, -1          /* 4B (0) */
    bgez    t1, .Lfg_loop       /* 4B (0) */

    srli    a5, t2, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    a5, a5, 14
    slli    t0, t0, 2           /* 4B (0) */
    .option rvc
    or      a5, a5, t0          /* 2B (0->2) */
    sw      a5, 0(a0)           /* 2B (2->0) */
    ret                         /* 2B (0->2) */
    .balign 4
.Lfg_last_h:
    .option norvc
    mulh    gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulh    tp, s1, a4          /* 4B (0) */
    j       .Lfg_join           /* 4B (0) */
#endif /* NEED_SAFEGCD_FG */

#ifdef NEED_SAFEGCD_FG_PAIR
/* sg_update_fg_pair(a0=f_new, a1=f, a2=g_inout, s0=u, s1=v, x26=q, x27=r, t1=n_unsigned)
 *   Fused update reading f[i], g[i] ONCE per limb:
 *     f_new[0..n] = (u*f + v*g) >> 30  (written to a0; MUST NOT alias f or g)
 *     g[0..n]     = (q*f + r*g) >> 30  (written in-place to a2)
 *   #ifdef FG_PAIR_UNROLL eliminates per-limb stack loads/stores & loop branches!
 *   Stack: 16 B. Preserves: s0, s1, x21..x27.
 */
#ifdef FG_PAIR_UNROLL
.macro FG_PAIR_STEP_U
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    srai    tp, t0, 31          /* 4B (0) */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t0          /* 4B (0) */
    add     t0, tp, gp          /* 4B (0) */
    mul     gp, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    .option norvc
    add     t0, t0, tp          /* 4B (0) */
    sltu    gp, a5, gp          /* 4B (0) */
    srli    t2, t2, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    t2, t2, 14
    slli    tp, a5, 2           /* 4B (0) */
    or      t2, t2, tp          /* 4B (0) */
    sw      t2, -4(a0)          /* 4B (0) */
    .option rvc
    add     t0, t0, gp          /* 2B (0->2) */
    mv      t2, a5              /* 2B (2->0) */
    .option norvc
    mul     a5, x26, a3         /* 4B (0) */
    mulhsu  gp, x26, a3         /* 4B (0) */
    srai    tp, t1, 31          /* 4B (0) */
    .option rvc
    add     a5, a5, t1          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t1          /* 4B (0) */
    add     t1, tp, gp          /* 4B (0) */
    mul     gp, x27, a4         /* 4B (0) */
    mulhsu  tp, x27, a4         /* 4B (0) */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    add     t1, t1, tp          /* 4B (0) */
    sltu    gp, a5, gp          /* 4B (0) */
    srli    ra, ra, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    ra, ra, 14
    slli    tp, a5, 2           /* 4B (0) */
    or      ra, ra, tp          /* 4B (0) */
    sw      ra, -4(a2)          /* 4B (0) */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    mv      ra, a5              /* 4B (0) */
.endm
#endif

.macro SG_UPDATE_FG_PAIR_EXEC sp_n_off=4
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) f[0] */
    lw      a4, 0(a2)           /* 2B (2->0) g[0] */
    .option norvc
    mul     t2, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a5, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     t2, t2, a5          /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    .option norvc
    add     t0, gp, tp          /* 4B (0) */
    sltu    a5, t2, a5          /* 4B (0) */
    .option rvc
    add     t0, t0, a5          /* 2B (0->2) */
    sw      t1, \sp_n_off(sp)   /* 2B (2->0) c.swsp */
    .option norvc
    mul     ra, x26, a3         /* 4B (0) */
    mulhsu  gp, x26, a3         /* 4B (0) */
    mul     a5, x27, a4         /* 4B (0) */
    mulhsu  tp, x27, a4         /* 4B (0) */
    .option rvc
    add     ra, ra, a5          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a5, ra, a5          /* 4B (0) */
    .option rvc
    addi    a1, a1, 4           /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    add     t1, gp, a5          /* 4B (0) t1 = acc_g */
#ifdef FG_PAIR_UNROLL
    .option rvc
    lw      a5, \sp_n_off(sp)   /* 2B (0->2) n_unsigned - 1 (1..7) */
    li      a3, 7               /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lfgp_e8    /* 4B (0) */
    .option rvc
    li      a3, 6               /* 2B (0->2) */
    li      a4, 5               /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lfgp_e7    /* 4B (0) */
    beq     a5, a4, .Lfgp_e6    /* 4B (0) */
    .option rvc
    li      a3, 4               /* 2B (0->2) */
    li      a4, 3               /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lfgp_e5    /* 4B (0) */
    beq     a5, a4, .Lfgp_e4    /* 4B (0) */
    .option rvc
    li      a3, 2               /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lfgp_e3    /* 4B (0) */
    bnez    a5, .Lfgp_e2        /* 4B (0) n=2 (avoids JAL BUG2 offset) */
    .balign 4
.Lfgp_e8:
    FG_PAIR_STEP_U
.Lfgp_e7:
    FG_PAIR_STEP_U
.Lfgp_e6:
    FG_PAIR_STEP_U
.Lfgp_e5:
    FG_PAIR_STEP_U
.Lfgp_e4:
    FG_PAIR_STEP_U
.Lfgp_e3:
    FG_PAIR_STEP_U
.Lfgp_e2:
    FG_PAIR_STEP_U
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) final f[n] */
    lw      a4, 0(a2)           /* 2B (2->0) final g[n] */
    .option norvc
    j       .Lfgp_last          /* 4B (0) */
    .balign 4
#else
.Lfgp_loop:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) f[i] */
    lw      a4, 0(a2)           /* 2B (2->0) g[i] */
    lw      a5, \sp_n_off(sp)   /* 2B (0->2) n_rem */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    beqz    a5, .Lfgp_last      /* 4B (0) */
    /* f_new limb i */
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    srai    tp, t0, 31          /* 4B (0) */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t0          /* 4B (0) */
    add     t0, tp, gp          /* 4B (0) */
    mul     gp, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    .option norvc
    add     t0, t0, tp          /* 4B (0) */
    sltu    gp, a5, gp          /* 4B (0) */
    srli    t2, t2, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    t2, t2, 14
    slli    tp, a5, 2           /* 4B (0) */
    or      t2, t2, tp          /* 4B (0) */
    sw      t2, -4(a0)          /* 4B (0) */
    .option rvc
    add     t0, t0, gp          /* 2B (0->2) */
    mv      t2, a5              /* 2B (2->0) */
    /* g_new limb i */
    .option norvc
    mul     a5, x26, a3         /* 4B (0) */
    mulhsu  gp, x26, a3         /* 4B (0) */
    srai    tp, t1, 31          /* 4B (0) */
    .option rvc
    add     a5, a5, t1          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t1          /* 4B (0) */
    add     t1, tp, gp          /* 4B (0) */
    mul     gp, x27, a4         /* 4B (0) */
    mulhsu  tp, x27, a4         /* 4B (0) */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    add     t1, t1, tp          /* 4B (0) */
    sltu    gp, a5, gp          /* 4B (0) */
    srli    ra, ra, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    ra, ra, 14
    slli    tp, a5, 2           /* 4B (0) */
    or      ra, ra, tp          /* 4B (0) */
    sw      ra, -8(a2)          /* 4B (0) */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    lw      a3, \sp_n_off(sp)   /* 2B (2->0) */
    addi    a3, a3, -1          /* 2B (0->2) */
    mv      ra, a5              /* 2B (2->0) */
    sw      a3, \sp_n_off(sp)   /* 2B (0->2) c.swsp */
    c.nop                       /* 2B (2->0) */
    .option norvc
    bgez    a3, .Lfgp_loop      /* 4B (0) */
#endif /* FG_PAIR_UNROLL */

    .balign 4
.Lfgp_last:
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    mulh    gp, s0, a3          /* 4B (0) */
    srai    tp, t0, 31          /* 4B (0) */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t0          /* 4B (0) */
    add     t0, tp, gp          /* 4B (0) */
    mul     gp, s1, a4          /* 4B (0) */
    mulh    tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    add     t0, t0, tp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, gp          /* 4B (0) */
    srli    t2, t2, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    t2, t2, 14
    slli    tp, a5, 2           /* 4B (0) */
    or      t2, t2, tp          /* 4B (0) */
    sw      t2, 0(a0)           /* 4B (0) out_f[n-1] */
    .option rvc
    add     t0, t0, gp          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srli    t2, a5, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    t2, t2, 14
    slli    t0, t0, 2           /* 4B (0) */
    or      t2, t2, t0          /* 4B (0) */
    sw      t2, 4(a0)           /* 4B (0) out_f[n] */

    mul     a5, x26, a3         /* 4B (0) */
    mulh    gp, x26, a3         /* 4B (0) */
    srai    tp, t1, 31          /* 4B (0) */
    .option rvc
    add     a5, a5, t1          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t1          /* 4B (0) */
    add     t1, tp, gp          /* 4B (0) */
    mul     gp, x27, a4         /* 4B (0) */
    mulh    tp, x27, a4         /* 4B (0) */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    add     t1, t1, tp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, gp          /* 4B (0) */
    srli    ra, ra, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    ra, ra, 14
    slli    tp, a5, 2           /* 4B (0) */
    or      ra, ra, tp          /* 4B (0) */
    sw      ra, -4(a2)          /* 4B (0) out_g[n-1] */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srli    ra, a5, 16          /* BLEP-001: 16+14 avoids rs2==30 */
    srli    ra, ra, 14
    slli    t1, t1, 2           /* 4B (0) */
    or      a5, ra, t1          /* 4B (0) */
    .option rvc
    sw      a5, 0(a2)           /* 2B (0->2) out_g[n] */
.endm

#ifndef FG_PAIR_OMIT_FN
    .balign 4
sg_update_fg_pair:
    .option rvc
    addi    sp, sp, -16         /* 2B (0->2) */
    sw      ra, 0(sp)           /* 2B (2->0) */
    SG_UPDATE_FG_PAIR_EXEC 4
    .option rvc
    lw      ra, 0(sp)           /* 2B (2->0) */
    addi    sp, sp, 16          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif
#endif /* NEED_SAFEGCD_FG_PAIR */

#if defined(NEED_SAFEGCD_DE_P) || defined(NEED_SAFEGCD_DE_N)
/* Shared 8-limb R = u*d + v*e -> 0..28(a0), returns t0 = Q (s32 at bit 256).
 * Preserves: a0, s0, s1, x26, ra. Clobbers: a1, a2, a3, a4, a5, gp, tp, t0, t1, t2.
 */
#ifdef DE_MAC8_UNROLL
.macro DE_MAC_STEP off
    .option rvc
    lw      a3, \off(a1)        /* 2B (0->2) c.lw avoids BUG2 on off=20 */
    lw      a4, \off(a2)        /* 2B (2->0) c.lw avoids BUG2 on off=20 */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B (0) */
    srai    tp, t0, 31          /* 4B (0) */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    add     gp, gp, a3          /* 2B (2->0) */
    .option norvc
    sltu    a4, a5, t0          /* 4B (0) */
    add     t0, tp, gp          /* 4B (0) */
    .option rvc
    sw      a5, \off(a0)        /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
.endm

    .balign 4
.Lde_mac8:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B (0) */
    .option rvc
    sw      a5, 0(a0)           /* 2B (0->2) */
    add     gp, gp, a3          /* 2B (2->0) */
    .option norvc
    mv      t0, gp              /* 4B (0) */
    DE_MAC_STEP 4
    DE_MAC_STEP 8
    DE_MAC_STEP 12
    DE_MAC_STEP 16
    DE_MAC_STEP 20
    DE_MAC_STEP 24
    DE_MAC_STEP 28
    .option rvc
    jr      x26                 /* 2B (0->2) */
#else
    .balign 4
.Lde_mac8:
    .option rvc
    li      t0, 0               /* 2B (0->2) */
    li      t1, 8               /* 2B (2->0) */
    .option norvc
    mv      t2, a0              /* 4B (0) */
.Lde_mac_loop:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B (0) */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    sltu    a4, a5, t0          /* 4B (0) */
    srai    t0, t0, 31          /* 4B (0) */
    .option rvc
    add     gp, gp, tp          /* 2B (0->2) */
    add     t0, t0, gp          /* 2B (2->0) */
    add     t0, t0, a3          /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
    .option norvc
    sw      a5, 0(t2)           /* 4B (0) */
    .option rvc
    addi    t2, t2, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    .option norvc
    bnez    t1, .Lde_mac_loop   /* 4B (0) */
    .option rvc
    jr      x26                 /* 2B (0->2) */
#endif /* DE_MAC8_UNROLL */
#endif

#ifdef NEED_SAFEGCD_DE_P
/* sg_update_de_p(a0=out, a1=d, a2=e, s0=u, s1=v): out = (u*d + v*e) mod P256_P in [0, 2^256)
 * Stack: 0 B. Preserves: s0, s1, x21..x25, ra. Clobbers: x26.
 */
.macro DE_PROP_C off
    .option norvc
    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, \off(a0)        /* 2B (0->2) (c.lw avoids BUG2 on off=20!) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    sw      a3, \off(a0)        /* 4B (0) */
.endm

    .balign 4
sg_update_de_p:
    .option norvc
    jal     x26, .Lde_mac8      /* 4B (0) */
    jal     x26, .Lde_p_fold    /* 4B (0) Fold 1: Q * K_P -> Q_1 in {-1, 0, +1} */
    jal     x26, .Lde_p_fold    /* 4B (0) Fold 2: Q_1 * K_P -> [0, 2^256) */
    .option rvc
    ret                         /* 2B (0->2) */

    .balign 4
.Lde_p_fold:
    .option norvc
    srai    gp, t0, 31          /* 4B (0) s_Q */
    neg     a5, t0              /* 4B (0) -Q */
    srai    tp, a5, 31          /* 4B (0) s_negQ */
    .option rvc
    lw      a3, 0(a0)           /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t0          /* 4B (0) */
    add     t1, gp, a4          /* 4B (0) */
    sw      a3, 0(a0)           /* 4B (0) */

    DE_PROP_C 4
    DE_PROP_C 8

    .option norvc
    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, 12(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    add     a3, a3, a5          /* 4B (0) */
    sltu    a4, a3, a5          /* 4B (0) */
    .option rvc
    add     t1, t1, tp          /* 2B (0->2) */
    add     t1, t1, a4          /* 2B (2->0) */
    .option norvc
    sw      a3, 12(a0)          /* 4B (0) */

    DE_PROP_C 16
    DE_PROP_C 20

    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, 24(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    add     a3, a3, a5          /* 4B (0) */
    sltu    a4, a3, a5          /* 4B (0) */
    .option rvc
    add     t1, t1, tp          /* 2B (0->2) */
    add     t1, t1, a4          /* 2B (2->0) */
    .option norvc
    sw      a3, 24(a0)          /* 4B (0) */

    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, 28(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    add     a3, a3, t0          /* 4B (0) */
    sltu    a4, a3, t0          /* 4B (0) */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    sw      a3, 28(a0)          /* 2B (2->0) */
    .option norvc
    add     t0, t1, a4          /* 4B (0) */
    .option rvc
    jr      x26                 /* 2B (0->2) */
#endif /* NEED_SAFEGCD_DE_P */

#ifdef NEED_SAFEGCD_DE_N
/* sg_update_de_n(a0=out, a1=d, a2=e, s0=u, s1=v): out = (u*d + v*e) mod P256_N in [0, 2^256)
 *   - Fold 1: out += Q * K_N (4 muls on K_N[0..3], leaves Q_1 in {-1, 0, +1})
 *   - Fold 2: 0-mul branchless out += Q_1 * K_N -> strictly in [0, 2^256)!
 *   - Uses .rodata .Lkn_tbl via zero-errata auipc (a1 in x8..x15).
 * Stack: 0 B. Preserves: s0, s1, x21..x25, ra. Clobbers: x26.
 */
    .section .rodata
    .balign 4
.Lkn_tbl:
    .word   0x039cdaaf          /* K_N[0] */
    .word   0x0c46353d          /* K_N[1] */
    .word   0x58e8617b          /* K_N[2] */
    .word   0x43190552          /* K_N[3] */
    .text

.macro DE_N_MUL_STEP k_off, out_off
    .option rvc
    lw      a4, \k_off(a1)      /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    mul     a5, t0, a4          /* 4B (0) */
    mulhsu  gp, t0, a4          /* 4B (0) */
    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, \out_off(a0)    /* 2B (0->2) */
    add     a3, a3, a5          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, a5          /* 4B (0) */
    .option rvc
    add     a3, a3, t1          /* 2B (0->2) */
    sw      a3, \out_off(a0)    /* 2B (2->0) */
    .option norvc
    sltu    a5, a3, t1          /* 4B (0) */
    add     t1, t2, gp          /* 4B (0) */
    .option rvc
    add     t1, t1, a4          /* 2B (0->2) */
    add     t1, t1, a5          /* 2B (2->0) */
.endm

/* Fold 2 limb step for i = 0..3: out[off] += ((K_N[k_off] & tp) ^ gp) + t1, t1 in {0,1} */
.macro DE_N_ZERO_MUL_STEP k_off, out_off
    .option rvc
    lw      a4, \k_off(a1)      /* 2B (0->2) K_N[i] */
    c.nop                       /* 2B (2->0) */
    .option norvc
    and     a4, a4, tp          /* 4B (0) tp=x4 -> 4B */
    xor     a4, a4, gp          /* 4B (0) gp=x3 -> 4B */
    .option rvc
    lw      a3, \out_off(a0)    /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    .option norvc
    sltu    t2, a3, a4          /* 4B (0) */
    .option rvc
    add     a3, a3, t1          /* 2B (0->2) */
    sw      a3, \out_off(a0)    /* 2B (2->0) */
    .option norvc
    sltu    t1, a3, t1          /* 4B (0) */
    .option rvc
    add     t1, t1, t2          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
.endm

/* Fold 2 upper limb step with constant reg val_reg: out[off] += val_reg + t1 */
.macro DE_N_CONST_STEP val_reg, out_off
    .option rvc
    lw      a3, \out_off(a0)    /* 2B (0->2) c.lw avoids BUG2 on off=20! */
    add     a3, a3, \val_reg    /* 2B (2->0) */
    .option norvc
    sltu    t2, a3, \val_reg    /* 4B (0) */
    .option rvc
    add     a3, a3, t1          /* 2B (0->2) */
    sw      a3, \out_off(a0)    /* 2B (2->0) */
    .option norvc
    sltu    t1, a3, t1          /* 4B (0) */
    .option rvc
    add     t1, t1, t2          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
.endm

    .balign 4
sg_update_de_n:
    .option norvc
    jal     x26, .Lde_mac8      /* 4B (0) */
.Lkn_pc:
    auipc   a1, %pcrel_hi(.Lkn_tbl)         /* 4B (0) a1 dead after .Lde_mac8 */
    addi    a1, a1, %pcrel_lo(.Lkn_pc)      /* 4B (0) */

    /* --- Fold 1: out += Q * K_N (returns Q_1 in t0 in {-1, 0, +1}) --- */
    .option rvc
    lw      a4, 0(a1)           /* 2B (0->2) K_N[0] */
    c.nop                       /* 2B (2->0) */
    .option norvc
    mul     a5, t0, a4          /* 4B (0) */
    mulhsu  gp, t0, a4          /* 4B (0) */
    .option rvc
    lw      a3, 0(a0)           /* 2B (0->2) */
    add     a3, a3, a5          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, a5          /* 4B (0) */
    sw      a3, 0(a0)           /* 4B (0) */
    add     t1, gp, a4          /* 4B (0) */

    DE_N_MUL_STEP 4, 4
    DE_N_MUL_STEP 8, 8
    DE_N_MUL_STEP 12, 12

    /* L4, L5: K_N[4]=K_N[5]=0 -> signed carry t1 */
    .option norvc
    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, 16(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    sw      a3, 16(a0)          /* 4B (0) */

    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, 20(a0)          /* 2B (0->2) c.lw avoids BUG2 */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    sw      a3, 20(a0)          /* 4B (0) */

    /* L6 (-Q + t1), L7 (+Q + t1) -> t0 = Q_1 in {-1, 0, +1} */
    srai    gp, t0, 31          /* 4B (0) s_Q */
    neg     a5, t0              /* 4B (0) -Q */
    srai    tp, a5, 31          /* 4B (0) s_negQ */
    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, 24(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    add     a3, a3, a5          /* 4B (0) */
    sltu    a4, a3, a5          /* 4B (0) */
    .option rvc
    add     t1, t1, tp          /* 2B (0->2) */
    add     t1, t1, a4          /* 2B (2->0) */
    .option norvc
    sw      a3, 24(a0)          /* 4B (0) */

    srai    t2, t1, 31          /* 4B (0) */
    .option rvc
    lw      a3, 28(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B (0) */
    add     t1, t2, a4          /* 4B (0) */
    add     a3, a3, t0          /* 4B (0) */
    sltu    a4, a3, t0          /* 4B (0) */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    sw      a3, 28(a0)          /* 2B (2->0) */
    .option norvc
    add     t0, t1, a4          /* 4B (0) */

    /* --- Fold 2 (0-MUL!): out += Q_1 * K_N, Q_1 in {-1, 0, +1} -> strictly [0, 2^256) --- */
    srai    gp, t0, 31          /* 4B (0) s = -1 if Q_1 == -1 else 0 */
    neg     a4, t0              /* 4B (0) */
    or      a4, a4, t0          /* 4B (0) t0=x5 -> 4B */
    andi    t1, gp, 1           /* 4B (0) initial carry c = (Q_1 == -1) ? 1 : 0 */
    srai    tp, a4, 31          /* 4B (0) nz = -1 if Q_1 != 0 else 0 */

    DE_N_ZERO_MUL_STEP 0, 0
    DE_N_ZERO_MUL_STEP 4, 4
    DE_N_ZERO_MUL_STEP 8, 8
    DE_N_ZERO_MUL_STEP 12, 12

    DE_N_CONST_STEP gp, 16
    DE_N_CONST_STEP gp, 20

    /* L6: val_6 = nz ^ s (a4) */
    .option norvc
    xor     a4, tp, gp          /* 4B (0) */
    .option rvc
    lw      a3, 24(a0)          /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    .option norvc
    sltu    t2, a3, a4          /* 4B (0) */
    .option rvc
    add     a3, a3, t1          /* 2B (0->2) */
    sw      a3, 24(a0)          /* 2B (2->0) */
    .option norvc
    sltu    t1, a3, t1          /* 4B (0) */
    .option rvc
    add     t1, t1, t2          /* 2B (0->2) */
    /* L7: val_7 = s (gp), carry-out ignored (guaranteed in [0, 2^256)) */
    lw      a3, 28(a0)          /* 2B (2->0) */
    add     a3, a3, gp          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    sw      a3, 28(a0)          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif /* NEED_SAFEGCD_DE_N */

#ifdef NEED_SAFEGCD_FINALIZE_P
/* sg_finalize_p(a0=d, a1=f_sign, a2=scratch32):
 *   1. Reduces d in [0, 2^256) -> [0, P256_P)
 *   2. If f_sign < 0 (bit 31 == 1): d = P256_P - d (in-place at a0)
 * Stack: 0 B. Preserves: a0, x21..x27, ra.
 */
    .balign 4
sg_finalize_p:
    /* cand = d + K_P = d + [1, 0, 0, -1, -1, -1, -2, 0] -> a2 */
    .option rvc
    lw      a3, 0(a0)           /* 2B (0->2) */
    addi    a3, a3, 1           /* 2B (2->0) */
    sw      a3, 0(a2)           /* 2B (0->2) */
    li      t1, 1               /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t1          /* 4B (0) carry from L0 */
    .option rvc
    /* L1, L2: +0 + t0 */
    lw      a3, 4(a0)           /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t0          /* 4B (0) */
    .option rvc
    sw      a3, 4(a2)           /* 2B (0->2) */
    lw      a3, 8(a0)           /* 2B (2->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t0          /* 4B (0) */
    .option rvc
    sw      a3, 8(a2)           /* 2B (0->2) */
    /* L3, L4, L5: + 0xffffffff + t0 -> equiv: add a3, -1 -> c1 = (a3 != 0), + t0 -> c2 = c1 | (a3+t0 < t0) */
    li      t1, -1              /* 2B (2->0) */
    lw      a3, 12(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    t2, a3, t1          /* 4B (0) */
    .option rvc
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 12(a2)          /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t0          /* 4B (0) */
    .option rvc
    add     t0, t0, t2          /* 2B (0->2) */

    lw      a3, 16(a0)          /* 2B (2->0) */
    add     a3, a3, t1          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sltu    t2, a3, t1          /* 4B (0) */
    .option rvc
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 16(a2)          /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t0          /* 4B (0) */
    .option rvc
    add     t0, t0, t2          /* 2B (0->2) */

    lw      a3, 20(a0)          /* 2B (2->0) c.lw avoids BUG2 */
    add     a3, a3, t1          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sltu    t2, a3, t1          /* 4B (0) */
    .option rvc
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 20(a2)          /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t0          /* 4B (0) */
    .option rvc
    add     t0, t0, t2          /* 2B (0->2) */

    /* L6: + 0xfffffffe (-2) + t0 */
    li      t1, -2              /* 2B (2->0) */
    lw      a3, 24(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    t2, a3, t1          /* 4B (0) */
    .option rvc
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 24(a2)          /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t0          /* 4B (0) */
    .option rvc
    add     t0, t0, t2          /* 2B (0->2) */

    /* L7: + 0 + t0 */
    lw      a3, 28(a0)          /* 2B (2->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 28(a2)          /* 2B (2->0) */
    .option norvc
    sltu    t0, a3, t0          /* 4B (0) carry_out in {0, 1} */
    neg     t0, t0              /* 4B (0) -1 if d >= P (use cand), 0 if d < P */
    srai    a1, a1, 31          /* 4B (0) neg_mask = -1 if f < 0 else 0 */

    .option rvc
    mv      a4, a0              /* 2B (0->2) */
    mv      a5, a2              /* 2B (2->0) */
    li      gp, 8               /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
1:
    .option rvc
    lw      a3, 0(a4)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      t1, 0(a5)           /* 4B (0) */
    xor     t1, t1, a3          /* 4B (0) */
    and     t1, t1, t0          /* 4B (0) */
    xor     a3, a3, t1          /* 4B (0) */
    .option rvc
    sw      a3, 0(a4)           /* 2B (0->2) */
    addi    a4, a4, 4           /* 2B (2->0) */
    addi    a5, a5, 4           /* 2B (0->2) */
    addi    gp, gp, -1          /* 2B (2->0) */
    .option norvc
    bnez    gp, 1b              /* 4B (0) */

    /* Compute (P - d) mod P: since 1 <= d < P (for invertible g0), P - d = ~d - K_P + 1?
     * Directly subtract d from P = [-1,-1,-1,0,0,0,1,-1]:
     * Using (~d) + [0, 0, 0, 1, 1, 1, 2, 0]? Check: -1 - d = ~d; 0 - d = ~d + 1; 1 - d = ~d + 2!
     * Wait: P + (~d + 1) = P - d = [0,-1,-1,-1].. check:
     * ~d + (P + 1) = (~d + [0, 0, 0, 1, 0, 0, 1, 0])? NO, borrow propagation!
     * Simple exact borrow subtraction P[i] - d[i]: */
    .option rvc
    li      t0, 0               /* 2B (0->2) borrow */
    lw      a3, 0(a0)           /* 2B (2->0) L0: ~d[0], borrow=0 */
    not     a3, a3              /* 2B (0->2) */
    sw      a3, 0(a2)           /* 2B (2->0) */
    lw      a3, 4(a0)           /* 2B (0->2) L1: ~d[1], borrow=0 */
    not     a3, a3              /* 2B (2->0) */
    sw      a3, 4(a2)           /* 2B (0->2) */
    lw      a3, 8(a0)           /* 2B (2->0) L2: ~d[2], borrow=0 */
    not     a3, a3              /* 2B (0->2) */
    sw      a3, 8(a2)           /* 2B (2->0) */
    /* L3, L4, L5: 0 - d[i] - b */
    .option rvc
    lw      a3, 12(a0)          /* 2B (2->0) */
    .option norvc
    sub     a4, zero, a3        /* 4B (0) */
    sltu    t0, zero, a3        /* 4B (0) borrow = (a3 != 0) */
    .option rvc
    sw      a4, 12(a2)          /* 2B (0->2) */
    lw      a3, 16(a0)          /* 2B (2->0) */
    .option norvc
    add     a4, a3, t0          /* 4B (0) d[4] + b */
    sltu    t2, a4, t0          /* 4B (0) overflow if d[4]=0xffffffff & b=1 */
    sub     gp, zero, a4        /* 4B (0) */
    sltu    tp, zero, a4        /* 4B (0) */
    sw      gp, 16(a2)          /* 4B (0) gp=x3 -> 4B */
    add     t0, t2, tp          /* 4B (0) next borrow in {0, 1} */

    .option rvc
    lw      a3, 20(a0)          /* 2B (0->2) c.lw avoids BUG2 */
    c.nop                       /* 2B (2->0) */
    .option norvc
    add     a4, a3, t0          /* 4B (0) */
    sltu    t2, a4, t0          /* 4B (0) */
    sub     gp, zero, a4        /* 4B (0) */
    sltu    tp, zero, a4        /* 4B (0) */
    sw      gp, 20(a2)          /* 4B (0) gp=x3 -> 4B */
    add     t0, t2, tp          /* 4B (0) */

    /* L6: 1 - d[6] - b */
    .option rvc
    li      t1, 1               /* 2B (0->2) */
    lw      a3, 24(a0)          /* 2B (2->0) */
    .option norvc
    sltu    t2, t1, t0          /* 4B (0) */
    sub     a4, t1, t0          /* 4B (0) */
    sltu    tp, a4, a3          /* 4B (0) */
    .option rvc
    sub     a4, a4, a3          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    add     t0, t2, tp          /* 4B (0) */
    .option rvc
    sw      a4, 24(a2)          /* 2B (0->2) */
    /* L7: (-1) - d[7] - b -> (~d[7]) - b */
    lw      a3, 28(a0)          /* 2B (2->0) */
    .option norvc
    not     a3, a3              /* 4B (0) xori -1 */
    sub     a4, a3, t0          /* 4B (0) */
    .option rvc
    sw      a4, 28(a2)          /* 2B (0->2) */

    /* CT mux (a0 vs a2) by neg_mask a1 */
    mv      a4, a0              /* 2B (2->0) */
    mv      a5, a2              /* 2B (0->2) */
    li      gp, 8               /* 2B (2->0) */
1:
    .option rvc
    lw      a3, 0(a4)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      t1, 0(a5)           /* 4B (0) */
    xor     t1, t1, a3          /* 4B (0) */
    and     t1, t1, a1          /* 4B (0) */
    xor     a3, a3, t1          /* 4B (0) */
    .option rvc
    sw      a3, 0(a4)           /* 2B (0->2) */
    addi    a4, a4, 4           /* 2B (2->0) */
    addi    a5, a5, 4           /* 2B (0->2) */
    addi    gp, gp, -1          /* 2B (2->0) */
    .option norvc
    bnez    gp, 1b              /* 4B (0) */
    .option rvc
    ret                         /* 2B (0->2) */
#endif /* NEED_SAFEGCD_FINALIZE_P */

#ifdef NEED_SAFEGCD_FINALIZE_N
/* sg_finalize_n(a0=d, a1=f_sign, a2=scratch32):
 *   1. Reduces d in [0, 2^256) -> [0, P256_N)
 *   2. If f_sign < 0 (bit 31 == 1): d = P256_N - d (in-place at a0)
 * Stack: 0 B. Preserves: a0, x21..x27, ra.
 */
    .section .rodata
    .balign 4
.Ln_tbl:
    .word   0xfc632551, 0xf3b9cac2, 0xa7179e84, 0xbce6faad
    .word   0xffffffff, 0xffffffff, 0x00000000, 0xffffffff
    .text

#ifdef FINALIZE_N_UNROLL
.macro FN_SUB_STEP off
    .option rvc
    lw      a3, \off(a0)        /* 2B (0->2) c.lw avoids BUG2 on off=20 */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      tp, \off(t2)        /* 4B (0) N[i] */
    sltu    t1, a3, t0          /* 4B (0) */
    sub     a3, a3, t0          /* 4B (0) */
    sltu    t0, a3, tp          /* 4B (0) */
    sub     a3, a3, tp          /* 4B (0) */
    .option rvc
    sw      a3, \off(a2)        /* 2B (0->2) */
    add     t0, t0, t1          /* 2B (2->0) */
.endm

.macro FN_SUB2_STEP off
    .option rvc
    lw      a3, \off(a0)        /* 2B (0->2) d[i] */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      tp, \off(t2)        /* 4B (0) N[i] */
    sltu    t1, tp, t0          /* 4B (0) */
    sub     tp, tp, t0          /* 4B (0) */
    sltu    t0, tp, a3          /* 4B (0) */
    sub     a3, tp, a3          /* 4B (0) */
    .option rvc
    sw      a3, \off(a2)        /* 2B (0->2) */
    add     t0, t0, t1          /* 2B (2->0) */
.endm

.macro FN_SUB_CONST off
    .option rvc
    lw      a3, \off(a0)        /* 2B (0->2) c.lw avoids BUG2 on off=20 */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sltu    t1, a3, t0          /* 4B (0) */
    sub     a3, a3, t0          /* 4B (0) */
    sltu    t0, a3, tp          /* 4B (0) tp = -1 */
    sub     a3, a3, tp          /* 4B (0) */
    .option rvc
    sw      a3, \off(a2)        /* 2B (0->2) */
    add     t0, t0, t1          /* 2B (2->0) */
.endm

.macro FN_SUB2_CONST off
    .option rvc
    lw      a3, \off(a0)        /* 2B (0->2) d[i] */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sltu    t1, tp, t0          /* 4B (0) tp = -1 */
    sub     a4, tp, t0          /* 4B (0) */
    sltu    t0, a4, a3          /* 4B (0) */
    .option rvc
    sub     a4, a4, a3          /* 2B (0->2) */
    sw      a4, \off(a2)        /* 2B (2->0) */
    add     t0, t0, t1          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
.endm

.macro FN_MUX_STEP off
    .option rvc
    lw      a3, \off(a0)        /* 2B (0->2) */
    lw      a4, \off(a2)        /* 2B (2->0) */
    xor     a4, a4, a3          /* 2B (0->2) */
    and     a4, a4, s0          /* 2B (2->0) */
    xor     a3, a3, a4          /* 2B (0->2) */
    sw      a3, \off(a0)        /* 2B (2->0) */
.endm

    .balign 4
sg_finalize_n:
.Ln_pc:
    .option norvc
    auipc   t2, %pcrel_hi(.Ln_tbl)          /* 4B (0) */
    addi    t2, t2, %pcrel_lo(.Ln_pc)       /* 4B (0) */
    mv      gp, s0              /* 4B (0) preserve s0 */
    /* Step 1: cand = d - N -> a2 */
    .option rvc
    lw      a3, 0(a0)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      tp, 0(t2)           /* 4B (0) */
    sltu    t0, a3, tp          /* 4B (0) */
    sub     a3, a3, tp          /* 4B (0) */
    .option rvc
    sw      a3, 0(a2)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    FN_SUB_STEP 4
    FN_SUB_STEP 8
    FN_SUB_STEP 12
    .option rvc
    li      tp, -1              /* 2B (0->2) N[4]=N[5]=N[7]=-1 */
    c.nop                       /* 2B (2->0) */
    FN_SUB_CONST 16
    FN_SUB_CONST 20
    /* L6: N[6] = 0 */
    .option rvc
    lw      a3, 24(a0)          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sltu    t1, a3, t0          /* 4B (0) */
    sub     a3, a3, t0          /* 4B (0) */
    .option rvc
    sw      a3, 24(a2)          /* 2B (0->2) */
    mv      t0, t1              /* 2B (2->0) */
    FN_SUB_CONST 28

    /* If borrow t0 == 1 (d < N), keep d (a0); if t0 == 0 (d >= N), take cand (a2) */
    .option norvc
    sltiu   s0, t0, 1           /* 4B (0) 1 if t0==0 (use cand), 0 if t0==1 (keep d) */
    neg     s0, s0              /* 4B (0) -1 if d >= N, 0 if d < N */
    FN_MUX_STEP 0
    FN_MUX_STEP 4
    FN_MUX_STEP 8
    FN_MUX_STEP 12
    FN_MUX_STEP 16
    FN_MUX_STEP 20
    FN_MUX_STEP 24
    FN_MUX_STEP 28

    /* Step 2: cand = N - d -> a2 */
    .option rvc
    lw      a3, 0(a0)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      tp, 0(t2)           /* 4B (0) */
    sltu    t0, tp, a3          /* 4B (0) */
    sub     a3, tp, a3          /* 4B (0) */
    .option rvc
    sw      a3, 0(a2)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    FN_SUB2_STEP 4
    FN_SUB2_STEP 8
    FN_SUB2_STEP 12
    .option rvc
    li      tp, -1              /* 2B (0->2) N[4]=N[5]=N[7]=-1 */
    c.nop                       /* 2B (2->0) */
    FN_SUB2_CONST 16
    FN_SUB2_CONST 20
    /* L6: N[6] = 0 -> 0 - d[6] - t0 */
    .option rvc
    lw      a3, 24(a0)          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    add     a4, a3, t0          /* 4B (0) */
    sltu    t1, a4, t0          /* 4B (0) */
    neg     a3, a4              /* 4B (0) */
    sltu    t0, zero, a4        /* 4B (0) */
    .option rvc
    sw      a3, 24(a2)          /* 2B (0->2) */
    add     t0, t0, t1          /* 2B (2->0) */
    FN_SUB2_CONST 28

    .option norvc
    srai    s0, a1, 31          /* 4B (0) -1 if f < 0 else 0 */
    FN_MUX_STEP 0
    FN_MUX_STEP 4
    FN_MUX_STEP 8
    FN_MUX_STEP 12
    FN_MUX_STEP 16
    FN_MUX_STEP 20
    FN_MUX_STEP 24
    FN_MUX_STEP 28
    mv      s0, gp              /* 4B (0) restore s0 */
    .option rvc
    ret                         /* 2B (0->2) */
#else
    .balign 4
sg_finalize_n:
.Ln_pc:
    .option norvc
    auipc   t2, %pcrel_hi(.Ln_tbl)          /* 4B (0) */
    addi    t2, t2, %pcrel_lo(.Ln_pc)       /* 4B (0) */
    .option rvc
    /* cand = d - N -> a2 */
    mv      a4, a0              /* 2B (0->2) */
    mv      a5, a2              /* 2B (2->0) */
    li      t0, 0               /* 2B (0->2) borrow */
    li      gp, 8               /* 2B (2->0) */
.Lfn_sub1:
    .option rvc
    lw      a3, 0(a4)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      tp, 0(t2)           /* 4B (0) N[i] */
    sltu    t1, a3, t0          /* 4B (0) */
    sub     a3, a3, t0          /* 4B (0) t0=x5 -> 4B */
    sltu    t0, a3, tp          /* 4B (0) */
    sub     a3, a3, tp          /* 4B (0) tp=x4 -> 4B */
    .option rvc
    sw      a3, 0(a5)           /* 2B (0->2) */
    add     t0, t0, t1          /* 2B (2->0) */
    addi    a4, a4, 4           /* 2B (0->2) */
    addi    a5, a5, 4           /* 2B (2->0) */
    addi    gp, gp, -1          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    addi    t2, t2, 4           /* 4B (0) */
    bnez    gp, .Lfn_sub1       /* 4B (0) */

    neg     t0, t0              /* 4B (0) -1 if d < N (keep a0), 0 if d >= N (take a2) */
    .option rvc
    mv      a4, a0              /* 2B (0->2) */
    mv      a5, a2              /* 2B (2->0) */
    li      gp, 8               /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
.Lfn_mux1:
    .option rvc
    lw      a3, 0(a4)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      t1, 0(a5)           /* 4B (0) */
    xor     a3, a3, t1          /* 4B (0) */
    and     a3, a3, t0          /* 4B (0) */
    xor     a3, t1, a3          /* 4B (0) */
    .option rvc
    sw      a3, 0(a4)           /* 2B (0->2) */
    addi    a4, a4, 4           /* 2B (2->0) */
    addi    a5, a5, 4           /* 2B (0->2) */
    addi    gp, gp, -1          /* 2B (2->0) */
    .option norvc
    bnez    gp, .Lfn_mux1       /* 4B (0) */

    /* cand = N - d -> a2 */
    addi    t2, t2, -32         /* 4B (0) reset t2 -> .Ln_tbl */
    .option rvc
    mv      a4, a0              /* 2B (0->2) */
    mv      a5, a2              /* 2B (2->0) */
    li      t0, 0               /* 2B (0->2) */
    li      gp, 8               /* 2B (2->0) */
.Lfn_sub2:
    .option rvc
    lw      a3, 0(a4)           /* 2B (0->2) d[i] */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      tp, 0(t2)           /* 4B (0) N[i] */
    sltu    t1, tp, t0          /* 4B (0) */
    sub     tp, tp, t0          /* 4B (0) */
    sltu    t0, tp, a3          /* 4B (0) */
    sub     a3, tp, a3          /* 4B (0) */
    .option rvc
    sw      a3, 0(a5)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    add     t0, t0, t1          /* 4B (0) */
    .option rvc
    addi    a4, a4, 4           /* 2B (0->2) */
    addi    a5, a5, 4           /* 2B (2->0) */
    addi    gp, gp, -1          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    addi    t2, t2, 4           /* 4B (0) */
    bnez    gp, .Lfn_sub2       /* 4B (0) */

    srai    a1, a1, 31          /* 4B (0) -1 if f < 0 else 0 */
    .option rvc
    mv      a4, a0              /* 2B (0->2) */
    mv      a5, a2              /* 2B (2->0) */
    li      gp, 8               /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
.Lfn_mux2:
    .option rvc
    lw      a3, 0(a4)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      t1, 0(a5)           /* 4B (0) */
    xor     t1, t1, a3          /* 4B (0) */
    and     t1, t1, a1          /* 4B (0) */
    xor     a3, a3, t1          /* 4B (0) */
    .option rvc
    sw      a3, 0(a4)           /* 2B (0->2) */
    addi    a4, a4, 4           /* 2B (2->0) */
    addi    a5, a5, 4           /* 2B (0->2) */
    addi    gp, gp, -1          /* 2B (2->0) */
    .option norvc
    bnez    gp, .Lfn_mux2       /* 4B (0) */
    .option rvc
    ret                         /* 2B (0->2) */
#endif /* FINALIZE_N_UNROLL */
#endif /* NEED_SAFEGCD_FINALIZE_N */

#endif /* P256_SAFEGCD_FAST_INC */
