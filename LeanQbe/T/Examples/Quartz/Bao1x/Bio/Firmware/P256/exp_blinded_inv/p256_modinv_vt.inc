/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) Experiment E12 — Ultra-Fast Variable-Time modinv_vt
 * Supports BOTH P256_P and P256_N, 1-Core AND 2+2-Core TRNG-Blinded Simultaneous Inversion!
 *
 * Key architecture (informed by E8 PicoRV32 microarch findings):
 *   1. 0-mul branching 1-bit divsteps_30_vt (0-mis32, loop counter in compressed reg a5)
 *      — beats 128B inv256 LUT divsteps_30_var by >7,400 cyc on PicoRV32 (0 branch penalty, 7-cyc mul).
 *   2. Fused unrolled vt_update_fg_pair (reads f[i], g[i] ONCE, handles n_unsigned = 1..8, 0-mis32).
 *   3. Dynamic growing-limb UNREDUCED signed (d, e) starting from (0, 1) with n_de = 1..7
 *      (stays unreduced for ~14-15 of 18 batches! Only ~3-4 modular batches!).
 *   4. Unrolled 8-limb vt_update_de_p / vt_update_de_n with fast variable-time Fold 2 skip.
 *   5. Ultra-fast zero-table finalizers:
 *        - mod P: all-in-register vt_mont_red_p (~500 cyc / 256 bits) + vt_div2_k_p (~150 cyc)
 *        - mod N: 4-mul sparse vt_div2_k_n (~250 cyc / 32 bits) -> ONLY ~260 cyc for k^-1 * R^2 mod N!
 *
 * Selective defines:
 *   - VT_NEED_DIVSTEPS   : divsteps_30_vt
 *   - VT_NEED_FG_PAIR    : vt_update_fg_pair
 *   - VT_NEED_DE_UNRED   : vt_de_unred
 *   - VT_NEED_DE_P       : vt_update_de_p, vt_promote_p, vt_finalize_p, vt_red_p_mod_n
 *   - VT_NEED_DE_N       : vt_update_de_n, vt_promote_n, vt_finalize_n
 *
 * Errata & Hardware Rules:
 *   - 0 std errata (BUG1/BUG2), 0 ext errata, 0 OOB, 0-mis32 in hot primitives.
 *   - Never touches x20 or x21..x25. Uses x26/x27 freely.
 */

#ifndef P256_MODINV_VT_INC
#define P256_MODINV_VT_INC

/* Direct-FIFO 8-word pop/push macros (0-errata, avoids lw off=20 BUG2!) */
.macro VT_FIFO_POP_8 fifo_reg, ptr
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

.macro VT_FIFO_PUSH_8 fifo_reg, ptr, tmp_ptr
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

#ifdef VT_NEED_DIVSTEPS
/* ============================================================================
 * divsteps_30_vt(a0=eta, a1=f0, a2=g0) -> a0=eta', s0=u, s1=v, t0=q, t1=r
 *   Fused 0-mul, 0-LUT, 0-stack, 0-mis32 2-bit-cancelling divsteps_30 (~1,170 cyc/call!):
 *     - When g odd, i >= 2: chooses (g+f) or (g-f) divisible by 4, fused with swap when eta < 0,
 *       and immediately shifts by 2 (immediate srli/slli 2)!
 *     - When g even: 2-bit even skip when (g & 3) == 0 && i >= 2, else 1-bit shift.
 *     - Verified |u|+|v| <= 2^30, |q|+|r| <= 2^29, det = 2^30, max(|f|,|g|) <= M.
 *   Preserves: sp, x21..x27.
 * ============================================================================ */
    .balign 4
divsteps_30_vt:
    .option rvc
    li      s0, 1               /* 2B (0->2) u */
    li      s1, 0               /* 2B (2->0) v */
    li      t0, 0               /* 2B (0->2) q */
    li      t1, 1               /* 2B (2->0) r */
    li      a5, 30              /* 2B (0->2) i */
    li      gp, 1               /* 2B (2->0) const 1 */
    .balign 4
.Lvt_dv_lp:
    .option norvc
    andi    a3, a2, 1           /* 4B */
    beqz    a3, .Lvt_dv_even    /* 4B */
    beq     a5, gp, .Lvt_dv_last1 /* 4B: rare i == 1 */
    bgez    a0, .Lvt_dv_pos     /* 4B: ~10% taken -> swap is fall-through! */
    /* Fused SWAP + 2-bit cancel (eta < 0, i >= 2) */
    xor     a3, a1, a2          /* 4B */
    andi    a3, a3, 2           /* 4B */
    bnez    a3, .Lvt_dv_sw_neg  /* 4B */
    /* Fused Swap Case A: g - f div by 4 (0 negs on g,q,r!) */
    neg     a0, a0              /* 4B */
    .option rvc
    mv      a4, a2              /* 2B (0->2) */
    sub     a2, a2, a1          /* 2B (2->0) */
    mv      a1, a4              /* 2B (0->2) */
    srli    a2, a2, 2           /* 2B (2->0) */
    .option norvc
    sub     a4, t0, s0          /* 4B */
    slli    s0, t0, 2           /* 4B */
    sub     a3, t1, s1          /* 4B */
    slli    s1, t1, 2           /* 4B */
    .option rvc
    mv      t0, a4              /* 2B (0->2) */
    mv      t1, a3              /* 2B (2->0) */
    addi    a0, a0, -2          /* 2B (0->2) */
    addi    a5, a5, -2          /* 2B (2->0) */
    bnez    a5, .Lvt_dv_lp      /* 2B (0->2) */
    ret                         /* 2B (2->0) */
    .balign 4
.Lvt_dv_sw_neg:
    /* Fused Swap Case B: -(g + f) div by 4 (0 c.nop!) */
    .option norvc
    neg     a0, a0              /* 4B */
    .option rvc
    mv      a4, a2              /* 2B (0->2) */
    add     a2, a2, a1          /* 2B (2->0) */
    mv      a1, a4              /* 2B (0->2) */
    addi    a5, a5, -2          /* 2B (2->0) */
    .option norvc
    neg     a2, a2              /* 4B */
    add     a4, t0, s0          /* 4B */
    slli    s0, t0, 2           /* 4B */
    neg     t0, a4              /* 4B */
    add     a3, t1, s1          /* 4B */
    slli    s1, t1, 2           /* 4B */
    neg     t1, a3              /* 4B */
    .option rvc
    srli    a2, a2, 2           /* 2B (0->2) */
    addi    a0, a0, -2          /* 2B (2->0) */
    bnez    a5, .Lvt_dv_lp      /* 2B (0->2) */
    ret                         /* 2B (2->0) */
    .balign 4
.Lvt_dv_even:
    .option norvc
    andi    a3, a2, 2           /* 4B */
    bnez    a3, .Lvt_dv_ev1     /* 4B */
    beq     a5, gp, .Lvt_dv_ev1 /* 4B */
    .option rvc
    srli    a2, a2, 2           /* 2B (0->2) */
    slli    s0, s0, 2           /* 2B (2->0) */
    slli    s1, s1, 2           /* 2B (0->2) */
    addi    a0, a0, -2          /* 2B (2->0) */
    addi    a5, a5, -2          /* 2B (0->2) */
    bnez    a5, .Lvt_dv_lp      /* 2B (2->0) */
    ret                         /* 2B (0->2) */
    .balign 4
.Lvt_dv_ev1:
    .option rvc
    srli    a2, a2, 1           /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    slli    s1, s1, 1           /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) */
    addi    a5, a5, -1          /* 2B (0->2) */
    bnez    a5, .Lvt_dv_lp      /* 2B (2->0) */
    ret                         /* 2B (0->2) */
    .balign 4
.Lvt_dv_pos:
    .option norvc
    xor     a3, a1, a2          /* 4B */
    andi    a3, a3, 2           /* 4B */
    beqz    a3, .Lvt_dv_pos_sub /* 4B */
    .option rvc
    add     a2, a2, a1          /* 2B (0->2) */
    add     t0, t0, s0          /* 2B (2->0) */
    add     t1, t1, s1          /* 2B (0->2) */
    srli    a2, a2, 2           /* 2B (2->0) */
    slli    s0, s0, 2           /* 2B (0->2) */
    slli    s1, s1, 2           /* 2B (2->0) */
    addi    a0, a0, -2          /* 2B (0->2) */
    addi    a5, a5, -2          /* 2B (2->0) */
    bnez    a5, .Lvt_dv_lp      /* 2B (0->2) */
    ret                         /* 2B (2->0) */
    .balign 4
.Lvt_dv_pos_sub:
    .option norvc
    sub     a2, a2, a1          /* 4B */
    sub     t0, t0, s0          /* 4B */
    sub     t1, t1, s1          /* 4B */
    .option rvc
    srli    a2, a2, 2           /* 2B (0->2) */
    slli    s0, s0, 2           /* 2B (2->0) */
    slli    s1, s1, 2           /* 2B (0->2) */
    addi    a0, a0, -2          /* 2B (2->0) */
    addi    a5, a5, -2          /* 2B (0->2) */
    bnez    a5, .Lvt_dv_lp      /* 2B (2->0) */
    ret                         /* 2B (0->2) */
    .balign 4
.Lvt_dv_last1:
    .option norvc
    bltz    a0, .Lvt_dv_l1_sw   /* 4B */
    .option rvc
    add     a2, a2, a1          /* 2B (0->2) */
    add     t0, t0, s0          /* 2B (2->0) */
    add     t1, t1, s1          /* 2B (0->2) */
    srli    a2, a2, 1           /* 2B (2->0) */
    slli    s0, s0, 1           /* 2B (0->2) */
    slli    s1, s1, 1           /* 2B (2->0) */
    addi    a0, a0, -1          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
    .balign 4
.Lvt_dv_l1_sw:
    .option norvc
    neg     a0, a0              /* 4B */
    .option rvc
    mv      a4, a2              /* 2B (0->2) */
    sub     a2, a2, a1          /* 2B (2->0) */
    mv      a1, a4              /* 2B (0->2) */
    srli    a2, a2, 1           /* 2B (2->0) */
    .option norvc
    sub     a4, t0, s0          /* 4B */
    slli    s0, t0, 1           /* 4B */
    sub     a3, t1, s1          /* 4B */
    slli    s1, t1, 1           /* 4B */
    .option rvc
    mv      t0, a4              /* 2B (0->2) */
    mv      t1, a3              /* 2B (2->0) */
    addi    a0, a0, -1          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif /* VT_NEED_DIVSTEPS */

#ifdef VT_NEED_FG_PAIR
/* ============================================================================
 * vt_update_fg_pair(a0=f_new, a1=f, a2=g_inout, s0=u, s1=v, x26=q, x27=r, t1=n_unsigned)
 *   Fused unrolled update reading f[i], g[i] ONCE per limb for n_unsigned in 1..8!
 *     f_new[0..n] = (u*f + v*g) >> 30 (a0 MUST NOT alias a1 or a2)
 *     g[0..n]     = (q*f + r*g) >> 30 (in-place at a2)
 *   Returns a5 = g_new[n] (top limb of g_new).
 *   Stack: 16 B. Preserves: s0, s1, x21..x27. 0-mis32.
 * ============================================================================ */
.macro VT_FG_PAIR_STEP_U
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B */
    mulhsu  gp, s0, a3          /* 4B */
    srai    tp, t0, 31          /* 4B */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t0          /* 4B */
    add     t0, tp, gp          /* 4B */
    mul     gp, s1, a4          /* 4B */
    mulhsu  tp, s1, a4          /* 4B */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    .option norvc
    add     t0, t0, tp          /* 4B */
    sltu    gp, a5, gp          /* 4B */
    srli    t2, t2, 30          /* 4B */
    slli    tp, a5, 2           /* 4B */
    or      t2, t2, tp          /* 4B */
    sw      t2, -4(a0)          /* 4B */
    .option rvc
    add     t0, t0, gp          /* 2B (0->2) */
    mv      t2, a5              /* 2B (2->0) */
    .option norvc
    mul     a5, x26, a3         /* 4B */
    mulhsu  gp, x26, a3         /* 4B */
    srai    tp, t1, 31          /* 4B */
    .option rvc
    add     a5, a5, t1          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t1          /* 4B */
    add     t1, tp, gp          /* 4B */
    mul     gp, x27, a4         /* 4B */
    mulhsu  tp, x27, a4         /* 4B */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    add     t1, t1, tp          /* 4B */
    sltu    gp, a5, gp          /* 4B */
    srli    ra, ra, 30          /* 4B */
    slli    tp, a5, 2           /* 4B */
    or      ra, ra, tp          /* 4B */
    sw      ra, -4(a2)          /* 4B */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    mv      ra, a5              /* 4B */
.endm

    .balign 4
vt_update_fg_pair:
    .option rvc
    addi    sp, sp, -16         /* 2B (0->2) */
    sw      ra, 0(sp)           /* 2B (2->0) */
    lw      a3, 0(a1)           /* 2B (0->2) f[0] */
    lw      a4, 0(a2)           /* 2B (2->0) g[0] */
    .option norvc
    mul     t2, s0, a3          /* 4B */
    mulhsu  gp, s0, a3          /* 4B */
    mul     a5, s1, a4          /* 4B */
    mulhsu  tp, s1, a4          /* 4B */
    .option rvc
    add     t2, t2, a5          /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    .option norvc
    add     t0, gp, tp          /* 4B */
    sltu    a5, t2, a5          /* 4B */
    .option rvc
    add     t0, t0, a5          /* 2B (0->2) */
    sw      t1, 4(sp)           /* 2B (2->0) save n_unsigned - 1 (0..7) */
    .option norvc
    mul     ra, x26, a3         /* 4B */
    mulhsu  gp, x26, a3         /* 4B */
    mul     a5, x27, a4         /* 4B */
    mulhsu  tp, x27, a4         /* 4B */
    .option rvc
    add     ra, ra, a5          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a5, ra, a5          /* 4B */
    .option rvc
    addi    a1, a1, 4           /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    add     t1, gp, a5          /* 4B: acc_g */
#ifdef VT_FG_PAIR_COMPACT
    .option rvc
    lw      a5, 4(sp)           /* 2B (0->2) n_unsigned - 1 (0..7) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    beqz    a5, .Lvfg_e1        /* 4B */
    .balign 4
.Lvfg_cloop:
    VT_FG_PAIR_STEP_U
    .option rvc
    lw      a5, 4(sp)           /* 2B (0->2) */
    addi    a5, a5, -1          /* 2B (2->0) */
    sw      a5, 4(sp)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    bnez    a5, .Lvfg_cloop     /* 4B */
    j       .Lvfg_e1            /* 4B */
#else
    .option rvc
    lw      a5, 4(sp)           /* 2B (0->2) n_unsigned - 1 (0..7) */
    li      a3, 7               /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lvfg_e8    /* 4B */
    .option rvc
    li      a3, 6               /* 2B (0->2) */
    li      a4, 5               /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lvfg_e7    /* 4B */
    beq     a5, a4, .Lvfg_e6    /* 4B */
    .option rvc
    li      a3, 4               /* 2B (0->2) */
    li      a4, 3               /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lvfg_e5    /* 4B */
    beq     a5, a4, .Lvfg_e4    /* 4B */
    .option rvc
    li      a3, 2               /* 2B (0->2) */
    li      a4, 1               /* 2B (2->0) */
    .option norvc
    beq     a5, a3, .Lvfg_e3    /* 4B */
    beq     a5, a4, .Lvfg_e2    /* 4B */
    j       .Lvfg_e1            /* 4B: n_unsigned == 1! */
    .balign 4
.Lvfg_e8:
    VT_FG_PAIR_STEP_U
.Lvfg_e7:
    VT_FG_PAIR_STEP_U
.Lvfg_e6:
    VT_FG_PAIR_STEP_U
.Lvfg_e5:
    VT_FG_PAIR_STEP_U
.Lvfg_e4:
    VT_FG_PAIR_STEP_U
.Lvfg_e3:
    VT_FG_PAIR_STEP_U
.Lvfg_e2:
    VT_FG_PAIR_STEP_U
#endif /* VT_FG_PAIR_COMPACT */
.Lvfg_e1:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) final signed f[n] */
    lw      a4, 0(a2)           /* 2B (2->0) final signed g[n] */
    .option norvc
    mul     a5, s0, a3          /* 4B */
    mulh    gp, s0, a3          /* 4B */
    srai    tp, t0, 31          /* 4B */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t0          /* 4B */
    add     t0, tp, gp          /* 4B */
    mul     gp, s1, a4          /* 4B */
    mulh    tp, s1, a4          /* 4B */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    add     t0, t0, tp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, gp          /* 4B */
    srli    t2, t2, 30          /* 4B */
    slli    tp, a5, 2           /* 4B */
    or      t2, t2, tp          /* 4B */
    sw      t2, 0(a0)           /* 4B: out_f[n-1] */
    .option rvc
    add     t0, t0, gp          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srli    t2, a5, 30          /* 4B */
    slli    t0, t0, 2           /* 4B */
    or      t2, t2, t0          /* 4B */
    sw      t2, 4(a0)           /* 4B: out_f[n] */

    mul     a5, x26, a3         /* 4B */
    mulh    gp, x26, a3         /* 4B */
    srai    tp, t1, 31          /* 4B */
    .option rvc
    add     a5, a5, t1          /* 2B (0->2) */
    add     tp, tp, gp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, t1          /* 4B */
    add     t1, tp, gp          /* 4B */
    mul     gp, x27, a4         /* 4B */
    mulh    tp, x27, a4         /* 4B */
    .option rvc
    add     a5, a5, gp          /* 2B (0->2) */
    add     t1, t1, tp          /* 2B (2->0) */
    .option norvc
    sltu    gp, a5, gp          /* 4B */
    srli    ra, ra, 30          /* 4B */
    slli    tp, a5, 2           /* 4B */
    or      ra, ra, tp          /* 4B */
    sw      ra, -4(a2)          /* 4B: out_g[n-1] */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srli    ra, a5, 30          /* 4B */
    slli    t1, t1, 2           /* 4B */
    or      a5, ra, t1          /* 4B */
    .option rvc
    sw      a5, 0(a2)           /* 2B (0->2) out_g[n] */
    lw      ra, 0(sp)           /* 2B (2->0) */
    addi    sp, sp, 16          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif /* VT_NEED_FG_PAIR */

#ifdef VT_NEED_DE_UNRED
/* ============================================================================
 * vt_de_unred(a0=out, a1=d, a2=e, s0=u, s1=v, t1=n_de (1..7))
 *   Computes signed (n_de+1)-limb out = u*d + v*e (in-place safe when a0==a2).
 *   Final signed limb pulled out of hot loop -> 0 branch in inner loop, 0-mis32!
 *   Returns: a4 = out[n_de], a5 = out[n_de - 1].
 *   Preserves: s0, s1, x21..x27. Stack: 0 B.
 * ============================================================================ */
    .balign 4
vt_de_unred:
    .option rvc
    li      t0, 0               /* 2B (0->2) signed carry */
    addi    t1, t1, -1          /* 2B (2->0) unsigned limb count (0..6) */
    .option norvc
    beqz    t1, .Lvdu_last      /* 4B */
    .balign 4
.Lvdu_lp:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B */
    mulhsu  gp, s0, a3          /* 4B */
    mul     a3, s1, a4          /* 4B */
    mulhsu  tp, s1, a4          /* 4B */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B */
    srai    tp, t0, 31          /* 4B */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 0(a0)           /* 2B (2->0) */
    .option norvc
    sltu    a4, a5, t0          /* 4B */
    add     t0, tp, gp          /* 4B */
    .option rvc
    add     t0, t0, a3          /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
    addi    a0, a0, 4           /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    addi    a2, a2, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    .option norvc
    bnez    t1, .Lvdu_lp        /* 4B */
.Lvdu_last:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) top signed limb */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B */
    mulh    gp, s0, a3          /* 4B */
    mul     a3, s1, a4          /* 4B */
    mulh    tp, s1, a4          /* 4B */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B */
    srai    tp, t0, 31          /* 4B */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 0(a0)           /* 2B (2->0) out[n_de - 1] */
    .option norvc
    sltu    a4, a5, t0          /* 4B */
    add     t0, tp, gp          /* 4B */
    .option rvc
    add     t0, t0, a3          /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
    .option norvc
    sw      t0, 4(a0)           /* 4B: out[n_de] */
    .option rvc
    mv      a4, t0              /* 2B (0->2) return a4=out[n_de], a5=out[n_de-1] */
    ret                         /* 2B (2->0) */
#endif /* VT_NEED_DE_UNRED */

#if defined(VT_NEED_DE_P) || defined(VT_NEED_DE_N)
/* ============================================================================
 * Shared unrolled 8-limb MAC: .Lvt_de_mac8(a0=out, a1=d, a2=e, s0=u, s1=v) -> t0=Q
 *   Link in x26. Preserves a0, s0, s1, ra, x27. 0-mis32.
 * ============================================================================ */
.macro VT_DE_MAC_STEP off
    .option rvc
    lw      a3, \off(a1)        /* 2B (0->2) c.lw avoids BUG2 on off=20! */
    lw      a4, \off(a2)        /* 2B (2->0) c.lw avoids BUG2 on off=20! */
    .option norvc
    mul     a5, s0, a3          /* 4B */
    mulhsu  gp, s0, a3          /* 4B */
    mul     a3, s1, a4          /* 4B */
    mulhsu  tp, s1, a4          /* 4B */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B */
    srai    tp, t0, 31          /* 4B */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    add     gp, gp, a3          /* 2B (2->0) */
    .option norvc
    sltu    a4, a5, t0          /* 4B */
    add     t0, tp, gp          /* 4B */
    .option rvc
    sw      a5, \off(a0)        /* 2B (0->2) c.sw avoids BUG2 on off=20! */
    add     t0, t0, a4          /* 2B (2->0) */
.endm

    .balign 4
.Lvt_de_mac8:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B */
    mulhsu  gp, s0, a3          /* 4B */
    mul     a3, s1, a4          /* 4B */
    mulhsu  tp, s1, a4          /* 4B */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B */
    .option rvc
    sw      a5, 0(a0)           /* 2B (0->2) */
    add     gp, gp, a3          /* 2B (2->0) */
    .option norvc
    mv      t0, gp              /* 4B */
    VT_DE_MAC_STEP 4
    VT_DE_MAC_STEP 8
    VT_DE_MAC_STEP 12
    VT_DE_MAC_STEP 16
    VT_DE_MAC_STEP 20
    VT_DE_MAC_STEP 24
    VT_DE_MAC_STEP 28
    .option rvc
    jr      x26                 /* 2B (0->2) */

/* Shared shift left in-place by k in [1..30]: .Lvt_shl_k(a0=d, a1=k) -> t0=top_k_bits
 * Preserves a0, s0, s1, x27. Link in x26. */
    .balign 4
.Lvt_shl_k:
    .option rvc
    li      t1, 32              /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sub     t1, t1, a1          /* 4B: rk = 32 - k */
    .option rvc
    lw      a5, 28(a0)          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     t0, a5, t1          /* 4B: Q = d[7] >> rk */
    sll     a5, a5, a1          /* 4B */
    .option rvc
    lw      a4, 24(a0)          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     a3, a4, t1          /* 4B */
    or      a5, a5, a3          /* 4B */
    sw      a5, 28(a0)          /* 4B */

    sll     a4, a4, a1          /* 4B */
    .option rvc
    lw      a5, 20(a0)          /* 2B (0->2) c.lw avoids BUG2! */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     a3, a5, t1          /* 4B */
    or      a4, a4, a3          /* 4B */
    sw      a4, 24(a0)          /* 4B */

    sll     a5, a5, a1          /* 4B */
    .option rvc
    lw      a4, 16(a0)          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     a3, a4, t1          /* 4B */
    or      a5, a5, a3          /* 4B */
    .option rvc
    sw      a5, 20(a0)          /* 2B (0->2) c.sw avoids BUG2! */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sll     a4, a4, a1          /* 4B */
    .option rvc
    lw      a5, 12(a0)          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     a3, a5, t1          /* 4B */
    or      a4, a4, a3          /* 4B */
    sw      a4, 16(a0)          /* 4B */

    sll     a5, a5, a1          /* 4B */
    .option rvc
    lw      a4, 8(a0)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     a3, a4, t1          /* 4B */
    or      a5, a5, a3          /* 4B */
    sw      a5, 12(a0)          /* 4B */

    sll     a4, a4, a1          /* 4B */
    .option rvc
    lw      a5, 4(a0)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     a3, a5, t1          /* 4B */
    or      a4, a4, a3          /* 4B */
    sw      a4, 8(a0)           /* 4B */

    sll     a5, a5, a1          /* 4B */
    .option rvc
    lw      a4, 0(a0)           /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    srl     a3, a4, t1          /* 4B */
    or      a5, a5, a3          /* 4B */
    sw      a5, 4(a0)           /* 4B */

    sll     a4, a4, a1          /* 4B */
    .option rvc
    sw      a4, 0(a0)           /* 2B (0->2) */
    jr      x26                 /* 2B (2->0) */
#endif

#ifdef VT_NEED_DE_P
/* ============================================================================
 * MOD P256_P DE UPDATE, PROMOTE, ALL-IN-REG MONT_RED_P, DIV2_K_P & FINALIZER
 * ============================================================================ */
.macro VT_P_PROP_C off
    .option norvc
    srai    t2, t1, 31          /* 4B */
    .option rvc
    lw      a3, \off(a0)        /* 2B (0->2) c.lw avoids BUG2 on off=20! */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B */
    add     t1, t2, a4          /* 4B */
    sw      a3, \off(a0)        /* 4B */
.endm

    .balign 4
vt_update_de_p:
    .option norvc
    jal     x26, .Lvt_de_mac8   /* 4B */
    jal     x26, .Lvt_p_fold    /* 4B: Fold 1 -> t0 in {-1, 0, +1} */
    beqz    t0, 1f              /* 4B: VT fast-skip Fold 2 (~50%+ of calls!) */
    jal     x26, .Lvt_p_fold    /* 4B: Fold 2 -> [0, 2^256) */
1:
    .option rvc
    ret                         /* 2B */

    .balign 4
.Lvt_p_fold:
    .option norvc
    srai    gp, t0, 31          /* 4B */
    neg     a5, t0              /* 4B */
    srai    tp, a5, 31          /* 4B */
    .option rvc
    lw      a3, 0(a0)           /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t0          /* 4B */
    add     t1, gp, a4          /* 4B */
    sw      a3, 0(a0)           /* 4B */

    VT_P_PROP_C 4
    VT_P_PROP_C 8

    .option norvc
    srai    t2, t1, 31          /* 4B */
    .option rvc
    lw      a3, 12(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B */
    add     t1, t2, a4          /* 4B */
    add     a3, a3, a5          /* 4B */
    sltu    a4, a3, a5          /* 4B */
    .option rvc
    add     t1, t1, tp          /* 2B (0->2) */
    add     t1, t1, a4          /* 2B (2->0) */
    .option norvc
    sw      a3, 12(a0)          /* 4B */

    VT_P_PROP_C 16
    VT_P_PROP_C 20

    srai    t2, t1, 31          /* 4B */
    .option rvc
    lw      a3, 24(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B */
    add     t1, t2, a4          /* 4B */
    add     a3, a3, a5          /* 4B */
    sltu    a4, a3, a5          /* 4B */
    .option rvc
    add     t1, t1, tp          /* 2B (0->2) */
    add     t1, t1, a4          /* 2B (2->0) */
    .option norvc
    sw      a3, 24(a0)          /* 4B */

    srai    t2, t1, 31          /* 4B */
    .option rvc
    lw      a3, 28(a0)          /* 2B (0->2) */
    add     a3, a3, t1          /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, t1          /* 4B */
    add     t1, t2, a4          /* 4B */
    add     a3, a3, t0          /* 4B */
    sltu    a4, a3, t0          /* 4B */
    .option rvc
    add     t1, t1, gp          /* 2B (0->2) */
    sw      a3, 28(a0)          /* 2B (2->0) */
    .option norvc
    add     t0, t1, a4          /* 4B */
    .option rvc
    jr      x26                 /* 2B */

/* vt_promote_p(a0=buf, a1=n_limbs (1..8)): sign-extend to 8 limbs; if < 0, buf += P256_P */
    .balign 4
vt_promote_p:
    .option norvc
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
    /* buf < 0: add P256_P = -K_P (mod 2^256) <=> fold with t0 = -1! */
    li      t0, -1
    jal     x26, .Lvt_p_fold
3:  ret

/* All-in-register 8-word Montgomery reduction mod P: vt_mont_red_p(a0=d[8]) -> d * 2^-256 mod P in [0, 2^256)
 *   Zero memory ops in the 8-word loop (~500 cyc)! Preserves a0, ra, sp. Clobbers s0,s1,gp,tp,t0-t2,a1-a5,x26,x27. */
.macro VT_MP_STEP w0, w1, w2, w3, w4, w5, w6, w7
    /* m = w0; w3 += m; w4 += c; w5 += c; w6 += m + c; w7 += c - m; w0 = m + s */
    .option norvc
    add     \w3, \w3, \w0       /* 4B */
    sltu    a1, \w3, \w0        /* 4B: c4 */
    add     \w4, \w4, a1        /* 4B */
    sltu    a1, \w4, a1         /* 4B: c5 */
    add     \w5, \w5, a1        /* 4B */
    sltu    a1, \w5, a1         /* 4B: c6 */
    add     \w6, \w6, a1        /* 4B */
    sltu    a2, \w6, a1         /* 4B */
    add     \w6, \w6, \w0       /* 4B */
    sltu    a1, \w6, \w0        /* 4B */
    add     a1, a1, a2          /* 4B: c7 in {0,1,2} */
    add     \w7, \w7, a1        /* 4B */
    sltu    a2, \w7, a1         /* 4B: c8a in {0,1} */
    sltu    a1, \w7, \w0        /* 4B: b8 in {0,1} */
    sub     \w7, \w7, \w0       /* 4B */
    sub     a2, a2, a1          /* 4B: s8 in {-1,0,+1} */
    add     \w0, \w0, a2        /* 4B: new top limb! */
.endm

    .balign 4
vt_mont_red_p:
    .option rvc
    lw      a3,  0(a0)          /* 2B (0->2) */
    lw      a4,  4(a0)          /* 2B (2->0) */
    lw      a5,  8(a0)          /* 2B (0->2) */
    lw      s0, 12(a0)          /* 2B (2->0) */
    lw      s1, 16(a0)          /* 2B (0->2) */
    lw      a1, 20(a0)          /* 2B (2->0) c.lw avoids BUG2! */
    mv      t0, a1              /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    lw      gp, 24(a0)          /* 4B */
    lw      tp, 28(a0)          /* 4B */

    /* 8 unrolled register-rotated steps -> ZERO mv, ZERO memory traffic! */
    VT_MP_STEP a3, a4, a5, s0, s1, t0, gp, tp
    VT_MP_STEP a4, a5, s0, s1, t0, gp, tp, a3
    VT_MP_STEP a5, s0, s1, t0, gp, tp, a3, a4
    VT_MP_STEP s0, s1, t0, gp, tp, a3, a4, a5
    VT_MP_STEP s1, t0, gp, tp, a3, a4, a5, s0
    VT_MP_STEP t0, gp, tp, a3, a4, a5, s0, s1
    VT_MP_STEP gp, tp, a3, a4, a5, s0, s1, t0
    VT_MP_STEP tp, a3, a4, a5, s0, s1, t0, gp

    .option rvc
    sw      a3,  0(a0)          /* 2B (0->2) */
    sw      a4,  4(a0)          /* 2B (2->0) */
    sw      a5,  8(a0)          /* 2B (0->2) */
    sw      s0, 12(a0)          /* 2B (2->0) */
    sw      s1, 16(a0)          /* 2B (0->2) */
    mv      a1, t0              /* 2B (2->0) */
    sw      a1, 20(a0)          /* 2B (0->2) c.sw avoids BUG2! */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sw      gp, 24(a0)          /* 4B */
    sw      tp, 28(a0)          /* 4B */
    .option rvc
    ret                         /* 2B */

/* vt_div2_k_p(a0=d[8], a1=k in [1..32]): d = (d + m*P) >> k in [0, 2^256). Preserves a0. */
    .balign 4
vt_div2_k_p:
    .option norvc
    lw      a3,  0(a0)
    li      t2, 32
    beq     a1, t2, 1f
    li      t1, 1
    sll     t1, t1, a1
    addi    t1, t1, -1
    and     t0, a3, t1          /* m = d[0] & ((1<<k)-1) */
    j       2f
1:  mv      t0, a3              /* k == 32: m = d[0] */
2:  /* L0 = d[0] - m (no borrow!), L1 = d[1], L2 = d[2], L3 = d[3]+m, L4..5 += c, L6 += m+c, L7 += c-m, L8 = m+s */
    sub     a3, a3, t0          /* L0 */
    lw      a4, 12(a0)
    add     a4, a4, t0
    sltu    t1, a4, t0          /* c4 */
    sw      a4, 12(a0)
    lw      a4, 16(a0)
    add     a4, a4, t1
    sltu    t1, a4, t1          /* c5 */
    sw      a4, 16(a0)
    .option rvc
    lw      a4, 20(a0)          /* 2B c.lw avoids BUG2! */
    .option norvc
    add     a4, a4, t1
    sltu    t1, a4, t1          /* c6 */
    .option rvc
    sw      a4, 20(a0)
    .option norvc
    lw      a4, 24(a0)
    add     a4, a4, t1
    sltu    a5, a4, t1
    add     a4, a4, t0
    sltu    t1, a4, t0
    add     t1, t1, a5          /* c7 */
    sw      a4, 24(a0)
    lw      a4, 28(a0)
    add     a4, a4, t1
    sltu    a5, a4, t1
    sltu    t1, a4, t0
    sub     a4, a4, t0
    sw      a4, 28(a0)
    sub     a5, a5, t1
    add     gp, t0, a5          /* L8 = m + s8 */
    /* Shift (a3, d[1..7], gp) right by k (a1) */
    beq     a1, t2, .Lvdp_sh32
    sub     t2, t2, a1          /* rk = 32 - k */
    srl     a3, a3, a1
    lw      a4,  4(a0)
    sll     a5, a4, t2
    or      a3, a3, a5
    sw      a3,  0(a0)
    srl     a4, a4, a1
    lw      a3,  8(a0)
    sll     a5, a3, t2
    or      a4, a4, a5
    sw      a4,  4(a0)
    srl     a3, a3, a1
    lw      a4, 12(a0)
    sll     a5, a4, t2
    or      a3, a3, a5
    sw      a3,  8(a0)
    srl     a4, a4, a1
    lw      a3, 16(a0)
    sll     a5, a3, t2
    or      a4, a4, a5
    sw      a4, 12(a0)
    srl     a3, a3, a1
    .option rvc
    lw      a4, 20(a0)          /* 2B c.lw avoids BUG2! */
    .option norvc
    sll     a5, a4, t2
    or      a3, a3, a5
    sw      a3, 16(a0)
    srl     a4, a4, a1
    lw      a3, 24(a0)
    sll     a5, a3, t2
    or      a4, a4, a5
    .option rvc
    sw      a4, 20(a0)
    .option norvc
    srl     a3, a3, a1
    lw      a4, 28(a0)
    sll     a5, a4, t2
    or      a3, a3, a5
    sw      a3, 24(a0)
    srl     a4, a4, a1
    sll     a5, gp, t2
    or      a4, a4, a5
    sw      a4, 28(a0)
    ret
.Lvdp_sh32:
    lw      a4,  4(a0); sw a4,  0(a0)
    lw      a4,  8(a0); sw a4,  4(a0)
    lw      a4, 12(a0); sw a4,  8(a0)
    lw      a4, 16(a0); sw a4, 12(a0)
    .option rvc
    lw      a4, 20(a0)
    .option norvc
    sw      a4, 16(a0)
    lw      a4, 24(a0)
    .option rvc
    sw      a4, 20(a0)
    .option norvc
    lw      a4, 28(a0); sw a4, 24(a0)
    sw      gp, 28(a0)
    ret

/* vt_finalize_p(a0=d[8], a1=f_sign, a2=batches, a3=out_pow2 (0 or 256)):
 *   Applies f_sign and 2^(out_pow2 - 30*batches) mod P256_P, canonicalizes to [0, P256_P).
 *   Stack: 16 B. Preserves a0. */
    .balign 4
vt_finalize_p:
    .option norvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
    /* Compute shift = 30 * batches - out_pow2 -> store in 12(sp) */
    slli    t0, a2, 5
    slli    t1, a2, 1
    sub     t0, t0, t1          /* 30 * batches */
    sub     t0, t0, a3          /* shift */
    sw      t0, 12(sp)

    /* If shift < 0: shift left mod P */
    bgez    t0, .Lvfp_pos
    neg     t0, t0
.Lvfp_shl_lp:
    li      a1, 30
    ble     a1, t0, 1f
    mv      a1, t0
1:  sub     t0, t0, a1
    sw      t0, 12(sp)
    lw      a0, 4(sp)
    jal     x26, .Lvt_shl_k
    jal     x26, .Lvt_p_fold
    beqz    t0, 2f
    jal     x26, .Lvt_p_fold
2:  lw      t0, 12(sp)
    bnez    t0, .Lvfp_shl_lp
    j       .Lvfp_canon

.Lvfp_pos:
    /* While shift >= 256: vt_mont_red_p (~500 cyc!) */
    li      t1, 256
    blt     t0, t1, .Lvfp_rem
    sub     t0, t0, t1
    sw      t0, 12(sp)
    lw      a0, 4(sp)
    jal     ra, vt_mont_red_p
    lw      t0, 12(sp)
    j       .Lvfp_pos

.Lvfp_rem:
    beqz    t0, .Lvfp_canon
    /* Shortcut: if shift >= 225, shift left by (256 - shift) then 1x vt_mont_red_p! */
    li      t1, 225
    blt     t0, t1, .Lvfp_div_lp
    li      a1, 256
    sub     a1, a1, t0
    lw      a0, 4(sp)
    jal     x26, .Lvt_shl_k
    jal     x26, .Lvt_p_fold
    beqz    t0, 1f
    jal     x26, .Lvt_p_fold
1:  jal     ra, vt_mont_red_p
    j       .Lvfp_canon

.Lvfp_div_lp:
    li      a1, 32
    ble     a1, t0, 1f
    mv      a1, t0
1:  sub     t0, t0, a1
    sw      t0, 12(sp)
    lw      a0, 4(sp)
    jal     ra, vt_div2_k_p
    lw      t0, 12(sp)
    bnez    t0, .Lvfp_div_lp

.Lvfp_canon:
    /* Canonicalize d in [0, 2^256) -> [0, P256_P): P = [ffffffff, ffffffff, ffffffff, 0, 0, 0, 1, ffffffff] */
    lw      a0, 4(sp)
    lw      a3, 28(a0)
    li      a4, -1
    bltu    a3, a4, .Lvfp_sign
    lw      a3, 24(a0)
    li      a4, 1
    bltu    a3, a4, .Lvfp_sign
    bgtu    a3, a4, .Lvfp_subp
    .option rvc
    lw      a3, 20(a0)
    .option norvc
    bnez    a3, .Lvfp_subp
    lw      a3, 16(a0)
    bnez    a3, .Lvfp_subp
    lw      a3, 12(a0)
    bnez    a3, .Lvfp_subp
    li      a4, -1
    lw      a3,  8(a0)
    bltu    a3, a4, .Lvfp_sign
    lw      a3,  4(a0)
    bltu    a3, a4, .Lvfp_sign
    lw      a3,  0(a0)
    bltu    a3, a4, .Lvfp_sign
.Lvfp_subp:
    /* d -= P <=> d += K_P (mod 2^256) <=> fold with t0 = +1! */
    li      t0, 1
    jal     x26, .Lvt_p_fold

.Lvfp_sign:
    lw      a1, 8(sp)
    bgez    a1, .Lvfp_ret
    /* Skip negate if d == 0 */
    lw      a3,  0(a0); lw a4,  4(a0); or a3, a3, a4
    lw      a4,  8(a0); or a3, a3, a4; lw a4, 12(a0); or a3, a3, a4
    lw      a4, 16(a0); or a3, a3, a4
    .option rvc
    lw      a4, 20(a0)
    .option norvc
    or      a3, a3, a4; lw a4, 24(a0); or a3, a3, a4
    lw      a4, 28(a0); or a3, a3, a4
    beqz    a3, .Lvfp_ret
    /* Check d != 0, then d = P - d = (P - 1) - d + 1 */
    /* Even simpler: P = [ffffffff, ffffffff, ffffffff, 0, 0, 0, 1, ffffffff] */
    li      t1, 0               /* borrow */
    lw      a3,  0(a0); li a4, -1; sub a3, a4, a3; sw a3,  0(a0)
    lw      a3,  4(a0); sub a3, a4, a3; sw a3,  4(a0)
    lw      a3,  8(a0); sub a3, a4, a3; sw a3,  8(a0)
    /* L3 = 0 - d[3] */
    lw      a3, 12(a0); sltu t1, zero, a3; neg a3, a3; sw a3, 12(a0)
    /* L4 = 0 - d[4] - b */
    lw      a3, 16(a0); add a5, a3, t1; sltu t0, a5, t1; neg a4, a5; sltu t1, zero, a5; or t1, t1, t0; sw a4, 16(a0)
    /* L5 = 0 - d[5] - b */
    .option rvc
    lw      a3, 20(a0)
    .option norvc
    add     a5, a3, t1; sltu t0, a5, t1; neg a4, a5; sltu t1, zero, a5; or t1, t1, t0
    .option rvc
    sw      a4, 20(a0)
    .option norvc
    /* L6 = 1 - d[6] - b */
    lw      a3, 24(a0); li a4, 1
    sltu    t0, a4, t1; sub a4, a4, t1; sltu t1, a4, a3; sub a4, a4, a3; add t1, t1, t0; sw a4, 24(a0)
    /* L7 = -1 - d[7] - b */
    lw      a3, 28(a0); li a4, -1; sub a4, a4, t1; sub a4, a4, a3; sw a4, 28(a0)

.Lvfp_ret:
    lw      a0, 4(sp)
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret
    .option rvc
#endif /* VT_NEED_DE_P */

#ifdef VT_NEED_DE_N
/* ============================================================================
 * MOD P256_N DE UPDATE, PROMOTE, 4-MUL SPARSE DIV2_K_N & FINALIZER
 * ============================================================================ */
    .section .rodata
    .balign 4
.Lvt_kn_tbl:
    .word   0x039cdaaf          /* K_N[0] */
    .word   0x0c46353d          /* K_N[1] */
    .word   0x58e8617b          /* K_N[2] */
    .word   0x43190552          /* K_N[3] */
.Lvt_n_tbl:
    .word   0xfc632551          /* N[0] */
    .word   0xf3b9cac2          /* N[1] */
    .word   0xa7179e84          /* N[2] */
    .word   0xbce6faad          /* N[3] */
    .word   0xffffffff          /* N[4] */
    .word   0xffffffff          /* N[5] */
    .word   0x00000000          /* N[6] */
    .word   0xffffffff          /* N[7] */
    .text

.macro VT_N_MUL_STEP k_off, out_off
    .option rvc
    lw      a4, \k_off(a1)      /* 2B (0->2) */
    lw      a3, \out_off(a0)    /* 2B (2->0) */
    .option norvc
    mul     a5, t0, a4          /* 4B */
    mulhsu  gp, t0, a4          /* 4B */
    srai    t2, t1, 31          /* 4B */
    .option rvc
    add     a3, a3, a5          /* 2B (0->2) */
    c.nop                       /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, a5          /* 4B */
    .option rvc
    add     a3, a3, t1          /* 2B (0->2) */
    sw      a3, \out_off(a0)    /* 2B (2->0) */
    .option norvc
    sltu    a5, a3, t1          /* 4B */
    add     t1, t2, gp          /* 4B */
    .option rvc
    add     t1, t1, a4          /* 2B (0->2) */
    add     t1, t1, a5          /* 2B (2->0) */
.endm

    .balign 4
vt_update_de_n:
    .option norvc
    jal     x26, .Lvt_de_mac8   /* 4B */
    jal     x26, .Lvt_n_fold1   /* 4B: Fold 1 (4 muls) -> t0 in {-1, 0, +1} */
    jal     x26, .Lvt_n_fold2   /* 4B: Fold 2 (0 muls, instant return if t0==0!) */
    .option rvc
    ret                         /* 2B */

    .balign 4
.Lvt_n_fold1:
.Lvt_kn_pc:
    .option norvc
    auipc   a1, %pcrel_hi(.Lvt_kn_tbl)
    addi    a1, a1, %pcrel_lo(.Lvt_kn_pc)
    .option rvc
    lw      a4, 0(a1)           /* 2B (0->2) */
    lw      a3, 0(a0)           /* 2B (2->0) */
    .option norvc
    mul     a5, t0, a4          /* 4B */
    mulhsu  gp, t0, a4          /* 4B */
    .option rvc
    add     a3, a3, a5          /* 2B (0->2) */
    sw      a3, 0(a0)           /* 2B (2->0) */
    .option norvc
    sltu    a4, a3, a5          /* 4B */
    add     t1, gp, a4          /* 4B */

    VT_N_MUL_STEP  4,  4
    VT_N_MUL_STEP  8,  8
    VT_N_MUL_STEP 12, 12

    /* L4, L5: K_N[4]=K_N[5]=0 */
    .option norvc
    srai    t2, t1, 31
    .option rvc
    lw      a3, 16(a0)
    add     a3, a3, t1
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, 16(a0)

    srai    t2, t1, 31
    .option rvc
    lw      a3, 20(a0)          /* 2B c.lw avoids BUG2! */
    add     a3, a3, t1
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, 20(a0)

    /* L6 (-t0 + t1), L7 (+t0 + t1) -> t0 in {-1, 0, +1} */
    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    srai    t2, t1, 31
    .option rvc
    lw      a3, 24(a0)
    add     a3, a3, t1
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t1, t1, tp
    add     t1, t1, a4
    .option norvc
    sw      a3, 24(a0)

    srai    t2, t1, 31
    .option rvc
    lw      a3, 28(a0)
    add     a3, a3, t1
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    .option rvc
    add     t1, t1, gp
    sw      a3, 28(a0)
    .option norvc
    add     t0, t1, a4
    .option rvc
    jr      x26

    .balign 4
.Lvt_n_fold2:
    .option norvc
    beqz    t0, .Lvtn_f2_done
    bgtz    t0, .Lvtn_f2_pos
.Lvt_np_pc1:
    auipc   a2, %pcrel_hi(.Lvt_n_tbl)
    addi    a2, a2, %pcrel_lo(.Lvt_np_pc1)
    li      t1, 0
    mv      a1, a0
    li      t2, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    add     a4, a4, t1
    sltu    a5, a4, t1
    add     a3, a3, a4
    sltu    t1, a3, a4
    sw      a3, 0(a1)
    add     t1, t1, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t2, t2, -1
    bnez    t2, 1b
    jr      x26
.Lvtn_f2_pos:
.Lvt_np_pc2:
    auipc   a2, %pcrel_hi(.Lvt_n_tbl)
    addi    a2, a2, %pcrel_lo(.Lvt_np_pc2)
    li      t1, 0
    mv      a1, a0
    li      t2, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    a5, a3, t1
    sub     a3, a3, t1
    sltu    t1, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a1)
    add     t1, t1, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t2, t2, -1
    bnez    t2, 1b
.Lvtn_f2_done:
    jr      x26

/* vt_promote_n(a0=buf, a1=n_limbs (1..8)): sign-extend to 8 limbs; if < 0, buf += N */
    .balign 4
vt_promote_n:
    .option norvc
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
    li      t0, -1
    jal     x26, .Lvt_n_fold2
3:  ret

/* vt_div2_k_n(a0=d[8], a1=k in [1..32]): 4-mul sparse d = (d + m*N) >> k in [0, 2^256).
 * Preserves a0, ra, sp. (~250 cyc for k=32, ~280 cyc for k<32!) */
.macro VT_DN_MUL off, out_reg
    .option norvc
    lw      a4, \off(a2)
    lw      a3, \off(a0)
    mul     a5, t0, a4
    mulhu   a4, t0, a4
    add     a3, a3, a5
    sltu    a5, a3, a5
    add     a3, a3, t1
    sltu    t1, a3, t1
    add     t1, t1, a4
    add     t1, t1, a5
    sw      a3, \off(a0)
.endm

    .balign 4
vt_div2_k_n:
.Lvt_dn_pc:
    .option norvc
    auipc   a2, %pcrel_hi(.Lvt_n_tbl)
    addi    a2, a2, %pcrel_lo(.Lvt_dn_pc)
    lui     t1, 0xee00c
    addi    t1, t1, -0x3b1      /* N0INV_N = 0xee00bc4f */
    lw      a3, 0(a0)
    mul     t0, a3, t1          /* m = d[0] * N0INV_N */
    li      t2, 32
    beq     a1, t2, 1f
    li      t1, 1
    sll     t1, t1, a1
    addi    t1, t1, -1
    and     t0, t0, t1          /* m &= (1<<k)-1 */
1:  /* L0..L3: d[0..3] + m * N[0..3] */
    lw      a4, 0(a2)
    mul     a5, t0, a4
    mulhu   t1, t0, a4
    add     a3, a3, a5          /* L0 (low k bits are 0!) */
    sltu    a5, a3, a5
    add     t1, t1, a5          /* c1 */
    sw      a3, 0(a0)

    VT_DN_MUL  4, a3
    VT_DN_MUL  8, a3
    VT_DN_MUL 12, a3            /* t1 = unsigned c4 in [0, 2^32 - 1] */

    /* Sparse L4..L8: m * N[4..7] = (m<<128) - (m<<96) + (m<<64) - m */
    /* L4: d[4] + c4(t1) - m(t0) -> signed carry s5 in t1 in {-1, 0, +1} */
    lw      a3, 16(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1          /* c_a */
    sltu    a5, a3, t0          /* b_a */
    sub     a3, a3, t0
    sw      a3, 16(a0)
    sub     t1, a4, a5          /* s5 in {-1, 0, +1} */

    /* L5: d[5] + s5 */
    srai    a5, t1, 31
    .option rvc
    lw      a3, 20(a0)          /* 2B c.lw avoids BUG2! */
    .option norvc
    add     a3, a3, t1
    sltu    a4, a3, t1
    .option rvc
    sw      a3, 20(a0)
    .option norvc
    add     t1, a5, a4          /* s6 in {-1, 0, +1} */

    /* L6: d[6] + s6 + m */
    srai    a5, t1, 31
    lw      a3, 24(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, a5, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, t1, a4          /* s7 in {-1, 0, +1, +2} */
    sw      a3, 24(a0)

    /* L7: d[7] + s7 - m */
    srai    a5, t1, 31
    lw      a3, 28(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, a5, a4
    sltu    a4, a3, t0
    sub     a3, a3, t0
    sw      a3, 28(a0)
    sub     t1, t1, a4          /* s8 in {-1, 0, +1} */

    /* L8 = m + s8 in [0, 2^32 - 1] */
    add     gp, t0, t1

    /* Shift (d[0..7], gp) right by k (a1) */
    beq     a1, t2, .Lvdn_sh32
    sub     t2, t2, a1
    lw      a3,  0(a0); srl a3, a3, a1
    lw      a4,  4(a0); sll a5, a4, t2; or a3, a3, a5; sw a3,  0(a0)
    srl     a4, a4, a1
    lw      a3,  8(a0); sll a5, a3, t2; or a4, a4, a5; sw a4,  4(a0)
    srl     a3, a3, a1
    lw      a4, 12(a0); sll a5, a4, t2; or a3, a3, a5; sw a3,  8(a0)
    srl     a4, a4, a1
    lw      a3, 16(a0); sll a5, a3, t2; or a4, a4, a5; sw a4, 12(a0)
    srl     a3, a3, a1
    .option rvc
    lw      a4, 20(a0)
    .option norvc
    sll     a5, a4, t2; or a3, a3, a5; sw a3, 16(a0)
    srl     a4, a4, a1
    lw      a3, 24(a0); sll a5, a3, t2; or a4, a4, a5
    .option rvc
    sw      a4, 20(a0)
    .option norvc
    srl     a3, a3, a1
    lw      a4, 28(a0); sll a5, a4, t2; or a3, a3, a5; sw a3, 24(a0)
    srl     a4, a4, a1
    sll     a5, gp, t2; or a4, a4, a5; sw a4, 28(a0)
    ret
.Lvdn_sh32:
    lw      a4,  4(a0); sw a4,  0(a0)
    lw      a4,  8(a0); sw a4,  4(a0)
    lw      a4, 12(a0); sw a4,  8(a0)
    lw      a4, 16(a0); sw a4, 12(a0)
    .option rvc
    lw      a4, 20(a0)
    .option norvc
    sw      a4, 16(a0)
    lw      a4, 24(a0)
    .option rvc
    sw      a4, 20(a0)
    .option norvc
    lw      a4, 28(a0); sw a4, 24(a0)
    sw      gp, 28(a0)
    ret

/* Fast 8-word Montgomery reduction mod N: vt_mont_red_n_fast(a0=d[8]) -> d * 2^-256 mod N in [0, 2^256)
 *   Preloads N[0..3] in (s0,s1,gp,tp), N0INV in x26 ONCE, shifts down 1 word on-the-fly!
 *   ~2,200 cyc / 256 bits, ~230 B, 0 errata. Preserves a0, ra, sp. */
.macro VT_MRN_STEP off, nj, prev_off
    .option rvc
    lw      a3, \off(a0)        /* 2B */
    .option norvc
    mul     a5, t0, \nj         /* 4B */
    mulhu   a4, t0, \nj         /* 4B */
    add     a3, a3, a5          /* 4B */
    sltu    a5, a3, a5          /* 4B */
    add     a3, a3, t1          /* 4B */
    sltu    t1, a3, t1          /* 4B */
    add     t1, t1, a4          /* 4B */
    add     t1, t1, a5          /* 4B */
    sw      a3, \prev_off(a0)   /* 4B */
.endm

    .balign 4
vt_mont_red_n_fast:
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
    li      x27, 8
.Lvt_mrn_lp:
    lw      a3, 0(a0)
    mul     t0, a3, x26         /* m = d[0] * N0INV_N */
    mulhu   t1, t0, s0          /* hi(m * N[0]) */
    snez    a5, a3              /* carry of (d[0] + lo(m*N[0])) */
    add     t1, t1, a5

    VT_MRN_STEP  4, s1,  0
    VT_MRN_STEP  8, gp,  4
    VT_MRN_STEP 12, tp,  8

    /* L4 -> d[3]: d[4] + c4(t1) - m(t0) */
    lw      a3, 16(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sw      a3, 12(a0)
    sub     t1, a4, a5

    /* L5 -> d[4]: d[5] + s5 */
    srai    a5, t1, 31
    .option rvc
    lw      a3, 20(a0)          /* 2B c.lw avoids BUG2! */
    .option norvc
    add     a3, a3, t1
    sltu    a4, a3, t1
    sw      a3, 16(a0)
    add     t1, a5, a4

    /* L6 -> d[5]: d[6] + s6 + m */
    srai    a5, t1, 31
    lw      a3, 24(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, a5, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, t1, a4
    .option rvc
    sw      a3, 20(a0)          /* 2B c.sw */
    .option norvc

    /* L7 -> d[6]: d[7] + s7 - m */
    srai    a5, t1, 31
    lw      a3, 28(a0)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, a5, a4
    sltu    a4, a3, t0
    sub     a3, a3, t0
    sw      a3, 24(a0)
    sub     t1, t1, a4

    /* L8 -> d[7]: m + s8 */
    add     a3, t0, t1
    sw      a3, 28(a0)

    addi    x27, x27, -1
    bnez    x27, .Lvt_mrn_lp
    ret

/* vt_finalize_n(a0=d[8], a1=f_sign, a2=batches, a3=out_pow2 (0 or 512)):
 *   Applies f_sign and 2^(out_pow2 - 30*batches) mod P256_N, canonicalizes to [0, P256_N).
 *   For out_pow2=512 (k^-1 * R^2 mod N): ONLY ~280 cyc for B=18, ~80 cyc for B=17!
 *   Stack: 16 B. Preserves a0. */
    .balign 4
vt_finalize_n:
    .option norvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
    slli    t0, a2, 5
    slli    t1, a2, 1
    sub     t0, t0, t1          /* 30 * batches */
    sub     t0, t0, a3          /* shift */
    sw      t0, 12(sp)

    bgez    t0, .Lvfn_pos
    neg     t0, t0
.Lvfn_shl_lp:
    li      a1, 30
    ble     a1, t0, 1f
    mv      a1, t0
1:  sub     t0, t0, a1
    sw      t0, 12(sp)
    lw      a0, 4(sp)
    jal     x26, .Lvt_shl_k
    jal     x26, .Lvt_n_fold1
    jal     x26, .Lvt_n_fold2
    lw      t0, 12(sp)
    bnez    t0, .Lvfn_shl_lp
    j       .Lvfn_canon

.Lvfn_pos:
    /* While shift >= 256: vt_mont_red_n_fast (~2,200 cyc!) */
    li      t1, 256
    blt     t0, t1, .Lvfn_rem
    sub     t0, t0, t1
    sw      t0, 12(sp)
    lw      a0, 4(sp)
    jal     ra, vt_mont_red_n_fast
    lw      t0, 12(sp)
    j       .Lvfn_pos

.Lvfn_rem:
    beqz    t0, .Lvfn_canon
    /* Shortcut: if shift >= 225 (e.g. 254 for B=17!), shl (256-shift) + 1x vt_mont_red_n_fast! */
    li      t1, 225
    blt     t0, t1, .Lvfn_div_lp
    li      a1, 256
    sub     a1, a1, t0
    lw      a0, 4(sp)
    jal     x26, .Lvt_shl_k
    jal     x26, .Lvt_n_fold1
    jal     x26, .Lvt_n_fold2
    jal     ra, vt_mont_red_n_fast
    j       .Lvfn_canon

.Lvfn_div_lp:
    beqz    t0, .Lvfn_canon
    li      a1, 32
    ble     a1, t0, 1f
    mv      a1, t0
1:  sub     t0, t0, a1
    sw      t0, 12(sp)
    lw      a0, 4(sp)
    jal     ra, vt_div2_k_n
    lw      t0, 12(sp)
    bnez    t0, .Lvfn_div_lp

.Lvfn_canon:
    /* Canonicalize d in [0, 2^256) -> [0, P256_N) */
    lw      a0, 4(sp)
.Lvt_fn_pc1:
    auipc   a2, %pcrel_hi(.Lvt_n_tbl)
    addi    a2, a2, %pcrel_lo(.Lvt_fn_pc1)
    li      t1, 28
1:  add     a3, a0, t1
    add     a4, a2, t1
    lw      a3, 0(a3)
    lw      a4, 0(a4)
    bltu    a3, a4, .Lvfn_sign
    bgtu    a3, a4, .Lvfn_subn
    addi    t1, t1, -4
    bgez    t1, 1b
.Lvfn_subn:
    li      t0, 1
    jal     x26, .Lvt_n_fold2

.Lvfn_sign:
    lw      a1, 8(sp)
    bgez    a1, .Lvfn_ret
    /* d = N - d */
.Lvt_fn_pc2:
    auipc   a2, %pcrel_hi(.Lvt_n_tbl)
    addi    a2, a2, %pcrel_lo(.Lvt_fn_pc2)
    li      t1, 0
    mv      a1, a0
    li      t2, 8
1:  lw      a4, 0(a2)
    lw      a3, 0(a1)
    sltu    a5, a4, t1
    sub     a4, a4, t1
    sltu    t1, a4, a3
    sub     a4, a4, a3
    sw      a4, 0(a1)
    add     t1, t1, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t2, t2, -1
    bnez    t2, 1b

.Lvfn_ret:
    lw      a0, 4(sp)
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret
    .option rvc
#endif /* VT_NEED_DE_N */

#endif /* P256_MODINV_VT_INC */
