/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) P-256 Constant-Time Bernstein-Yang SafeGCD (divstep2)
 * Supports BOTH P256_P and P256_N (600 steps = 20 * 30 = 20 identical 15+15 iterations).
 *
 * Components (all enabled by default; define SAFEGCD_SELECTIVE + NEED_SAFEGCD_* to subset):
 *   - divsteps_n:     0-mis32 5x-unrolled SWAR 15+15 divstep2 (16 B stack)
 *       Inputs:  a0 = m (-delta - 1/2, init -1), a1 = f0, a2 = g0, t2 = n_blocks (3 for 30 steps)
 *       Outputs: a0 = m', s0 = u, s1 = v, t0 = q, t1 = r
 *       Preserves: sp, t2, x21..x25
 *   - sg_update_fg:   0-mis32 0-stack local in-place (u*f + v*g) >> 30
 *       Inputs:  a0 = out (4*(n+1) B, MAY alias a1/a2), a1 = f, a2 = g, s0 = u, s1 = v, t1 = n_unsigned (2..8; 8 for P-256)
 *       Outputs: writes out[0..n], returns a5 = out[n]
 *       Preserves: s0, s1, sp, x21..x25
 *   - sg_update_de_p: 0-mis32 0-stack 0-mul (u*d + v*e) mod P256_P -> [0, 2^256)
 *   - sg_update_de_n: 0-mis32 0-stack 4-mul (u*d + v*e) mod P256_N -> [0, 2^256)
 *       Inputs:  a0 = out (32 B, MAY alias a1/a2), a1 = d, a2 = e, s0 = u (s32), s1 = v (s32)
 *       Preserves: s0, s1, sp, x21..x25
 */

#ifndef P256_SAFEGCD_INC
#define P256_SAFEGCD_INC

#ifndef SAFEGCD_SELECTIVE
#define NEED_SAFEGCD_DIVSTEPS
#define NEED_SAFEGCD_FG
#define NEED_SAFEGCD_DE
#endif

#ifdef NEED_SAFEGCD_DE
#define NEED_SAFEGCD_DE_P
#define NEED_SAFEGCD_DE_N
#endif

#ifdef NEED_SAFEGCD_DIVSTEPS
.macro DIVSTEP2_SWAR
    slli    a3, a2, 31          /* 4B (0)   a3 = (g0 & 1) << 31 */
    srai    a4, a0, 31          /* 4B (0)   a4 = (m < 0) ? -1 : 0 */
    srai    a3, a3, 31          /* 2B (0->2) a3 = -(g0 & 1) */
    and     a4, a4, a3          /* 2B (2->0) a4 = c = (m < 0 && g0 odd) ? -1 : 0 */
    xor     a0, a0, a4          /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) m' = (m ^ c) - 1 */

    and     a5, a1, a3          /* 4B (0) */
    xor     a5, a5, a4          /* 2B (0->2) */
    sub     a5, a5, a4          /* 2B (2->0) */
    xor     gp, a1, a2          /* 4B (0) */
    and     gp, gp, a4          /* 4B (0) */
    xor     a1, a1, gp          /* 4B (0) */
    add     a2, a2, a5          /* 2B (0->2) */
    srai    a2, a2, 1           /* 2B (2->0) */

    and     a5, s0, a3          /* 4B (0) */
    xor     a5, a5, a4          /* 2B (0->2) */
    sub     a5, a5, a4          /* 2B (2->0) */
    xor     a3, s0, s1          /* 4B (0) */
    and     a3, a3, a4          /* 2B (0->2) */
    xor     s0, s0, a3          /* 2B (2->0) */
    add     s1, s1, a5          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
.endm

    .balign 4
divsteps_swar_half:
    li      s0, 1               /* 2B (0->2) (v=0 << 16) + (u=1) */
    lui     s1, 16              /* 2B (2->0) (r=1 << 16) + (q=0) */
    .option norvc
    mv      tp, t2              /* 4B (0->0) 3 (15 steps) or 2 (10 steps) */
    .option rvc
.Lds5_loop:
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1          /* 4B (0->0) */
    .option rvc
    bnez    tp, .Lds5_loop      /* 4B (0->0) */

    /* Unpack biased SWAR s0 = (v << 16) + u (valid for -24576 <= u,v <= 40959) */
    lui     a5, 0x60000         /* 4B (0->0) */
    .option norvc
    lui     a4, 6               /* 4B (0->0) */
    .option rvc
    add     a3, s0, a4          /* 4B (0->0) */
    slli    a3, a3, 16          /* 2B (0->2) */
    srli    a3, a3, 16          /* 2B (2->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sub     s0, s0, a3          /* 2B (2->0) */
    add     s0, s0, a5          /* 2B (0->2) */
    srli    s0, s0, 16          /* 2B (2->0) */
    sub     s0, s0, a4          /* 2B (0->2) */

    /* Unpack signed SWAR s1 = (r << 16) + q (-32768 <= q,r <= 32767) */
    mv      a5, s1              /* 2B (2->0) */
    slli    a5, a5, 16          /* 2B (0->2) */
    srai    a5, a5, 16          /* 2B (2->0) */
    sub     s1, s1, a5          /* 2B (0->2) */
    srai    s1, s1, 16          /* 2B (2->0) */
    ret                         /* 2B (0->2) */

    .balign 4
divsteps_n:
    addi    sp, sp, -16         /* 2B (0->2) */
    sw      ra, 0(sp)           /* 2B (2->0) */
    jal     ra, divsteps_swar_half /* 4B (0->0) */
    mv      x26, a3             /* 2B (0->2) u1 */
    mv      x27, s0             /* 2B (2->0) v1 */
    mv      t0, a5              /* 2B (0->2) q1 */
    mv      t1, s1              /* 2B (2->0) r1 */
    jal     ra, divsteps_swar_half /* 4B (0->0) */
    mul     a4, a3, x26         /* 4B (0->0) u2*u1 */
    mul     gp, s0, t0          /* 4B (0->0) v2*q1 */
    mul     tp, a3, x27         /* 4B (0->0) u2*v1 */
    mul     a1, s0, t1          /* 4B (0->0) v2*r1 */
    add     a4, a4, gp          /* 2B (0->2) u */
    add     tp, tp, a1          /* 2B (2->0) v */
    mul     gp, a5, x27         /* 4B (0->0) q2*v1 */
    mul     t1, s1, t1          /* 4B (0->0) r2*r1 */
    mul     a1, a5, x26         /* 4B (0->0) q2*u1 */
    mul     t0, s1, t0          /* 4B (0->0) r2*q1 */
    add     t1, t1, gp          /* 2B (0->2) r */
    add     t0, t0, a1          /* 2B (2->0) q */
    mv      s0, a4              /* 2B (0->2) s0 = u */
    mv      s1, tp              /* 2B (2->0) s1 = v */
    lw      ra, 0(sp)           /* 2B (0->2) */
    addi    sp, sp, 16          /* 2B (2->0) */
    ret                         /* 2B (0->2) */
#endif /* NEED_SAFEGCD_DIVSTEPS */

#ifdef NEED_SAFEGCD_FG
/* sg_update_fg: out = (u*f + v*g) >> 30 ((n+1)-limb two's complement: limbs 0..n-1 u32, limb n s32)
 *   Inputs:  a0 = out (MAY alias a1 or a2!), a1 = f, a2 = g, s0 = u, s1 = v, t1 = n_unsigned (2..8)
 *   Outputs: writes out[0..n] to a0, returns a5 = out[n]
 */
    .balign 4
sg_update_fg:
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    mul     t2, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    add     t2, t2, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    sltu    a3, t2, a3          /* 4B (0) */
    addi    a2, a2, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    add     t0, gp, tp          /* 4B (0->0) */
    .option norvc
    add     t0, t0, a3          /* 4B (0->0) */
    .option rvc
.Lfg_loop:
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    mul     a5, s0, a3          /* 4B (0) */
    .option norvc
    beqz    t1, .Lfg_last_h     /* 4B (0) */
    .option rvc
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
.Lfg_join:
    add     a5, a5, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    sltu    a3, a5, a3          /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    sltu    a4, a5, t0          /* 4B (0) */
    srai    t0, t0, 31          /* 4B (0) */
    add     gp, gp, tp          /* 2B (0->2) */
    add     t0, t0, gp          /* 2B (2->0) */
    add     t0, t0, a3          /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
    srli    t2, t2, 30          /* 4B (0) */
    slli    a3, a5, 2           /* 4B (0) */
    or      t2, t2, a3          /* 4B (0) */
    sw      t2, 0(a0)           /* 4B (0) */
    mv      t2, a5              /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    .option norvc
    addi    t1, t1, -1          /* 4B (0) */
    .option rvc
    bgez    t1, .Lfg_loop       /* 4B (0) */

    srli    a5, t2, 30          /* 4B (0) */
    .option norvc
    slli    t0, t0, 2           /* 4B (0) */
    .option rvc
    or      a5, a5, t0          /* 4B (0) */
    sw      a5, 0(a0)           /* 2B (0->2) */
    ret                         /* 2B (2->0) */
.Lfg_last_h:
    mulh    gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulh    tp, s1, a4          /* 4B (0) */
    j       .Lfg_join           /* 2B */
#endif /* NEED_SAFEGCD_FG */

#if defined(NEED_SAFEGCD_DE_P) || defined(NEED_SAFEGCD_DE_N)
/* Shared 8-limb R = u*d + v*e -> 0..28(a0), returns t0 = Q (s32 at bit 256). Preserves a0,s0,s1,x26. */
    .balign 4
.Lde_mac8:
    li      t0, 0               /* 2B (0->2) acc (s32) */
    li      t1, 8               /* 2B (2->0) */
    .option norvc
    mv      t2, a0              /* 4B (0->0) */
    .option rvc
.Lde_mac_loop:
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    add     a5, a5, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    sltu    a3, a5, a3          /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    sltu    a4, a5, t0          /* 4B (0) */
    srai    t0, t0, 31          /* 4B (0) */
    add     gp, gp, tp          /* 2B (0->2) */
    add     t0, t0, gp          /* 2B (2->0) */
    add     t0, t0, a3          /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
    sw      a5, 0(t2)           /* 4B (0) */
    addi    t2, t2, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    bnez    t1, .Lde_mac_loop   /* 4B (0) */
    jr      x26
#endif

#ifdef NEED_SAFEGCD_DE_P
/* sg_update_de_p(a0=out, a1=d, a2=e, s0=u, s1=v): out = (u*d + v*e) mod P256_P in [0, 2^256) */
    .balign 4
sg_update_de_p:
    jal     x26, .Lde_mac8
    jal     x26, .Lde_p_fold    /* Fold Q * K_P -> acc_final in {-1, 0, +1} */
    jal     x26, .Lde_p_fold    /* Fold acc_final * K_P -> strictly in [0, 2^256) */
    ret

/* Helper .Lde_p_fold: out[0..7] += t0 * K_P, returns t0 = signed carry at bit 256.
 *   K_P = 2^256 - P256_P = 1 - 2^96 - 2^192 + 2^224
 *   Preserves a0, s0, s1, ra. Link in x26.
 */
.macro DE_PROP_C off
    srai    t2, t1, 31
    .option rvc
    lw      a3, \off(a0)        /* 2B (avoids BUG2 on off=20) */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, \off(a0)
.endm

    .balign 4
.Lde_p_fold:
    .option norvc
    srai    gp, t0, 31          /* s_Q */
    neg     a5, t0              /* -Q */
    srai    tp, a5, 31          /* s_negQ */
    /* L0: + Q */
    .option rvc
    lw      a3, 0(a0)           /* 2B */
    add     a3, a3, t0          /* 2B */
    .option norvc
    sltu    a4, a3, t0
    add     t1, gp, a4
    sw      a3, 0(a0)
    /* L1, L2: + c */
    DE_PROP_C 4
    DE_PROP_C 8
    /* L3: - Q + c */
    srai    t2, t1, 31
    .option rvc
    lw      a3, 12(a0)          /* 2B */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t1, t1, tp          /* 2B */
    add     t1, t1, a4          /* 2B */
    .option norvc
    sw      a3, 12(a0)
    /* L4, L5: + c */
    DE_PROP_C 16
    DE_PROP_C 20
    /* L6: - Q + c */
    srai    t2, t1, 31
    .option rvc
    lw      a3, 24(a0)          /* 2B */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t1, t1, tp          /* 2B */
    add     t1, t1, a4          /* 2B */
    .option norvc
    sw      a3, 24(a0)
    /* L7: + Q + c -> t0 = carry out */
    srai    t2, t1, 31
    .option rvc
    lw      a3, 28(a0)          /* 2B */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, t1, gp
    add     t0, t1, a4
    sw      a3, 28(a0)
    .option rvc
    jr      x26
#endif /* NEED_SAFEGCD_DE_P */

#ifdef NEED_SAFEGCD_DE_N
/* sg_update_de_n(a0=out, a1=d, a2=e, s0=u, s1=v): out = (u*d + v*e) mod P256_N in [0, 2^256) */
    .balign 4
sg_update_de_n:
    jal     x26, .Lde_mac8
    jal     x26, .Lde_n_fold    /* Fold Q * K_N -> acc_final in {-1, 0, +1} */
    jal     x26, .Lde_n_fold    /* Fold acc_final * K_N -> strictly in [0, 2^256) */
    ret

/* Helper .Lde_n_fold: out[0..7] += t0 * K_N, returns t0 = signed carry at bit 256.
 *   K_N = 2^256 - P256_N = [0x039cdaaf, 0x0c46353d, 0x58e8617b, 0x43190552, 0, 0, -1, 0]
 *   Preserves a0, s0, s1, ra. Link in x26.
 */
.macro DE_N_MUL_STEP off
    .option norvc
    mul     a5, t0, a4
    mulhsu  gp, t0, a4
    srai    t2, t1, 31
    .option rvc
    lw      a3, \off(a0)        /* 2B */
    add     a3, a3, a5          /* 2B */
    .option norvc
    sltu    a4, a3, a5
    .option rvc
    add     a3, a3, t1          /* 2B */
    sw      a3, \off(a0)        /* 2B */
    .option norvc
    sltu    a5, a3, t1
    add     t1, t2, gp
    .option rvc
    add     t1, t1, a4          /* 2B */
    add     t1, t1, a5          /* 2B */
    .option norvc
.endm

    .balign 4
.Lde_n_fold:
    .option norvc
    /* L0: K_N[0] = 0x039cdaaf */
    lui     a4, 0x039ce
    addi    a4, a4, -1361
    mul     a5, t0, a4
    mulhsu  gp, t0, a4
    .option rvc
    lw      a3, 0(a0)           /* 2B */
    add     a3, a3, a5          /* 2B */
    .option norvc
    sltu    a4, a3, a5
    sw      a3, 0(a0)
    add     t1, gp, a4

    /* L1: K_N[1] = 0x0c46353d */
    lui     a4, 0x0c463
    addi    a4, a4, 0x53d
    DE_N_MUL_STEP 4

    /* L2: K_N[2] = 0x58e8617b (avoid lui 0x58e86 -> BUG1 rs1=16) */
    lui     a4, 0x58e00
    lui     a5, 0x60
    add     a4, a4, a5
    lui     a5, 0x26
    addi    a5, a5, 0x17b
    add     a4, a4, a5
    DE_N_MUL_STEP 8

    /* L3: K_N[3] = 0x43190552 (avoid lui 0x43190 -> BUG1/EXT rs1=18) */
    lui     a4, 0x43140
    lui     a5, 0x50
    add     a4, a4, a5
    addi    a4, a4, 0x552
    DE_N_MUL_STEP 12

    /* L4, L5: K_N[4]=K_N[5]=0 -> propagate signed carry t1 */
    srai    t2, t1, 31
    .option rvc
    lw      a3, 16(a0)          /* 2B */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, 16(a0)

    srai    t2, t1, 31
    .option rvc
    lw      a3, 20(a0)          /* 2B c.lw avoids BUG2 on off=20 */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, 20(a0)

    /* L6: - Q + t1; L7: + Q + t1 (since K_N[6] = 2^32 - 1) */
    srai    gp, t0, 31          /* s_Q */
    neg     a5, t0              /* -Q */
    srai    tp, a5, 31          /* s_negQ */
    srai    t2, t1, 31
    .option rvc
    lw      a3, 24(a0)          /* 2B */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t1, t1, tp          /* 2B */
    add     t1, t1, a4          /* 2B */
    .option norvc
    sw      a3, 24(a0)

    srai    t2, t1, 31
    .option rvc
    lw      a3, 28(a0)          /* 2B */
    add     a3, a3, t1          /* 2B */
    .option norvc
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, t1, gp
    add     t0, t1, a4
    sw      a3, 28(a0)
    .option rvc
    jr      x26
#endif /* NEED_SAFEGCD_DE_N */

#endif /* P256_SAFEGCD_INC */
