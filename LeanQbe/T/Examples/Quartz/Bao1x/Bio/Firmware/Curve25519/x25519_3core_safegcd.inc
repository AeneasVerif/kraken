/*
 * Stage-3 Pipelined 3-Core Constant-Time Bernstein-Yang SafeGCD (590 divsteps: 19x30 + 20)
 * for modular inversion modulo p = 2^255 - 19 on Baochip-1x bio_bdma.
 * Features:
 *   - Pure SWAR 15+15 (or 10+10) 0-mis32 divstep2 with m = -delta - 1/2 (Core 1 master)
 *   - 85-cyc sg_limb0 fast-path + 0-stack 0-mis32 local sg_update_fg (Core 0 f,g owner)
 *   - 156 B 0-mis32 b30-centered single-pass sg_update_de (Core 2 d,e owner)
 */

#ifdef NEED_SAFEGCD_DIVSTEPS
/* Pure SWAR divstep2 with m = -delta - 1/2 (0 mis32, 60 B/step):
 *   Inputs:  a0 = m (init -1 for delta = 1/2), a1 = f0, a2 = g0
 *            If DIVSTEPS_UNROLL5: t2 = 3 (for 15 steps) or 2 (for 10 steps)
 *            Else (2x Duff):      t2 = 15 (for 30 total) or 10 (for 20 total)
 *   Outputs: a0 = m', s0 = u, s1 = v, t0 = q, t1 = r
 *   Clobbers: a1..a5, gp, tp, x26, x27; saves ra at 0(sp) (0 stack!)
 */
.macro DIVSTEP2_SWAR
    slli    a3, a2, 31          /* 4B (0) */
    srai    a4, a0, 31          /* 4B (0) a4 = (m < 0) ? -1 : 0  <=> delta > 0 */
    srai    a3, a3, 31          /* 2B (0->2) a3 = -(g0 & 1) */
    and     a4, a4, a3          /* 2B (2->0) a4 = c */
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
    li      s0, 1               /* uv = (0 << 16) + 1 */
    lui     s1, 16              /* qr = (1 << 16) + 0 */
#ifdef DIVSTEPS_UNROLL5
    mv      tp, t2              /* 3 for 15 steps, 2 for 10 steps */
    .balign 4
.Lds15_loop:
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1          /* 4B (0) */
    .option rvc
    bnez    tp, .Lds15_loop     /* 4B (0) */
#elif defined(DIVSTEPS_UNROLL1)
    mv      tp, t2              /* 15 or 10 steps */
    .balign 4
.Lds15_loop:
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1          /* 4B (0) */
    .option rvc
    bnez    tp, .Lds15_loop     /* 4B (0) */
#else
    srli    tp, t2, 1           /* 7 for 15, 5 for 10 */
    andi    a3, t2, 1           /* 1 for 15, 0 for 10 (PUBLIC!) */
    add     tp, tp, a3          /* 8 for 15, 5 for 10 */
    bnez    a3, .Lds15_second   /* 1 + 2*7 = 15, or 2*5 = 10 */
    .balign 4
.Lds15_loop:
    DIVSTEP2_SWAR
.Lds15_second:
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1          /* 4B (0) */
    .option rvc
    bnez    tp, .Lds15_loop     /* 4B (0) */
#endif

    /* Unpack biased SWAR uv in [-21844, +32768] -> a3=u, s0=v */
    .balign 4
    lui     a4, 6               /* 2B (0->2) 0x6000 = 24576 */
    add     a3, s0, a4          /* 2B (2->0) */
    slli    a3, a3, 16          /* 2B (0->2) */
    srli    a3, a3, 16          /* 2B (2->0) */
    sub     a3, a3, a4          /* 2B (0->2) u */
    sub     s0, s0, a3          /* 2B (2->0) v << 16 */
    lui     a5, 0x60000         /* 4B (0) 0x60000000 */
    add     s0, s0, a5          /* 2B (0->2) */
    srli    s0, s0, 16          /* 2B (2->0) */
    sub     s0, s0, a4          /* 2B (0->2) v */

    /* Unpack signed SWAR qr in [-16384, +16384] -> a5=q, s1=r */
    mv      a5, s1              /* 2B (2->0) */
    slli    a5, a5, 16          /* 2B (0->2) */
    srai    a5, a5, 16          /* 2B (2->0) q */
    sub     s1, s1, a5          /* 2B (0->2) */
    srai    s1, s1, 16          /* 2B (2->0) r */
    ret

    .balign 4
divsteps_n:
    .option norvc
    sw      ra, 0(sp)           /* 4B (0) */
    .option rvc
    jal     ra, divsteps_swar_half
    mv      x26, a3             /* 2B (0->2) */
    mv      x27, s0             /* 2B (2->0) */
    mv      t0, a5              /* 2B (0->2) */
    mv      t1, s1              /* 2B (2->0) */
    jal     ra, divsteps_swar_half
    mul     a4, a3, x26
    mul     gp, s0, t0
    .option norvc
    add     a4, a4, gp          /* 4B (0) */
    .option rvc
    mul     gp, a3, x27
    mul     tp, s0, t1
    .option norvc
    add     gp, gp, tp          /* 4B (0) */
    .option rvc
    mul     tp, a5, x27
    mul     t1, s1, t1
    .option norvc
    add     t1, t1, tp          /* 4B (0) */
    .option rvc
    mul     tp, a5, x26
    mul     t0, s1, t0
    add     t0, t0, tp          /* 2B (0->2) */
    mv      s0, a4              /* 2B (2->0) */
    mv      s1, gp              /* 2B (0->2) */
    lw      ra, 0(sp)           /* 2B (2->0) */
    ret
#endif

#ifdef NEED_SAFEGCD_FG
/* Ultra-fast 85-cyc sg_limb0: computes ONLY out[0] = ((s0*f + s1*g) >> 30)[0] -> a3!
 *   Preserves a1, a2, s0, s1! Feeds Core 1's next divsteps_n in 170 cyc (both f0 & g0)! */
    .balign 4
sg_limb0:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    sltu    a3, a5, a3
    add     gp, gp, tp
    add     gp, gp, a3
    srli    a5, a5, 30
    lw      a3, 4(a1)
    lw      a4, 4(a2)
    mul     a3, s0, a3
    mul     a4, s1, a4
    add     a3, a3, a4
    add     a3, a3, gp
    slli    a3, a3, 2
    or      a3, a3, a5
    ret

/* Local in-place sg_update_fg (0-mis32, 0 B stack, all local on Core 0!)
 *   Inputs:  a0 = out (36 B, may alias a2!), a1 = f, a2 = g, s0 = u, s1 = v, t1 = n_unsigned (2..8)
 *   Outputs: writes out[0..n] to a0, returns a5 = out[n] (top signed limb)! */
    .balign 4
sg_update_fg:
    li      t0, 0
    li      t2, -1
    .balign 4
.Lfg_loop:
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    mul     a5, s0, a3          /* 4B (0) */
    .option norvc
    beqz    t1, .Lfg_top_h      /* 4B (0) */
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
    bltz    t2, 1f              /* 4B (0) */
    .option norvc
    slli    a3, a5, 2           /* 4B (0) */
    .option rvc
    or      a3, a3, t2          /* 4B (0) */
    sw      a3, 0(a0)           /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
1:
    srli    t2, a5, 30          /* 4B (0) */
    .option norvc
    addi    t1, t1, -1          /* 4B (0) */
    .option rvc
    bgez    t1, .Lfg_loop       /* 4B (0) */

    slli    t0, t0, 2
    or      a5, t2, t0
    sw      a5, 0(a0)
    ret
.Lfg_top_h:
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    j       .Lfg_join
#endif

#ifdef NEED_SAFEGCD_DE
/* 0-mis32 Single-Pass b30-Centered sg_update_de (156 B, 0 B stack, NO 2nd/3rd pass!)
 *   Guarantees a' in [2^254, 3*2^254), so a' + 19*(q0 - add_p) in (0, 2^256) with ZERO overflow/underflow!
 *   Inputs: a0 = out (32 B), a1 = d (32 B), a2 = e (32 B), s0 = u (s32), s1 = v (s32)
 */
    .balign 4
sg_update_de:
    li      t0, 0
    li      t1, 8
    mv      t2, a0
    .balign 4
.Lde_loop:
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
    bnez    t1, .Lde_loop       /* 4B (0) */

    /* Center a'[7] into [0x40000000, 0xbfffffff] via add_p = 1 - bit30(a5) */
    srli    a3, a5, 31
    slli    t0, t0, 1
    or      t0, t0, a3          /* q0 = (t0 << 1) | b31 */
    slli    a3, a5, 1
    srli    a3, a3, 31          /* b30 */
    xori    a3, a3, 1           /* add_p = 1 - b30 */
    sub     t0, t0, a3          /* q = q0 - add_p */
    slli    a5, a5, 1
    srli    a5, a5, 1           /* a5 & 0x7fffffff */
    slli    a3, a3, 31          /* add_p << 31 */
    or      a5, a5, a3
    sw      a5, 28(a0)

    li      a3, 19
    mul     a4, t0, a3          /* lo(19*q) */
    mulh    a5, t0, a3          /* hi(19*q) */
    srai    gp, a5, 31          /* sign_ext(19*q) in {0, -1} */

    /* Single-pass 0-mis32 add (a4, a5, gp, ..., gp) to a[0..7] */
    mv      a1, a0
    li      t0, 0
    li      a2, 8
    .balign 4
.Lde_addm:
    lw      a3, 0(a1)           /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    tp, a3, a4          /* 4B (0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 0(a1)           /* 2B (2->0) */
    sltu    t1, a3, t0          /* 4B (0) */
    add     t0, tp, t1          /* 2B (0->2) */
    mv      a4, a5              /* 2B (2->0) */
    mv      a5, gp              /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    addi    a2, a2, -1          /* 2B (0->2) */
    bnez    a2, .Lde_addm       /* 2B (2->0) */
    ret
#endif
