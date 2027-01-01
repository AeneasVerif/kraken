/*
 * 4-Core Parallel Pipelined Constant-Time Bernstein-Yang safegcd (590 divsteps: 19x30 + 20)
 * for modular inversion modulo p = 2^255 - 19 on Baochip-1x bio_bdma.
 * Features:
 *   - 0-mis32 5x-unrolled m = -delta - 1/2 SWAR divsteps_n (0 B leaf stack on Core 0!)
 *   - Parallel 2-core 85-cyc sg_limb0 (Core 1 computes f_new[0], Core 2 computes g_new[0] in parallel!)
 *   - 0-mis32 local peeled-i=0 in-place sg_update_fg on Core 1 (100% hidden behind Core 0!)
 *   - 0-mis32 single-pass b30-centered sg_update_de on Core 2 (100% hidden behind Core 0!)
 */

#ifdef NEED_SAFEGCD_DIVSTEPS
/* 0-mis32 5x-unrolled SWAR divstep2 with m = -delta - 1/2 (init m = -1):
 *   DIVSTEP2_SWAR: 60 B exact (0->0), 22 insns (88 cyc), 0 mis32!
 *   Inputs:  a0 = m, a1 = f0, a2 = g0, t2 = n_blocks (3 for 15+15=30 steps, 2 for 10+10=20 steps)
 *   Outputs: a0 = m', s0 = u, s1 = v, t0 = q, t1 = r
 *   Preserves: sp (0 B leaf stack; saves ra at 100(sp)), t2
 */
.macro DIVSTEP2_SWAR
    slli    a3, a2, 31          /* 4B (0)   a3 = (g0 & 1) << 31 */
    srai    a4, a0, 31          /* 4B (0)   a4 = (m < 0) ? -1 : 0 */
    srai    a3, a3, 31          /* 2B (0->2) a3 = -(g0 & 1) */
    and     a4, a4, a3          /* 2B (2->0) a4 = c = (m < 0 && g0 odd) ? -1 : 0 */
    xor     a0, a0, a4          /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) m' = (m ^ c) - 1! */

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

    /* Unpack biased SWAR s0 = (v << 16) + u (valid for -24576 <= u,v <= 40959), 0 mis32! */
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

    /* Unpack signed SWAR s1 = (r << 16) + q (|q|,|r| <= 16384) */
    mv      a5, s1              /* 2B (2->0) */
    slli    a5, a5, 16          /* 2B (0->2) */
    srai    a5, a5, 16          /* 2B (2->0) */
    sub     s1, s1, a5          /* 2B (0->2) */
    srai    s1, s1, 16          /* 2B (2->0) */
    ret                         /* 2B (0->2) */

    .balign 4
divsteps_n:
    .option norvc
    sw      ra, 100(sp)         /* 4B (0->0) 0-stack save in dead frame slot! */
    .option rvc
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
    lw      ra, 100(sp)         /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif

#ifdef NEED_SAFEGCD_FG
/* Compact 0-mis32 local in-place sg_update_fg (shared mulhsu/mulh loop, 0 B stack, no FIFO push!):
 *   out = (u*f + v*g) >> 30 ((n+1)-limb two's complement: limbs 0..n-1 u32, limb n s32)
 *   Inputs:  a0 = out (36 B, MAY alias a1 or a2!), a1 = f, a2 = g, s0 = u, s1 = v, t1 = n_unsigned (2..8)
 *   Outputs: writes out[0..n] to a0, returns a5 = out[n]!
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
    add     t0, gp, tp          /* 4B (0->0) rd!=rs1 */
    .option norvc
    add     t0, t0, a3          /* 4B (0->0) -> .Lfg_loop starts at pc%4==0! */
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
#endif

#ifdef NEED_SAFEGCD_DE
/* 0-mis32 Single-Pass b30-Centered sg_update_de (0 B stack, NO 3rd pass!):
 *   out = (u*d + v*e) mod p (8-limb unsigned, result in (0, 2^256), b30-centered in [2^254, 3*2^254) + 19*q)
 *   Inputs: a0 = out (32 B, MAY alias a1 or a2!), a1 = d (32 B), a2 = e (32 B), s0 = u (s32), s1 = v (s32)
 */
    .balign 4
sg_update_de:
    li      t0, 0               /* 2B (0->2) acc (signed s32) */
    li      t1, 8               /* 2B (2->0) */
    .option norvc
    mv      t2, a0              /* 4B (0->0) -> .Lde_loop starts at pc%4==0! */
    .option rvc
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

    /* Center a'[7] into [0x40000000, 0xbfffffff] via add_p = 1 - bit30(a5), 0 mis32! */
    srli    a3, a5, 31          /* 4B (0) */
    .option norvc
    slli    t0, t0, 1           /* 4B (0) */
    .option rvc
    or      t0, t0, a3          /* 4B (0) q0 = (t0 << 1) | b31 */
    slli    a3, a5, 1           /* 4B (0) rd != rs1 */
    .option norvc
    srli    a3, a3, 31          /* 4B (0) b30 */
    .option rvc
    xori    a3, a3, 1           /* 4B (0) add_p = 1 - b30 */
    sub     t0, t0, a3          /* 4B (0) q = q0 - add_p */
    slli    a5, a5, 1           /* 2B (0->2) */
    srli    a5, a5, 1           /* 2B (2->0) a5 & 0x7fffffff */
    slli    a3, a3, 31          /* 2B (0->2) add_p << 31 */
    or      a5, a5, a3          /* 2B (2->0) */
    sw      a5, 28(a0)          /* 2B (0->2) */
    li      a3, 19              /* 2B (2->0) */
    mul     a4, t0, a3          /* 4B (0) lo(19*q) */
    mulh    a5, t0, a3          /* 4B (0) hi(19*q) */
    srai    gp, a5, 31          /* 4B (0) sign_ext(19*q) in {0, -1} */

    /* Single-pass 0-mis32 add (a4, a5, gp, ..., gp) to a[0..7] (peeled i=0,1 eliminates 16 mv/call!) */
    lw      a3, 0(a0)           /* 2B (0->2) i = 0 (t0 == 0!) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0) */
    sw      a3, 0(a0)           /* 2B (0->2) */
    lw      a3, 4(a0)           /* 2B (2->0) i = 1 */
    add     a3, a3, a5          /* 2B (0->2) */
    mv      a1, a0              /* 2B (2->0) */
    sltu    tp, a3, a5          /* 4B (0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 4(a0)           /* 2B (2->0) */
    sltu    t1, a3, t0          /* 4B (0) */
    add     t0, tp, t1          /* 4B (0) rd!=rs1 */
    .option norvc
    li      a2, 6               /* 4B (0) -> .Lde_addm at pc%4==0! */
    .option rvc
.Lde_addm:
    lw      a3, 8(a1)           /* 2B (0->2) */
    add     a3, a3, gp          /* 2B (2->0) */
    sltu    tp, a3, gp          /* 4B (0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 8(a1)           /* 2B (2->0) */
    sltu    t1, a3, t0          /* 4B (0) */
    add     t0, tp, t1          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    addi    a2, a2, -1          /* 2B (0->2) */
    bnez    a2, .Lde_addm       /* 2B (2->0) */
    ret                         /* 2B (0->2) */
#endif
