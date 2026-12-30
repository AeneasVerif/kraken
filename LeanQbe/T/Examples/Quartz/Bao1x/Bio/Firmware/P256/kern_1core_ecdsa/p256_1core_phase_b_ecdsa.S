/*
 * 1-Core (Core 0 ONLY) Constant-Time P-256 ECDSA Phase-B Companion Kernel (B1-Opt):
 *   Inputs:  k (8w LE) <- FIFO0 (x16)
 *            r (8w LE) <- FIFO1 (x17)
 *            d (8w LE) <- FIFO2 (x18)
 *            z (8w LE) <- FIFO3 (x19)
 *   Outputs: s (8w LE) -> FIFO2 (x18)
 *            x31 cycles (1w) -> FIFO3 (x19)
 *            trap (.hword 0x0000)
 *
 * Computes s = k^{-1} * (z + r * d) mod P256_N in ~148k cycles (~0.21 ms @ 700 MHz):
 *   1. Phase A: Spin-off E15 CT Growing-Limb Unreduced (d, e) 600-Step SafeGCD mod P256_N!
 *      - Seeds d = 0, e = 1 (ZERO extra .rodata; shares .Ln_tbl with p256_safegcd_fast.inc!).
 *      - Batches b = 1..8: ct_de_unred (n = 1..7 signed limbs, 0 modular reductions!)
 *        + ct_promote_n -> [0, N).
 *      - Batches b = 9..20: E2 DE_MAC8_UNROLL sg_update_de_n (only 23 calls vs 39!).
 *      - Post-finalize shift: k^{-1} * 2^{600} -> k^{-1} * R_n^2 = k^{-1} * 2^{512} mod N
 *        requires ONLY 600 - 512 = 88 bits = 2x32-bit (reusing fe_mac_mod_n's sparse-N
 *        FIFO reduction step for 0 extra bytes!) + 1x24-bit pass (~950 cyc total!).
 *      - Zero SRAM for (r, d, z) during SafeGCD (kept in hardware FIFOs x17/x18/x19!).
 *   2. Phase B: 2x FIFO-Resident 4-Mul Sparse-N CIOS fe_mac_mod_n (0 muls on N[4..7]=[-1,-1,0,-1]!):
 *      - T[0..7] lives 100% in FIFO0 (x16) with snez carry trick!
 *      - U = (z + r * d) * R_n^{-1} mod N  (handles arbitrary 256-bit z in [0, 2^256)!)
 *      - s = (k^{-1} * R_n^2) * U * R_n^{-1} = k^{-1} * (z + r * d) mod N!
 *
 * Stack layout (240 B main frame + 16 B SafeGCD callee = 256 B peak! Reuses dead 0..31(sp) for sg_finalize_n scratch!):
 *   Phase A (240 B frame):
 *       0..35(sp):  f_buf0 (9w)    36..71(sp):  f_buf1 (9w)    72..107(sp): g_buf (9w)
 *     108..139(sp): d_buf0 (8w)   140..171(sp): d_buf1 (8w)   172..203(sp): e_buf (8w)
 *     204(sp): m    208(sp): f_sel  212(sp): d_sel  216(sp): q  220(sp): r_sg
 *     224(sp): rem/d_ptr  228(sp): batch  232(sp): start_cycle  236(sp): unused
 *   Phase B (sp += 96 -> 144 B frame + 16 B fe_mac_mod_n = 160 B << 256 B peak):
 *       0..31(sp): r   32..63(sp): d/U/s   64..95(sp): z   96..127(sp): k_inv_R2   136(sp): start_cycle
 */

#ifndef NO_DIVSTEPS_UNROLL15
#define DIVSTEPS_UNROLL15
#endif
#ifndef NO_DE_MAC8_UNROLL
#define DE_MAC8_UNROLL
#endif
#define SAFEGCD_SELECTIVE
#define NEED_SAFEGCD_DIVSTEPS
#define NEED_SAFEGCD_FG
#define NEED_SAFEGCD_FG_PAIR
#define NEED_SAFEGCD_DE_N
#define NEED_SAFEGCD_FINALIZE_N

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "p256_safegcd_fast_blep.inc"

/* ============================================================================
 * E15 CT Growing-Limb Unreduced Update: ct_de_unred(a0=out[n+1], a1=d[n], a2=e[n], s0=u, s1=v, t1=n)
 *   100% CT signed (n+1)-limb out = u*d + v*e (in-place safe, 0 modular folds!).
 * ============================================================================ */
    .balign 4
ct_de_unred:
    .option rvc
    li      t0, 0
    addi    t1, t1, -1
    beqz    t1, .Ldu_last
    .balign 4
.Ldu_lp:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    .option norvc
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    .option rvc
    add     a5, a5, a3
    add     gp, gp, tp
    .option norvc
    sltu    a3, a5, a3
    .option rvc
    add     a5, a5, t0
    sw      a5, 0(a0)
    .option norvc
    sltu    a4, a5, t0
    srai    t0, t0, 31
    .option rvc
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    .option norvc
    addi    t1, t1, -1
    bnez    t1, .Ldu_lp
    .option rvc
.Ldu_last:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    .option norvc
    mul     a5, s0, a3
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    .option rvc
    add     a5, a5, a3
    add     gp, gp, tp
    .option norvc
    sltu    a3, a5, a3
    .option rvc
    add     a5, a5, t0
    sw      a5, 0(a0)
    .option norvc
    sltu    a4, a5, t0
    srai    t0, t0, 31
    .option rvc
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    sw      t0, 4(a0)
    ret

/* ============================================================================
 * ct_promote_n(a0 = buf[8]): branchless CT signed 8-limb (|x| <= 2^240 < N) -> [0, N)
 * ============================================================================ */
    .balign 4
ct_promote_n:
    .option rvc
    lw      a3, 28(a0)
    .option norvc
    srai    t0, a3, 31
    lui     a1, %hi(.Ln_tbl)
    addi    a1, a1, %lo(.Ln_tbl)
    .option rvc
    li      t1, 0
    li      t2, 8
1:  lw      a3, 0(a0)
    lw      a4, 0(a1)
    .option norvc
    and     a4, a4, t0
    .option rvc
    add     a4, a4, t1
    .option norvc
    sltu    a5, a4, t1
    .option rvc
    add     a3, a3, a4
    sw      a3, 0(a0)
    .option norvc
    sltu    t1, a3, a4
    .option rvc
    add     t1, t1, a5
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    t2, t2, -1
    bnez    t2, 1b
    ret

/* ============================================================================
 * Shared 1-Step FIFO Sparse-N Montgomery Reduction:
 *   .Lmn_red_1step (called via `jal t2, .Lmn_red_1step`):
 *   In:  x16 = T[0..7], x27 = T[8], a0 = T[9] in {0, 1}, a4 = n0inv (0xee00bc4f)
 *   Out: x16 = ((T + m*N) >> 32)[0..7], x27 = new T[8] in {0, 1}
 * ============================================================================ */
    .balign 4
.Lmn_red_1step:
    .option rvc
    mv      a3, x16             /* T[0] */
    .option norvc
    mul     s0, a3, a4          /* s0 = m = T[0] * n0inv */
    lui     a2, %hi(.Ln_tbl)
    addi    a2, a2, %lo(.Ln_tbl)
    lw      a5, 0(a2)           /* N[0] */
    mulhu   t0, s0, a5
    snez    tp, a3
    .option rvc
    add     t0, t0, tp

    /* j = 1, 2, 3: 3x unrolled (0 loop overhead!) */
    .irp noff, 4, 8, 12
    lw      a3, \noff(a2)
    .option norvc
    mul     a5, s0, a3
    mulhu   s1, s0, a3
    add     gp, a5, x16
    sltu    tp, gp, a5
    .option rvc
    add     gp, gp, t0
    mv      x16, gp
    .option norvc
    sltu    a3, gp, t0
    .option rvc
    add     t0, s1, tp
    add     t0, t0, a3
    .endr

    /* Sparse j = 4..8 (0 muls!): N_hi = 2^256 - 2^224 + 2^192 - 2^128 */
    .option norvc
    add     gp, t0, x16
    sltu    a3, gp, t0
    sltu    a5, gp, s0
    sub     gp, gp, s0
    .option rvc
    mv      x16, gp
    .option norvc
    sub     t0, a3, a5          /* j = 4: cs in {-1, 0, 1} */

    add     gp, t0, x16
    srai    a3, t0, 31
    sltu    a5, gp, t0
    .option rvc
    mv      x16, gp
    add     t0, a3, a5          /* j = 5 */

    .option norvc
    add     gp, t0, x16
    srai    a3, t0, 31
    sltu    a5, gp, t0
    .option rvc
    add     t0, a3, a5
    add     gp, gp, s0
    .option norvc
    sltu    a5, gp, s0
    .option rvc
    mv      x16, gp
    add     t0, t0, a5          /* j = 6 */

    .option norvc
    add     gp, t0, x16
    srai    a3, t0, 31
    sltu    a5, gp, t0
    .option rvc
    add     t0, a3, a5
    .option norvc
    sltu    a5, gp, s0
    sub     gp, gp, s0
    .option rvc
    mv      x16, gp
    .option norvc
    sub     t0, t0, a5          /* j = 7 */

    srai    a3, t0, 31
    .option rvc
    add     x27, x27, t0
    .option norvc
    sltu    a5, x27, t0
    .option rvc
    add     t0, a3, a5
    add     x27, x27, s0
    .option norvc
    sltu    a5, x27, s0
    .option rvc
    mv      x16, x27
    add     t0, t0, a5
    add     x27, a0, t0         /* j = 8 */
    jr      t2

/* ============================================================================
 * mul_inv2_88_n(a0 = in[8], a1 = out[8]): out = in * 2^{-88} mod P256_N in [0, N)!
 *   Writes directly to final destination a1 (eliminating post-copy loop in main!).
 * ============================================================================ */
    .balign 4
mul_inv2_88_n:
    .option rvc
    li      t1, 8
1:  lw      a3, 0(a0)
    mv      x16, a3
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, 1b

    .option norvc
    lui     a4, 0xee00c
    addi    a4, a4, -0x3b1      /* n0inv = 0xee00bc4f */
    .option rvc
    li      x27, 0
    li      a0, 0
    jal     t2, .Lmn_red_1step  /* * 2^{-32} mod N */
    li      a0, 0
    jal     t2, .Lmn_red_1step  /* * 2^{-64} mod N */

    /* Final 24-bit pass directly popping from x16 -> writing to 0..28(a1)! */
    mv      a3, x16
    .option norvc
    mul     s0, a3, a4
    slli    s0, s0, 8
    srli    s0, s0, 8
    lui     a2, %hi(.Ln_tbl)
    addi    a2, a2, %lo(.Ln_tbl)
    lw      a5, 0(a2)
    mul     s1, s0, a5
    mulhu   t0, s0, a5
    add     x26, a3, s1
    sltu    a5, x26, s1
    .option rvc
    add     t0, t0, a5
    addi    a2, a2, 4
    li      t1, 7
.Lm24_lp:
    lw      a5, 0(a2)
    .option norvc
    mul     s1, s0, a5
    mulhu   a5, s0, a5
    add     a3, s1, x16
    sltu    gp, a3, s1
    .option rvc
    add     a3, a3, t0
    .option norvc
    sltu    t0, a3, t0
    .option rvc
    add     t0, t0, a5
    add     t0, t0, gp
    .option norvc
    srli    x26, x26, 24
    slli    a5, a3, 8
    or      x26, x26, a5
    .option rvc
    sw      x26, 0(a1)
    mv      x26, a3
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t1, t1, -1
    bnez    t1, .Lm24_lp
    .option norvc
    srli    x26, x26, 24
    slli    a5, t0, 8
    or      x26, x26, a5
    .option rvc
    sw      x26, 0(a1)
    ret

/* ============================================================================
 * FIFO-Resident 4-Mul Sparse-N CIOS fe_mac_mod_n(a0=out, a1=a, a2=b, a3=z_ptr_or_0)
 * ============================================================================ */
    .balign 4
fe_mac_mod_n:
    .option rvc
    addi    sp, sp, -16
    sw      a0,  0(sp)
    sw      a2,  4(sp)
    sw      ra,  8(sp)
    li      t1, 8
.Lmn_init:
    li      a5, 0
    beqz    a3, 1f
    lw      a5, 0(a3)
    addi    a3, a3, 4
1:  mv      x16, a5
    addi    t1, t1, -1
    bnez    t1, .Lmn_init

    .option norvc
    lui     a4, 0xee00c
    addi    a4, a4, -0x3b1
    li      x27, 0
    li      x26, 8
    .option rvc
    .balign 4
.Lmn_outer:
    lw      s0, 0(a1)
    lw      a2, 4(sp)
    li      t0, 0
    li      t1, 8
.Lmn_mul_b:
    lw      a5, 0(a2)
    .option norvc
    mul     s1, s0, a5
    mulhu   a5, s0, a5
    add     gp, s1, x16
    sltu    tp, gp, s1
    .option rvc
    add     gp, gp, t0
    mv      x16, gp
    .option norvc
    sltu    s1, gp, t0
    .option rvc
    add     t0, a5, tp
    add     t0, t0, s1
    addi    a2, a2, 4
    addi    t1, t1, -1
    bnez    t1, .Lmn_mul_b

    add     x27, x27, t0
    .option norvc
    sltu    a0, x27, t0
    .option rvc
    jal     t2, .Lmn_red_1step
    addi    a1, a1, 4
    .option norvc
    addi    x26, x26, -1
    bnez    x26, .Lmn_outer

    .option rvc
    lw      a0, 0(sp)
    .option norvc
    lui     a2, %hi(.Ln_tbl)
    addi    a2, a2, %lo(.Ln_tbl)
    .option rvc
    li      t0, 0
    li      t1, 8
.Lmn_sub:
    mv      a3, x16
    mv      x17, a3
    lw      a5, 0(a2)
    .option norvc
    sltu    s0, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a5
    sub     a3, a3, a5
    .option rvc
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    t1, t1, -1
    bnez    t1, .Lmn_sub

    .option norvc
    sub     t0, x27, t0
    srai    t0, t0, 31
    .option rvc
    lw      a0, 0(sp)
    li      t1, 8
.Lmn_sel:
    lw      a3, 0(a0)
    mv      a5, x17
    .option norvc
    xor     a5, a5, a3
    and     a5, a5, t0
    xor     a3, a3, a5
    .option rvc
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Lmn_sel

    lw      a0, 0(sp)
    lw      ra, 8(sp)
    addi    sp, sp, 16
    ret

/* ============================================================================
 * Main: Phase A (E15 600-step CT Dyn-DE SafeGCD mod N) + Phase B (2x Sparse-N CIOS)
 * ============================================================================ */
    .balign 4
main:
    .option rvc
    addi    sp, sp, -240

    /* Pop k (8w) <- x16 -> g_buf (72..103(sp)) and init f_buf0 (0..31(sp)) = P256_N in 1 loop! */
    .option norvc
    lui     a1, %hi(.Ln_tbl)
    addi    a1, a1, %lo(.Ln_tbl)
    .option rvc
    mv      a0, sp
    li      a2, 8
1:  lw      a3, 0(a1); sw a3, 0(a0)
    mv      a3, x16;   sw a3, 72(a0)
    addi    a0, a0, 4; addi a1, a1, 4; addi a2, a2, -1
    bnez    a2, 1b
    sw      zero, 32(sp)
    sw      zero, 104(sp)

    mv      a3, x31
    sw      a3, 232(sp)         /* start_cycle */

    li      a3, -1
    sw      a3, 204(sp)         /* m = -1 */
    sw      zero, 208(sp)       /* f_sel = 0 */
    sw      zero, 212(sp)       /* d_sel = 0 */
    li      a3, 20
    sw      a3, 224(sp)         /* rem = 20 */
    sw      zero, 228(sp)       /* batch = 0 */

.Lsg_loop:
    lw      a0, 204(sp)
    lw      a3, 208(sp)
    add     a1, sp, a3
    lw      a1, 0(a1)
    lw      a2, 72(sp)
    jal     ra, divsteps_n
    sw      a0, 204(sp)
    sw      t0, 216(sp)
    sw      t1, 220(sp)

    lw      a3, 224(sp)
    addi    a3, a3, -1
    sw      a3, 224(sp)
    beqz    a3, .Lsg_last

    srli    t1, a3, 1
    addi    t1, t1, 3
    li      a4, 8
    blt     t1, a4, 1f
    li      t1, 8
1:
    lw      x26, 216(sp)
    lw      x27, 220(sp)
    lw      a3, 208(sp)
    add     a1, sp, a3
    xori    a4, a3, 36
    add     a0, sp, a4
    addi    a2, sp, 72
    jal     ra, sg_update_fg_pair

    /* Precompute d_cur (a1), d_nxt (a0), e_buf (a2) ONCE for all 3 branches! */
    lw      a5, 228(sp)
    addi    a5, a5, 1
    sw      a5, 228(sp)
    lw      a3, 212(sp)
    addi    a1, sp, 108
    add     a1, a1, a3
    xori    a4, a3, 32
    addi    a0, sp, 108
    add     a0, a0, a4
    addi    a2, sp, 172

    li      a4, 1
    bne     a5, a4, .Lsg_not_b1
    sw      s1, 0(a0)
    lw      a4, 220(sp)
    sw      a4, 172(sp)
    j       .Lsg_flip

.Lsg_not_b1:
    li      a4, 8
    bgt     a5, a4, .Lsg_mod_de

    addi    t1, a5, -1
    jal     ra, ct_de_unred
    lw      s0, 216(sp)
    lw      s1, 220(sp)
    lw      a5, 228(sp)
    addi    t1, a5, -1
    lw      a3, 212(sp)
    addi    a1, sp, 108
    add     a1, a1, a3
    addi    a0, sp, 172
    mv      a2, a0
    jal     ra, ct_de_unred

    lw      a5, 228(sp)
    li      a4, 8
    bne     a5, a4, .Lsg_flip
    lw      a3, 212(sp)
    xori    a4, a3, 32
    addi    a0, sp, 108
    add     a0, a0, a4
    jal     ra, ct_promote_n
    addi    a0, sp, 172
    jal     ra, ct_promote_n
    j       .Lsg_flip

.Lsg_mod_de:
    jal     ra, sg_update_de_n
    lw      s0, 216(sp)
    lw      s1, 220(sp)
    lw      a3, 212(sp)
    addi    a1, sp, 108
    add     a1, a1, a3
    addi    a0, sp, 172
    mv      a2, a0
    jal     ra, sg_update_de_n

.Lsg_flip:
    lw      a3, 208(sp)
    xori    a3, a3, 36
    sw      a3, 208(sp)
    lw      a3, 212(sp)
    xori    a3, a3, 32
    sw      a3, 212(sp)
    j       .Lsg_loop

.Lsg_last:
    lw      a3, 208(sp)
    add     a1, sp, a3
    xori    a4, a3, 36
    add     a0, sp, a4
    addi    a2, sp, 72
    li      t1, 2
    jal     ra, sg_update_fg
    sw      a5, 216(sp)

    lw      a3, 212(sp)
    addi    a1, sp, 108
    add     a1, a1, a3
    xori    a4, a3, 32
    addi    a0, sp, 108
    add     a0, a0, a4
    sw      a0, 224(sp)         /* d_final_ptr */
    addi    a2, sp, 172
    jal     ra, sg_update_de_n

    /* Reuse dead 0..31(sp) as sg_finalize_n scratch32! */
    lw      a0, 224(sp)
    lw      a1, 216(sp)
    mv      a2, sp
    jal     ra, sg_finalize_n   /* 0..28(a0) = k^{-1} * 2^{600} mod N in [0, N)! */

    /* Multiply by 2^{-88} mod N directly into 192..223(sp) (= 96..127(sp) after sp += 96!) */
    lw      a0, 224(sp)
    addi    a1, sp, 192
    jal     ra, mul_inv2_88_n

    /* Shrink sp += 96 -> 144 B frame (+16 B fe_mac_mod_n = 160 B << 256 B peak!)
     *   0..31=r, 32..63=d/U/s, 64..95=z, 96..127=k_inv_R2, 136=start_cycle! */
    addi    sp, sp, 96

    mv      a0, sp
    li      a1, 8
1:  mv      a3, x17; sw a3,  0(a0)
    mv      a3, x18; sw a3, 32(a0)
    mv      a3, x19; sw a3, 64(a0)
    addi    a0, a0, 4; addi a1, a1, -1
    bnez    a1, 1b

    /* U = (z + r * d) * R_n^{-1} mod N -> 32(sp) */
    addi    a0, sp, 32
    mv      a1, sp
    addi    a2, sp, 32
    addi    a3, sp, 64
    jal     ra, fe_mac_mod_n

    /* s = (k^{-1} * R_n^2) * U * R_n^{-1} mod N -> 32(sp) */
    addi    a0, sp, 32
    addi    a1, sp, 96
    addi    a2, sp, 32
    li      a3, 0
    jal     ra, fe_mac_mod_n

    /* Sample end x31 BEFORE pushing outputs -> 0-cyc CT delta! */
    mv      a3, x31
    lw      a4, 136(sp)
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    addi    a0, sp, 32
    li      a1, 8
1:  lw      a4, 0(a0); mv x18, a4
    addi    a0, a0, 4; addi a1, a1, -1
    bnez    a1, 1b
    mv      x19, a3

    addi    sp, sp, 144
    .hword  0x0000
