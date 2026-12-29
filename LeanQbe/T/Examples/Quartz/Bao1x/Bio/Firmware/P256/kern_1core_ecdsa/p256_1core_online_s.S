/*
 * 1-Core Constant-Time P-256 Online-Only ECDSA Finalization:
 *   s = k^{-1} * (z + r * d) mod P256_N
 *
 * Protocol:
 *   Inputs:  r (8w LE) <- FIFO0 (x16)
 *            d (8w LE) <- FIFO1 (x17)
 *            z (8w LE) <- FIFO2 (x18)
 *            k_inv (8w LE) <- FIFO3 (x19)
 *   Outputs: s (8w LE) -> FIFO2 (x18)
 *            x31 cycles (1w) -> FIFO3 (x19)
 *            trap (.hword 0x0000)
 *
 * Optimizations:
 *   - 0-mis32 shared 4-limb rotating sliding-window MAC kernels (p1_4x / p2_4x)
 *   - Shift-free 16-mul sparse Barrett mod P256_N:
 *       mu_N = 2^256 + 2^224 - 2^160 - 2^128 + mu_lo (4 non-trivial limbs)
 *       N    = 2^256 - 2^224 + 2^192 - 2^128 + N_lo  (4 non-trivial limbs)
 *       q    = ((H<<128) + (H<<96) - (H<<32) - H + H[4..7]*mu_lo) >> 128
 *       Proven strict bound: 0 <= T - q*N < 2.664*N < 3*N (2x in-register csub_N_9)
 *   - Handles arbitrary 256-bit z in [0, 2^256) with zero pre-reduction!
 *   - 0 std errata, 0 ext errata, 0 OOB, 0-cycle CT delta.
 *
 * Stack layout (304 B):
 *     0..63(sp):  T[0..15] (64 B, 512-bit product)
 *    64..111(sp): M[0..7] / P[0..8] (36 B used)
 *   112..143(sp): q[0..7] (32 B)
 *   144..175(sp): d[0..7] / U[0..7] (32 B)
 *   176..207(sp): r[0..7] (32 B)
 *   208..239(sp): k_inv[0..7] (32 B)
 *   240..271(sp): tmp[0..7] (32 B, csub_N scratch)
 *   288(sp):      start_cycle (4 B)
 *   292(sp):      saved_ra (4 B)
 *   296(sp):      saved_a / saved_out (4 B)
 *   300(sp):      saved_b (4 B)
 */

#define NEED_CONST_N_LO4
#define NEED_CONST_MUN_LO4

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* === 0-mis32 4-limb rotating sliding-window MAC macros (uses a1 for carry; preserves ra!) === */
.macro WMAC0_R ai, w_dst, c_out
    mul     a3, \ai, x27
    mulhu   a4, \ai, x27
    .option norvc
    add     \w_dst, \w_dst, a3
    .option rvc
    sltu    a5, \w_dst, a3
    add     \c_out, a4, a5
.endm

.macro WMAC_R ai, w_dst, c_in, c_out
    mul     a3, \ai, x27
    mulhu   a4, \ai, x27
    .option norvc
    add     \w_dst, \w_dst, a3
    .option rvc
    sltu    a5, \w_dst, a3
    .option norvc
    add     \w_dst, \w_dst, \c_in
    .option rvc
    sltu    a3, \w_dst, \c_in
    add     \c_out, a4, a5
    .option norvc
    add     \c_out, \c_out, a3
    .option rvc
.endm

.macro P1_STEP j, w0, w1, w2, w3
    lw      x27, (\j*4)(a2)
    WMAC0_R s0, \w0, a1
    .option norvc
    sw      \w0, (\j*4)(a0)
    .option rvc
    WMAC_R  s1, \w1, a1, a1
    WMAC_R  gp, \w2, a1, a1
    WMAC_R  tp, \w3, a1, \w0
.endm

.macro P2_STEP j, w0, w1, w2, w3
    lw      x27, (\j*4)(a2)
    .option norvc
    lw      a1, (\j*4)(a0)
    .option rvc
    WMAC_R  s0, \w0, a1, a1
    .option norvc
    sw      \w0, (\j*4)(a0)
    .option rvc
    WMAC_R  s1, \w1, a1, a1
    WMAC_R  gp, \w2, a1, a1
    WMAC_R  tp, \w3, a1, \w0
.endm

/* Signed 64-bit accumulator (s1:s0) helper macros */
.macro SACC_INIT
    srai    s1, s0, 31
.endm

.macro SACC_ADD reg
    add     s0, s0, \reg
    sltu    a3, s0, \reg
    add     s1, s1, a3
.endm

.macro SACC_SUB reg
    sltu    a3, s0, \reg
    sub     s0, s0, \reg
    sub     s1, s1, a3
.endm

/* Shared 0-mis32 4-limb sliding-window step blocks (advance a0+=16, a2+=16) */
    .balign 4
p1_4x:
    P1_STEP 0, t0, t1, t2, x26
    P1_STEP 1, t1, t2, x26, t0
    P1_STEP 2, t2, x26, t0, t1
    P1_STEP 3, x26, t0, t1, t2
    .option norvc
    addi    a0, a0, 16
    addi    a2, a2, 16
    ret
    .option rvc

    .balign 4
p2_4x:
    P2_STEP 0, t0, t1, t2, x26
    P2_STEP 1, t1, t2, x26, t0
    P2_STEP 2, t2, x26, t0, t1
    P2_STEP 3, x26, t0, t1, t2
    .option norvc
    addi    a0, a0, 16
    addi    a2, a2, 16
    ret
    .option rvc

/* mul_8x8_mac(a1=a, a2=b, a4=mode: 0=T_is_zero, 1=T_has_z) -> T[0..15] at 0..63(sp) */
    .balign 4
mul_8x8_mac:
    .option norvc
    sw      ra, 292(sp)
    sw      a1, 296(sp)
    sw      a2, 300(sp)
    mv      a0, sp
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    bnez    a4, .Lm_p1_mac
    jal     ra, p1_4x
    jal     ra, p1_4x
    j       .Lm_p1_end
.Lm_p1_mac:
    jal     ra, p2_4x
    jal     ra, p2_4x
.Lm_p1_end:
    sw      t0,  0(a0)
    sw      t1,  4(a0)
    sw      t2,  8(a0)
    sw      x26, 12(a0)

    /* Pass 2: T[4..15] += a[4..7] * b[0..7] */
    lw      a1, 296(sp)
    lw      a2, 300(sp)
    .option rvc
    lw      s0, 16(a1)          /* 2B */
    lw      s1, 20(a1)          /* 2B c.lw avoids BUG2 on off=20! */
    .option norvc
    lw      gp, 24(a1)
    lw      tp, 28(a1)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a0, sp, 16
    jal     ra, p2_4x
    jal     ra, p2_4x
    sw      t0,  0(a0)
    sw      t1,  4(a0)
    sw      t2,  8(a0)
    sw      x26, 12(a0)
    lw      ra, 292(sp)
    .option rvc
    ret

/* === In-register 9-limb conditional subtract N: (t0,t1,t2,s0,s1,gp,tp,x26; a5=rem[8]) ===
 * Inputs: a1 = tmp (240(sp)), a2 = const_N_lo4
 */
.macro CSUB_N_MEM idx, sreg
    lw      a4, (\idx*4)(a2)
    sltu    a3, \sreg, a4
    sub     a0, \sreg, a4
    sltu    a4, a0, x27
    sub     a0, a0, x27
    add     x27, a3, a4
    sw      a0, (\idx*4)(a1)
.endm

.macro CSUB_N_FF idx, sreg
    li      a4, -1
    sltu    a3, \sreg, a4
    sub     a0, \sreg, a4
    sltu    a4, a0, x27
    sub     a0, a0, x27
    add     x27, a3, a4
    sw      a0, (\idx*4)(a1)
.endm

.macro CSUB_N_ZERO idx, sreg
    sltu    a4, \sreg, x27
    sub     a0, \sreg, x27
    mv      x27, a4
    sw      a0, (\idx*4)(a1)
.endm

.macro CSEL_N_REG idx, sreg
.if \idx == 5
    .option rvc
    lw      a4, 20(a1)          /* 2B c.lw avoids BUG2 on off=20! */
    c.nop
    .option norvc
.else
    lw      a4, (\idx*4)(a1)
.endif
    xor     a4, a4, \sreg
    and     a4, a4, x27
    xor     \sreg, \sreg, a4
.endm

    .balign 4
    .option norvc
csub_N_9:
    lw      a4, 0(a2)
    sltu    x27, t0, a4
    sub     a0, t0, a4
    sw      a0, 0(a1)
    CSUB_N_MEM  1, t1
    CSUB_N_MEM  2, t2
    CSUB_N_MEM  3, s0
    CSUB_N_FF   4, s1
    CSUB_N_FF   5, gp
    CSUB_N_ZERO 6, tp
    CSUB_N_FF   7, x26
    sub     a0, a5, x27
    srai    x27, a0, 31
    not     x27, x27
    xor     a0, a0, a5
    and     a0, a0, x27
    xor     a5, a5, a0
    CSEL_N_REG 0, t0
    CSEL_N_REG 1, t1
    CSEL_N_REG 2, t2
    CSEL_N_REG 3, s0
    CSEL_N_REG 4, s1
    CSEL_N_REG 5, gp
    CSEL_N_REG 6, tp
    CSEL_N_REG 7, x26
    ret
    .option rvc

/* === barrett_mod_n(a0 = out_ptr): reduces 0..63(sp) (T[0..15]) mod P256_N -> 0..28(a0) === */
    .balign 4
barrett_mod_n:
    .option norvc
    sw      ra, 292(sp)
    sw      a0, 296(sp)

    /* 1. M[0..7] = T[12..15] * mu_lo[0..3] -> 64..95(sp) (16 muls via p1_4x!) */
    lui     a1, %hi(const_muN_lo4)
    addi    a1, a1, %lo(const_muN_lo4)
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a0, sp, 64
    addi    a2, sp, 48          /* T[12..15] */
    jal     ra, p1_4x
    sw      t0, 80(sp)          /* M[4] */
    sw      t1, 84(sp)          /* M[5] */
    sw      t2, 88(sp)          /* M[6] */
    sw      x26, 92(sp)         /* M[7] */

    /* 2. q[0..7] = ((H<<128) + (H<<96) - (H<<32) - H + M) >> 128 -> 112..143(sp) */
    addi    a1, sp, 32          /* H ptr */
    addi    a2, sp, 64          /* M ptr */
    addi    a0, sp, 112         /* q ptr */
    /* k = 0: M[0] - H[0] */
    lw      s0, 0(a2)
    li      s1, 0
    lw      t0, 0(a1)           /* H[0] */
    SACC_SUB t0
    mv      s0, s1
    SACC_INIT
    /* k = 1: M[1] - H[1] - H[0] */
    lw      a4, 4(a2)
    SACC_ADD a4
    lw      t1, 4(a1)           /* H[1] */
    SACC_SUB t1
    SACC_SUB t0
    mv      s0, s1
    SACC_INIT
    /* k = 2: M[2] - H[2] - H[1] */
    lw      a4, 8(a2)
    SACC_ADD a4
    lw      t2, 8(a1)           /* H[2] */
    SACC_SUB t2
    SACC_SUB t1
    mv      s0, s1
    SACC_INIT
    /* k = 3: M[3] - H[3] - H[2] + H[0] */
    lw      a4, 12(a2)
    SACC_ADD a4
    lw      gp, 12(a1)          /* H[3] */
    SACC_SUB gp
    SACC_SUB t2
    SACC_ADD t0
    mv      s0, s1
    SACC_INIT
    /* k = 4 (q[0]): M[4] + H[0] + H[1] - H[4] - H[3] + c */
    lw      a4, 16(a2)
    SACC_ADD a4
    SACC_ADD t0
    SACC_ADD t1
    lw      tp, 16(a1)          /* H[4] */
    SACC_SUB tp
    SACC_SUB gp
    sw      s0, 0(a0)
    mv      s0, s1
    SACC_INIT
    /* k = 5 (q[1]): M[5] + H[1] + H[2] - H[5] - H[4] + c */
    .option rvc
    lw      a4, 20(a2)          /* 2B c.lw avoids BUG2 on off=20 */
    lw      a5, 20(a1)          /* 2B c.lw avoids BUG2 on off=20 */
    mv      x26, a5             /* 2B */
    c.nop                       /* 2B -> 0-mis32 */
    .option norvc
    SACC_ADD a4
    SACC_ADD t1
    SACC_ADD t2
    SACC_SUB x26
    SACC_SUB tp
    sw      s0, 4(a0)
    mv      s0, s1
    SACC_INIT
    /* k = 6 (q[2]): M[6] + H[2] + H[3] - H[6] - H[5] + c */
    lw      a4, 24(a2)
    SACC_ADD a4
    SACC_ADD t2
    SACC_ADD gp
    lw      x27, 24(a1)         /* H[6] */
    SACC_SUB x27
    SACC_SUB x26
    sw      s0, 8(a0)
    mv      s0, s1
    SACC_INIT
    /* k = 7 (q[3]): M[7] + H[3] + H[4] - H[7] - H[6] + c */
    lw      a4, 28(a2)
    SACC_ADD a4
    SACC_ADD gp
    SACC_ADD tp
    lw      t0, 28(a1)          /* H[7] */
    SACC_SUB t0
    SACC_SUB x27
    sw      s0, 12(a0)
    mv      s0, s1
    SACC_INIT
    /* k = 8 (q[4]): H[4] + H[5] - H[7] + c */
    SACC_ADD tp
    SACC_ADD x26
    SACC_SUB t0
    sw      s0, 16(a0)
    mv      s0, s1
    SACC_INIT
    /* k = 9 (q[5]): H[5] + H[6] + c */
    SACC_ADD x26
    SACC_ADD x27
    sw      s0, 20(a0)
    mv      s0, s1
    SACC_INIT
    /* k = 10 (q[6]): H[6] + H[7] + c */
    SACC_ADD x27
    SACC_ADD t0
    sw      s0, 24(a0)
    mv      s0, s1
    SACC_INIT
    /* k = 11 (q[7]): H[7] + c */
    SACC_ADD t0
    sw      s0, 28(a0)

    /* 3. P_lo[0..8] = (q[0..7] * N_lo[0..3]) mod 2^288 -> 64..95(sp) + P[8] in a5! */
    lui     a1, %hi(const_N_lo4)
    addi    a1, a1, %lo(const_N_lo4)
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a0, sp, 64          /* P_lo ptr */
    addi    a2, sp, 112         /* q ptr */
    jal     ra, p1_4x           /* j = 0..3 -> P[0..3], a0=sp+80, a2=sp+128 */
    /* j = 4: q[4] at 0(a2) -> P[4] at 0(a0) */
    P1_STEP 0, t0, t1, t2, x26
    /* j = 5: q[5] at 4(a2) -> P[5] at 4(a0), update t2(P6), x26(P7), t0(P8, lo-only!) */
    lw      x27, 4(a2)
    WMAC0_R s0, t1, a1
    .option norvc
    sw      t1, 4(a0)           /* P[5] */
    .option rvc
    WMAC_R  s1, t2, a1, a1
    WMAC_R  gp, x26, a1, a1
    .option norvc
    mul     a3, tp, x27
    add     t0, t0, a3
    add     t0, t0, a1
    /* j = 6: q[6] at 8(a2) -> P[6] at 8(a0), update x26(P7), t0(P8, lo-only!) */
    lw      x27, 8(a2)
    WMAC0_R s0, t2, a1
    .option norvc
    sw      t2, 8(a0)           /* P[6] */
    .option rvc
    WMAC_R  s1, x26, a1, a1
    .option norvc
    mul     a3, gp, x27
    add     t0, t0, a3
    add     t0, t0, a1
    /* j = 7: q[7] at 12(a2) -> P[7] at 12(a0), update t0(P8, lo-only!) */
    lw      x27, 12(a2)
    WMAC0_R s0, x26, a1
    .option norvc
    sw      x26, 12(a0)         /* P[7] */
    mul     a3, s1, x27
    add     t0, t0, a3
    add     a5, t0, a1          /* P[8] in a5! */

    /* 4. Fused rem[0..8] = (T[0..8] - P_lo[0..8] + (q<<128) - (q<<192) + (q<<224) - (q<<256)) mod 2^288 */
    lw      a3,  0(sp)
    lw      a4, 64(sp)
    sltu    s1, a3, a4
    sub     t0, a3, a4
    .irp idx, 1, 2
    lw      a3, (\idx*4)(sp)
    lw      a4, (64+\idx*4)(sp)
    sltu    gp, a3, a4
    sub     a3, a3, a4
    sltu    tp, a3, s1
    .if \idx == 1
    sub     t1, a3, s1
    .else
    sub     t2, a3, s1
    .endif
    add     s1, gp, tp
    .endr
    lw      a3, 12(sp)
    lw      a4, 76(sp)
    sltu    gp, a3, a4
    sub     a3, a3, a4
    sltu    tp, a3, s1
    sub     x27, a3, s1         /* rem[3] */
    add     s1, gp, tp
    neg     s0, s1
    SACC_INIT

    addi    a1, sp, 112         /* q ptr */
    addi    a2, sp, 64          /* P_lo ptr */
    /* rem[4] = T[4] - P[4] + q[0] + c */
    lw      a4, 16(sp)
    SACC_ADD a4
    lw      a4, 16(a2)
    SACC_SUB a4
    lw      gp, 0(a1)           /* q[0] */
    SACC_ADD gp
    sw      s0, 256(sp)
    mv      s0, s1
    SACC_INIT
    /* rem[5] = T[5] - P[5] + q[1] + c */
    .option rvc
    lw      a4, 20(sp)          /* 2B c.lwsp avoids BUG2 */
    lw      a3, 20(a2)          /* 2B c.lw avoids BUG2 */
    mv      tp, a3              /* 2B */
    c.nop                       /* 2B -> 0-mis32 */
    .option norvc
    SACC_ADD a4
    SACC_SUB tp
    lw      x26, 4(a1)          /* q[1] */
    SACC_ADD x26
    sw      s0, 260(sp)
    mv      s0, s1
    SACC_INIT
    /* rem[6] = T[6] - P[6] + q[2] - q[0] + c */
    lw      a4, 24(sp)
    SACC_ADD a4
    lw      a4, 24(a2)
    SACC_SUB a4
    lw      tp, 8(a1)           /* q[2] */
    SACC_ADD tp
    SACC_SUB gp
    sw      s0, 264(sp)
    mv      s0, s1
    SACC_INIT
    /* rem[7] = T[7] - P[7] + q[3] - q[1] + q[0] + c */
    lw      a4, 28(sp)
    SACC_ADD a4
    lw      a4, 28(a2)
    SACC_SUB a4
    lw      a4, 12(a1)          /* q[3] */
    SACC_ADD a4
    SACC_SUB x26
    SACC_ADD gp
    sw      s0, 268(sp)
    mv      s0, s1
    SACC_INIT
    /* rem[8] = T[8] - P[8](in a5) + q[4] - q[2] + q[1] - q[0] + c */
    lw      a4, 32(sp)
    SACC_ADD a4
    SACC_SUB a5
    lw      a4, 16(a1)          /* q[4] */
    SACC_ADD a4
    SACC_SUB tp
    SACC_ADD x26
    SACC_SUB gp
    mv      a5, s0

    mv      s0, x27
    lw      s1, 256(sp)
    lw      gp, 260(sp)
    lw      tp, 264(sp)
    lw      x26, 268(sp)

    /* 5. Two in-register constant-time conditional subtractions of N */
    addi    a1, sp, 240
    lui     a2, %hi(const_N_lo4)
    addi    a2, a2, %lo(const_N_lo4)
    jal     ra, csub_N_9
    jal     ra, csub_N_9

    lw      a0, 296(sp)
    sw      t0,  0(a0)
    sw      t1,  4(a0)
    sw      t2,  8(a0)
    sw      s0, 12(a0)
    sw      s1, 16(a0)
    sw      gp, 20(a0)
    sw      tp, 24(a0)
    sw      x26, 28(a0)
    lw      ra, 292(sp)
    .option rvc
    ret

/* === Main (0-mis32!) === */
    .balign 4
    .option norvc
main:
    addi    sp, sp, -304
    mv      a0, sp
    li      a1, 8
.Lpop_in:
    mv      a3, x16
    sw      a3, 176(a0)         /* r */
    mv      a3, x17
    sw      a3, 144(a0)         /* d */
    mv      a3, x18
    sw      a3, 0(a0)           /* z directly into T[0..7]! */
    mv      a3, x19
    sw      a3, 208(a0)         /* k_inv */
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lpop_in

    mv      a0, x31
    sw      a0, 288(sp)

    /* 1. T1 = z + r * d -> 0..63(sp) */
    addi    a1, sp, 176
    addi    a2, sp, 144
    li      a4, 1
    jal     ra, mul_8x8_mac

    /* 2. U = T1 mod N -> 144..175(sp) */
    addi    a0, sp, 144
    jal     ra, barrett_mod_n

    /* 3. T2 = k_inv * U -> 0..63(sp) */
    addi    a1, sp, 208
    addi    a2, sp, 144
    li      a4, 0
    jal     ra, mul_8x8_mac

    /* 4. s = T2 mod N -> 144..175(sp) */
    addi    a0, sp, 144
    jal     ra, barrett_mod_n

    mv      a3, x31
    lw      a4, 288(sp)
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    addi    a0, sp, 144
    li      a1, 8
.Lpush_s:
    lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lpush_s
    mv      x19, a3

    addi    sp, sp, 304
    .option rvc
    .hword  0x0000

#include "p256_1core_tables.inc"
