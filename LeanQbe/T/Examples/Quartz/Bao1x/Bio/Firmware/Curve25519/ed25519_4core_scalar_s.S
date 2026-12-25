/* Companion 1-Core Constant-Time Ed25519 Scalar Finalization: S = (r + h * a) mod L
 * Protocol:
 *   Inputs:  r (8w) <- FIFO0 (x16), h (8w) <- FIFO1 (x17), a (8w) <- FIFO2 (x18)
 *   Outputs: S (8w) -> FIFO2 (x18), x31 cycles (1w) -> FIFO3 (x19), then trap.
 * Optimizations:
 *   - 0-mis32 4-limb rotating sliding-window 8x4 / 8x8 MACs using x26 + x27 (0 mv's!)
 *   - Fused T[8..15] carry propagation + q1 = T >> 252 (zero T[8..15] reload/store!)
 *   - Algebraic mu_L = 2^256 - 2^129 + mu_lo (single 8x4 pass via mul_8x4_p1)
 *   - Single-pass algebraic sparse (q*L) mod 2^256 (0 redundant P loads/stores!)
 *   - In-register S[0..7] subtraction + 2x csub_L (0 intermediate S loads/stores!)
 * Stack layout (272 bytes):
 *   0(sp):   T (64 B, 16 words)
 *   64(sp):  M / P (48 B, 12 words)
 *   128(sp): r (32 B)
 *   160(sp): h / q1 (32 B)
 *   192(sp): a / q (32 B)
 *   224(sp): tmp (32 B)
 *   256(sp): start_cycle (4 B), 260(sp): saved ra (4 B)
 */
#define NEED_CONST_BARRETT_L
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* 0-mis32 rotating 4-limb sliding-window MAC macros (uses x27=y_j, x26=w3, a3..a5, ra) */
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
    WMAC0_R s0, \w0, ra
    .option norvc
    sw      \w0, (\j*4)(a0)
    .option rvc
    WMAC_R  s1, \w1, ra, ra
    WMAC_R  gp, \w2, ra, ra
    WMAC_R  tp, \w3, ra, \w0
.endm

.macro P2_STEP j, w0, w1, w2, w3
    lw      x27, (\j*4)(a2)
    .option norvc
    lw      ra, (\j*4)(a0)
    .option rvc
    WMAC_R  s0, \w0, ra, ra
    .option norvc
    sw      \w0, (\j*4)(a0)
    .option rvc
    WMAC_R  s1, \w1, ra, ra
    WMAC_R  gp, \w2, ra, ra
    WMAC_R  tp, \w3, ra, \w0
.endm

.macro QL_STEP j, w0, w1, w2, w3
    .option norvc
    lw      x27, (192+\j*4)(sp)
    .option rvc
    WMAC0_R s0, \w0, ra
    .option norvc
    sw      \w0, (64+\j*4)(sp)
    .option rvc
    WMAC_R  s1, \w1, ra, ra
    WMAC_R  gp, \w2, ra, ra
    WMAC_R  tp, \w3, ra, \w0
.endm

/* In-register S[0..7] = (t0, t1, t2, s0, s1, gp, tp, x26) conditional subtract L:
 * Inputs: a1 = tmp (32B scratch), a2 = const_L, 0-mis32
 */
.macro CSUB_STEP_L idx, sreg
    lw      a4, (\idx*4)(a2)
    sltu    a3, \sreg, a4
    sub     a5, \sreg, a4
    sltu    a4, a5, x27
    sub     a5, a5, x27
    add     x27, a3, a4
    sw      a5, (\idx*4)(a1)
.endm

.macro CSUB_STEP_Z idx, sreg
    sltu    a4, \sreg, x27
    sub     a5, \sreg, x27
    mv      x27, a4
    sw      a5, (\idx*4)(a1)
.endm

.macro CSEL_REG idx, sreg
.if \idx == 5
    .option rvc
    lw      a4, (\idx*4)(a1)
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
csub_L_regs:
    lw      a4, 0(a2)
    sltu    x27, t0, a4
    sub     a5, t0, a4
    sw      a5, 0(a1)
    CSUB_STEP_L 1, t1
    CSUB_STEP_L 2, t2
    CSUB_STEP_L 3, s0
    CSUB_STEP_Z 4, s1
    CSUB_STEP_Z 5, gp
    CSUB_STEP_Z 6, tp
    CSUB_STEP_L 7, x26
    addi    x27, x27, -1
    CSEL_REG 0, t0
    CSEL_REG 1, t1
    CSEL_REG 2, t2
    CSEL_REG 3, s0
    CSEL_REG 4, s1
    CSEL_REG 5, gp
    CSEL_REG 6, tp
    CSEL_REG 7, x26
    ret
    .option rvc

    .balign 4
main:
    addi    sp, sp, -272

    /* Pop r <- x16 (0(sp) = T[0..7]!), h <- x17 (160(sp)), a <- x18 (192(sp)) */
    .irp idx, 0, 1, 2, 3, 4, 5, 6, 7
    mv      a4, x16
    sw      a4, (\idx*4)(sp)
    mv      a4, x17
    sw      a4, (160+\idx*4)(sp)
    mv      a4, x18
    sw      a4, (192+\idx*4)(sp)
    .endr

    mv      a0, x31
    sw      a0, 256(sp)

    /* 1a. Fused T[0..11] = r[0..7] + h[0..3] * a[0..7] (ZERO separate T += r pass!) */
    lw      s0, 160(sp)
    lw      s1, 164(sp)
    lw      gp, 168(sp)
    lw      tp, 172(sp)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    mv      a0, sp
    addi    a2, sp, 192
    addi    a1, a2, 32
    .balign 4
.Lp1r_wloop:
    P2_STEP 0, t0, t1, t2, x26
    P2_STEP 1, t1, t2, x26, t0
    P2_STEP 2, t2, x26, t0, t1
    P2_STEP 3, x26, t0, t1, t2
    .option norvc
    addi    a0, a0, 16
    addi    a2, a2, 16
    .option rvc
    bne     a2, a1, .Lp1r_wloop
    sw      t0,  0(a0)
    sw      t1,  4(a0)
    sw      t2,  8(a0)
    sw      x26, 12(a0)

    /* 1b. T[4..15] += h[4..7] * a[0..7] (T[12..15] stay live in t0, t1, t2, x26!) */
    lw      s0, 176(sp)
    lw      s1, 180(sp)
    lw      gp, 184(sp)
    lw      tp, 188(sp)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a0, sp, 16
    addi    a2, sp, 192
    addi    a1, a2, 32
    .balign 4
.Lp2_wloop:
    P2_STEP 0, t0, t1, t2, x26
    P2_STEP 1, t1, t2, x26, t0
    P2_STEP 2, t2, x26, t0, t1
    P2_STEP 3, x26, t0, t1, t2
    .option norvc
    addi    a0, a0, 16
    addi    a2, a2, 16
    .option rvc
    bne     a2, a1, .Lp2_wloop

    /* 2. q1 = T >> 252 -> 160(sp) (T[12..15] directly from t0, t1, t2, x26 — 0 sw/lw!) */
    .option norvc
    lw      a5, 28(sp)
    .option rvc
    srli    s0, a5, 28
    c.nop
    .irp idx, 0, 1, 2, 3
    .if \idx > 0
    .option norvc
    lw      a3, (32+\idx*4)(sp)
    .option rvc
    .else
    lw      a3, (32+\idx*4)(sp)
    .endif
    slli    a4, a3, 4
    or      a4, a4, s0
    sw      a4, (160+\idx*4)(sp)
    srli    s0, a3, 28
    .endr
    slli    a4, t0, 4
    or      a4, a4, s0
    sw      a4, 176(sp)
    srli    s0, t0, 28
    slli    a4, t1, 4
    or      a4, a4, s0
    sw      a4, 180(sp)
    srli    s0, t1, 28
    slli    a4, t2, 4
    or      a4, a4, s0
    sw      a4, 184(sp)
    srli    s0, t2, 28
    slli    a4, x26, 4
    or      a4, a4, s0
    sw      a4, 188(sp)

    /* 3. M = mu_lo * q1 (inlined 8x4 -> 12 words at 64..111(sp), 0 jal/ret/ra overhead!) */
    c.nop
    addi    a0, sp, 64
    lui     a1, %hi(const_mu_L)
    addi    a1, a1, %lo(const_mu_L)
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a2, sp, 160
    .balign 4
    addi    a1, a2, 32
    .balign 4
.Lp1_wloop:
    P1_STEP 0, t0, t1, t2, x26
    P1_STEP 1, t1, t2, x26, t0
    P1_STEP 2, t2, x26, t0, t1
    P1_STEP 3, x26, t0, t1, t2
    .option norvc
    addi    a0, a0, 16
    addi    a2, a2, 16
    .option rvc
    bne     a2, a1, .Lp1_wloop
    sw      t0,  0(a0)
    sw      t1,  4(a0)
    sw      t2,  8(a0)
    sw      x26, 12(a0)

    /* q = ((q1 << 256) + M - (q1 << 129)) >> 256 -> 192(sp) */
    lw      a3, 80(sp)
    lw      a4, 160(sp)
    slli    a5, a4, 1
    sltu    t0, a3, a5

    .irp idx, 1, 2, 3
    lw      a3, (80+\idx*4)(sp)
    lw      gp, (160+\idx*4)(sp)
    slli    a5, gp, 1
    srli    a4, a4, 31
    or      a5, a5, a4
    sltu    s1, a3, a5
    .option norvc
    sub     a3, a3, a5
    .option rvc
    sltu    a3, a3, t0
    add     t0, s1, a3
    .option norvc
    mv      a4, gp
    .option rvc
    .endr

    neg     t0, t0
    .irp idx, 0, 1, 2, 3
    lw      a3, (160+\idx*4)(sp)
    lw      gp, (96+\idx*4)(sp)
    lw      tp, (176+\idx*4)(sp)
    srli    a4, a4, 31
    slli    a5, tp, 1
    or      a5, a5, a4
    mv      a4, tp
    add     s1, a3, gp
    sltu    s0, s1, gp
    sltu    tp, s1, a5
    srai    a3, t0, 31
    sub     s1, s1, a5
    add     s1, s1, t0
    sltu    t2, s1, t0
    add     t0, a3, t2
    sub     t0, t0, tp
    add     t0, t0, s0
    sw      s1, (192+\idx*4)(sp)
    .endr

    .option norvc
    lw      a3, 176(sp)
    .option rvc
    srli    a5, a4, 31
    sltu    tp, a3, a5
    sub     s1, a3, a5
    srai    a4, t0, 31
    .option norvc
    add     s1, s1, t0
    .option rvc
    sltu    t2, s1, t0
    add     t0, a4, t2
    sub     t0, t0, tp
    sw      s1, 208(sp)

    .irp idx, 5, 6, 7
    lw      a3, (160+\idx*4)(sp)
    srai    a4, t0, 31
    add     s1, a3, t0
    sltu    t2, s1, t0
    add     t0, a4, t2
    sw      s1, (192+\idx*4)(sp)
    .endr

    /* 4. P = (q * L) mod 2^256 -> 64..95(sp) in ONE single-pass 4-limb window, 0-mis32! */
    .balign 4
    .option norvc
    lui     a2, %hi(const_L)
    addi    a2, a2, %lo(const_L)
    lw      s0,  0(a2)
    lw      s1,  4(a2)
    lw      gp,  8(a2)
    lw      tp, 12(a2)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    .option norvc
    li      x26, 0
    .option rvc

    QL_STEP 0, t0, t1, t2, x26
    QL_STEP 1, t1, t2, x26, t0
    QL_STEP 2, t2, x26, t0, t1
    QL_STEP 3, x26, t0, t1, t2

    .option norvc
    lw      x27, 208(sp)
    .option rvc
    WMAC0_R s0, t0, ra
    .option norvc
    sw      t0, 80(sp)          /* P[4] */
    .option rvc
    WMAC_R  s1, t1, ra, ra
    WMAC_R  gp, t2, ra, ra
    mul     a3, tp, x27
    .option norvc
    add     x26, x26, a3
    add     x26, x26, ra
    .option rvc
    lw      x27, 212(sp)
    c.nop
    WMAC0_R s0, t1, ra
    .option norvc
    sw      t1, 84(sp)          /* P[5] */
    .option rvc
    WMAC_R  s1, t2, ra, ra
    mul     a3, gp, x27
    .option norvc
    add     x26, x26, a3
    add     x26, x26, ra
    lw      x27, 216(sp)
    .option rvc
    WMAC0_R s0, t2, ra
    .option norvc
    sw      t2, 88(sp)          /* P[6] */
    .option rvc
    mul     a3, s1, x27
    .option norvc
    add     x26, x26, a3
    add     x26, x26, ra
    lw      x27, 220(sp)
    mul     a3, s0, x27
    add     x26, x26, a3
    lw      a4, 192(sp)
    slli    a4, a4, 28
    add     x26, x26, a4        /* P[7] stays live in x26! */

    /* 5. S = (T[0..7] - P[0..7]) mod 2^256 directly into (t0..x26)! */
    lw      a3, 0(sp)
    lw      a4, 64(sp)
    sltu    x27, a3, a4
    sub     t0, a3, a4

.macro SUB_TP dst, off
.if \off == 20
    .option rvc
    lw      a3, \off(sp)
    lw      a4, (64+\off)(sp)
    .option norvc
.else
    lw      a3, \off(sp)
    lw      a4, (64+\off)(sp)
.endif
    sltu    a5, a3, a4
    sub     a3, a3, a4
    sltu    a4, a3, x27
    sub     \dst, a3, x27
    add     x27, a5, a4
.endm
    SUB_TP  t1,  4
    SUB_TP  t2,  8
    SUB_TP  s0, 12
    SUB_TP  s1, 16
    SUB_TP  gp, 20
    SUB_TP  tp, 24
    lw      a3, 28(sp)
    sub     a3, a3, x26
    sub     x26, a3, x27

    /* 6. Two in-register constant-time conditional subtractions of L */
    .option rvc
    .option norvc
    addi    a1, sp, 224
    .option rvc
    jal     ra, csub_L_regs
    jal     ra, csub_L_regs

    .option norvc
    mv      a3, x31
    .option rvc
    lw      a4, 256(sp)
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    mv      x18, t0
    mv      x18, t1
    mv      x18, t2
    mv      x18, s0
    mv      x18, s1
    mv      x18, gp
    mv      x18, tp
    mv      x18, x26
    mv      x19, a3
    .word   0x00000000

#include "ed25519_4core_tables.inc"
