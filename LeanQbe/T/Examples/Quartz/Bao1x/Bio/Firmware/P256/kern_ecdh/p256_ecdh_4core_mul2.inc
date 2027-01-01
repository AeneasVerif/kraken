/*
 * 2-Core Lockstep Streaming Lazy Montgomery Multiplication mod P256_P (2,721 cyc, 0-mis32, 0-errata!)
 *   Master: Single merged 0-mis32 2x-unrolled 4-limb sliding window (x27=-1 for lo, x27>=0 for hi)
 *           + direct ALU FIFO pop (add r, r, H2M_FIFO) -> tail-jumps to .Lmont_red8_lazy!
 *   Helper: 0-mis32 2x-unrolled 8-step streaming MAC (16 B stack for ra)!
 */
#ifndef P256_ECDH_4CORE_MUL2_INC
#define P256_ECDH_4CORE_MUL2_INC

#ifdef MUL2_MASTER
.macro M2_WMAC ai, w_dst, c_in, c_out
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

.macro M2_STEP_2 b_off, t_off, w0, w1, w2, w3
    .option norvc
    lw      a0, \b_off(a2)
    mv      M2H_FIFO, a0
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a3, a3, \w0
    sltu    a5, a3, \w0
    add     ra, ra, a5
    bltz    x27, 11f            /* lo (b[0..3]): x27 == -1; hi (b[4..7]): x27 in {0,1,2} >= 0! */
    add     a4, a3, H2M_FIFO    /* DIRECT ALU FIFO POP + ADD! */
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, x27
    sw      a4, \t_off(a1)
    .option norvc
    sltu    x27, a4, x27
    add     x27, x27, a5
    j       12f
    .balign 4
11: .option norvc
    sw      a3, \t_off(a1)
    .balign 4
12: M2_WMAC s1, \w1, ra, a4
    M2_WMAC gp, \w2, a4, ra
    M2_WMAC tp, \w3, ra, \w0
.endm

    .balign 4
fe_mul2:
    .option rvc
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
    lw      a3, 16(a1)
    mv      M2H_FIFO, a3
    lw      a3, 20(a1)          /* 2B c.lw -> 0 BUG2! */
    mv      M2H_FIFO, a3
    lw      a3, 24(a1)
    mv      M2H_FIFO, a3
    lw      a3, 28(a1)
    mv      M2H_FIFO, a3
    .option norvc
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      x27, -1             /* x27 < 0 signals lo phase! */
    mv      a1, sp
    .balign 4
.Lm2_2x:
    M2_STEP_2 0, 0, t0, t1, t2, x26
    M2_STEP_2 4, 4, t1, t2, x26, t0
    .option rvc
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    addi    a2, a2, 8
    addi    a1, a1, 8
    .option norvc
    sub     a3, a1, sp
    addi    a3, a3, -16
    bnez    a3, 1f
    .option rvc
    li      x27, 0              /* transition lo -> hi (x27 = carry = 0 >= 0)! */
1:  .option norvc
    addi    a3, a3, -16
    bnez    a3, .Lm2_2x

    /* 0-mis32 direct-FIFO tail drain: 4w sliding window + 3w carry + t2=T[15] */
    .option rvc
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    li      a2, 4
    .balign 4
.Lm2_tail4:
    .option norvc
    lw      a3, 0(a1)
    add     a4, a3, H2M_FIFO
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, x27
    sw      a4, 0(a1)
    .option norvc
    sltu    x27, a4, x27
    add     x27, x27, a5
    .option rvc
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lm2_tail4

    li      a2, 3
    .balign 4
.Lm2_tail3:
    .option norvc
    add     a3, x27, H2M_FIFO
    sltu    x27, a3, x27
    .option rvc
    sw      a3, 0(a1)
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lm2_tail3

    .option norvc
    add     t2, x27, H2M_FIFO
    j       .Lmont_red8_lazy
    .option rvc
#endif /* MUL2_MASTER */

#ifdef MUL2_HELPER
.macro H_WMAC_A0 ai, w_dst, c_in, c_out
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

.macro H_STEP w0, w1, w2, w3
    .option norvc
    mv      a0, M2H_FIFO
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0
    mv      H2M_FIFO, a3
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    H_WMAC_A0 s1, \w1, ra, a4
    H_WMAC_A0 gp, \w2, a4, ra
    H_WMAC_A0 tp, \w3, ra, \w0
.endm

    .balign 4
fe_mul2_helper:
    .option rvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    mv      s0, M2H_FIFO
    mv      s1, M2H_FIFO
    mv      gp, M2H_FIFO
    mv      tp, M2H_FIFO
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      x27, 4
    .balign 4
.Lm2h_2x:
    H_STEP  t0, t1, t2, x26
    H_STEP  t1, t2, x26, t0
    .option rvc
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    addi    x27, x27, -1
    bnez    x27, .Lm2h_2x
    mv      H2M_FIFO, t0
    mv      H2M_FIFO, t1
    mv      H2M_FIFO, t2
    mv      H2M_FIFO, x26
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret
#endif /* MUL2_HELPER */

#endif /* P256_ECDH_4CORE_MUL2_INC */
