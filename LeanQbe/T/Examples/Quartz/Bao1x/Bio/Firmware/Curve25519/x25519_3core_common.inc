/*
 * Ultra-fast 100% 4-byte-aligned RV32IMC 8-limb radix-2^32 field arithmetic
 * for 3-core Baochip-1x bio_bdma X25519 (OOTB x26/x27 Wave 1!).
 *
 * Uses x26 (gpio_mask) + x27 (event_mask) as two free 32-bit hardware GPRs:
 *   - fe_mul (MUL_WIN4): 4x-unrolled rotating 4-limb sliding window, ping-pong carry, 0 mv, 0 mis32 (~3,146 cyc; ~3,100 cyc with MUL_A_ALWAYS_FIFO)
 *   - fe_mul (MUL_WIN2): 2x-unrolled rotating 4-limb sliding window (~3,372 cyc, 526 B body)
 *   - fe_mul (MUL_WIN1): 1x-loop 4-limb sliding window (~3,617 cyc, 324 B body)
 *   - fe_sqr: 100% register-resident rotating Comba with CMAC_FIRST/CMAC_NOC2/CMAC_C1Z (~2,275 cyc, 0 mis32!)
 *   - .Lreduce512: single-pass 100% 4B-aligned reduction modulo p = 2^255 - 19
 */

.macro FIFO_PUSH reg, ptr
    lw      a4, 0(\ptr)
    mv      \reg, a4
    lw      a4, 4(\ptr)
    mv      \reg, a4
    lw      a4, 8(\ptr)
    mv      \reg, a4
    lw      a4, 12(\ptr)
    mv      \reg, a4
    lw      a4, 16(\ptr)
    mv      \reg, a4
    lw      a4, 20(\ptr)
    mv      \reg, a4
    lw      a4, 24(\ptr)
    mv      \reg, a4
    lw      a4, 28(\ptr)
    mv      \reg, a4
.endm

/* Push limb 7 FIRST, then limbs 0..6 (enables single-pass pre-fold add/sub on receiver!) */
.macro FIFO_PUSH_7FIRST reg, ptr
    lw      a4, 28(\ptr)
    mv      \reg, a4
    lw      a4, 0(\ptr)
    mv      \reg, a4
    lw      a4, 4(\ptr)
    mv      \reg, a4
    lw      a4, 8(\ptr)
    mv      \reg, a4
    lw      a4, 12(\ptr)
    mv      \reg, a4
    lw      a4, 16(\ptr)
    mv      \reg, a4
    lw      a4, 20(\ptr)
    mv      \reg, a4
    lw      a4, 24(\ptr)
    mv      \reg, a4
.endm

.macro FIFO_POP reg, ptr
    mv      a4, \reg
    sw      a4, 0(\ptr)
    mv      a4, \reg
    sw      a4, 4(\ptr)
    mv      a4, \reg
    sw      a4, 8(\ptr)
    mv      a4, \reg
    sw      a4, 12(\ptr)
    mv      a4, \reg
    sw      a4, 16(\ptr)
    mv      a4, \reg
    sw      a4, 20(\ptr)
    mv      a4, \reg
    sw      a4, 24(\ptr)
    mv      a4, \reg
    sw      a4, 28(\ptr)
.endm

/* 4B-aligned fe_sub: a0 = out, a1 = a, a2 = b */
#ifdef NEED_FE_SUB
#ifdef HALF_UNROLL_FE_SUB
.macro SUB_STEP idx
    lw      a3, (\idx*4)(a1)
    lw      a4, (\idx*4)(a2)
    sltu    s1, a3, a4
    sub     a5, a3, a4
    sltu    t2, a5, s0
    sub     a5, a5, s0
    sw      a5, (\idx*4)(a0)
    add     s0, s1, t2
.endm
    .align 2
fe_sub:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    s0, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a0)
    SUB_STEP 1
    SUB_STEP 2
    SUB_STEP 3
    SUB_STEP 4
    SUB_STEP 5
    SUB_STEP 6
    SUB_STEP 7

    neg     s0, s0
    andi    s0, s0, 38
    mv      a1, a0
    li      a2, 4
    .align 2
.Lsub_prop_h:
    lw      a3, 0(a1)
    lw      a4, 4(a1)
    sltu    s1, a3, s0
    sub     a3, a3, s0
    sw      a3, 0(a1)
#ifdef FE_SUB_PUSH_F3
    mv      x19, a3
#endif
    sltu    s0, a4, s1
    sub     a4, a4, s1
    sw      a4, 4(a1)
#ifdef FE_SUB_PUSH_F3
    mv      x19, a4
#endif
    addi    a1, a1, 8
    addi    a2, a2, -1
    bnez    a2, .Lsub_prop_h
    ret
#else
    .align 2
fe_sub:
    li      t0, 0
    li      t1, 8
    mv      gp, a0
    mv      tp, a1
    mv      s0, a2
    .align 2
.Lsub_loop:
    lw      a3, 0(tp)
    lw      a4, 0(s0)
    sltu    s1, a3, a4
    sub     a5, a3, a4
    sltu    t2, a5, t0
    sub     a5, a5, t0
    add     t0, s1, t2
    sw      a5, 0(gp)
    addi    gp, gp, 4
    addi    tp, tp, 4
    addi    s0, s0, 4
    addi    t1, t1, -1
    bnez    t1, .Lsub_loop
    neg     t0, t0
    andi    t0, t0, 38
    mv      gp, a0
    li      t1, 8
    .align 2
.Lsub_prop:
    lw      a3, 0(gp)
    sltu    t2, a3, t0
    sub     a3, a3, t0
    sw      a3, 0(gp)
#ifdef FE_SUB_PUSH_F3
    mv      x19, a3
#endif
    mv      t0, t2
    addi    gp, gp, 4
    addi    t1, t1, -1
    bnez    t1, .Lsub_prop
    ret
#endif
#endif

#ifdef NEED_FE_E_T2
/* OOTB x26/x27 Single-Pass Pre-Fold Fused E = (AA - BB) mod p (-> F3) + t2 = (AA + 121665*E) mod p (-> F1)!
 * Inputs: a0 = base (0(a0)=scratch, 32(a0)=AA, 64(a0)=BB; AA and BB preserved!).
 * Single-pointer indexing (32(a0), 64(a0)) eliminates 2 pointers & 2 loop ADDI ops! */
    .balign 4
fe_e_t2:
    /* Pre-fold E = AA - BB at limb 7: s0 = (1 + 2*borrow7 - sign7)*19, gp = (AA[7]-BB[7]) | 0x80000000 */
    lw      a3, 60(a0)
    lw      a4, 92(a0)
    sltu    s0, a3, a4
    sub     a3, a3, a4
    slli    s0, s0, 1
    srli    s1, a3, 31
    sub     s0, s0, s1
    addi    s0, s0, 1
    li      s1, 19
    mv      tp, a0              /* save scratch base ptr (keeps all 32b insns 4B-aligned!) */
    mul     s0, s0, s1
    lui     gp, 0x80000
    lui     x26, 0x1e
    addi    x26, x26, -1215     /* x26 = 121665 */
    li      t0, 0               /* t2 carry = 0 */
    or      gp, gp, a3
    .option norvc
    li      t1, 7
    .option rvc
    .balign 4
.Let2_loop:
    lw      a3, 32(a0)          /* 2B (0->2) AA[i] */
    lw      a4, 64(a0)          /* 2B (2->0) BB[i] */
    sltu    s1, a3, s0          /* 4B (0) borrow1 */
    sub     a5, a3, s0          /* 4B (0) tmp = AA[i] - borrow_in (keeps AA[i] in a3!) */
    sltu    s0, a5, a4          /* 4B (0) borrow2 */
    sub     a5, a5, a4          /* 2B (0->2) E[i] */
    mv      x19, a5             /* 2B (2->0) stream E[i] -> F3 (x19)! */
    mul     a4, a5, x26         /* 4B (0) lo(121665 * E[i]) */
    mulhu   a5, a5, x26         /* 4B (0) hi(121665 * E[i]) */
    add     s0, s0, s1          /* 2B (0->2) borrow_out */
    add     a4, a4, t0          /* 2B (2->0) lo + c_in */
    sltu    t2, a4, t0          /* 4B (0) carry1 */
    add     a3, a3, a4          /* 2B (0->2) t2[i] = AA[i] + lo + c_in */
    sw      a3, 0(a0)           /* 2B (2->0) store t2[i] */
    sltu    t0, a3, a4          /* 4B (0) carry2 */
    add     t0, t0, t2          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) c_out */
    addi    a0, a0, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    bnez    t1, .Let2_loop      /* 4B (0) -> 0 mis32! */

    /* Limb 7: E[7] = E7_base - s0 -> F3 (x19), t2[7] = AA[7] + 121665*E[7] + t0 */
    sub     a5, gp, s0
    mv      x19, a5
    lw      a3, 32(a0)
    mul     a4, a5, x26
    mulhu   a5, a5, x26
    .option norvc
    add     a4, a4, t0
    .option rvc
    sltu    t2, a4, t0
    .option norvc
    add     a3, a3, a4
    .option rvc
    sltu    t0, a3, a4
    add     t0, t0, t2
    add     t0, t0, a5

    /* Fold top * 19 into t2[0..7] and stream t2 -> F1 (x17), 0 mis32! (Unrolled 7 limbs!) */
    slli    t0, t0, 1
    mv      a0, tp
    slli    a4, a3, 1
    srli    t1, a3, 31
    or      t0, t0, t1
    srli    a4, a4, 1
    li      s1, 19
    mul     t0, t0, s1
.macro ET2_PROP_STEP off
    lw      a3, \off(a0)        /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    .option norvc
    mv      x17, a3             /* 4B (0->0) */
    .option rvc
.endm
    .balign 4
    ET2_PROP_STEP  0
    ET2_PROP_STEP  4
    ET2_PROP_STEP  8
    ET2_PROP_STEP 12
    ET2_PROP_STEP 16
    ET2_PROP_STEP 20
    ET2_PROP_STEP 24
    add     a4, a4, t0
    mv      x17, a4
    ret
#endif

#ifdef NEED_FE_MADD_A24_PUSH_F1
/* 100% 4B-aligned fused t2 = AA + 121665 * E mod p, streamed directly to FIFO1 (x17)!
 * Inputs: a0 = scratch (32 B), a1 = E, a2 = AA. */
.macro MADD_A24_STEP idx
    lw      a3, (\idx*4)(a1)
    mul     a4, a3, s0
    mulhu   a5, a3, s0
    lw      a3, (\idx*4)(a2)
    add     a4, a4, a3
    sltu    s1, a4, a3
    add     a4, a4, t0
    sw      a4, (\idx*4)(a0)
    sltu    t2, a4, t0
    add     t0, a5, s1
    add     t0, t0, t2
.endm

.macro MADD_PROP_PUSH_PAIR i0, i1
    lw      a3, (\i0*4)(a0)
    lw      s0, (\i1*4)(a0)
    add     a3, a3, t0
    mv      x17, a3
    sltu    t0, a3, t0
    add     s0, s0, t0
    mv      x17, s0
    sltu    t0, s0, t0
.endm

    .align 2
fe_madd_a24_push_f1:
    lui     s0, 0x1e            /* 2B c.lui (0->2) */
    c.nop                       /* 2B (2->0) */
    addi    s0, s0, -1215       /* 4B (0) */
#ifdef COMPACT_MADD_A24
    li      t0, 0
    mv      gp, a0
    li      t1, 8
    .align 2
.Lmadd_loop:
    lw      a3, 0(a1)
    addi    a1, a1, 4
    mul     a4, a3, s0
    mulhu   a5, a3, s0
    lw      a3, 0(a2)
    addi    a2, a2, 4
    add     a4, a4, a3
    addi    gp, gp, 4
    sltu    s1, a4, a3
    add     a4, a4, t0
    addi    t1, t1, -1
    sltu    t2, a4, t0
    sw      a4, -4(gp)
    add     t0, a5, s1
    add     t0, t0, t2
    bnez    t1, .Lmadd_loop
#else
    lw      a3, 0(a1)
    lw      a5, 0(a2)
    mul     a4, a3, s0
    mulhu   t0, a3, s0
    add     a4, a4, a5
    sw      a4, 0(a0)
    sltu    s1, a4, a5
    add     t0, t0, s1
    MADD_A24_STEP 1
    MADD_A24_STEP 2
    MADD_A24_STEP 3
    MADD_A24_STEP 4
    MADD_A24_STEP 5
    MADD_A24_STEP 6
    MADD_A24_STEP 7
#endif

    slli    t0, t0, 1
    srli    t1, a4, 31
    or      t0, t0, t1
    slli    a4, a4, 1
    srli    a4, a4, 1

    li      t1, 19
    mul     t0, t0, t1

#ifdef COMPACT_MADD_PROP
    li      t1, 7
    .align 2
.Lmadd_prop:
    lw      a3, 0(a0)
    add     a3, a3, t0
    addi    a0, a0, 4
    sltu    t0, a3, t0
    mv      x17, a3
    addi    t1, t1, -1
    bnez    t1, .Lmadd_prop
    add     a4, a4, t0
    mv      x17, a4
    ret
#else
    .align 2
    MADD_PROP_PUSH_PAIR 0, 1
    MADD_PROP_PUSH_PAIR 2, 3
    MADD_PROP_PUSH_PAIR 4, 5
    lw      a3, 24(a0)
    add     a3, a3, t0
    mv      x17, a3
    sltu    t0, a3, t0
    add     a4, a4, t0
    mv      x17, a4
    ret
#endif
#endif

/* ============================================================================
 * OOTB x26/x27 100% 4B-Aligned 4-Limb Sliding-Window fe_mul
 *   Inputs:
 *     - Default (memory): a0 = out, a1 = a, a2 = b
 *     - With MUL_A_ALWAYS_FIFO <reg>: a0 = out, a2 = b (a[0..7] streamed from FIFO <reg>!)
 * ============================================================================ */

/* WMAC_PP: 24 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32, 0 mv! */
.macro WMAC_PP ai, w_dst, c_in, c_out
    mul     a3, \ai, x27
    mulhu   \c_out, \ai, x27
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    add     \c_out, \c_out, a5
    add     \c_out, \c_out, a3
.endm

/* P1_STEP: 96 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32! */
.macro P1_STEP b_off, sp_off, w0, w1, w2, w3
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    sltu    a5, a3, \w0
    .option norvc
    add     ra, ra, a5
    .option rvc
    WMAC_PP s1, \w1, ra, a4
    WMAC_PP gp, \w2, a4, ra
    WMAC_PP tp, \w3, ra, \w0
.endm

/* P1_STEP_BFIFO: 100 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32!
 * Pops b[j] <- MUL_B_BFIFO straight into x27 and stores to a2 for Pass 2! */
#ifdef MUL_B_BFIFO
.macro P1_STEP_BFIFO b_off, sp_off, w0, w1, w2, w3
    .option norvc
    mv      x27, MUL_B_BFIFO
    .option rvc
    sw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    sltu    a5, a3, \w0
    .option norvc
    add     ra, ra, a5
    .option rvc
    WMAC_PP s1, \w1, ra, a4
    WMAC_PP gp, \w2, a4, ra
    WMAC_PP tp, \w3, ra, \w0
.endm
#endif

/* P2_STEP: 104 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32! */
.macro P2_STEP b_off, sp_off, w0, w1, w2, w3
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    lw      a4, \sp_off(a1)
    add     a3, a3, a4
    sltu    a5, a3, a4
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    sltu    a4, a3, \w0
    add     ra, ra, a5
    add     ra, ra, a4
    WMAC_PP s1, \w1, ra, a4
    WMAC_PP gp, \w2, a4, ra
    WMAC_PP tp, \w3, ra, \w0
.endm

#ifdef MUL_B_BFIFO
    .balign 4
fe_mul_bfifo:
    addi    sp, sp, -56
    sw      ra, 48(sp)
    sw      a0, 52(sp)
    mv      s0, MUL_A_ALWAYS_FIFO
    mv      s1, MUL_A_ALWAYS_FIFO
    mv      gp, MUL_A_ALWAYS_FIFO
    mv      tp, MUL_A_ALWAYS_FIFO
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    mv      a1, sp
    li      a0, 2
    .balign 4
.Lp1_bfifo_loop:
    P1_STEP_BFIFO  0,  0, t0,  t1,  t2,  x26
    P1_STEP_BFIFO  4,  4, t1,  t2,  x26, t0
    P1_STEP_BFIFO  8,  8, t2,  x26, t0,  t1
    P1_STEP_BFIFO 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp1_bfifo_loop
    j       .Lp1_finish
#endif

#ifdef MUL_A_DUAL_FIFO
    .balign 4
fe_mul_mem:
    addi    sp, sp, -60         /* 4B (0->0) */
    sw      ra, 48(sp)          /* 2B (0->2) */
    sw      a0, 52(sp)          /* 2B (2->0) */
    .option norvc
    sw      a1, 56(sp)          /* 4B (0->0) */
    .option rvc
    lw      s0,  0(a1)          /* 2B (0->2) */
    lw      s1,  4(a1)          /* 2B (2->0) */
    lw      gp,  8(a1)          /* 4B (0->0) */
    lw      tp, 12(a1)          /* 4B (0->0) */
    j       .Lmul_p1_init
#endif

    .balign 4
fe_mul:
#ifdef MUL_A_ALWAYS_FIFO
    addi    sp, sp, -56
#else
    addi    sp, sp, -60
#endif
    sw      ra, 48(sp)
    sw      a0, 52(sp)
#ifdef MUL_A_ALWAYS_FIFO
    mv      s0, MUL_A_ALWAYS_FIFO
    mv      s1, MUL_A_ALWAYS_FIFO
    mv      gp, MUL_A_ALWAYS_FIFO
    mv      tp, MUL_A_ALWAYS_FIFO
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    mv      a1, sp
#elif defined(MUL_A_DUAL_FIFO)
    sw      zero, 56(sp)
    mv      s0, MUL_A_DUAL_FIFO
    mv      s1, MUL_A_DUAL_FIFO
    mv      gp, MUL_A_DUAL_FIFO
    mv      tp, MUL_A_DUAL_FIFO
.Lmul_p1_init:
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    mv      a1, sp
#else
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    sw      a1, 56(sp)
    lw      s0,  0(a1)
    li      x26, 0
    lw      s1,  4(a1)
    li      t0, 0
    li      t1, 0
    li      t2, 0
    .option norvc
    mv      a1, sp
    .option rvc
#endif
#if defined(MUL_WIN2)
    li      a0, 4
    .balign 4
.Lp1_loop:
    P1_STEP  0,  0, t0,  t1,  t2,  x26
    P1_STEP  4,  4, t1,  t2,  x26, t0
    addi    a2, a2, 8
    addi    a1, a1, 8
    addi    a0, a0, -1
    beqz    a0, .Lp1_done
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    j       .Lp1_loop
.Lp1_done:
    sw      t2, 32(sp)
    sw      x26, 36(sp)
    sw      t0, 40(sp)
    sw      t1, 44(sp)
#elif defined(MUL_WIN1)
    li      a0, 8
    .balign 4
.Lp1_loop:
    P1_STEP  0,  0, t0,  t1,  t2,  x26
    mv      a3, t0
    mv      t0, t1
    mv      t1, t2
    mv      t2, x26
    mv      x26, a3
    addi    a2, a2, 4
    addi    a1, a1, 4
    addi    a0, a0, -1
    bnez    a0, .Lp1_loop
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
#else
    /* Default: MUL_WIN4 (4x-unrolled, 0 mv!) */
    li      a0, 2
    .balign 4
.Lp1_loop:
    P1_STEP  0,  0, t0,  t1,  t2,  x26
    P1_STEP  4,  4, t1,  t2,  x26, t0
    P1_STEP  8,  8, t2,  x26, t0,  t1
    P1_STEP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp1_loop
.Lp1_finish:
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
#endif

    addi    a2, a2, -32
#ifdef MUL_A_ALWAYS_FIFO
    mv      s0, MUL_A_ALWAYS_FIFO
    mv      s1, MUL_A_ALWAYS_FIFO
    mv      gp, MUL_A_ALWAYS_FIFO
    mv      tp, MUL_A_ALWAYS_FIFO
#elif defined(MUL_A_DUAL_FIFO)
    .balign 4
    lw      a1, 56(sp)          /* 2B (0->2) */
    beqz    a1, .Lmul_p2_fifo   /* 2B (2->0) */
    lw      s0, 16(a1)          /* 2B (0->2) */
    lw      s1, 20(a1)          /* 2B (2->0) */
    lw      gp, 24(a1)          /* 4B (0->0) */
    lw      tp, 28(a1)          /* 4B (0->0) */
    j       .Lmul_p2_init
.Lmul_p2_fifo:
    mv      s0, MUL_A_DUAL_FIFO
    mv      s1, MUL_A_DUAL_FIFO
    mv      gp, MUL_A_DUAL_FIFO
    mv      tp, MUL_A_DUAL_FIFO
.Lmul_p2_init:
#else
    lw      a1, 56(sp)
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    lw      gp, 24(a1)
    lw      tp, 28(a1)
#endif

    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a1, sp, 16
#if defined(MUL_WIN2)
    li      a0, 4
    .balign 4
.Lp2_loop:
    P2_STEP  0,  0, t0,  t1,  t2,  x26
    P2_STEP  4,  4, t1,  t2,  x26, t0
    addi    a2, a2, 8
    addi    a1, a1, 8
    addi    a0, a0, -1
    beqz    a0, .Lp2_done
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    j       .Lp2_loop
.Lp2_done:
    sw      t2, 48(sp)
    sw      x26, 52(sp)
    sw      t0, 56(sp)
    sw      t1, 60(sp)
#elif defined(MUL_WIN1)
    li      a0, 8
    .balign 4
.Lp2_loop:
    P2_STEP  0,  0, t0,  t1,  t2,  x26
    mv      a3, t0
    mv      t0, t1
    mv      t1, t2
    mv      t2, x26
    mv      x26, a3
    addi    a2, a2, 4
    addi    a1, a1, 4
    addi    a0, a0, -1
    bnez    a0, .Lp2_loop
    sw      t0, 48(sp)
    sw      t1, 52(sp)
    sw      t2, 56(sp)
    sw      x26, 60(sp)
#else
    li      a0, 2
    .balign 4
.Lp2_loop:
    P2_STEP  0,  0, t0,  t1,  t2,  x26
    P2_STEP  4,  4, t1,  t2,  x26, t0
    P2_STEP  8,  8, t2,  x26, t0,  t1
    P2_STEP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp2_loop
    mv      gp, t0              /* t[12] */
    mv      x27, t1             /* t[13] */
    mv      t1, t2              /* t[14] */
    mv      t0, x26             /* t[15] */
#endif

    lw      a0, 52(sp)
    lw      ra, 48(sp)

/* 30B 0-mis32 RED_A (0->2) and RED_B (2->0), plus 26B RED_STEP_REG (0->0)! */
.macro RED_A idx
    lw      a3, (32+\idx*4)(sp) /* 2B: 0->2 */
    lw      a4, (\idx*4)(sp)    /* 2B: 2->0 */
    mul     a5, a3, s0          /* 4B: 0->0 */
    mulhu   s1, a3, s0          /* 4B: 0->0 */
    add     a5, a5, t0          /* 2B: 0->2 */
    add     a4, a4, a5          /* 2B: 2->0 */
    sltu    t0, a5, t0          /* 4B: 0->0 */
    sltu    a5, a4, a5          /* 4B: 0->0 */
    add     t0, t0, s1          /* 2B: 0->2 */
    add     t0, t0, a5          /* 2B: 2->0 */
    sw      a4, (\idx*4)(a0)    /* 2B: 0->2 */
.endm

.macro RED_B idx
    lw      a3, (32+\idx*4)(sp) /* 2B: 2->0 */
    mul     a5, a3, s0          /* 4B: 0->0 */
    mulhu   s1, a3, s0          /* 4B: 0->0 */
    lw      a4, (\idx*4)(sp)    /* 2B: 0->2 */
    add     a5, a5, t0          /* 2B: 2->0 */
    sltu    t0, a5, t0          /* 4B: 0->0 */
    add     a4, a4, a5          /* 2B: 0->2 */
    sw      a4, (\idx*4)(a0)    /* 2B: 2->0 */
    sltu    a5, a4, a5          /* 4B: 0->0 */
    add     t0, t0, s1          /* 2B: 0->2 */
    add     t0, t0, a5          /* 2B: 2->0 */
.endm

.macro RED_STEP_REG idx, reg
    mul     a5, \reg, s0        /* 4B: 0->0 */
    mulhu   s1, \reg, s0        /* 4B: 0->0 */
    lw      a4, (\idx*4)(sp)    /* 2B: 0->2 */
    add     a5, a5, t0          /* 2B: 2->0 */
    sltu    t0, a5, t0          /* 4B: 0->0 */
    add     a4, a4, a5          /* 2B: 0->2 */
    sw      a4, (\idx*4)(a0)    /* 2B: 2->0 */
    sltu    a5, a4, a5          /* 4B: 0->0 */
    add     t0, t0, s1          /* 2B: 0->2 */
    add     t0, t0, a5          /* 2B: 2->0 */
.endm

/* Single-pass 100% 4B-aligned .Lreduce512 (takes t[12..15] in gp, x27, t1, t0) */
    .balign 4
.Lreduce512:
    li      s0, 38              /* 4B: 0->0 */
    mul     a5, t0, s0          /* 4B: 0->0 */
    mulhu   t0, t0, s0          /* 4B: 0->0 */
    lw      a4, 28(sp)          /* 2B: 0->2 */
    add     a4, a4, a5          /* 2B: 2->0 */
    sltu    t2, a4, a5          /* 4B: 0->0 */
    add     t0, t0, t2          /* 2B: 0->2 */
    slli    t0, t0, 1           /* 2B: 2->0 */
    srli    a3, a4, 31          /* 4B: 0->0 */
    slli    a4, a4, 1           /* 2B: 0->2 */
    li      a5, 19              /* 2B: 2->0 */
    or      t0, t0, a3          /* 4B: 0->0 top in 0..77 */
    srli    a4, a4, 1           /* 2B: 0->2 rem7 < 2^31 */
    mv      a2, a4              /* 2B: 2->0 keep rem7 in a2 */
    mul     t0, t0, a5          /* 4B: 0->0 t0 = top * 19 in 0..1463 */
    RED_A 0                     /* 0->2 */
    RED_B 1                     /* 2->0 */
    RED_A 2                     /* 0->2 */
    RED_B 3                     /* 2->0 */
    RED_STEP_REG 4, gp          /* 0->0 */
    RED_STEP_REG 5, x27         /* 0->0 */
    RED_STEP_REG 6, t1          /* 0->0 */

    add     a2, a2, t0
    sw      a2, 28(a0)

#ifdef MUL_A_ALWAYS_FIFO
    addi    sp, sp, 56
#else
    addi    sp, sp, 60
#endif
    ret

/* ============================================================================
 * OOTB x26/x27 100% 4B-Aligned Rotating Register-Resident Comba fe_sqr (~2,275 cyc!)
 *   All 8 limbs held in (a1, a2, s0, s1, gp, tp, x26, x27). Zero memory loads inside!
 * ============================================================================ */
.macro CMAC rx, ry, c0, c1, c2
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

/* CMAC_FIRST: overwrites c2 directly (eliminates li c0,0 in FIN_* and add c2,c2,a3) */
.macro CMAC_FIRST rx, ry, c0, c1, c2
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

/* CMAC_NOC2: proven c2_out == 0 for all 0 <= a < 2^256 (Col 2 and Col 12) */
.macro CMAC_NOC2 rx, ry, c0, c1
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    add     \c1, \c1, a4
    sltu    a5, \c0, a3
    .option norvc
    add     \c1, \c1, a5
    .option rvc
.endm

/* CMAC_C1Z: proven c1_in == 0 and c2_out == 0 (Col 3 first prod, Col 13) */
.macro CMAC_C1Z rx, ry, c0, c1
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

.macro FIN_EVEN k, ai, c0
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

.macro FIN_ODD k, c0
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

.macro FIN_EVEN_REG ai, c0, dst_reg
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     a4, a4, ra
    sltu    a3, a4, ra
    add     a4, a4, \c0
    mv      \dst_reg, a4
    sltu    \c0, a4, \c0
    add     ra, a5, a3
    .option norvc
    add     ra, ra, \c0
    .option rvc
.endm

.macro FIN_ODD_REG c0, dst_reg
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     \c0, \c0, ra
    sltu    ra, \c0, ra
    .option norvc
    mv      \dst_reg, \c0
    .option rvc
.endm

    .balign 4
fe_sqr:
#ifndef FE_SQR_REG_INPUT
    lw      a2,  4(a1)
    lw      s0,  8(a1)
    lw      s1, 12(a1)
    lw      a3, 20(a1)          /* 16-bit c.lw avoids phantom rs2==20 on lw tp,20(a1)! */
    .balign 4
    lw      gp, 16(a1)
    lw      x26, 24(a1)
    lw      x27, 28(a1)
    mv      tp,  a3
    lw      a1,  0(a1)
#endif
    .balign 4
fe_sqr_reg:
#ifdef MUL_A_ALWAYS_FIFO
    addi    sp, sp, -56
#else
    addi    sp, sp, -60
#endif
    sw      ra, 48(sp)
    sw      a0, 52(sp)

    /* Col 0 */
    .balign 4
    mul     a3, a1, a1
    mulhu   ra, a1, a1
    sw      a3, 0(sp)
    li      a0, 0

    /* Col 1 */
    mul     t0, a1, a2
    mulhu   t1, a1, a2
    .option norvc
    li      t2, 0
    .option rvc
    .balign 4
    FIN_ODD 1, t0

    /* Col 2 */
    CMAC_NOC2 a1, s0, t1, t2
    FIN_EVEN 2, a2, t1

    /* Col 3 */
    CMAC_C1Z   a1, s1, t2, t0
    CMAC_FIRST a2, s0, t2, t0, t1
    FIN_ODD 3, t2

    /* Col 4 */
    CMAC_FIRST a1, gp, t0, t1, t2
    CMAC       a2, s1, t0, t1, t2
    FIN_EVEN 4, s0, t0

    /* Col 5 */
    CMAC_FIRST a1, tp, t1, t2, t0
    CMAC       a2, gp, t1, t2, t0
    CMAC       s0, s1, t1, t2, t0
    FIN_ODD 5, t1

    /* Col 6 */
    CMAC_FIRST a1, x26, t2, t0, t1
    CMAC       a2, tp,  t2, t0, t1
    CMAC       s0, gp,  t2, t0, t1
    FIN_EVEN 6, s1, t2

    /* Col 7 */
    CMAC_FIRST a1, x27, t0, t1, t2
    CMAC       a2, x26, t0, t1, t2
    CMAC       s0, tp,  t0, t1, t2
    CMAC       s1, gp,  t0, t1, t2
    FIN_ODD 7, t0

    /* Col 8 */
    CMAC_FIRST a2, x27, t1, t2, t0
    CMAC       s0, x26, t1, t2, t0
    CMAC       s1, tp,  t1, t2, t0
    FIN_EVEN 8, gp, t1

    /* Col 9 */
    CMAC_FIRST s0, x27, t2, t0, t1
    CMAC       s1, x26, t2, t0, t1
    CMAC       gp, tp,  t2, t0, t1
    FIN_ODD 9, t2

    /* Col 10 */
    CMAC_FIRST s1, x27, t0, t1, t2
    CMAC       gp, x26, t0, t1, t2
    FIN_EVEN 10, tp, t0

    /* Col 11 */
    CMAC_FIRST gp, x27, t1, t2, t0
    CMAC       tp, x26, t1, t2, t0
    FIN_ODD 11, t1

    /* Col 12: carry_out <= 0xffffffff proven for all 0 <= a < 2^256 -> c2_out == 0! */
    CMAC_NOC2 tp, x27, t2, t0
    FIN_EVEN_REG x26, t2, gp

    /* Col 13: c1_in == 0 and c2_out == 0 proven for all 0 <= a < 2^256! */
    CMAC_C1Z  x26, x27, t0, t1
    FIN_ODD_REG t0, x26

    /* Col 14 */
    FIN_EVEN_REG x27, t1, s0

    /* Col 15 */
    add     t0, ra, a0          /* t[15] */
    mv      t1, s0              /* t[14] */
    mv      x27, x26            /* t[13] (gp already holds t[12]!) */

    lw      a0, 52(sp)
    lw      ra, 48(sp)
    j       .Lreduce512
