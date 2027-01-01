/*
 * Ultra-fast RV32IMC 8-limb radix-2^32 field arithmetic for 4-core Baochip-1x bio_bdma X25519.
 * Round 7 Microarchitecture Upgrade:
 *   - 0-mis32 WMAC_PP ping-pong 4-limb sliding window (MUL_WIN4_B, MUL_WIN4_SH_PP, MUL_WIN_1x4_PP)
 *   - (4, 4, 0) split z3' = x1 * t:
 *       * Core 2 & Core 0: 0-mis32 WMAC_PP fe_mul_4rows_push (2x or 4x unrolled, 0 stack buffer!)
 *       * Core 3: fe_merge_440_reduce (on-the-fly streaming *38 reduction while C0/C2 compute!)
 *   - 0-mis32 100% register-resident FIFO-fused fe_add_x{16,18,19} and fe_sub_x{18_b,19_a,17_a_push_x19}
 *   - Core 1 single-pass pre-fold fe_sub + fused single-pass fe_madd_a24 (eliminates fe_add!)
 *   - 0-mis32 rotating register-resident Comba fe_sqr (2,370 cyc)
 */

#ifdef MUL_A_FIFO
#define MUL_FRAME_SZ 56
#define MUL_RA_OFF 48
#define MUL_A0_OFF 52
#else
#define MUL_FRAME_SZ 60
#define MUL_RA_OFF 48
#define MUL_A0_OFF 52
#define MUL_A1_OFF 56
#endif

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

/* 2x-unrolled fused push + in-place cswap (4 iters x 2 limbs) */
.macro CSWAP_SP_FUSED_4X push_reg, pop_reg
    mv      a0, sp
    li      a1, 4
    .balign 4
1:  .irp idx, 0, 1
        lw      a3, (\idx*4)(a0)
        mv      \push_reg, a3
        mv      a4, \pop_reg
        xor     a4, a4, a3
        and     a4, a4, a2
        xor     a3, a3, a4
        sw      a3, (\idx*4)(a0)
    .endr
    addi    a0, a0, 8
    addi    a1, a1, -1
    bnez    a1, 1b
.endm

/* 4x-unrolled fused push + in-place cswap (2 iters x 4 limbs, 66 B — saves 46 B vs 8x!) */
.macro CSWAP_SP_FUSED_2X push_reg, pop_reg
    mv      a0, sp
    li      a1, 2
    .balign 4
1:  .irp idx, 0, 1, 2, 3
        lw      a3, (\idx*4)(a0)
        mv      \push_reg, a3
        mv      a4, \pop_reg
        xor     a4, a4, a3
        and     a4, a4, a2
        xor     a3, a3, a4
        sw      a3, (\idx*4)(a0)
    .endr
    addi    a0, a0, 16
    addi    a1, a1, -1
    bnez    a1, 1b
.endm

/* Unrolled fused push + in-place cswap of 0..28(sp) with remote FIFO using mask a2 (-1 or 0). */
.macro CSWAP_SP_FUSED push_reg, pop_reg
    .irp idx, 0, 1, 2, 3, 4, 5, 6, 7
        lw      a3, (\idx*4)(sp)
        mv      \push_reg, a3
        mv      a4, \pop_reg
        xor     a4, a4, a3
        and     a4, a4, a2
        xor     a3, a3, a4
        sw      a3, (\idx*4)(sp)
    .endr
.endm

/* 4B-aligned carry propagation pair (20 B, 0 mis32) */
.macro ADD_PROP_PAIR i0, i1
    lw      a3, (\i0*4)(a0)
    lw      a4, (\i1*4)(a0)
    add     a3, a3, t0
    sw      a3, (\i0*4)(a0)
    sltu    t0, a3, t0
    add     a4, a4, t0
    sw      a4, (\i1*4)(a0)
    sltu    t0, a4, t0
.endm

/* 0-mis32 100% register-resident FIFO-fused fe_add with fused push of a[0..7] -> push_reg!
 *   pop_first=0: push a[i] -> push_reg, then pop b[i] <- pop_reg (Core 2 DA+CB, Core 3 z3+x3)
 *   pop_first=1: pop b[i] <- pop_reg, then push a[i] -> push_reg (Core 0 x2+z2: causally after C1 Phase 0!)
 *   ADD_FIFO_PUSH_REG is 24 B exact, 0 mis32! */
.macro ADD_FIFO_PUSH_REG pop_reg, push_reg, idx, dst
    lw      a3, (\idx*4)(a1)
    mv      \push_reg, a3
    mv      a4, \pop_reg
    add     a3, a3, a4
    sltu    s1, a3, a4
    add     a3, a3, t0
    mv      \dst, a3
    sltu    t0, a3, t0
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    add     t0, t0, s1
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
.endm

.macro DEFINE_FE_ADD_FIFO_PUSH name, pop_reg, push_reg, pop_first
    .balign 4
\name:
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    lw      a3, 0(a1)
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
    .if \pop_first
    mv      a4, \pop_reg
    mv      \push_reg, a3
    .else
    mv      \push_reg, a3
    mv      a4, \pop_reg
    .endif
    add     s0, a3, a4
    sltu    t0, s0, a4
    ADD_FIFO_PUSH_REG \pop_reg, \push_reg, 1, a2
    ADD_FIFO_PUSH_REG \pop_reg, \push_reg, 2, gp
    ADD_FIFO_PUSH_REG \pop_reg, \push_reg, 3, tp
    ADD_FIFO_PUSH_REG \pop_reg, \push_reg, 4, t1
    ADD_FIFO_PUSH_REG \pop_reg, \push_reg, 5, a5
    ADD_FIFO_PUSH_REG \pop_reg, \push_reg, 6, x26
    lw      a3, 28(a1)
    mv      \push_reg, a3
    mv      a4, \pop_reg
    add     a3, a3, a4
    sltu    s1, a3, a4
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    add     a3, a3, t0
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
    sltu    t0, a3, t0
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    add     t0, t0, s1
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
    neg     t0, t0
    andi    t0, t0, 38
    add     s0, s0, t0
    sw      s0, 0(a0)
    sltu    t0, s0, t0
    add     a2, a2, t0
    sw      a2, 4(a0)
    sltu    t0, a2, t0
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    add     gp, gp, t0
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
    sw      gp, 8(a0)
    sltu    t0, gp, t0
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    add     tp, tp, t0
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
    sw      tp, 12(a0)
    sltu    t0, tp, t0
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    add     t1, t1, t0
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
    sw      t1, 16(a0)
    sltu    t0, t1, t0
    add     a5, a5, t0
    sw      a5, 20(a0)
    sltu    t0, a5, t0
#ifndef COMPACT_ADD_FIFO
    .option norvc
#endif
    add     x26, x26, t0
#ifndef COMPACT_ADD_FIFO
    .option rvc
#endif
    sw      x26, 24(a0)
    sltu    t0, x26, t0
    add     a3, a3, t0
    sw      a3, 28(a0)
    ret
.endm

/* 0-mis32 Single-Pass Pre-Fold Limb-7-First FIFO-fused fe_add (ZERO 2nd pass! 196 B, 0 mis32!)
 *   pop_first=0: limb 7 pushes a[7] -> push_reg FIRST, then pops b[7] <- pop_reg (C2 DA+CB, C3 z3+x3)
 *   pop_first=1: limb 7 pops b[7] <- pop_reg FIRST, then pushes a[7] -> push_reg (C0 x2+z2)
 *   Limbs 0..6 alternate 22 B STEP_A (0->2) and STEP_B (2->0) -> 0 mis32, saves 14 B! */
.macro ADD_PF_FIFO_STEP_A pop_reg, push_reg, idx, src_reg=a1
    lw      a3, (\idx*4)(\src_reg) /* 2B (0->2) */
    mv      \push_reg, a3       /* 2B (2->0) */
    mv      a4, \pop_reg        /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    s1, a3, a4          /* 4B (0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, (\idx*4)(a0)    /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
.endm

.macro ADD_PF_FIFO_STEP_B pop_reg, push_reg, idx, src_reg=a1
    lw      a3, (\idx*4)(\src_reg) /* 2B (2->0) */
    mv      \push_reg, a3       /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    s1, a3, t0          /* 4B (0) */
    mv      a4, \pop_reg        /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0) */
    sw      a3, (\idx*4)(a0)    /* 2B (0->2) */
    add     t0, t0, s1          /* 2B (2->0) */
.endm

.macro DEFINE_FE_ADD_PF_FIFO_PUSH name, pop_reg, push_reg, pop_first, src_reg=a1, set_ev_x3=0, push_a_x18=0
    .balign 4
\name:
    lw      a3, 28(\src_reg)    /* 2B (0->2) */
    .if \pop_first
    mv      a4, \pop_reg        /* 2B (2->0) */
    mv      \push_reg, a3       /* 2B (0->2) */
    .else
    mv      \push_reg, a3       /* 2B (2->0) */
    mv      a4, \pop_reg        /* 2B (0->2) */
    .endif
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0) */
    srli    a4, a3, 31          /* 4B (0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a3, a3, 1           /* 2B (2->0) */
    or      t0, t0, a4          /* 4B (0) */
    srli    a5, a3, 1           /* 4B (0) */
    .option norvc
    li      s1, 19              /* 4B (0) */
    .option rvc
    mul     t0, t0, s1          /* 4B (0) */
    ADD_PF_FIFO_STEP_A \pop_reg, \push_reg, 0, \src_reg
    ADD_PF_FIFO_STEP_B \pop_reg, \push_reg, 1, \src_reg
    ADD_PF_FIFO_STEP_A \pop_reg, \push_reg, 2, \src_reg
    ADD_PF_FIFO_STEP_B \pop_reg, \push_reg, 3, \src_reg
    ADD_PF_FIFO_STEP_A \pop_reg, \push_reg, 4, \src_reg
    ADD_PF_FIFO_STEP_B \pop_reg, \push_reg, 5, \src_reg
    .if \set_ev_x3
    /* Limb 6 + immediate ev_x3_done (bits 3 & 4) right after draining x3[6] from x19 (0 mis32!) */
    lw      a3, 24(\src_reg)    /* 2B (0->2) */
    mv      \push_reg, a3       /* 2B (2->0) */
    mv      a4, \pop_reg        /* 2B (0->2) pop x3[6] (LAST word of x3 in x19!) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    s1, a3, a4          /* 4B (0) */
    lw      a4, 96(sp)          /* 2B (0->2) packed (iter << 7) | b_cur_all */
    andi    a4, a4, 24          /* 2B (2->0) 8 (even) or 16 (odd) */
    mv      x28, a4             /* 2B (0->2) signal C1 & C0 IMMEDIATELY that x3[6] popped & z3[6] pushed! */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0) */
    sw      a3, 24(a0)          /* 2B (0->2) */
    add     t0, t0, s1          /* 2B (2->0) */
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 28(a0)          /* 2B (2->0) */
    ret                         /* 2B (0->2) */
    .elseif \push_a_x18
    /* Limb 6 on Core 0: push x2[6] & pop z2[6], causally wait ev_x3_done (t1=8/16 -> proves C3 pushed z3[6] -> x18!),
     * stream A[0..3] -> x18 IMMEDIATELY so C2 never stalls on fe_mul(DA), then finish A[6..7] & stream A[4..7]! */
    lw      a3, 24(\src_reg)    /* 2B (0->2) */
    mv      \push_reg, a3       /* 2B (2->0) */
    mv      a4, \pop_reg        /* 2B (0->2) */
    mv      x27, t1             /* 2B (2->0) b_cur_x3 = 8 (even) or 16 (odd) */
    mv      a1, x30             /* 2B (0->2) CAUSALLY WAIT on ev_x3_done (z3[6] already in x18!) */
    lw      s1, 0(a0)           /* 2B (2->0) */
    mv      x18, s1             /* 2B (0->2) push A[0] -> C2! */
    lw      s1, 4(a0)           /* 2B (2->0) */
    mv      x18, s1             /* 2B (0->2) push A[1] -> C2! */
    lw      s1, 8(a0)           /* 2B (2->0) */
    mv      x18, s1             /* 2B (0->2) push A[2] -> C2! */
    lw      s1, 12(a0)          /* 2B (2->0) */
    mv      x18, s1             /* 2B (0->2) push A[3] -> C2! */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    s1, a3, a4          /* 4B (0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 24(a0)          /* 2B (2->0) A[6] */
    sltu    t0, a3, t0          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     a5, a5, t0          /* 2B (2->0) A[7] */
    sw      a5, 28(a0)          /* 2B (0->2) */
    lw      s1, 16(a0)          /* 2B (2->0) */
    mv      x18, s1             /* 2B (0->2) push A[4] -> C2! */
    lw      s1, 20(a0)          /* 2B (2->0) */
    mv      x18, s1             /* 2B (0->2) push A[5] -> C2! */
    mv      x18, a3             /* 2B (2->0) push A[6] -> C2! */
    mv      x18, a5             /* 2B (0->2) push A[7] -> C2! */
    ret                         /* 2B (2->0) */
    .else
    ADD_PF_FIFO_STEP_A \pop_reg, \push_reg, 6, \src_reg
    add     a5, a5, t0          /* 2B (2->0) */
    sw      a5, 28(a0)          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
    .endif
.endm

#ifdef NEED_FE_ADD_X16
#ifdef FE_SQR_REG_INPUT
.macro ADD_PF_X16_REG_A idx, r_dst
    lw      a3, (\idx*4)(sp)    /* 2B (0->2) c.lwsp! */
    mv      x17, a3             /* 2B (2->0) */
    mv      a4, x16             /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t2, a3, a4          /* 4B (0->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    mv      \r_dst, a3          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    add     t0, t0, t2          /* 2B (0->2) */
.endm
.macro ADD_PF_X16_REG_B idx, r_dst
    lw      a3, (\idx*4)(sp)    /* 2B (2->0) c.lwsp! */
    mv      x17, a3             /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    t2, a3, t0          /* 4B (0->0) */
    mv      a4, x16             /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0->0) */
    mv      \r_dst, a3          /* 2B (0->2) */
    add     t0, t0, t2          /* 2B (2->0) */
.endm
    .balign 4
fe_add_x16:
    lw      a3, 28(sp)          /* 2B (0->2) */
    mv      a4, x16             /* 2B (2->0) pop z2[7] FIRST! */
    mv      x17, a3             /* 2B (0->2) push x2[7] SECOND! */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0->0) */
    srli    a4, a3, 31          /* 4B (0->0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a3, a3, 1           /* 2B (2->0) */
    or      t0, t0, a4          /* 4B (0->0) */
    srli    a5, a3, 1           /* 4B (0->0) */
    .option norvc
    li      t2, 19              /* 4B (0->0) */
    .option rvc
    mul     t0, t0, t2          /* 4B (0->0) */
    ADD_PF_X16_REG_A 0, a1
    ADD_PF_X16_REG_B 1, a2
    ADD_PF_X16_REG_A 2, s0
    ADD_PF_X16_REG_B 3, s1
    ADD_PF_X16_REG_A 4, gp
    ADD_PF_X16_REG_B 5, tp
    lw      a3, 24(sp)          /* 2B (0->2) */
    mv      x17, a3             /* 2B (2->0) */
    mv      a4, x16             /* 2B (0->2) */
    mv      x27, t1             /* 2B (2->0) b_cur_x3 = 8 or 16 */
    mv      t2, x30             /* 2B (0->2) CAUSALLY WAIT on ev_x3_done! */
    mv      x18, a1             /* 2B (2->0) push A[0] -> C2! */
    mv      x18, a2             /* 2B (0->2) push A[1] -> C2! */
    mv      x18, s0             /* 2B (2->0) push A[2] -> C2! */
    mv      x18, s1             /* 2B (0->2) push A[3] -> C2! */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t2, a3, a4          /* 4B (0->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    mv      x26, a3             /* 2B (2->0) A[6] -> x26! */
    sltu    t0, a3, t0          /* 4B (0->0) */
    .option norvc
    add     t0, t0, t2          /* 4B (0->0) */
    .option rvc
    add     x27, a5, t0         /* 4B (0->0) A[7] -> x27! */
    mv      x18, gp             /* 2B (0->2) push A[4] -> C2! */
    mv      x18, tp             /* 2B (2->0) push A[5] -> C2! */
    mv      x18, x26            /* 2B (0->2) push A[6] -> C2! */
    mv      x18, x27            /* 2B (2->0) push A[7] -> C2! */
    j       fe_sqr              /* tail-chain straight into fe_sqr (a0 = sp+48)! */
#else
DEFINE_FE_ADD_PF_FIFO_PUSH fe_add_x16, x16, x17, 1, a1, 0, 1
#endif
#endif
#ifdef NEED_FE_ADD_X18
#ifdef FE_SQR_REG_INPUT
.macro ADD_PF_X18_REG_A idx, r_dst
    lw      a3, (\idx*4)(a0)    /* 2B (0->2) */
    mv      x19, a3             /* 2B (2->0) */
    mv      a4, x18             /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t1, a3, a4          /* 4B (0->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    mv      \r_dst, a3          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    add     t0, t0, t1          /* 2B (0->2) */
.endm
.macro ADD_PF_X18_REG_B idx, r_dst
    lw      a3, (\idx*4)(a0)    /* 2B (2->0) */
    mv      x19, a3             /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    t1, a3, t0          /* 4B (0->0) */
    mv      a4, x18             /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0->0) */
    mv      \r_dst, a3          /* 2B (0->2) */
    add     t0, t0, t1          /* 2B (2->0) */
.endm
    .balign 4
fe_add_x18:
    mv      x19, a2             /* 2B (0->2) push DA[7] (live in a2!) FIRST! */
    mv      a4, x18             /* 2B (2->0) pop CB[7] SECOND! */
    add     a3, a2, a4          /* 4B (0->0) */
    sltu    t0, a3, a4          /* 4B (0->0) */
    srli    a4, a3, 31          /* 4B (0->0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a3, a3, 1           /* 2B (2->0) */
    or      t0, t0, a4          /* 4B (0->0) */
    srli    a5, a3, 1           /* 4B (0->0) */
    .option norvc
    li      t1, 19              /* 4B (0->0) */
    .option rvc
    mul     t0, t0, t1          /* 4B (0->0) */
    ADD_PF_X18_REG_A 0, a1
    ADD_PF_X18_REG_B 1, a2
    ADD_PF_X18_REG_A 2, s0
    ADD_PF_X18_REG_B 3, s1
    ADD_PF_X18_REG_A 4, gp
    ADD_PF_X18_REG_B 5, tp
    ADD_PF_X18_REG_A 6, x26
    mv      a0, sp              /* 2B (2->0) output ptr = 0(sp) for fe_sqr! */
    add     x27, a5, t0         /* 4B (0->0) s[7] -> x27! */
    j       fe_sqr              /* tail-chain directly into fe_sqr! */
#else
DEFINE_FE_ADD_PF_FIFO_PUSH fe_add_x18, x18, x19, 0
#endif
#endif
#ifdef NEED_FE_ADD_X19
DEFINE_FE_ADD_PF_FIFO_PUSH fe_add_x19, x19, x18, 0, sp, 1
#endif

/* 0-mis32 Single-Pass Pre-Fold Limb-7-First FIFO-fused fe_sub: a0 = out, a1 = a (pushed -> x19), b = pop(x18).
 * Limb 7 pops z3[7] <- x18 FIRST (causally proves C3 drained x19!), then limbs 0..6 push x3[i] -> x19 FIRST
 * to eliminate all ping-pong round-trip stalls AND eliminates the 2nd borrow pass! (218 B, 0 mis32!) */
#ifdef NEED_FE_SUB_X18_B
.macro SUB_PF_X18_STEP idx
    lw      a3, (\idx*4)(a1)    /* 2B (0->2) */
    mv      x19, a3             /* 2B (2->0) push x3[i] -> Core 3 FIRST! */
    sltu    s1, a3, s0          /* 4B (0) */
    sub     a3, a3, s0          /* 2B (0->2) */
    mv      a4, x18             /* 2B (2->0) pop z3[i] <- Core 3 SECOND! */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, (\idx*4)(a0)    /* 2B (2->0) */
    .option norvc
    add     s0, s0, s1          /* 4B (0) */
    .option rvc
.endm
    .balign 4
fe_sub_x18_b:
    lw      a3, 28(a1)          /* 2B (0->2) */
    mv      a4, x18             /* 2B (2->0) pop z3[7] FIRST! */
    .option norvc
    mv      x19, a3             /* 4B (0)    push x3[7] SECOND! */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    .option norvc
    li      s1, 19              /* 4B (0) */
    .option rvc
    mul     s0, s0, s1          /* 4B (0) */
    lui     a5, 0x80000         /* 4B (0) */
    .option norvc
    or      a5, a5, a3          /* 4B (0) */
    .option rvc
    SUB_PF_X18_STEP 0
    SUB_PF_X18_STEP 1
    SUB_PF_X18_STEP 2
    SUB_PF_X18_STEP 3
    SUB_PF_X18_STEP 4
    SUB_PF_X18_STEP 5
    SUB_PF_X18_STEP 6
    sub     a5, a5, s0          /* 2B */
    sw      a5, 28(a0)          /* 2B */
    ret                         /* 2B */
#endif

/* 0-mis32 Single-Pass Pre-Fold Limb-7-First FIFO-fused fe_sub: a0 = out = b (pushed -> x18!), a = pop(x19).
 * In-place (a0 == b on Core 3). ZERO 2nd borrow pass! (216 B, 0 mis32!) */
#ifdef NEED_FE_SUB_X19_A
#ifdef FE_SQR_REG_INPUT
.macro SUB_PF_X19_REG_STEP idx, r_dst, wide_last=0
    lw      a4, (\idx*4)(a0)    /* 2B (2->0) */
    mv      x18, a4             /* 2B (0->2) push CB[i] -> Core 2 FIRST! */
    mv      a3, x19             /* 2B (2->0) pop DA[i] <- Core 2 SECOND! */
    sltu    t1, a3, t0          /* 4B (0) */
    .option norvc
    sub     a3, a3, t0          /* 4B (0) */
    .option rvc
    sltu    t0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    mv      \r_dst, a3          /* 2B (2->0) */
    .if \wide_last
    .option norvc
    add     t0, t0, t1          /* 4B (0->0) */
    .option rvc
    .else
    add     t0, t0, t1          /* 2B (0->2) */
    .endif
.endm
    .balign 4
fe_sub_x19_a:
    mv      a3, x19             /* 2B (0->2) pop DA[7] FIRST (causally proves C2 drained A & ev_aa)! */
    mv      x18, a2             /* 2B (2->0) push CB[7] (live in a2!) SECOND! */
    sltu    t0, a3, a2          /* 4B (0) */
    sub     a3, a3, a2          /* 2B (0->2) */
    slli    t0, t0, 1           /* 2B (2->0) */
    srli    t1, a3, 31          /* 4B (0) */
    sub     t0, t0, t1          /* 4B (0) */
    addi    t0, t0, 1           /* 2B (0->2) */
    li      t1, 19              /* 2B (2->0) */
    mul     t0, t0, t1          /* 4B (0) */
    lui     a5, 0x80000         /* 4B (0) */
    or      a5, a5, a3          /* 2B (0->2) leaves pc%4==2 for SUB_PF_X19_REG_STEP! */
    SUB_PF_X19_REG_STEP 0, a1
    SUB_PF_X19_REG_STEP 1, a2
    SUB_PF_X19_REG_STEP 2, s0
    SUB_PF_X19_REG_STEP 3, s1
    SUB_PF_X19_REG_STEP 4, gp
    SUB_PF_X19_REG_STEP 5, tp
    SUB_PF_X19_REG_STEP 6, x26, 1
    sub     x27, a5, t0         /* 4B (0->0) t[7] -> x27! */
    j       fe_sqr              /* tail-chain directly into fe_sqr! */
#else
/* SUB_PF_X19_STEP: 24 B exact, entry pc%4==2 -> exit pc%4==2, 0 mis32! */
.macro SUB_PF_X19_STEP idx
    lw      a4, (\idx*4)(a0)    /* 2B (2->0) */
    mv      x18, a4             /* 2B (0->2) push CB[i] -> Core 2 FIRST! */
    mv      a3, x19             /* 2B (2->0) pop DA[i] <- Core 2 SECOND! */
    sltu    s1, a3, s0          /* 4B (0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0) */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, (\idx*4)(a0)    /* 2B (2->0) */
    add     s0, s0, s1          /* 2B (0->2) */
.endm
    .balign 4
fe_sub_x19_a:
    lw      a4, 28(a0)          /* 2B (0->2) */
    mv      x18, a4             /* 2B (2->0) push CB[7] FIRST! */
    .option norvc
    mv      a3, x19             /* 4B (0)    pop DA[7] SECOND! */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    .option norvc
    li      s1, 19              /* 4B (0) */
    .option rvc
    mul     s0, s0, s1          /* 4B (0) */
    lui     a5, 0x80000         /* 4B (0) */
    or      a5, a5, a3          /* 2B (0->2) leaves pc%4==2 for SUB_PF_X19_STEP! */
    SUB_PF_X19_STEP 0
    SUB_PF_X19_STEP 1
    SUB_PF_X19_STEP 2
    SUB_PF_X19_STEP 3
    SUB_PF_X19_STEP 4
    SUB_PF_X19_STEP 5
    SUB_PF_X19_STEP 6
    sub     a5, a5, s0          /* 2B (2->0) */
    sw      a5, 28(a0)          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif
#endif

/* 0-mis32 Single-Pass Pre-Fold Limb-7-First FIFO-fused fe_sub: a0 = out, a = pop(x17), a2 = b (pushed -> x16!),
 * then pushes out[0..7] -> x19 (causally AFTER Core 2 finished pushing x3[7, 0..6] -> x19!). ZERO 2nd pass! */
#ifdef NEED_FE_SUB_X17_A_PUSH_X19
#ifdef FE_SQR_REG_INPUT
.macro SUB_PF_X17_REG_STEP idx, r_dst
    lw      a4, (\idx*4)(a2)    /* 2B (2->0) */
    mv      x16, a4             /* 2B (0->2) push z2[i] -> Core 0 FIRST! */
    mv      a3, x17             /* 2B (2->0) pop x2[i] <- Core 0 SECOND! */
    sltu    s1, a3, s0          /* 4B (0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0) */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    mv      \r_dst, a3          /* 2B (2->0) */
    add     s0, s0, s1          /* 2B (0->2) */
.endm
    .balign 4
fe_sub_x17_a_push_x19:
    lw      a4, 28(a2)          /* 2B (0->2) */
    mv      x16, a4             /* 2B (2->0) push z2[7] FIRST! */
    .option norvc
    mv      a3, x17             /* 4B (0)    pop x2[7] SECOND! */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    .option norvc
    li      s1, 19              /* 4B (0) */
    .option rvc
    mul     s0, s0, s1          /* 4B (0) */
    lui     a5, 0x80000         /* 4B (0) */
    or      a5, a5, a3          /* 2B (0->2) leaves pc%4==2 for SUB_PF_X17_REG_STEP! */
    SUB_PF_X17_REG_STEP 0, a1
    SUB_PF_X17_REG_STEP 1, t0
    SUB_PF_X17_REG_STEP 2, t2
    SUB_PF_X17_REG_STEP 3, x26
    SUB_PF_X17_REG_STEP 4, gp
    SUB_PF_X17_REG_STEP 5, tp
    lw      a4, 24(a2)          /* 2B (2->0) z2[6] (a2 dead after this!) */
    mv      x16, a4             /* 2B (0->2) push z2[6] -> Core 0! */
    mv      a3, x17             /* 2B (2->0) pop x2[6] <- Core 0! */
    .option norvc
    mv      x27, t1             /* 4B (0)    b_cur_x3 = 8 (even) or 16 (odd) */
    .option rvc
    mv      a2, x30             /* 2B (0->2) CAUSALLY WAIT on ev_x3_done! */
    mv      x19, a1             /* 2B (2->0) push B[0] -> C3! */
    mv      x19, t0             /* 2B (0->2) push B[1] -> C3! */
    mv      x19, t2             /* 2B (2->0) push B[2] -> C3! */
    mv      x19, x26            /* 2B (0->2) push B[3] -> C3! */
    mv      a2, t0              /* 2B (2->0) B[1] -> a2 */
    mv      t0, t2              /* 2B (0->2) B[2] -> t0 */
    mv      t1, x26             /* 2B (2->0) B[3] -> t1 */
    sltu    s1, a3, s0          /* 4B (0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0) */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    mv      x26, a3             /* 2B (2->0) B[6] -> x26! */
    add     s0, s0, s1          /* 2B (0->2) */
    sub     a5, a5, s0          /* 2B (2->0) */
    mv      x27, a5             /* 2B (0->2) B[7] -> x27! */
    mv      s0, t0              /* 2B (2->0) B[2] -> s0! */
    mv      s1, t1              /* 2B (0->2) B[3] -> s1! */
    mv      x19, gp             /* 2B (2->0) push B[4] -> C3! */
    mv      x19, tp             /* 2B (0->2) push B[5] -> C3! */
    mv      x19, x26            /* 2B (2->0) push B[6] -> C3! */
    mv      x19, x27            /* 2B (0->2) push B[7] -> C3! */
    j       fe_sqr              /* 2B (2->0) tail-chain straight into fe_sqr (a0 = sp+32)! */
#else
.macro SUB_PF_X17_STEP idx
    lw      a4, (\idx*4)(a2)    /* 2B (2->0) */
    mv      x16, a4             /* 2B (0->2) push z2[i] -> Core 0 FIRST! */
    mv      a3, x17             /* 2B (2->0) pop x2[i] <- Core 0 SECOND! */
    sltu    s1, a3, s0          /* 4B (0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0) */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, (\idx*4)(a0)    /* 2B (2->0) */
    add     s0, s0, s1          /* 2B (0->2) */
.endm
    .balign 4
fe_sub_x17_a_push_x19:
    lw      a4, 28(a2)          /* 2B (0->2) */
    mv      x16, a4             /* 2B (2->0) push z2[7] FIRST! */
    .option norvc
    mv      a3, x17             /* 4B (0)    pop x2[7] SECOND! */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    .option norvc
    li      s1, 19              /* 4B (0) */
    .option rvc
    mul     s0, s0, s1          /* 4B (0) */
    lui     a5, 0x80000         /* 4B (0) */
    or      a5, a5, a3          /* 2B (0->2) leaves pc%4==2 for SUB_PF_X17_STEP! */
    SUB_PF_X17_STEP 0
    SUB_PF_X17_STEP 1
    SUB_PF_X17_STEP 2
    SUB_PF_X17_STEP 3
    SUB_PF_X17_STEP 4
    SUB_PF_X17_STEP 5
    /* Limb 6: push z2[6] -> C0 FIRST (0 delay to C0/C2!), then causally wait ev_x3_done (t1 = 8 or 16)
     * and stream B[0..3] -> x19 IMMEDIATELY so C3 never stalls on fe_mul(CB)! Then finish B[6..7] & stream B[4..7]! */
    lw      a4, 24(a2)          /* 2B (2->0) z2[6] (a2 dead after this!) */
    mv      x16, a4             /* 2B (0->2) push z2[6] -> Core 0! */
    mv      a3, x17             /* 2B (2->0) pop x2[6] <- Core 0! */
    mv      x27, t1             /* 2B (0->2) b_cur_x3 = 8 (even) or 16 (odd) */
    mv      a2, x30             /* 2B (2->0) CAUSALLY WAIT on ev_x3_done! */
    lw      s1, 0(a0)           /* 2B (0->2) */
    mv      x19, s1             /* 2B (2->0) push B[0] -> C3! */
    lw      s1, 4(a0)           /* 2B (0->2) */
    mv      x19, s1             /* 2B (2->0) push B[1] -> C3! */
    lw      s1, 8(a0)           /* 2B (0->2) */
    mv      x19, s1             /* 2B (2->0) push B[2] -> C3! */
    lw      s1, 12(a0)          /* 2B (0->2) */
    mv      x19, s1             /* 2B (2->0) push B[3] -> C3! */
    sltu    s1, a3, s0          /* 4B (0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0) */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, 24(a0)          /* 2B (2->0) B[6] */
    add     s0, s0, s1          /* 2B (0->2) */
    sub     a5, a5, s0          /* 2B (2->0) B[7] */
    sw      a5, 28(a0)          /* 2B (0->2) */
    lw      s1, 16(a0)          /* 2B (2->0) */
    mv      x19, s1             /* 2B (0->2) push B[4] -> C3! */
    lw      s1, 20(a0)          /* 2B (2->0) */
    mv      x19, s1             /* 2B (0->2) push B[5] -> C3! */
    mv      x19, a3             /* 2B (2->0) push B[6] -> C3! */
    mv      x19, a5             /* 2B (0->2) push B[7] -> C3! */
    ret                         /* 2B (2->0) */
#endif
#endif

/* 100% 4B-aligned single-pass pre-fold 8x-unrolled fe_sub (ZERO 2nd pass! 356 cyc, 0 mis32!)
 * a0 = a - b + k*p (exact for ANY a, b < 2^256, arbitrary aliasing, outputs < 2^256). */
#ifdef NEED_FE_SUB_PREFOLD
.macro SUB_PF_STEP idx
    lw      a3, (\idx*4)(a1)
    sltu    s1, a3, s0
    sub     a3, a3, s0
    lw      a4, (\idx*4)(a2)
    sltu    s0, a3, a4
    sub     a3, a3, a4
    sw      a3, (\idx*4)(a0)
    add     s0, s0, s1
.endm
    .balign 4
fe_sub:
    lw      a3, 28(a1)
    lw      a4, 28(a2)
    sltu    s0, a3, a4
    sub     a3, a3, a4
    slli    s0, s0, 1
    srli    s1, a3, 31
    sub     s0, s0, s1
    li      s1, 19
    .option norvc
    addi    s0, s0, 1
    .option rvc
    mul     s0, s0, s1
    lui     a5, 0x80000
    or      a5, a5, a3
    SUB_PF_STEP 0
    SUB_PF_STEP 1
    SUB_PF_STEP 2
    SUB_PF_STEP 3
    SUB_PF_STEP 4
    SUB_PF_STEP 5
    SUB_PF_STEP 6
    sub     a5, a5, s0
    sw      a5, 28(a0)
    ret
#endif

/* 100% 4B-aligned single-pass pre-fold fused fe_madd_a24:
 * a0 = a2 + 121665 * a1 mod p (a1 = E, a2 = AA). ZERO 2nd pass! Eliminates fe_add on Core 1! 0 mis32! */
#ifdef NEED_FE_MADD_A24
.macro MADD_STEP off
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    mul     a5, a3, s0
    mulhu   s1, a3, s0
    .option norvc
    add     a4, a4, a5
    .option rvc
    sltu    a5, a4, a5
    add     a4, a4, t0
    sw      a4, \off(a0)
    sltu    t0, a4, t0
    add     s1, s1, a5
    add     t0, t0, s1
.endm
    .balign 4
fe_madd_a24:
    lui     s0, 0x1e
    lw      a3, 28(a1)
    addi    s0, s0, -1215
    mul     a5, a3, s0
    mulhu   t0, a3, s0
    lw      a4, 28(a2)
    add     a4, a4, a5
    sltu    s1, a4, a5
    add     t0, t0, s1
    slli    t0, t0, 1
    srli    a3, a4, 31
    or      t0, t0, a3
    slli    a4, a4, 1
    li      s1, 19
    mul     t0, t0, s1
    srli    gp, a4, 1
    li      t1, 7
    .balign 4
.Lmadd_1x:
    MADD_STEP 0
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a0, a0, 4
    addi    t1, t1, -1
    .option norvc
    bnez    t1, .Lmadd_1x
    .option rvc
    add     a4, gp, t0
    sw      a4, 0(a0)
    ret
#endif

/* ============================================================================
 * 0-mis32 Ping-Pong WMAC_PP 4-Limb Sliding-Window fe_mul (using x26 + x27!)
 *   - MUL_WIN4_B:     Full 4x-unrolled Pass 1 + Pass 2 (~3,210 cyc, 0 mis32!)
 *   - MUL_WIN4_SH_PP: Shared 4x-unrolled Pass 1 + Pass 2 (~3,330 cyc, 0 mis32!)
 *   - MUL_WIN_1x4_PP: Compact 1x Pass 1 + 4x Pass 2 (~3,310 cyc, 0 mis32!)
 *   - MUL_A_FIFO:     Pop a[0..3] & a[4..7] straight from FIFO reg (72 B stack!)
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

/* P1_STEP_PP: 96 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32! */
.macro P1_STEP_PP b_off, sp_off, w0, w1, w2, w3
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

/* P2_STEP_PP: 104 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32! */
.macro P2_STEP_PP b_off, sp_off, w0, w1, w2, w3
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

#ifdef MUL_WIN4_B
    .balign 4
fe_mul:
    addi    sp, sp, -MUL_FRAME_SZ
    sw      ra, MUL_RA_OFF(sp)
#ifndef MUL_A0_FIXED_32
    sw      a0, MUL_A0_OFF(sp)
#endif
#ifdef MUL_A_FIFO
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
#else
    sw      a1, MUL_A1_OFF(sp)
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    .balign 4
    lw      gp,  8(a1)
    lw      tp, 12(a1)
#endif
#ifdef MUL_WIN4_B_FAST_J0_P2
    /* Peeled j = 0 (Pass 1 + Pass 2 share .Lmul_j0_tail via jal a3 -> +24 B total, 0 mis32!) */
    .balign 4
    lw      x27, 0(a2)          /* 4B (0->0) */
    mul     a3, s0, x27         /* 4B (0->0) */
    mulhu   ra, s0, x27         /* 4B (0->0) */
    sw      a3, 0(sp)           /* 2B (0->2) */
    mv      a1, sp              /* 2B (2->0) */
    jal     a3, .Lmul_j0_tail   /* 4B (0->0) sets t1,t2,x26,t0 and a0=2! */
.Lp1_4b:
    P1_STEP_PP  4,  4, t1,  t2,  x26, t0
    P1_STEP_PP  8,  8, t2,  x26, t0,  t1
    P1_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a0, a0, -1          /* 2B (0->2) c.addi! */
    beqz    a0, .Lp1_done       /* 2B (2->0) c.beqz! */
    P1_STEP_PP 16, 16, t0,  t1,  t2,  x26
    addi    a2, a2, 16          /* 2B (0->2) */
    addi    a1, a1, 16          /* 2B (2->0) */
    j       .Lp1_4b             /* 2B (0->2) c.j! */
.Lp1_done:
    sw      t0, 32(sp)          /* 2B (2->0) */
    sw      t1, 36(sp)          /* 2B (0->2) */
    sw      t2, 40(sp)          /* 2B (2->0) */
    sw      x26, 44(sp)         /* 2B (0->2) */

    addi    a2, a2, -16         /* 2B (2->0) */
#elif defined(MUL_WIN4_B_FAST_J0)
    /* Peeled j = 0 (t0=t1=t2=x26=0 -> saves 18 insns / ~72 cyc per fe_mul, 0 mis32!) */
    .balign 4
    lw      x27, 0(a2)          /* 4B (0->0) */
    mul     a3, s0, x27         /* 4B (0->0) */
    mulhu   ra, s0, x27         /* 4B (0->0) */
    mul     t1, s1, x27         /* 4B (0->0) */
    mulhu   a4, s1, x27         /* 4B (0->0) */
    add     t1, t1, ra          /* 2B (0->2) */
    sw      a3, 0(sp)           /* 2B (2->0) */
    sltu    a5, t1, ra          /* 4B (0->0) */
    mul     t2, gp, x27         /* 4B (0->0) */
    mulhu   ra, gp, x27         /* 4B (0->0) */
    add     a4, a4, a5          /* 2B (0->2) */
    add     t2, t2, a4          /* 2B (2->0) */
    sltu    a5, t2, a4          /* 4B (0->0) */
    mul     x26, tp, x27        /* 4B (0->0) */
    mulhu   t0, tp, x27         /* 4B (0->0) */
    add     ra, ra, a5          /* 2B (0->2) */
    add     x26, x26, ra        /* 2B (2->0) */
    sltu    a5, x26, ra         /* 4B (0->0) */
    add     t0, t0, a5          /* 2B (0->2) */
    mv      a1, sp              /* 2B (2->0) */
    .option norvc
    li      a0, 2               /* 4B (0->0) */
    .option rvc
.Lp1_4b:
    P1_STEP_PP  4,  4, t1,  t2,  x26, t0
    P1_STEP_PP  8,  8, t2,  x26, t0,  t1
    P1_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a0, a0, -1          /* 2B (0->2) c.addi! */
    beqz    a0, .Lp1_done       /* 2B (2->0) c.beqz! */
    P1_STEP_PP 16, 16, t0,  t1,  t2,  x26
    addi    a2, a2, 16          /* 2B (0->2) */
    addi    a1, a1, 16          /* 2B (2->0) */
    j       .Lp1_4b             /* 2B (0->2) c.j! */
.Lp1_done:
    sw      t0, 32(sp)          /* 2B (2->0) */
    sw      t1, 36(sp)          /* 2B (0->2) */
    sw      t2, 40(sp)          /* 2B (2->0) */
    sw      x26, 44(sp)         /* 2B (0->2) */

    addi    a2, a2, -16         /* 2B (2->0) */
#else
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    mv      a1, sp
    li      a0, 2
    .balign 4
.Lp1_4b:
    P1_STEP_PP  0,  0, t0,  t1,  t2,  x26
    P1_STEP_PP  4,  4, t1,  t2,  x26, t0
    P1_STEP_PP  8,  8, t2,  x26, t0,  t1
    P1_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp1_4b
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)

    addi    a2, a2, -32
#endif
#ifdef MUL_A_FIFO
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
#else
    lw      a1, MUL_A1_OFF(sp)
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    .balign 4
    lw      gp, 24(a1)
    lw      tp, 28(a1)
#endif
#ifdef MUL_WIN4_B_FAST_J0_P2
    /* Peeled j = 0 of Pass 2 (shares .Lmul_j0_tail with Pass 1 -> saves ~52 cyc/mul, 0 mis32!) */
    .balign 4
    lw      x27, 0(a2)          /* 4B (0->0) */
    mul     a3, s0, x27         /* 4B (0->0) */
    mulhu   ra, s0, x27         /* 4B (0->0) */
    lw      a4, 16(sp)          /* 2B (0->2) c.lwsp */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    a5, a3, a4          /* 4B (0->0) */
    sw      a3, 16(sp)          /* 2B (0->2) c.swsp */
    add     ra, ra, a5          /* 2B (2->0) */
    .option norvc
    addi    a1, sp, 16          /* 4B (0->0) */
    .option rvc
    jal     a3, .Lmul_j0_tail   /* 4B (0->0) sets t1,t2,x26,t0 and a0=2! */
.Lp2_4b:
    P2_STEP_PP  4,  4, t1,  t2,  x26, t0
    P2_STEP_PP  8,  8, t2,  x26, t0,  t1
    P2_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a0, a0, -1          /* 2B (0->2) */
    beqz    a0, .Lp2_done       /* 2B (2->0) */
    P2_STEP_PP 16, 16, t0,  t1,  t2,  x26
    addi    a2, a2, 16          /* 2B (0->2) */
    addi    a1, a1, 16          /* 2B (2->0) */
    j       .Lp2_4b             /* 2B (0->2) */
.Lp2_done:
#else
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a1, sp, 16
    li      a0, 2
    .balign 4
.Lp2_4b:
    P2_STEP_PP  0,  0, t0,  t1,  t2,  x26
    P2_STEP_PP  4,  4, t1,  t2,  x26, t0
    P2_STEP_PP  8,  8, t2,  x26, t0,  t1
    P2_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp2_4b
#endif
    mv      gp, t0              /* t[12..14] live in gp, x27, t1 -> RED_STEP_REG! */
    mv      x27, t1
    mv      t1, t2
    mv      a3, x26             /* pass hi[7] directly to .Lreduce512 in a3! */

#ifdef MUL_A0_FIXED_32
    addi    a0, sp, MUL_FRAME_SZ + 32
#else
    lw      a0, MUL_A0_OFF(sp)
#endif
    lw      ra, MUL_RA_OFF(sp)
#ifdef SQR_STREAM_SPLIT_T
    li      a1, 0
#endif
    j       .Lreduce512
#ifdef MUL_WIN4_B_FAST_J0_P2
    .balign 4
.Lmul_j0_tail:
    mul     t1, s1, x27         /* 4B (0->0) */
    mulhu   a4, s1, x27         /* 4B (0->0) */
    add     t1, t1, ra          /* 2B (0->2) */
    li      a0, 2               /* 2B (2->0) */
    sltu    a5, t1, ra          /* 4B (0->0) */
    mul     t2, gp, x27         /* 4B (0->0) */
    mulhu   ra, gp, x27         /* 4B (0->0) */
    add     a4, a4, a5          /* 2B (0->2) */
    add     t2, t2, a4          /* 2B (2->0) */
    sltu    a5, t2, a4          /* 4B (0->0) */
    mul     x26, tp, x27        /* 4B (0->0) */
    mulhu   t0, tp, x27         /* 4B (0->0) */
    add     ra, ra, a5          /* 2B (0->2) */
    add     x26, x26, ra        /* 2B (2->0) */
    sltu    a5, x26, ra         /* 4B (0->0) */
    add     t0, t0, a5          /* 2B (0->2) */
    jr      a3                  /* 2B (2->0) */
#endif
#endif

#ifdef MUL_WIN4_SH_PP
    .balign 4
fe_mul:
    addi    sp, sp, -MUL_FRAME_SZ
    sw      ra, MUL_RA_OFF(sp)
#ifndef MUL_A0_FIXED_32
    sw      a0, MUL_A0_OFF(sp)
#endif
#ifndef MUL_A_FIFO
    sw      a1, MUL_A1_OFF(sp)
#endif
    sw      zero,  0(sp)
    sw      zero,  4(sp)
    sw      zero,  8(sp)
    sw      zero, 12(sp)
    sw      zero, 16(sp)
    sw      zero, 20(sp)
    sw      zero, 24(sp)
    sw      zero, 28(sp)

#ifdef MUL_A_FIFO
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
#else
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    .balign 4
    lw      gp,  8(a1)
    lw      tp, 12(a1)
#endif
    mv      a1, sp
#ifdef MUL_WIN4_SH_PP_FAST_J0
    .balign 4
.Lp_sh_start:
    /* Peeled j = 0 shared by BOTH Pass 1 and Pass 2 (~136 cyc saved per fe_mul, 0 mis32!) */
    lw      x27, 0(a2)          /* 4B (0->0) */
    mul     a3, s0, x27         /* 4B (0->0) */
    mulhu   ra, s0, x27         /* 4B (0->0) */
    lw      a4, 0(a1)           /* 2B (0->2) c.lw */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    a5, a3, a4          /* 4B (0->0) */
    sw      a3, 0(a1)           /* 2B (0->2) c.sw */
    add     ra, ra, a5          /* 2B (2->0) */
    mul     t1, s1, x27         /* 4B (0->0) */
    mulhu   a4, s1, x27         /* 4B (0->0) */
    add     t1, t1, ra          /* 2B (0->2) */
    li      a0, 2               /* 2B (2->0) */
    sltu    a5, t1, ra          /* 4B (0->0) */
    mul     t2, gp, x27         /* 4B (0->0) */
    mulhu   ra, gp, x27         /* 4B (0->0) */
    add     a4, a4, a5          /* 2B (0->2) */
    add     t2, t2, a4          /* 2B (2->0) */
    sltu    a5, t2, a4          /* 4B (0->0) */
    mul     x26, tp, x27        /* 4B (0->0) */
    mulhu   t0, tp, x27         /* 4B (0->0) */
    add     ra, ra, a5          /* 2B (0->2) */
    add     x26, x26, ra        /* 2B (2->0) */
    sltu    a5, x26, ra         /* 4B (0->0) */
    .option norvc
    add     t0, t0, a5          /* 4B (0->0) */
    .option rvc
.Lp_sh:
    P2_STEP_PP  4,  4, t1,  t2,  x26, t0
    P2_STEP_PP  8,  8, t2,  x26, t0,  t1
    P2_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a0, a0, -1          /* 2B (0->2) */
    beqz    a0, .Lp_sh_end      /* 2B (2->0) */
    P2_STEP_PP 16, 16, t0,  t1,  t2,  x26
    addi    a2, a2, 16          /* 2B (0->2) */
    addi    a1, a1, 16          /* 2B (2->0) */
    j       .Lp_sh              /* 2B (0->2) */
.Lp_sh_end:
    addi    a3, sp, 16          /* 2B (2->0) c.addi4spn */
    bne     a1, a3, .Lp_sh_done /* 4B (0->0) */
    sw      t0, 32(sp)          /* 2B (0->2) */
    sw      t1, 36(sp)          /* 2B (2->0) */
    sw      t2, 40(sp)          /* 2B (0->2) */
    sw      x26, 44(sp)         /* 2B (2->0) */
    addi    a2, a2, -16         /* 2B (0->2) (a1 is ALREADY sp + 16!) */
#ifdef MUL_A_FIFO
    mv      s0, MUL_A_FIFO      /* 2B (2->0) */
    mv      s1, MUL_A_FIFO      /* 2B (0->2) */
    mv      gp, MUL_A_FIFO      /* 2B (2->0) */
    mv      tp, MUL_A_FIFO      /* 2B (0->2) */
#else
    lw      a1, MUL_A1_OFF(sp)
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    .balign 4
    lw      gp, 24(a1)
    lw      tp, 28(a1)
    addi    a1, sp, 16
#endif
    j       .Lp_sh_start
#else
    li      a0, 2
.Lp_sh_start:
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    .balign 4
.Lp_sh:
    P2_STEP_PP  0,  0, t0,  t1,  t2,  x26
    P2_STEP_PP  4,  4, t1,  t2,  x26, t0
    P2_STEP_PP  8,  8, t2,  x26, t0,  t1
    P2_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp_sh
    .option norvc
    addi    a3, sp, 32
    .option rvc
    bne     a1, a3, .Lp_sh_done
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    addi    a2, a2, -32
#ifdef MUL_A_FIFO
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
#else
    lw      a1, MUL_A1_OFF(sp)
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    .balign 4
    lw      gp, 24(a1)
    lw      tp, 28(a1)
#endif
    addi    a1, sp, 16
    li      a0, 2
    j       .Lp_sh_start
#endif
.Lp_sh_done:
    mv      gp, t0              /* t[12..14] live in gp, x27, t1 -> RED_STEP_REG! */
    mv      x27, t1
    mv      t1, t2
    mv      a3, x26             /* pass hi[7] directly to .Lreduce512 in a3! */
#ifdef MUL_A0_FIXED_32
    addi    a0, sp, MUL_FRAME_SZ + 32
#else
    lw      a0, MUL_A0_OFF(sp)
#endif
    lw      ra, MUL_RA_OFF(sp)
#ifdef SQR_STREAM_SPLIT_T
    li      a1, 0
#endif
    j       .Lreduce512
#ifdef MUL_WIN4_B_FAST_J0_P2
    .balign 4
.Lmul_j0_tail:
    mul     t1, s1, x27         /* 4B (0->0) */
    mulhu   a4, s1, x27         /* 4B (0->0) */
    add     t1, t1, ra          /* 2B (0->2) */
    li      a0, 2               /* 2B (2->0) */
    sltu    a5, t1, ra          /* 4B (0->0) */
    mul     t2, gp, x27         /* 4B (0->0) */
    mulhu   ra, gp, x27         /* 4B (0->0) */
    add     a4, a4, a5          /* 2B (0->2) */
    add     t2, t2, a4          /* 2B (2->0) */
    sltu    a5, t2, a4          /* 4B (0->0) */
    mul     x26, tp, x27        /* 4B (0->0) */
    mulhu   t0, tp, x27         /* 4B (0->0) */
    add     ra, ra, a5          /* 2B (0->2) */
    add     x26, x26, ra        /* 2B (2->0) */
    sltu    a5, x26, ra         /* 4B (0->0) */
    add     t0, t0, a5          /* 2B (0->2) */
    jr      a3                  /* 2B (2->0) */
#endif
#endif

#ifdef MUL_WIN_1x4_PP
    .balign 4
fe_mul:
    addi    sp, sp, -MUL_FRAME_SZ
    sw      ra, MUL_RA_OFF(sp)
#ifndef MUL_A0_FIXED_32
    sw      a0, MUL_A0_OFF(sp)
#endif
#ifdef MUL_A_FIFO
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
#else
    sw      a1, MUL_A1_OFF(sp)
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    .balign 4
    lw      gp,  8(a1)
    lw      tp, 12(a1)
#endif
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    mv      a1, sp
    li      a0, 8
    .balign 4
.Lp1_1x4p:
    P1_STEP_PP 0, 0, t0, t1, t2, x26
    mv      a3, t0
    mv      t0, t1
    mv      t1, t2
    mv      t2, x26
    mv      x26, a3
    addi    a2, a2, 4
    addi    a1, a1, 4
    addi    a0, a0, -1
    bnez    a0, .Lp1_1x4p
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)

    addi    a2, a2, -32
#ifdef MUL_A_FIFO
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
#else
    lw      a1, MUL_A1_OFF(sp)
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    .balign 4
    lw      gp, 24(a1)
    lw      tp, 28(a1)
#endif
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a1, sp, 16
    li      a0, 2
    .balign 4
.Lp2_1x4p:
    P2_STEP_PP  0,  0, t0,  t1,  t2,  x26
    P2_STEP_PP  4,  4, t1,  t2,  x26, t0
    P2_STEP_PP  8,  8, t2,  x26, t0,  t1
    P2_STEP_PP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp2_1x4p
    mv      gp, t0              /* t[12..14] live in gp, x27, t1 -> RED_STEP_REG! */
    mv      x27, t1
    mv      t1, t2
    mv      a3, x26             /* pass hi[7] directly to .Lreduce512 in a3! */

#ifdef MUL_A0_FIXED_32
    addi    a0, sp, MUL_FRAME_SZ + 32
#else
    lw      a0, MUL_A0_OFF(sp)
#endif
    lw      ra, MUL_RA_OFF(sp)
#ifdef SQR_STREAM_SPLIT_T
    li      a1, 0
#endif
    j       .Lreduce512
#ifdef MUL_WIN4_B_FAST_J0_P2
    .balign 4
.Lmul_j0_tail:
    mul     t1, s1, x27         /* 4B (0->0) */
    mulhu   a4, s1, x27         /* 4B (0->0) */
    add     t1, t1, ra          /* 2B (0->2) */
    li      a0, 2               /* 2B (2->0) */
    sltu    a5, t1, ra          /* 4B (0->0) */
    mul     t2, gp, x27         /* 4B (0->0) */
    mulhu   ra, gp, x27         /* 4B (0->0) */
    add     a4, a4, a5          /* 2B (0->2) */
    add     t2, t2, a4          /* 2B (2->0) */
    sltu    a5, t2, a4          /* 4B (0->0) */
    mul     x26, tp, x27        /* 4B (0->0) */
    mulhu   t0, tp, x27         /* 4B (0->0) */
    add     ra, ra, a5          /* 2B (0->2) */
    add     x26, x26, ra        /* 2B (2->0) */
    sltu    a5, x26, ra         /* 4B (0->0) */
    add     t0, t0, a5          /* 2B (0->2) */
    jr      a3                  /* 2B (2->0) */
#endif
#endif

/* ============================================================================
 * 0-mis32 WMAC_PP 3-Limb Sliding-Window fe_mul_3rows_push (0 stack buffer! Streams 11w -> SPLIT_MUL_FIFO!)
 *   Inputs: a1 = x1 (32 B), pops b[0..2] from MUL_B_FIFO
 *   - NEED_SPLIT_MUL_3ROWS_3X: 3x-unrolled rotating (0 mv, ~268 B)
 *   - NEED_SPLIT_MUL_3ROWS_2X: 2x-unrolled (4 mv/2 limbs, ~196 B, saves 72 B!)
 * ============================================================================ */
#if defined(NEED_SPLIT_MUL_3ROWS_2X) || defined(NEED_SPLIT_MUL_3ROWS_3X)
/* W3_STEP_PP: 72 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32! */
.macro W3_STEP_PP a_off, w0, w1, w2
    lw      x27, \a_off(a1)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a3, a3, \w0
    mv      SPLIT_MUL_FIFO, a3
    sltu    a5, a3, \w0
    .option norvc
    add     ra, ra, a5
    .option rvc
    WMAC_PP s1, \w1, ra, a4
    WMAC_PP gp, \w2, a4, \w0
.endm

    .balign 4
fe_mul_3rows_push:
    mv      x26, ra             /* 0-stack save of ra in x26 (saves 16 cyc/iter + 8 B!) */
    mv      s0, MUL_B_FIFO
    mv      s1, MUL_B_FIFO
    mv      gp, MUL_B_FIFO
#ifdef SPLIT_MUL_3ROWS_FAST_K0
    /* Specialized k = 0 (t0=t1=t2=0 -> 14 insns, 0 mis32, saves ~48 cyc/iter!) */
    .balign 4
    lw      x27, 0(a1)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    mul     t1, s1, x27
    mulhu   a4, s1, x27
    mv      SPLIT_MUL_FIFO, a3
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, x27
    mulhu   t0, gp, x27
    .option norvc
    add     a4, a4, a5
    .option rvc
    add     t2, t2, a4
    li      a0, 3
    sltu    a5, t2, a4
    add     t0, t0, a5
    .balign 4
.L3rw_3x:
    W3_STEP_PP 4, t1, t2, t0
    addi    a0, a0, -1
    beqz    a0, .L3rw_done
    W3_STEP_PP 8, t2, t0, t1
    W3_STEP_PP 12, t0, t1, t2
    addi    a1, a1, 12
    j       .L3rw_3x
.L3rw_done:
    mv      SPLIT_MUL_FIFO, t2
    mv      SPLIT_MUL_FIFO, t0
    mv      SPLIT_MUL_FIFO, t1
#else
    li      t0, 0
    li      t1, 0
    li      t2, 0
#ifdef NEED_SPLIT_MUL_3ROWS_3X
    li      a0, 3
    .balign 4
.L3rw_3x:
    W3_STEP_PP 0, t0, t1, t2
    W3_STEP_PP 4, t1, t2, t0
    addi    a0, a0, -1
    beqz    a0, .L3rw_done
    W3_STEP_PP 8, t2, t0, t1
    addi    a1, a1, 12
    j       .L3rw_3x
.L3rw_done:
    mv      SPLIT_MUL_FIFO, t2
    mv      SPLIT_MUL_FIFO, t0
    mv      SPLIT_MUL_FIFO, t1
#else
    li      a0, 4
    .balign 4
.L3rw_2x:
    W3_STEP_PP 0, t0, t1, t2
    W3_STEP_PP 4, t1, t2, t0
    addi    a1, a1, 8
    addi    a0, a0, -1
    beqz    a0, .L3rw_done
    mv      a3, t0
    mv      t0, t2
    mv      t2, t1
    mv      t1, a3
    j       .L3rw_2x
.L3rw_done:
    mv      SPLIT_MUL_FIFO, t2
    mv      SPLIT_MUL_FIFO, t0
    mv      SPLIT_MUL_FIFO, t1
#endif
#endif
    jr      x26
#endif

/* ============================================================================
 * Core 3 (3,3,2) Split z3' = x1 * t: Fused 2-Row Sliding Window + Single-Pass FIFO Merge!
 *   Eliminates ALL 8 intermediate stack stores & reloads of r_lo2[2..9]!
 *   Falls straight into shared .Lreduce512 (MUL_FRAME_SZ = 72 B stack)! 0 mis32!
 *   Inputs: a0 = out (z3'), a1 = x1 (32 B), a2 = t (only t[0..1] read!)
 * ============================================================================ */
#ifdef NEED_SPLIT_MUL_LO2_FUSED
/* W2_STEP_PP_20: 42 B exact, entry pc%4==2 -> exit pc%4==0, 0 mis32, ZERO mv, ZERO addi a1!
 * Outputs a3 = r_lo2[k], swaps w1 = next w0 and w0 = next w1 in-place! */
.macro W2_STEP_PP_20 x_off, w0, w1
    lw      a5, \x_off(a1)      /* 2B (2->0) c.lw! */
    mul     a3, s0, a5          /* 4B (0) */
    mulhu   ra, s0, a5          /* 4B (0) */
    mul     a4, s1, a5          /* 4B (0) */
    mulhu   a5, s1, a5          /* 4B (0) */
    add     a3, a3, \w0         /* 2B (0->2) */
    add     \w1, \w1, a4        /* 2B (2->0) */
    sltu    \w0, a3, \w0        /* 4B (0) */
    sltu    a4, \w1, a4         /* 4B (0) */
    add     ra, ra, \w0         /* 2B (0->2) */
    add     \w1, \w1, ra        /* 2B (2->0) w1 = next w0! */
    sltu    \w0, \w1, ra        /* 4B (0) */
    add     \w0, \w0, a5        /* 2B (0->2) */
    add     \w0, \w0, a4        /* 2B (2->0) w0 = next w1! */
.endm

/* FUSED_REG_MERGE: 28 B exact, 0 mis32! Merges register r_lo2[8/9] + x17 + x19 + x26 -> off(sp)! */
.macro FUSED_REG_MERGE reg, off
    mv      a4, x17
    add     \reg, \reg, a4
    sltu    gp, \reg, a4
    mv      a5, x19
    add     \reg, \reg, a5
    sltu    tp, \reg, a5
    add     \reg, \reg, x26
    sw      \reg, \off(sp)
    sltu    x26, \reg, x26
    add     gp, gp, tp
    add     x26, x26, gp
.endm

/* FUSED_HI_STEP: 24 B exact, 0 mis32! Merges x17 + x19 + x26 -> off(sp)! */
.macro FUSED_HI_STEP off
    mv      a3, x17
    mv      a5, x19
    .option norvc
    add     a3, a3, a5
    .option rvc
    sltu    gp, a3, a5
    add     a3, a3, x26
    sw      a3, \off(sp)
    sltu    x26, a3, x26
    .option norvc
    add     x26, x26, gp
    .option rvc
.endm

    .balign 4
fe_mul_lo2_3way:
    /* Tail-chained directly from .Lred_stream_t (sp = sp_main - MUL_FRAME_SZ, a0 = &t[0], MUL_RA_OFF(sp) = ra)! */
    lw      s0, 0(a0)                   /* 2B (0->2) t[0] */
    lw      s1, 4(a0)                   /* 2B (2->0) t[1] */
    addi    a1, sp, MUL_FRAME_SZ + 64   /* 2B (0->2) c.addi4spn a1, sp, 120 (&x1[0])! */

    /* k = 0 (entry pc%4==2 -> exit pc%4==2, 0 mis32!) */
    lw      a5, 0(a1)                   /* 2B (2->0) c.lw */
    mul     a3, s0, a5                  /* 4B (0) */
    mulhu   ra, s0, a5                  /* 4B (0) */
    mul     t0, s1, a5                  /* 4B (0) */
    mulhu   t1, s1, a5                  /* 4B (0) */
    sw      a3, 0(sp)                   /* 2B (0->2) */
    add     t0, t0, ra                  /* 2B (2->0) */
    sltu    a5, t0, ra                  /* 4B (0) */
    add     t1, t1, a5                  /* 2B (0->2) */

    /* k = 1 (unrolled 0-mis32 W2_STEP_PP_20, 2->2) */
    W2_STEP_PP_20 4, t0, t1
    sw      a3, 4(sp)                   /* 2B (0->2) */

    /* k = 2 (unrolled 0-mis32 W2_STEP_PP_20, specialized x26 == 0!, 2->2) */
    W2_STEP_PP_20 8, t1, t0
    mv      a4, x17                     /* 2B (0->2) */
    add     a3, a3, a4                  /* 2B (2->0) */
    sltu    x26, a3, a4                 /* 4B (0) */
    sw      a3, 8(sp)                   /* 2B (0->2) */

    /* k = 3 (unrolled 0-mis32 W2_STEP_PP_20, 2->2) */
    W2_STEP_PP_20 12, t0, t1
    mv      a4, x17                     /* 2B (0->2) */
    add     a3, a3, a4                  /* 2B (2->0) */
    sltu    gp, a3, a4                  /* 4B (0) */
    add     a3, a3, x26                 /* 2B (0->2) */
    sw      a3, 12(sp)                  /* 2B (2->0) */
    sltu    x26, a3, x26                /* 4B (0) */
    add     x26, x26, gp                /* 2B (0->2) */

    /* k = 4 (unrolled 0-mis32 W2_STEP_PP_20, 2->2, leaves t0=w0, t1=w1!) */
    W2_STEP_PP_20 16, t1, t0
    mv      a4, x17                     /* 2B (0->2) */
    add     a3, a3, a4                  /* 2B (2->0) */
    sltu    gp, a3, a4                  /* 4B (0) */
    add     a3, a3, x26                 /* 2B (0->2) */
    sw      a3, 16(sp)                  /* 2B (2->0) */
    sltu    x26, a3, x26                /* 4B (0) */
    add     x26, x26, gp                /* 2B (0->2) */

    /* k = 5..7 (unrolled 0-mis32 W2_STEP_PP_20 + fused merge, ZERO loop/addi/mv!) */
.macro FUSED_W2_MERGE off, w0, w1, exit_p2
    W2_STEP_PP_20 \off, \w0, \w1
    mv      a4, x17
    add     a3, a3, a4
    sltu    gp, a3, a4
    mv      a5, x19
    add     a3, a3, a5
    sltu    tp, a3, a5
    add     a3, a3, x26
    sw      a3, \off(sp)
    sltu    x26, a3, x26
    .if \exit_p2
    .option norvc
    add     gp, gp, tp
    .option rvc
    .else
    add     gp, gp, tp
    .endif
    add     x26, x26, gp
.endm
    FUSED_W2_MERGE 20, t0, t1, 1
    FUSED_W2_MERGE 24, t1, t0, 1
    FUSED_W2_MERGE 28, t0, t1, 0

    /* k = 8..9 (unrolled 0-mis32 straight from t0 & t1 registers, ZERO stack store/reload!) */
    FUSED_REG_MERGE t1, 32
    FUSED_REG_MERGE t0, 36

    /* k = 10..11 (unrolled 0-mis32: x17 + x19 + m_carry -> 40..44(sp)!) */
    FUSED_HI_STEP 40
    FUSED_HI_STEP 44

    /* k = 12..15 (unrolled 0-mis32, t[12..15] straight into gp, x27, t1, a3; pop #11 LAST!) */
    mv      gp, x17
    mv      a5, x19
    .option norvc
    add     gp, gp, a5
    .option rvc
    sltu    a4, gp, a5
    .option norvc
    add     gp, gp, x26
    .option rvc
    sltu    x26, gp, x26
    .option norvc
    add     x26, x26, a4
    .option rvc

    mv      x27, x19
    add     x27, x27, x26
    sltu    x26, x27, x26
    mv      t1, x19
    add     t1, t1, x26
    sltu    x26, t1, x26
    mv      a3, x19
    add     a3, a3, x26
    addi    a0, sp, MUL_FRAME_SZ
    lw      ra, MUL_RA_OFF(sp)
#ifdef SQR_STREAM_SPLIT_T
    li      a1, 0
#endif
    /* Fall through to .Lreduce512! */
#endif

/* ============================================================================
 * Single-pass 100% 4B-aligned .Lreduce512 (48 B stack: t[12..15] in gp, x27, t1, a3!)
 *   With SQR_STREAM_SPLIT_T: when a1 != 0 (fe_sqr on Core 3), streams t[2..4] -> x18
 *   and t[5..7] -> x16 directly without storing to memory!
 * ============================================================================ */
/* 30 B 0-mis32 RED_A (0->2) and RED_B (2->0) */
.macro RED_A idx
    lw      a3, (32+\idx*4)(sp) /* 2B */
    lw      a4, (\idx*4)(sp)    /* 2B */
    mul     a5, a3, s0          /* 4B */
    mulhu   s1, a3, s0          /* 4B */
    add     a5, a5, t0          /* 2B */
    add     a4, a4, a5          /* 2B */
    sltu    t0, a5, t0          /* 4B */
    sltu    a5, a4, a5          /* 4B */
    add     t0, t0, s1          /* 2B */
    add     t0, t0, a5          /* 2B */
    sw      a4, (\idx*4)(a0)    /* 2B */
.endm

.macro RED_B idx
    lw      a3, (32+\idx*4)(sp) /* 2B */
    mul     a5, a3, s0          /* 4B */
    mulhu   s1, a3, s0          /* 4B */
    lw      a4, (\idx*4)(sp)    /* 2B */
    add     a5, a5, t0          /* 2B */
    sltu    t0, a5, t0          /* 4B */
    add     a4, a4, a5          /* 2B */
    sw      a4, (\idx*4)(a0)    /* 2B */
    sltu    a5, a4, a5          /* 4B */
    add     t0, t0, s1          /* 2B */
    add     t0, t0, a5          /* 2B */
.endm

/* 28 B 0-mis32 RED_STEP_REG (0->0): reads t[12..14] directly from gp, x27, t1! */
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

#ifdef SQR_STREAM_SPLIT_T
.macro RED_FIFO_A idx, fifo_reg
    lw      a3, (32+\idx*4)(sp) /* 2B */
    lw      a4, (\idx*4)(sp)    /* 2B */
    mul     a5, a3, s0          /* 4B */
    mulhu   s1, a3, s0          /* 4B */
    add     a5, a5, t0          /* 2B */
    add     a4, a4, a5          /* 2B */
    sltu    t0, a5, t0          /* 4B */
    sltu    a5, a4, a5          /* 4B */
    add     t0, t0, s1          /* 2B */
    add     t0, t0, a5          /* 2B */
    mv      \fifo_reg, a4       /* 2B */
.endm

.macro RED_FIFO_B idx, fifo_reg
    lw      a3, (32+\idx*4)(sp) /* 2B */
    mul     a5, a3, s0          /* 4B */
    mulhu   s1, a3, s0          /* 4B */
    lw      a4, (\idx*4)(sp)    /* 2B */
    add     a5, a5, t0          /* 2B */
    sltu    t0, a5, t0          /* 4B */
    add     a4, a4, a5          /* 2B */
    mv      \fifo_reg, a4       /* 2B */
    sltu    a5, a4, a5          /* 4B */
    add     t0, t0, s1          /* 2B */
    add     t0, t0, a5          /* 2B */
.endm

.macro RED_STEP_REG_FIFO idx, reg, fifo_reg
    mul     a5, \reg, s0        /* 4B: 0->0 */
    mulhu   s1, \reg, s0        /* 4B: 0->0 */
    lw      a4, (\idx*4)(sp)    /* 2B: 0->2 */
    add     a5, a5, t0          /* 2B: 2->0 */
    sltu    t0, a5, t0          /* 4B: 0->0 */
    add     a4, a4, a5          /* 2B: 0->2 */
    mv      \fifo_reg, a4       /* 2B: 2->0 */
    sltu    a5, a4, a5          /* 4B: 0->0 */
    add     t0, t0, s1          /* 2B: 0->2 */
    add     t0, t0, a5          /* 2B: 2->0 */
.endm
#endif

    .balign 4
.Lreduce512:
    li      s0, 38              /* 4B (0) */
    mul     a5, a3, s0          /* 4B (0) */
    mulhu   t0, a3, s0          /* 4B (0) */
    lw      a4, 28(sp)          /* 2B (0->2) */
    add     a4, a4, a5          /* 2B (2->0) */
    sltu    t2, a4, a5          /* 4B (0) */
    add     t0, t0, t2          /* 2B (0->2) */
    slli    t0, t0, 1           /* 2B (2->0) */
    srli    a3, a4, 31          /* 4B (0) */
    or      t0, t0, a3          /* 4B (0) */
    slli    a4, a4, 1           /* 2B (0->2) */
    li      a5, 19              /* 2B (2->0) */
    srli    a2, a4, 1           /* 4B (0) */
    mul     t0, t0, a5          /* 4B (0) */
    RED_A 0                     /* 0->2 */
    RED_B 1                     /* 2->0 */
#ifdef SQR_STREAM_SPLIT_T
    .option norvc
    bnez    a1, .Lred_stream_t  /* 4B (0) */
    .option rvc
#endif
    RED_A 2                     /* 0->2 */
    RED_B 3                     /* 2->0 */
    RED_STEP_REG 4, gp          /* 0->0 */
    RED_STEP_REG 5, x27         /* 0->0 */
    RED_STEP_REG 6, t1          /* 0->0 */

    add     a2, a2, t0
    sw      a2, 28(a0)
.Lred_ret:
    addi    sp, sp, MUL_FRAME_SZ
    ret

#ifdef SQR_STREAM_SPLIT_T
    .balign 4
.Lred_stream_t:
    RED_FIFO_A 2, x18           /* 0->2 */
    RED_FIFO_B 3, x18           /* 2->0 */
    RED_STEP_REG_FIFO 4, gp,  x18 /* 0->0 */
    RED_STEP_REG_FIFO 5, x27, x16 /* 0->0 */
    RED_STEP_REG_FIFO 6, t1,  x16 /* 0->0 */
    add     a2, a2, t0
    mv      x16, a2
    j       fe_mul_lo2_3way     /* Tail-chain straight into z3' = x1 * t! */
#endif

/* ============================================================================
 * 0-mis32 Rotating Register-Resident Comba fe_sqr (~2,281 cyc, using x26 + x27!)
 *   CMAC_FIRST / CMAC_NOC2 / CMAC_C1Z eliminate all 14 `li c0, 0` in FIN_*!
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

    .balign 4
fe_sqr:
    addi    sp, sp, -MUL_FRAME_SZ
#if defined(FE_SQR_REG_INPUT) && defined(MUL_A0_FIXED_32)
    .option norvc
    sw      ra, MUL_RA_OFF(sp)
    .option rvc
#else
    sw      ra, MUL_RA_OFF(sp)
#endif
#ifndef MUL_A0_FIXED_32
    sw      a0, MUL_A0_OFF(sp)
#endif

#ifndef FE_SQR_REG_INPUT
#ifdef MUL_A0_FIXED_32
    lw      a2,  4(a0)
    lw      s0,  8(a0)
    lw      s1, 12(a0)
    lw      a3, 20(a0)          /* 16-bit c.lw avoids phantom rs2==20 on lw tp,20(a0)! */
    .balign 4
    lw      gp, 16(a0)
    lw      x26, 24(a0)
    lw      x27, 28(a0)
    mv      tp,  a3
    lw      a1,  0(a0)
#else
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
#endif

    /* Col 0 */
    .balign 4
    mul     a3, a1, a1
    mulhu   ra, a1, a1
    sw      a3, 0(sp)
    li      a0, 0

    /* Col 1 */
    mul     t0, a1, a2
    mulhu   t1, a1, a2
    li      t2, 0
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

    /* Col 12: carry_out <= 0xffffffff proven -> c2_out == 0! Write t[12] directly to gp! */
    CMAC_NOC2 tp, x27, t2, t0
    mul     a4, x26, x26
    mulhu   a5, x26, x26
    srli    a3, t2, 31
    slli    t2, t2, 1
    add     t2, t2, a0
    mv      a0, a3
    add     a4, a4, ra
    sltu    a3, a4, ra
    add     a4, a4, t2
    mv      gp, a4              /* t[12] -> gp! */
    sltu    t2, a4, t2
    add     ra, a5, a3
    .option norvc
    add     ra, ra, t2
    .option rvc

    /* Col 13: c1_in == 0 and c2_out == 0! Write t[13] directly to s1! */
    CMAC_C1Z  x26, x27, t0, t1
    srli    a3, t0, 31
    slli    t0, t0, 1
    add     t0, t0, a0
    mv      a0, a3
    add     t0, t0, ra
    sltu    ra, t0, ra
    .option norvc
    mv      s1, t0              /* t[13] -> s1! */
    .option rvc

    /* Col 14: Write t[14] directly to t1, move t[13] (s1) -> x27! */
    mul     a4, x27, x27
    mulhu   a5, x27, x27
    srli    a3, t1, 31
    slli    t1, t1, 1
    add     t1, t1, a0
    mv      a0, a3
    add     a4, a4, ra
    sltu    a3, a4, ra
    add     a4, a4, t1
    mv      x27, s1             /* t[13] -> x27! */
    sltu    t1, a4, t1
    add     ra, a5, a3
    add     ra, ra, t1
    mv      t1, a4              /* t[14] -> t1! */

    /* Col 15 */
    add     a3, ra, a0          /* pass hi[7] directly to .Lreduce512 in a3! */

#ifdef MUL_A0_FIXED_32
    addi    a0, sp, MUL_FRAME_SZ + 32
#else
    lw      a0, MUL_A0_OFF(sp)
#endif
#ifdef SQR_STREAM_SPLIT_T
    li      a1, 1
#else
    lw      ra, MUL_RA_OFF(sp)
#endif
    j       .Lreduce512
