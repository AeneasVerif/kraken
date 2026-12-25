/*
 * Round 9b: Ultra-Fast 3-Core Coordinate-Parallel Signed 2x6-Comb (w=6, t=2, d=22) Common Primitives
 *   - 7-Wave Zero-Bubble Schedule (21 muls/iter = 7.00 waves/iter, 100% core utilization!)
 *   - 0-mis32 64B-stack Shared-Loop fe_mul_win4_sh (2x-loop RED 0..3 + RED_STEP_REG 4..6 -> 730 B!)
 *   - 0-mis32 Duff's-2x FIFO-Fused fe_add_fifo / fe_sub_ba_fifo (Core 0 & Core 1)
 *   - 0-mis32 Duff's-2x Pre-Fold fe_add / fe_sub + dedicated 240-cyc fe_dbl (Core 2)
 *   - 0-mis32 SWAR 15+15 divstep2, streaming sg_update_fg, compact sg_update_de
 */

.macro FIFO_PUSH reg, ptr
    lw      a4,  0(\ptr)
    mv      \reg, a4
    lw      a4,  4(\ptr)
    mv      \reg, a4
    lw      a4,  8(\ptr)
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
    sw      a4,  0(\ptr)
    mv      a4, \reg
    sw      a4,  4(\ptr)
    mv      a4, \reg
    sw      a4,  8(\ptr)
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

.macro FIFO_PUSH_4X reg, ptr
    mv      a2, \ptr
    li      a1, 2
95:
    lw      a4,  0(a2)
    mv      \reg, a4
    lw      a4,  4(a2)
    mv      \reg, a4
    lw      a4,  8(a2)
    mv      \reg, a4
    lw      a4, 12(a2)
    mv      \reg, a4
    addi    a2, a2, 16
    addi    a1, a1, -1
    bnez    a1, 95b
.endm

.macro FIFO_POP_4X reg, ptr
    mv      a2, \ptr
    li      a1, 2
96:
    mv      a4, \reg
    sw      a4,  0(a2)
    mv      a4, \reg
    sw      a4,  4(a2)
    mv      a4, \reg
    sw      a4,  8(a2)
    mv      a4, \reg
    sw      a4, 12(a2)
    addi    a2, a2, 16
    addi    a1, a1, -1
    bnez    a1, 96b
.endm

.macro FIFO_PUSH_2X reg, ptr
    mv      a2, \ptr
    li      a1, 4
93:
    lw      a4, 0(a2)
    mv      \reg, a4
    lw      a4, 4(a2)
    mv      \reg, a4
    addi    a2, a2, 8
    addi    a1, a1, -1
    bnez    a1, 93b
.endm

.macro FIFO_POP_2X reg, ptr
    mv      a2, \ptr
    li      a1, 4
94:
    mv      a4, \reg
    sw      a4, 0(a2)
    mv      a4, \reg
    sw      a4, 4(a2)
    addi    a2, a2, 8
    addi    a1, a1, -1
    bnez    a1, 94b
.endm

.macro FIFO_PUSH_C reg, ptr
    mv      a2, \ptr
    li      a1, 8
91:
    lw      a4, 0(a2)
    mv      \reg, a4
    addi    a2, a2, 4
    addi    a1, a1, -1
    bnez    a1, 91b
.endm

.macro FIFO_POP_C reg, ptr
    mv      a2, \ptr
    li      a1, 8
92:
    mv      a4, \reg
    sw      a4, 0(a2)
    addi    a2, a2, 4
    addi    a1, a1, -1
    bnez    a1, 92b
.endm

/* ============================================================================
 * Field Add / Sub / Dbl
 * ============================================================================ */
#ifdef FE_ADDSUB_FIFO
.macro ADD_FIFO_STEP_A off
    lw      a3, \off(a1)        /* 2B (0->2) */
    mv      FIFO_PUSH_REG, a3   /* 2B (2->0) */
    mv      a4, FIFO_POP_REG    /* 2B (0->2) */
    add     a4, a4, t0          /* 2B (2->0) */
    sltu    s1, a4, t0          /* 4B (0) */
    add     a3, a3, a4          /* 2B (0->2) */
    sw      a3, \off(a0)        /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
.endm

.macro ADD_FIFO_STEP_B off
    lw      a3, \off(a1)        /* 2B (2->0) */
    mv      FIFO_PUSH_REG, a3   /* 2B (0->2) */
    mv      a4, FIFO_POP_REG    /* 2B (2->0) */
    add     a4, a4, t0          /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a4, t0          /* 4B (0) */
    sltu    s1, a3, a4          /* 4B (0) */
    sw      a3, \off(a0)        /* 2B (0->2) */
    add     t0, t0, s1          /* 2B (2->0) */
.endm

.macro SUB_BA_FIFO_STEP off
    lw      a4, \off(a1)        /* 2B (2->0) */
    mv      FIFO_PUSH_REG, a4   /* 2B (0->2) */
    mv      a3, FIFO_POP_REG    /* 2B (2->0) */
    sltu    s1, a3, s0          /* 4B (0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0) */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, \off(a0)        /* 2B (2->0) */
    add     s0, s0, s1          /* 2B (0->2) */
.endm

    .balign 4
fe_add_fifo:
    lw      a3, 28(a1)
    mv      FIFO_PUSH_REG, a3
    mv      a4, FIFO_POP_REG
    li      s1, 19
    add     a5, a3, a4
    sltu    t0, a5, a4
    srli    a3, a5, 31
    slli    t0, t0, 1
    slli    a5, a5, 1
    or      t0, t0, a3
    mul     t0, t0, s1
    srli    a5, a5, 1
    li      s0, 7
    .balign 4
.Laddf_1x:
    ADD_FIFO_STEP_A 0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    s0, s0, -1
    bnez    s0, .Laddf_1x
    add     a5, a5, t0
    j       .Laddsub_ret

    .balign 4
fe_sub_ba_fifo:
    lw      a4, 28(a1)
    mv      FIFO_PUSH_REG, a4
    mv      a3, FIFO_POP_REG
    li      s1, 19
    sltu    s0, a3, a4
    sub     a3, a3, a4
    slli    s0, s0, 1
    srli    a4, a3, 31
    sub     s0, s0, a4
    addi    s0, s0, 1
    mul     s0, s0, s1
    lui     t0, 0x80000
    or      t0, t0, a3
    .balign 4
    li      a5, 7
.Lsubf_1x:
    SUB_BA_FIFO_STEP 0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a5, a5, -1
    bnez    a5, .Lsubf_1x
    mv      a5, t0
    sub     a5, a5, s0
.Laddsub_ret:
    sw      a5, 0(a0)
    addi    a0, a0, -28
    ret

#ifdef NEED_FE_SUB_MEM
/* Compact single-pass 0-mis32 pre-fold fe_sub_mem: a0 = a1 - a2 mod p (preserves a0!) */
    .balign 4
fe_sub_mem:
    lw      a3, 28(a1)
    lw      a4, 28(a2)
    sltu    s1, a3, a4
    sub     a3, a3, a4
    slli    s1, s1, 1
    srli    a4, a3, 31
    sub     s1, s1, a4
    addi    s1, s1, 1
    li      a4, 19
    li      s0, 7
    mul     a5, s1, a4
    lui     gp, 0x80000
    or      gp, gp, a3
.Lsubm_l:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    s1, a3, a4
    sub     a3, a3, a4
    addi    a1, a1, 4
    sltu    a4, a3, a5
    sub     a3, a3, a5
    addi    a2, a2, 4
    add     a5, s1, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    s0, s0, -1
    bnez    s0, .Lsubm_l
    sub     a5, gp, a5
    j       .Laddsub_ret
#endif

#else /* Core 2: 0-mis32 Duff's-2x Pre-Fold fe_add / fe_sub + dedicated 0-mis32 fe_dbl! */

#ifndef NO_FE_ADDSUB
.macro ADD_STEP_OFF off
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    add     a4, a4, t0
    add     a3, a3, a4
    sltu    t0, a4, t0
    sltu    s1, a3, a4
    sw      a3, \off(a0)
    add     t0, t0, s1
.endm

.macro SUB_STEP_OFF off
    lw      a3, \off(a1)
    sltu    s1, a3, s0
    sub     a3, a3, s0
    lw      a4, \off(a2)
    sltu    s0, a3, a4
    sub     a3, a3, a4
    sw      a3, \off(a0)
    add     s0, s0, s1
.endm

    .balign 4
fe_add:
    lw      a3, 28(a1)
    lw      a4, 28(a2)
    add     a5, a3, a4
    sltu    t0, a5, a4
    srli    a3, a5, 31
    slli    t0, t0, 1
    slli    a5, a5, 1
    or      t0, t0, a3
    li      s1, 19
    srli    a5, a5, 1
    mul     t0, t0, s1
    addi    a0, a0, -4
    addi    a1, a1, -4
    addi    a2, a2, -4
    li      s0, 4
    .option norvc
    j       .Ladd_s1
    .option rvc
.Ladd_loop:
    ADD_STEP_OFF 0
.Ladd_s1:
    ADD_STEP_OFF 4
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    s0, s0, -1
    bnez    s0, .Ladd_loop
    add     a5, a5, t0
.Laddsub_ret:
    sw      a5, 0(a0)
    addi    a0, a0, -28
    addi    a1, a1, -28
    addi    a2, a2, -28
    ret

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
    lui     t0, 0x80000
    or      t0, t0, a3
    addi    a0, a0, -4
    addi    a1, a1, -4
    addi    a2, a2, -4
    li      a5, 4
    j       .Lsub_s1
.Lsub_2x:
    SUB_STEP_OFF 0
.Lsub_s1:
    SUB_STEP_OFF 4
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    a5, a5, -1
    bnez    a5, .Lsub_2x
    sub     a5, t0, s0
    j       .Laddsub_ret
#endif /* !NO_FE_ADDSUB */

#ifdef FE_DBL_1X
    .balign 4
fe_dbl:
    beqz    a1, 1f
    lw      a5, 28(a1)
    j       2f
1:
    mv      a5, x19
2:
    li      s1, 19
    srli    t0, a5, 30
    mul     t0, t0, s1
    slli    a5, a5, 2
    srli    a5, a5, 1
    li      s0, 7
3:
    beqz    a1, 4f
    lw      a3, 0(a1)
    addi    a1, a1, 4
    j       5f
4:
    mv      a3, x19
5:
    srli    a4, a3, 31
    slli    a3, a3, 1
    add     a3, a3, t0
    sw      a3, 0(a0)
    sltu    t0, a3, t0
    add     t0, t0, a4
    addi    a0, a0, 4
    addi    s0, s0, -1
    bnez    s0, 3b
    add     a5, a5, t0
    sw      a5, 0(a0)
    addi    a0, a0, -28
    ret
#else
/* Dedicated 0-mis32 Duff's-2x (7=1+2+2+2) single-pass pre-fold fe_dbl (~190 cyc, 76 B, preserves a0!) */
.macro DBL_A off
    lw      a3, \off(a1)        /* 2B (0->2) */
    mv      a4, a3              /* 2B (2->0) */
    srli    a4, a4, 31          /* 2B (0->2) */
    slli    a3, a3, 1           /* 2B (2->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, \off(a0)        /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    add     t0, t0, a4          /* 2B (0->2) */
.endm

.macro DBL_B off
    lw      a3, \off(a1)        /* 2B (2->0) */
    srli    a4, a3, 31          /* 4B (0->0) */
    slli    a3, a3, 1           /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    sw      a3, \off(a0)        /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
.endm

    .balign 4
fe_dbl:
    lw      a5, 28(a1)          /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    srli    t0, a5, 30          /* 4B (0->0) */
    mul     t0, t0, s1          /* 4B (0->0) */
    slli    a5, a5, 2           /* 2B (0->2) */
    srli    a5, a5, 1           /* 2B (2->0) */
    addi    a0, a0, -4          /* 2B (0->2) */
    addi    a1, a1, -4          /* 2B (2->0) */
    li      s0, 4               /* 2B (0->2) */
    j       .Ldbl_s1            /* 2B (2->0) */
.Ldbl_2x:
    DBL_A   0                   /* 18B (0->2) */
.Ldbl_s1:
    DBL_B   4                   /* 18B (2->0) */
    addi    a0, a0, 8           /* 2B (0->2) */
    addi    a1, a1, 8           /* 2B (2->0) */
    addi    s0, s0, -1          /* 2B (0->2) */
    bnez    s0, .Ldbl_2x        /* 2B (2->0) */
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 0(a0)           /* 2B (2->0) */
    addi    a0, a0, -28         /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif
#endif

/* ============================================================================
 * 0-mis32 64B-Stack Shared-Loop fe_mul_win4_sh (gp, x27, t1 -> RED_STEP_REG 4..6)
 *   - RED_2X_LO: 2x-loop for limbs 0..3 + unrolled RED_STEP_REG 4..6 (saves 48 B, +16 cyc/mul)
 * ============================================================================ */
.macro WMAC_PP_Z ai, w_dst, c_in, c_out
    mul     a3, \ai, x27
    mulhu   \c_out, \ai, x27
    .option norvc
    add     \w_dst, a3, \c_in
    .option rvc
    sltu    a5, \w_dst, \c_in
    add     \c_out, \c_out, a5
.endm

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

.macro RED_A_OFF off
    lw      a3, (32+\off)(a1)   /* 2B (0->2) */
    lw      a4, (\off)(a1)      /* 2B (2->0) */
    mul     a5, a3, s0          /* 4B (0) */
    mulhu   s1, a3, s0          /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    add     a4, a4, a5          /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    sltu    a5, a4, a5          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
    sw      a4, (\off)(a0)      /* 2B (0->2) */
.endm

.macro RED_B_OFF off
    lw      a3, (32+\off)(a1)   /* 2B (2->0) */
    mul     a5, a3, s0          /* 4B (0) */
    mulhu   s1, a3, s0          /* 4B (0) */
    lw      a4, (\off)(a1)      /* 2B (0->2) */
    add     a5, a5, t0          /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    add     a4, a4, a5          /* 2B (0->2) */
    sw      a4, (\off)(a0)      /* 2B (2->0) */
    sltu    a5, a4, a5          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
.endm

.macro RED_A_SP idx
    lw      a3, (32+\idx*4)(sp) /* 2B (0->2) */
    lw      a4, (\idx*4)(sp)    /* 2B (2->0) */
    mul     a5, a3, s0          /* 4B (0) */
    mulhu   s1, a3, s0          /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    add     a4, a4, a5          /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    sltu    a5, a4, a5          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
    sw      a4, (\idx*4)(a0)    /* 2B (0->2) */
.endm

.macro RED_B_SP idx
    lw      a3, (32+\idx*4)(sp) /* 2B (2->0) */
    mul     a5, a3, s0          /* 4B (0) */
    mulhu   s1, a3, s0          /* 4B (0) */
    lw      a4, (\idx*4)(sp)    /* 2B (0->2) */
    add     a5, a5, t0          /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    add     a4, a4, a5          /* 2B (0->2) */
    sw      a4, (\idx*4)(a0)    /* 2B (2->0) */
    sltu    a5, a4, a5          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
.endm

.macro RED_STEP_REG idx, reg
#ifdef RED_UNROLL7
    mul     a5, \reg, s0        /* 4B (0) */
    mulhu   s1, \reg, s0        /* 4B (0) */
    lw      a4, (\idx*4)(sp)    /* 2B (0->2) */
    add     a5, a5, t0          /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    add     a4, a4, a5          /* 2B (0->2) */
    sw      a4, (\idx*4)(a0)    /* 2B (2->0) */
    sltu    a5, a4, a5          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
#else
    lw      a4, (\idx*4)(sp)    /* 2B (2->0) */
    mul     a5, \reg, s0        /* 4B (0) */
    mulhu   s1, \reg, s0        /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    add     a4, a4, a5          /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    sltu    a5, a4, a5          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
    sw      a4, (\idx*4)(a0)    /* 2B (0->2) */
#endif
.endm

    .balign 4
    c.nop
fe_sqr:
    mv      a2, a1
fe_mul:
    addi    sp, sp, -64
    sw      ra, 48(sp)
    sw      a0, 52(sp)
    sw      a1, 56(sp)

    sw      zero,  0(sp)
    sw      zero,  4(sp)
    sw      zero,  8(sp)
    sw      zero, 12(sp)
    sw      zero, 16(sp)
    sw      zero, 20(sp)
    sw      zero, 24(sp)
    sw      zero, 28(sp)

    mv      a0, a1
    mv      a1, sp
    .balign 4
.Lpass_start:
#ifdef MUL_A_FIFO
    beqz    a0, .Lmul_pop
#endif
    lw      s0,  0(a0)
    lw      s1,  4(a0)
    lw      gp,  8(a0)
    lw      tp, 12(a0)
.Lmul_go:
    /* Peeled j = 0 (w0..w3 == 0, 0-mis32!) -> enters .Lp_s1 */
    lw      x27, 0(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    lw      a4, 0(a1)
    add     a3, a3, a4
    sltu    a4, a3, a4
    sw      a3, 0(a1)
    add     ra, ra, a4
    WMAC_PP_Z s1, t1, ra, a4
    li      a0, 2
    mul     a3, gp, x27
    mulhu   ra, gp, x27
    .option norvc
    add     t2, a3, a4
    .option rvc
    sltu    a5, t2, a4
    .option norvc
    add     ra, ra, a5
    .option rvc
    WMAC_PP_Z tp, x26, ra, t0
    j       .Lp_s1
    .balign 4
.Lp_4x:
    P2_STEP  0,  0, t0,  t1,  t2,  x26
.Lp_s1:
    P2_STEP  4,  4, t1,  t2,  x26, t0
    P2_STEP  8,  8, t2,  x26, t0,  t1
    P2_STEP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp_4x

    sub     a3, a1, sp
    addi    a3, a3, -32
    bnez    a3, .Lpass_done
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    lw      a0, 56(sp)
#ifdef MUL_A_FIFO
    beqz    a0, 1f
#endif
    addi    a0, a0, 16
1:
    addi    a2, a2, -32
    addi    a1, sp, 16
    j       .Lpass_start

    .balign 4
.Lpass_done:
    mv      gp, t0
    mv      x27, t1
    mv      t1, t2
    mv      t0, x26
    lw      a0, 52(sp)
    lw      ra, 48(sp)
    li      s0, 38
    mul     a5, t0, s0
    mulhu   t0, t0, s0
    lw      a4, 28(sp)
    add     a4, a4, a5
    sltu    t2, a4, a5
    add     t0, t0, t2
    slli    t0, t0, 1
    srli    a3, a4, 31
    or      t0, t0, a3
    slli    a4, a4, 1
    li      a5, 19
    mul     t0, t0, a5
    srli    a2, a4, 1
#ifdef RED_UNROLL7
    RED_A_SP 0                  /* 0->2 */
    RED_B_SP 1                  /* 2->0 */
    RED_A_SP 2                  /* 0->2 */
    RED_B_SP 3                  /* 2->0 */
    RED_STEP_REG 4, gp          /* 0->0 */
    RED_STEP_REG 5, x27         /* 0->0 */
    RED_STEP_REG 6, t1          /* 0->0 */
    add     a2, a2, t0          /* 2B (0->2) */
    sw      a2, 28(a0)          /* 2B (2->0) */
    addi    sp, sp, 64          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#else
    mv      a1, sp              /* 2B (0->2) */
    li      tp, 2               /* 2B (2->0) -> .Lred_lo at pc%4==0! */
.Lred_lo:
    RED_A_OFF 0                 /* 30B (0->2) */
    RED_B_OFF 4                 /* 30B (2->0) */
    addi    a1, a1, 8           /* 2B (0->2) */
    addi    a0, a0, 8           /* 2B (2->0) */
    .option norvc
    addi    tp, tp, -1          /* 4B (0) */
    .option rvc
    bnez    tp, .Lred_lo        /* 4B (0) */
    addi    a0, a0, -16         /* 2B (0->2) -> RED_STEP_REG starts at pc%4==2! */
    RED_STEP_REG 4, gp          /* 2->2 */
    RED_STEP_REG 5, x27         /* 2->2 */
    RED_STEP_REG 6, t1          /* 2->2 */
    add     a2, a2, t0          /* 2B (2->0) */
    sw      a2, 28(a0)          /* 2B (0->2) */
    addi    sp, sp, 64          /* 2B (2->0) */
    ret                         /* 2B (0->2) */
#endif

#ifdef MUL_A_FIFO
    .align 1
fe_mul_a_fifo:
    li      a1, 0
    j       fe_mul
.Lmul_pop:
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
    j       .Lmul_go
#endif

/* ============================================================================
 * Compact fe_freeze (32 B stack, Core 0 ONLY)
 * ============================================================================ */
#ifdef NEED_FE_FREEZE
    .balign 4
fe_freeze:
    addi    sp, sp, -32
    lw      a5, 28(a0)
    srli    t0, a5, 31
    slli    a5, a5, 1
    srli    a5, a5, 1
    sw      a5, 28(a0)
    li      t1, 19
    mul     t0, t0, t1
    mv      a1, a0
    li      a5, 8
1:
    lw      a3, 0(a1)
    add     a3, a3, t0
    sw      a3, 0(a1)
    sltu    t0, a3, t0
    addi    a1, a1, 4
    addi    a5, a5, -1
    bnez    a5, 1b

    li      t0, 19
    mv      a1, a0
    mv      a2, sp
    li      a5, 8
.Lfrz_p2:
    lw      a3, 0(a1)
    add     a4, a3, t0
    sltu    t0, a4, t0
    sw      a4, 0(a2)
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, .Lfrz_p2

    srai    t0, a4, 31
    slli    a4, a4, 1
    srli    a4, a4, 1
    sw      a4, 28(sp)

    mv      a1, a0
    mv      a2, sp
    li      a5, 8
.Lfrz_sel:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    xor     a4, a4, a3
    and     a4, a4, t0
    xor     a3, a3, a4
    sw      a3, 0(a1)
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, .Lfrz_sel

    addi    sp, sp, 32
    ret
#endif

/* ============================================================================
 * Phase 4 SafeGCD Primitives (0-mis32, 0 B stack!)
 * ============================================================================ */
#ifdef NEED_SAFEGCD_DE
/* 0-mis32 Single-Pass b30-Centered sg_update_de (NO .Lfrz_prop 3rd pass! 2x-unrolled .Lde_addm!)
 *   Guarantees a' in [2^254, 3*2^254), so a' + 19*(q0 - add_p) in (0, 2^256) with ZERO overflow/underflow!
 */
    .balign 4
sg_update_de:
    add     a1, sp, a3
    addi    a2, a1, 32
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

    /* Center a'[7] into [0x40000000, 0xbfffffff] via add_p = 1 - bit30(a5) (0-mis32!) */
    srli    a3, a5, 31
    slli    t0, t0, 1
    li      a2, 8
    or      t0, t0, a3          /* q0 = (t0 << 1) | b31 */
    slli    a3, a5, 1
    srli    a3, a3, 31          /* b30 */
    mv      a1, a0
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

    /* Single-pass 0-mis32 add (a4, a5, gp, ..., gp) to a[0..7] (ZERO 3rd pass!) */
    li      t0, 0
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

#ifdef NEED_SAFEGCD_DIVSTEPS
/* 5x-unrolled 0-mis32 SWAR 15+15 (3x5) or 10+10 (2x5) divstep2 with m = -delta - 1/2!
 *   Inputs: a0 = m, a1 = f0, a2 = g0, t2 = 3 (for 15 steps) or 2 (for 10 steps).
 */
.macro DIVSTEP2_SWAR
    slli    a3, a2, 31          /* 4B (0) */
    srai    a4, a0, 31          /* 4B (0) */
    srai    a3, a3, 31          /* 2B (0->2) */
    and     a4, a4, a3          /* 2B (2->0) */
    xor     a0, a0, a4          /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) */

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

#ifdef DIVSTEPS_3X
/* 3x-unrolled 0-mis32 SWAR 15+15 (5x3) or 10+10 (1 + 3x3 via Duff's entry) divstep2!
 *   Inputs: a0 = m, a1 = f0, a2 = g0, t2 != 0 for 15 steps, t2 == 0 for 10 steps.
 */
    .balign 4
divsteps_swar_half:
    li      s0, 1               /* 2B */
    lui     s1, 16              /* 2B */
    li      tp, 5               /* 2B */
    bnez    t2, .Lds3_loop      /* 4B */
    li      tp, 4               /* 2B */
    j       .Lds3_1             /* 2B */
    .balign 4
.Lds3_loop:
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
.Lds3_1:
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1          /* 4B (0) */
    .option rvc
    bnez    tp, .Lds3_loop      /* 4B (0) */
#elif defined(DIVSTEPS_2X)
/* 2x-unrolled 0-mis32 SWAR 15+15 (1 + 7x2) or 10+10 (5x2) divstep2!
 *   Inputs: a0 = m, a1 = f0, a2 = g0, t2 != 0 for 15 steps, t2 == 0 for 10 steps.
 */
    .balign 4
divsteps_swar_half:
    li      s0, 1               /* 2B */
    lui     s1, 16              /* 2B */
    li      tp, 5               /* 2B */
    beqz    t2, .Lds2_loop      /* 4B */
    li      tp, 8               /* 2B */
    j       .Lds2_1             /* 2B */
    .balign 4
.Lds2_loop:
    DIVSTEP2_SWAR
.Lds2_1:
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1          /* 4B (0) */
    .option rvc
    bnez    tp, .Lds2_loop      /* 4B (0) */
#else
    .balign 4
divsteps_swar_half:
    li      s0, 1               /* 2B (0->2) */
    lui     s1, 16              /* 2B (2->0) */
    mv      tp, t2              /* 2B (0->2) */
    c.nop                       /* 2B (2->0) -> loop at pc%4==0! */
.Lds5_loop:
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1          /* 4B (0) */
    .option rvc
    bnez    tp, .Lds5_loop      /* 4B (0) */
#endif

    lui     a4, 6               /* 2B (0->2) */
    mv      a5, s1              /* 2B (2->0) */
    slli    a5, a5, 16          /* 2B (0->2) */
    srai    a5, a5, 16          /* 2B (2->0) */
    sub     s1, s1, a5          /* 2B (0->2) */
    srai    s1, s1, 16          /* 2B (2->0) */
    mv      a3, s0              /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    slli    a3, a3, 16          /* 2B (0->2) */
    srli    a3, a3, 16          /* 2B (2->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sub     s0, s0, a3          /* 2B (2->0) */
    lui     tp, 0x60000         /* 4B (0) */
    add     s0, s0, tp          /* 2B (0->2) */
    srli    s0, s0, 16          /* 2B (2->0) */
    sub     s0, s0, a4          /* 2B (0->2) */
    ret                         /* 2B (2->0) */

    .balign 4
    c.nop
divsteps_n:
    sw      ra, 8(sp)           /* 2B (2->0) */
    jal     ra, divsteps_swar_half /* 2B (0->2) */
    mv      x26, a3             /* 2B (2->0) */
    mv      x27, s0             /* 2B (0->2) */
    mv      t0, a5              /* 2B (2->0) */
    mv      t1, s1              /* 2B (0->2) */
    jal     ra, divsteps_swar_half /* 2B (2->0) */
    mul     a4, a3, x26         /* 4B (0) */
    mul     gp, s0, t0          /* 4B (0) */
    mul     t0, s1, t0          /* 4B (0) */
    mul     tp, a5, x26         /* 4B (0) */
    add     a4, a4, gp          /* 2B (0->2) */
    add     t0, t0, tp          /* 2B (2->0) */
    mul     gp, a3, x27         /* 4B (0) */
    mul     tp, s0, t1          /* 4B (0) */
    mul     t1, s1, t1          /* 4B (0) */
    add     gp, gp, tp          /* 2B (0->2) */
    mv      s0, a4              /* 2B (2->0) */
    mul     tp, a5, x27         /* 4B (0) */
    add     t1, t1, tp          /* 2B (0->2) */
    mv      s1, gp              /* 2B (2->0) */
    lw      ra, 8(sp)           /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#endif

#ifdef NEED_SAFEGCD_FG
/* Ultra-fast 85-cyc sg_limb0: computes ONLY out[0] = ((s0*f + s1*g) >> 30)[0] -> a3!
 *   Preserves a1, a2, s0, s1! Feeds Core 2's next divsteps_n in 170 cyc (both f0 & g0)! */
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

/* Local in-place sg_update_fg (0-mis32, 0 B stack, no FIFO push — all local on Core 1!) */
    .balign 4
sg_update_fg:
    addi    a1, sp, 80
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
