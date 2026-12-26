/*
 * Optimized 3-Core Coordinate-Parallel Signed 2x6-Comb (w=6, t=2, d=22) Common Primitives
 *   - 7-Wave Zero-Bubble Schedule (21 muls/iter = 7.00 waves/iter)
 *   - 0-mis32 64B-stack Shared-Loop fe_mul (eliminated 3 redundant mvs at .Lpass_done)
 *   - 0-mis32 Duff's-2x cycle-balanced FIFO-Fused fe_sub_ba_fifo / fe_add_fifo (C0 & C1)
 *   - 0-mis32 Duff's-2x FIFO-popping fe_sub_s_fifo (C0: fuses pop S<-x18 + E'=H'-S!)
 *   - 0-mis32 Duff's-2x Pre-Fold fe_dbl (Core 2)
 *   - 0-mis32 SWAR 15+15 divstep2, preloaded sg_limb0, streaming sg_update_fg, compact sg_update_de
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

.macro FIFO_PUSH_7F reg, ptr
    lw      a4, 28(\ptr)
    mv      \reg, a4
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

/* 0-mis32 Duff's-2x cycle-balanced fe_sub_ba_fifo (455 cyc) == fe_add_fifo (455 cyc)! */
    .balign 4
fe_sub_ba_fifo:
    lw      a4, 28(a1)          /* 2B (0->2) */
    mv      FIFO_PUSH_REG, a4   /* 2B (2->0) */
    mv      a3, FIFO_POP_REG    /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    a4, a3, 31          /* 4B (0) */
    sub     s0, s0, a4          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    mul     s0, s0, s1          /* 4B (0) */
    lui     t0, 0x80000         /* 4B (0) */
    or      t0, t0, a3          /* 4B (0) */
    addi    a0, a0, -4          /* 2B (0->2) */
    addi    a1, a1, -4          /* 2B (2->0) */
    .option norvc
    li      a5, 4               /* 4B (0->0) */
    .option rvc
    j       .Lsubf_s1           /* 2B (0->2) -> .Lsubf_2x at pc%4==2! */
.Lsubf_2x:
    SUB_BA_FIFO_STEP 0          /* 24B (2->2) */
.Lsubf_s1:
    SUB_BA_FIFO_STEP 4          /* 24B (2->2) */
    addi    a0, a0, 8           /* 2B (2->0) */
    addi    a1, a1, 8           /* 2B (0->2) */
    addi    a5, a5, -1          /* 2B (2->0) */
    bnez    a5, .Lsubf_2x       /* 2B (0->2) */
    mv      a5, t0              /* 2B (2->0) */
    .option norvc
    sub     a5, a5, s0          /* 4B (0->0) exact lockstep match (455 == 455 cyc!) */
    .option rvc
.Laddsub_ret:
    sw      a5, 0(a0)           /* 2B (0->2) */
    addi    a0, a0, -28         /* 2B (2->0) */
    ret                         /* 2B (0->2) */

    .balign 4
fe_add_fifo:
    lw      a3, 28(a1)          /* 2B (0->2) */
    mv      FIFO_PUSH_REG, a3   /* 2B (2->0) */
    mv      a4, FIFO_POP_REG    /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    add     a5, a3, a4          /* 4B (0) */
    sltu    t0, a5, a4          /* 4B (0) */
    srli    a3, a5, 31          /* 4B (0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a5, a5, 1           /* 2B (2->0) */
    or      t0, t0, a3          /* 4B (0) */
    mul     t0, t0, s1          /* 4B (0) */
    srli    a5, a5, 1           /* 2B (0->2) */
    addi    a0, a0, -4          /* 2B (2->0) */
    addi    a1, a1, -4          /* 2B (0->2) */
    li      s0, 4               /* 2B (2->0) */
    .option norvc
    j       .Laddf_s1           /* 4B (0->0) -> .Laddf_2x at pc%4==0! */
    .option rvc
.Laddf_2x:
    ADD_FIFO_STEP_A 0           /* 22B (0->2) */
.Laddf_s1:
    ADD_FIFO_STEP_B 4           /* 22B (2->0) */
    addi    a0, a0, 8           /* 2B (0->2) */
    addi    a1, a1, 8           /* 2B (2->0) */
    addi    s0, s0, -1          /* 2B (0->2) */
    bnez    s0, .Laddf_2x       /* 2B (2->0) */
    add     a5, a5, t0          /* 2B (0->2) */
    j       .Laddsub_ret        /* 2B (2->0) */

#ifdef NEED_FE_SUB_S_FIFO
/* 0-mis32 FIFO-popping fe_sub_s_fifo: a0 = a1 - pop(x18, limb-7-first!) mod p (preserves a0!) */
.macro SUB_S_FIFO_STEP off
    lw      a3, \off(a1)        /* 2B (2->0) */
    sltu    s1, a3, s0          /* 4B (0) */
    mv      a4, x18             /* 2B (0->2) pop S[i] */
    sub     a3, a3, s0          /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, \off(a0)        /* 2B (2->0) */
    add     s0, s0, s1          /* 2B (0->2) */
.endm

    .balign 4
fe_sub_s_fifo:
    lw      a3, 28(a1)          /* 2B (0->2) */
    mv      a4, x18             /* 2B (2->0) pop S[7] */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    a4, a3, 31          /* 4B (0) */
    sub     s0, s0, a4          /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    .option norvc
    addi    s0, s0, 1           /* 4B (0) */
    .option rvc
    mul     s0, s0, s1          /* 4B (0) */
    lui     t0, 0x80000         /* 4B (0) */
    or      t0, t0, a3          /* 4B (0) */
#ifdef SUB_S_1X
    li      a5, 7               /* 2B (0->2) -> .Lsubs_1x at pc%4==2! */
.Lsubs_1x:
    SUB_S_FIFO_STEP 0           /* 20B (2->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    addi    a1, a1, 4           /* 2B (0->2) */
    addi    a5, a5, -1          /* 2B (2->0) */
    bnez    a5, .Lsubs_1x       /* 2B (0->2) */
#else
    addi    a0, a0, -4          /* 2B (0->2) */
    addi    a1, a1, -4          /* 2B (2->0) */
    .option norvc
    li      a5, 4               /* 4B (0) */
    .option rvc
    j       .Lsubs_s1           /* 2B (0->2) -> .Lsubs_2x at pc%4==2! */
.Lsubs_2x:
    SUB_S_FIFO_STEP 0           /* 20B (2->2) */
.Lsubs_s1:
    SUB_S_FIFO_STEP 4           /* 20B (2->2) */
    addi    a0, a0, 8           /* 2B (2->0) */
    addi    a1, a1, 8           /* 2B (0->2) */
    addi    a5, a5, -1          /* 2B (2->0) */
    bnez    a5, .Lsubs_2x       /* 2B (0->2) */
#endif
    mv      a5, t0              /* 2B (2->0) */
    sub     a5, a5, s0          /* 2B (0->2) */
    j       .Laddsub_ret        /* 2B (2->0) */
#endif

#else /* Core 2: fe_dbl (compact 1x or Duff's-2x) */
#ifdef FE_DBL_COMPACT
    .balign 4
fe_dbl:
    beqz    a1, 1f
    lw      a5, 28(a1)
    j       2f
1:  mv      a5, x19
2:  li      s1, 19
    srli    t0, a5, 30
    mul     t0, t0, s1
    slli    a5, a5, 2
    srli    a5, a5, 1
    li      s0, 7
    beqz    a1, .Ldbl_f
    .balign 4
.Ldbl_m:
    lw      a3, 0(a1)           /* 2B (0->2) */
    mv      a4, a3              /* 2B (2->0) */
    srli    a4, a4, 31          /* 2B (0->2) */
    slli    a3, a3, 1           /* 2B (2->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 0(a0)           /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0) */
    add     t0, t0, a4          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    addi    a0, a0, 4           /* 2B (0->2) */
    addi    s0, s0, -1          /* 2B (2->0) */
    bnez    s0, .Ldbl_m         /* 2B (0->2) */
.Ldbl_ret:
    add     a5, a5, t0          /* 2B (2->0) */
    sw      a5, 0(a0)           /* 2B (0->2) */
    addi    a0, a0, -28         /* 2B (2->0) */
    ret                         /* 2B (0->2) */
    .balign 4
.Ldbl_f:
    mv      a3, x19             /* 2B (0->2) */
    mv      a4, a3              /* 2B (2->0) */
    srli    a4, a4, 31          /* 2B (0->2) */
    slli    a3, a3, 1           /* 2B (2->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 0(a0)           /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0) */
    add     t0, t0, a4          /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    addi    s0, s0, -1          /* 2B (0->2) */
    bnez    s0, .Ldbl_f         /* 2B (2->0) */
    j       .Ldbl_ret           /* 2B (0->2) */
#else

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
 * 0-mis32 64B-Stack Shared-Loop fe_mul_win4_sh (direct t1/t2/x26 at .Lpass_done!)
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
    /* Peeled j = 0 (w0..w3 == 0, 0-mis32, direct dst regs!) -> enters .Lp_s1 */
    lw      x27, 0(a2)          /* 4B (0) */
    mul     a3, s0, x27         /* 4B (0) */
    mulhu   ra, s0, x27         /* 4B (0) */
    lw      a4, 0(a1)           /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    a4, a3, a4          /* 4B (0) */
    sw      a3, 0(a1)           /* 2B (0->2) */
    add     ra, ra, a4          /* 2B (2->0) */
    mul     t1, s1, x27         /* 4B (0) */
    mulhu   a4, s1, x27         /* 4B (0) */
    add     t1, t1, ra          /* 2B (0->2) */
    li      a0, 2               /* 2B (2->0) */
    sltu    a5, t1, ra          /* 4B (0) */
    mul     t2, gp, x27         /* 4B (0) */
    mulhu   ra, gp, x27         /* 4B (0) */
    add     a4, a4, a5          /* 2B (0->2) */
    add     t2, t2, a4          /* 2B (2->0) */
    sltu    a5, t2, a4          /* 4B (0) */
    mul     x26, tp, x27        /* 4B (0) */
    mulhu   t0, tp, x27         /* 4B (0) */
    add     ra, ra, a5          /* 2B (0->2) */
    add     x26, x26, ra        /* 2B (2->0) */
    sltu    a5, x26, ra         /* 4B (0) */
    add     t0, t0, a5          /* 2B (0->2) */
    j       .Lp_s1              /* 2B (2->0) */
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
    mv      gp, t0              /* 2B (0->2) t[12] in gp */
    lw      a0, 52(sp)          /* 2B (2->0) */
    li      s0, 38              /* 4B (0) */
    mul     a5, x26, s0         /* 4B (0) t[15] directly from x26! */
    mulhu   t0, x26, s0         /* 4B (0) */
    lw      ra, 48(sp)          /* 2B (0->2) */
    lw      a4, 28(sp)          /* 2B (2->0) */
    .option norvc
    add     a4, a4, a5          /* 4B (0) */
    .option rvc
    sltu    a3, a4, a5          /* 4B (0) (t2 preserved as t[14]!) */
    add     t0, t0, a3          /* 2B (0->2) */
    slli    t0, t0, 1           /* 2B (2->0) */
    srli    a3, a4, 31          /* 4B (0) */
    or      t0, t0, a3          /* 4B (0) */
    slli    a4, a4, 1           /* 2B (0->2) */
    li      a5, 19              /* 2B (2->0) */
    mul     t0, t0, a5          /* 4B (0) */
    srli    a2, a4, 1           /* 4B (0) */
#ifdef RED_UNROLL7
    RED_A_SP 0                  /* 0->2 */
    RED_B_SP 1                  /* 2->0 */
    RED_A_SP 2                  /* 0->2 */
    RED_B_SP 3                  /* 2->0 */
    RED_STEP_REG 4, gp          /* 0->0 */
    RED_STEP_REG 5, t1          /* 0->0 */
    RED_STEP_REG 6, t2          /* 0->0 */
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
    RED_STEP_REG 5, t1          /* 2->2 */
    RED_STEP_REG 6, t2          /* 2->2 */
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
/* Compact fe_freeze (shares add+carry loop across Pass 1 & Pass 2 -> saves 20 B!) */
    .align 1
.Lfrz_add:
    mv      a1, a0
    li      a5, 8
1:  lw      a3, 0(a1)
    add     a4, a3, t0
    sltu    t0, a4, t0
    sw      a4, 0(a2)
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    ret

    .align 1
fe_freeze:
    addi    sp, sp, -32
    mv      x26, ra
    lw      a5, 28(a0)
    srli    t0, a5, 31
    slli    a5, a5, 1
    srli    a5, a5, 1
    sw      a5, 28(a0)
    li      t1, 19
    mul     t0, t0, t1
    mv      a2, a0
    jal     ra, .Lfrz_add

    li      t0, 19
    mv      a2, sp
    jal     ra, .Lfrz_add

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

    mv      ra, x26
    addi    sp, sp, 32
    ret
#endif

/* ============================================================================
 * Phase 4 SafeGCD Primitives (0-mis32, 0 B stack!)
 * ============================================================================ */
#ifdef NEED_SAFEGCD_DE
    .balign 4
sg_update_de:
    add     a1, sp, a3
    addi    a2, a1, 32
    li      t0, 0
    li      t1, 8
    mv      t2, a0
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

    srli    a3, a5, 31
    slli    t0, t0, 1
    li      a2, 8
    or      t0, t0, a3
    slli    a5, a5, 1
    srli    a3, a5, 31
    mv      a1, a0
    xori    a3, a3, 1
    sub     t0, t0, a3
    srli    a5, a5, 1
    slli    a3, a3, 31
    or      a5, a5, a3
    sw      a5, 28(a0)

    li      a3, 19
    mul     a4, t0, a3
    mulh    a5, t0, a3
    srai    gp, a5, 31

    li      t0, 0
.Lde_addm:
    lw      a3, 0(a1)
    add     a3, a3, a4
    sltu    tp, a3, a4
    add     a3, a3, t0
    sw      a3, 0(a1)
    sltu    t1, a3, t0
    add     t0, tp, t1
    mv      a4, a5
    mv      a5, gp
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lde_addm
    ret
#endif

#ifdef NEED_SAFEGCD_DIVSTEPS
/* Compact 0-mis32 SWAR divstep2 (58 B/step vs 62 B/step: uses RVC a3 for a1 swap!) */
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
    .balign 4
divsteps_swar_half:
    li      s0, 1
    lui     s1, 16
    li      tp, 5
    bnez    t2, .Lds3_loop
    li      tp, 4
    j       .Lds3_1
    .balign 4
.Lds3_loop:
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
.Lds3_1:
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1
    .option rvc
    bnez    tp, .Lds3_loop
#elif defined(DIVSTEPS_2X)
    .balign 4
divsteps_swar_half:
    li      s0, 1
    lui     s1, 16
    li      tp, 5
    beqz    t2, .Lds2_loop
    li      tp, 8
    j       .Lds2_1
    .balign 4
.Lds2_loop:
    DIVSTEP2_SWAR
.Lds2_1:
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1
    .option rvc
    bnez    tp, .Lds2_loop
#else
    .balign 4
divsteps_swar_half:
    li      s0, 1
    lui     s1, 16
    mv      tp, t2
    c.nop
.Lds5_loop:
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    DIVSTEP2_SWAR
    .option norvc
    addi    tp, tp, -1
    .option rvc
    bnez    tp, .Lds5_loop
#endif

    lui     a4, 6
    mv      a5, s1
    slli    a5, a5, 16
    srai    a5, a5, 16
    sub     s1, s1, a5
    srai    s1, s1, 16
    mv      a3, s0
    add     a3, a3, a4
    slli    a3, a3, 16
    srli    a3, a3, 16
    sub     a3, a3, a4
    sub     s0, s0, a3
    lui     tp, 0x60000
    add     s0, s0, tp
    srli    s0, s0, 16
    sub     s0, s0, a4
    ret

    .align 1
divsteps_n:
    sw      ra, 8(sp)
    jal     ra, divsteps_swar_half
    mv      x26, a3
    mv      x27, s0
    mv      t0, a5
    mv      t1, s1
    jal     ra, divsteps_swar_half
    mul     a4, a3, x26
    mul     gp, s0, t0
    mul     t0, s1, t0
    mul     tp, a5, x26
    add     a4, a4, gp
    add     t0, t0, tp
    mul     gp, a3, x27
    mul     tp, s0, t1
    mul     t1, s1, t1
    add     gp, gp, tp
    mv      s0, a4
    mul     tp, a5, x27
    add     t1, t1, tp
    mv      s1, gp
    lw      ra, 8(sp)
    ret
#endif

#ifdef NEED_SAFEGCD_FG
/* Ultra-fast register-resident sg_limb0_reg:
 *   Inputs: s0, s1 = (u,v) or (q,r); t0=f[0], t1=g[0], t2=f[1], a0=g[1] (ALL PRELOADED!)
 *   Output: a3 = ((s0*f + s1*g) >> 30)[0] (preserves t0, t1, t2, a0, s0, s1!) */
    .balign 4
sg_limb0_reg:
    mul     a5, s0, t0          /* 4B (0) */
    mulhsu  gp, s0, t0          /* 4B (0) */
    mul     a3, s1, t1          /* 4B (0) */
    mulhsu  tp, s1, t1          /* 4B (0) */
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    sltu    a3, a5, a3          /* 4B (0) */
    mul     a4, s0, t2          /* 4B (0) */
    add     gp, gp, a3          /* 2B (0->2) */
    add     a4, a4, gp          /* 2B (2->0) */
    mul     a3, s1, a0          /* 4B (0) */
    srli    a5, a5, 30          /* 4B (0) */
    add     a3, a3, a4          /* 2B (0->2) */
    slli    a3, a3, 2           /* 2B (2->0) */
    or      a3, a3, a5          /* 2B (0->2) */
    ret                         /* 2B (2->0) */

/* Local in-place sg_update_fg (0-mis32, 0 B stack, no FIFO push — all local on Core 1!) */
    .align 1
sg_update_fg8:
    li      t1, 8
sg_update_fg:
    addi    a1, sp, 80
    addi    a2, sp, 116
    li      t0, 0
    li      t2, -1
.Lfg_loop:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    beqz    t1, .Lfg_top_h
    mulhsu  gp, s0, a3
    mulhsu  tp, s1, a4
.Lfg_join:
    mul     a3, s1, a4
    add     a5, a5, a3
    addi    a1, a1, 4
    sltu    a3, a5, a3
    add     a5, a5, t0
    addi    a2, a2, 4
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     gp, gp, tp
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    bltz    t2, 1f
    slli    a3, a5, 2
    or      a3, a3, t2
    sw      a3, 0(a0)
    addi    a0, a0, 4
1:
    srli    t2, a5, 30
    addi    t1, t1, -1
    bgez    t1, .Lfg_loop

    slli    t0, t0, 2
    or      a5, t2, t0
    sw      a5, 0(a0)
    ret
.Lfg_top_h:
    mulh    gp, s0, a3
    mulh    tp, s1, a4
    j       .Lfg_join
#endif
