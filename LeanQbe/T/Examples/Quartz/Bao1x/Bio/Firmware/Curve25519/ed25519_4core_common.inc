/*
 * 4-Core Coordinate-Parallel Signed 2x6-Comb (w=6, t=2, d=22) Common Primitives (Round 8 Wave 2)
 * Target: Baochip-1x bio_bdma PicoRV32 (RV32IMC, 4,096 B SRAM/core)
 *
 * Wave 2 Upgrades:
 *   - 0-mis32 Duff's-2x FIFO-Fused fe_add_fifo / fe_sub_ba_fifo on Core 0 & Core 1
 *     (eliminates X<->Y, M0<->M1, A<->B, ymx<->ypx push+pop+reload across 108 exchanges!)
 *   - Algebraic sign-trick on neg==1 (U1 = X-Y, M1 = -A => C0 uses only add & sub_ba, C1 uses only add & sub_ba!)
 *   - Projective negation in pt_dbl ((-X',-Y',-Z',-T') == (X',Y',Z',T')): C0 computes G_neg = B-A (sub_ba),
 *     C1 computes G_neg = 2*B - H', C2 computes F' = C - G_neg, C3 computes E_neg = S - H'!
 *   - 100% 0-mis32 fe_mul (72 B stack, direct fe_sqr fall-through, direct a3=x26, MUL_A_FIFO)
 *   - Core 2: 0-mis32 cycle-balanced 8x fe_add == fe_sub (360 cyc), 7x .Lreduce512,
 *     zero-loop 15x-unrolled 0-mis32 SWAR divstep2 (m = -delta - 1/2), 0-mis32 streaming sg_update_fg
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

/* ============================================================================
 * 0-mis32 Single-Pass Pre-Fold Field Add / Sub / Dbl
 *   - FE_ADDSUB_FIFO    (Core 0 & Core 1): Duff's-2x FIFO-fused add & sub_ba + fe_dbl_ip (+ fe_sub_mem on C1)
 *   - FE_ADDSUB_UNROLL8 (Core 2):          Full 8x-unrolled cycle-balanced fe_add == fe_sub (0 mis32!)
 *   - Default           (Core 3):          Duff's-2x memory fe_add / fe_sub (0 mis32!)
 * ============================================================================ */

#ifdef FE_ADDSUB_FIFO
/* Paired 22B 0-mis32 ADD_FIFO_STEP_A (0->2) + ADD_FIFO_STEP_B (2->0) = 44 B! */
.macro ADD_FIFO_STEP_A off
    lw      a3, \off(a1)        /* 2B (0->2) */
    mv      FIFO_PUSH_REG, a3   /* 2B (2->0) push local[i] FIRST! */
    mv      a4, FIFO_POP_REG    /* 2B (0->2) pop remote[i] SECOND! */
    add     a4, a4, t0          /* 2B (2->0) */
    sltu    s1, a4, t0          /* 4B (0) */
    add     a3, a3, a4          /* 2B (0->2) */
    sw      a3, \off(a0)        /* 2B (2->0) */
    sltu    t0, a3, a4          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
.endm

.macro ADD_FIFO_STEP_B off
    lw      a3, \off(a1)        /* 2B (2->0) */
    mv      FIFO_PUSH_REG, a3   /* 2B (0->2) push local[i] FIRST! */
    mv      a4, FIFO_POP_REG    /* 2B (2->0) pop remote[i] SECOND! */
    add     a4, a4, t0          /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a4, t0          /* 4B (0) */
    sltu    s1, a3, a4          /* 4B (0) */
    sw      a3, \off(a0)        /* 2B (0->2) */
    add     t0, t0, s1          /* 2B (2->0) */
.endm

/* 24B 0-mis32 SUB_BA_FIFO_STEP (2->2): out = remote(FIFO_POP_REG) - local(a1, pushed -> FIFO_PUSH_REG)! */
.macro SUB_BA_FIFO_STEP off
    lw      a4, \off(a1)        /* 2B (2->0) */
    mv      FIFO_PUSH_REG, a4   /* 2B (0->2) push local[i] FIRST! */
    mv      a3, FIFO_POP_REG    /* 2B (2->0) pop remote[i] SECOND! */
    sltu    s1, a3, s0          /* 4B (0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0) */
    .option rvc
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, \off(a0)        /* 2B (2->0) */
    add     s0, s0, s1          /* 2B (0->2) */
.endm

/* fe_sub_ba_fifo FIRST (falls into .Laddsub_ret -> -6 cyc faster & narrows CT gap to 6 cyc!)
 * a0 = out = remote(FIFO_POP_REG) - local(a1, pushed -> FIFO_PUSH_REG); preserves a0! */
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
    sub     a5, a5, s0          /* 4B (0->0) +1 cyc exact lockstep match (455 == 455 cyc!) */
    .option rvc
.Laddsub_ret:
    sw      a5, 0(a0)           /* 2B (2->0) */
    addi    a0, a0, -28         /* 2B (0->2) */
    ret                         /* 2B (2->0) */

/* fe_add_fifo SECOND (j .Laddsub_ret + 2B CT balance => exact 0-cyc diff with fe_sub_ba_fifo!)
 * a0 = out = local(a1, pushed -> FIFO_PUSH_REG) + remote(FIFO_POP_REG); preserves a0! */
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
    j       .Laddsub_ret        /* 2B (2->0) lockstep exit == fe_sub_ba_fifo! */

#ifdef NEED_FE_2A_SUB_B
/* Compact single-pass fe_2a_sub_b: a0 = (2*a1 - a2) mod p (in-place safe, preserves a0!)
 * Exact for ALL 0 <= a1, a2 < 2^256 (t2 in {0,1,2} keeps lim7 in [2^30, 3*2^30-1]!). */
    .align 1
fe_2a_sub_b:
    lw      a3, 28(a1)
    lw      a4, 28(a2)
    srli    s0, a3, 30          /* h_a (0..3) */
    slli    a3, a3, 2
    srli    a3, a3, 1           /* lo_a */
    srli    a5, a4, 31          /* h_b (0..1) */
    slli    a4, a4, 1
    srli    a4, a4, 1           /* lo_b */
    sub     a3, a3, a4          /* d7 = lo_a - lo_b (2B c.sub!) */
    lui     t1, 0x40000         /* +2^30 */
    slt     a4, a3, t1          /* (d7 < +2^30) */
    neg     t1, t1              /* -2^30 */
    slt     s1, a3, t1          /* (d7 < -2^30) */
    add     a4, a4, s1          /* t2 in {0, 1, 2} (2B c.add!) */
    sub     s0, s0, a5          /* 2B c.sub! */
    sub     s0, s0, a4          /* k = h_a - h_b - t2 (2B c.sub!) */
    slli    a4, a4, 31          /* 2B */
    li      s1, 19
    mul     t0, s0, s1          /* t0 = 19 * k (signed) */
    add     a5, a3, a4          /* lim7_base in [2^30, 3*2^30-1] */
    li      s0, 7
.L2as_l:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    srli    s1, a3, 31
    slli    a3, a3, 1
    srai    t1, t0, 31
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     s1, s1, t1
    add     s1, s1, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a0)
    sub     t0, s1, t0
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a0, a0, 4
    addi    s0, s0, -1
    bnez    s0, .L2as_l
    add     a5, a5, t0
    j       .Laddsub_ret
#endif

#else /* !FE_ADDSUB_FIFO */

/* ADD_STEP_OFF: 20 B exact, entry pc%4==0 -> exit pc%4==0, 0 mis32! */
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

/* SUB_STEP_OFF: 20 B exact, entry pc%4==2 -> exit pc%4==2, 0 mis32! */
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

#ifdef FE_ADDSUB_UNROLL8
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

/* Core 2: Full 8x-unrolled 0-mis32 pre-fold fe_add & fe_sub (exact 360 == 360 cyc!) */
    .balign 4
fe_add:
    lw      a3, 28(a1)          /* 2B (0->2) */
    lw      a4, 28(a2)          /* 2B (2->0) */
    add     a5, a3, a4          /* 4B (0) */
    sltu    t0, a5, a4          /* 4B (0) */
    srli    a3, a5, 31          /* 4B (0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a5, a5, 1           /* 2B (2->0) */
    or      t0, t0, a3          /* 4B (0) */
    li      s1, 19              /* 2B (0->2) */
    srli    a5, a5, 1           /* 2B (2->0) */
    mul     t0, t0, s1          /* 4B (0) */
    ADD_STEP_OFF  0
    ADD_STEP_OFF  4
    ADD_STEP_OFF  8
    ADD_STEP_OFF 12
    ADD_STEP_OFF 16
    ADD_STEP_OFF 20
    ADD_STEP_OFF 24
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 28(a0)          /* 2B (2->0) */
    c.nop                       /* 2B (0->2) exact 3-cyc balance with fe_sub (357+3=360)! */
    ret                         /* 2B (2->0) */

    .balign 4
fe_sub:
    lw      a3, 28(a1)          /* 2B (0->2) */
    lw      a4, 28(a2)          /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    .option norvc
    addi    s0, s0, 1           /* 4B (0) */
    .option rvc
    mul     s0, s0, s1          /* 4B (0) */
    lui     a5, 0x80000         /* 4B (0) */
    or      a5, a5, a3          /* 2B (0->2) -> pc%4==2 for SUB_STEP_OFF! */
    SUB_STEP_OFF  0
    SUB_STEP_OFF  4
    SUB_STEP_OFF  8
    SUB_STEP_OFF 12
    SUB_STEP_OFF 16
    SUB_STEP_OFF 20
    SUB_STEP_OFF 24
    sub     a5, a5, s0          /* 2B (2->0) */
    sw      a5, 28(a0)          /* 2B (0->2) */
    ret                         /* 2B (2->0) */
#else
/* Core 3: 0-mis32 Duff's-2x (7=1+2+2+2) pre-fold fe_add & fe_sub (preserves a0,a1,a2!) */
#ifndef NO_FE_ADD
    .align 1
fe_dbl:
    mv      a2, a1              /* 2B at pc%4==2 -> fe_add starts at pc%4==0! */
fe_add:
    lw      a3, 28(a1)          /* 2B (0->2) */
    lw      a4, 28(a2)          /* 2B (2->0) */
    add     a5, a3, a4          /* 4B (0) */
    sltu    t0, a5, a4          /* 4B (0) */
    srli    a3, a5, 31          /* 4B (0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a5, a5, 1           /* 2B (2->0) */
    or      t0, t0, a3          /* 4B (0) */
    li      s1, 19              /* 2B (0->2) */
    srli    a5, a5, 1           /* 2B (2->0) */
    mul     t0, t0, s1          /* 4B (0) */
    addi    a0, a0, -4          /* 2B (0->2) */
    addi    a1, a1, -4          /* 2B (2->0) */
    addi    a2, a2, -4          /* 2B (0->2) */
    li      s0, 4               /* 2B (2->0) */
    .option norvc
    j       .Ladd_s1            /* 4B (0->0) -> .Ladd_loop at pc%4==0! */
    .option rvc
.Ladd_loop:
    ADD_STEP_OFF  0
.Ladd_s1:
    ADD_STEP_OFF  4
    addi    a0, a0, 8           /* 2B (0->2) */
    addi    a1, a1, 8           /* 2B (2->0) */
    addi    a2, a2, 8           /* 2B (0->2) */
    addi    s0, s0, -1          /* 2B (2->0) */
    bnez    s0, .Ladd_loop      /* 2B (0->2) */
    add     a5, a5, t0          /* 2B (2->0) */
.Laddsub_ret:
    sw      a5, 0(a0)           /* 2B (0->2) */
    addi    a0, a0, -28         /* 2B (2->0) */
    addi    a1, a1, -28         /* 2B (0->2) */
    addi    a2, a2, -28         /* 2B (2->0) */
    ret                         /* 2B (0->2) */
#endif

#ifndef NO_FE_SUB
#ifdef FE_SUB_COMPACT
/* Core 3: Compact 1x-looped pre-fold fe_sub (frees 38 B to fit RED_UNROLL7!) */
    .align 1
fe_sub:
    lw      a3, 28(a1)
    lw      a4, 28(a2)
    sltu    s1, a3, a4
    sub     a3, a3, a4
    slli    s1, s1, 1
    srli    a4, a3, 31
    sub     s1, s1, a4
    addi    s1, s1, 1
    li      a4, 19
    mul     a5, s1, a4
    li      s0, 7
    lui     gp, 0x80000
    or      gp, gp, a3
.Lsub1x:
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
    bnez    s0, .Lsub1x
    sub     a5, gp, a5
    sw      a5, 0(a0)
    addi    a0, a0, -28
    ret
#else
    .balign 4
fe_sub:
    lw      a3, 28(a1)          /* 2B (0->2) */
    lw      a4, 28(a2)          /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    .option norvc
    addi    s0, s0, 1           /* 4B (0) */
    .option rvc
    mul     s0, s0, s1          /* 4B (0) */
    lui     t0, 0x80000         /* 4B (0) */
    or      t0, t0, a3          /* 4B (0) */
    addi    a0, a0, -4          /* 2B (0->2) */
    addi    a1, a1, -4          /* 2B (2->0) */
    addi    a2, a2, -4          /* 2B (0->2) */
    li      a5, 4               /* 2B (2->0) */
    j       .Lsub_s1            /* 2B (0->2) -> .Lsub_2x lands at pc%4==2! */
.Lsub_2x:
    SUB_STEP_OFF 0              /* 20B (2->2) */
.Lsub_s1:
    SUB_STEP_OFF 4              /* 20B (2->2) */
    addi    a0, a0, 8           /* 2B (2->0) */
    addi    a1, a1, 8           /* 2B (0->2) */
    addi    a2, a2, 8           /* 2B (2->0) */
    addi    a5, a5, -1          /* 2B (0->2) */
    bnez    a5, .Lsub_2x        /* 2B (2->0) */
    sub     a5, t0, s0          /* 2B (0->2) */
#ifdef NO_FE_ADD
    sw      a5, 0(a0)
    addi    a0, a0, -28
    ret
#else
    j       .Laddsub_ret        /* 2B (2->0) */
#endif
#endif /* FE_SUB_COMPACT */
#endif /* !NO_FE_SUB */
#endif
#endif /* FE_ADDSUB_FIFO */

#ifdef NEED_FE_FREEZE
    .align 1
.Lfrz_mul19_prop:
    li      t1, 19
    mul     t0, t0, t1
    mv      a1, a0
    li      a2, 8
.Lprop_loop:
    lw      a3, 0(a1)
    add     a3, a3, t0
    sw      a3, 0(a1)
    sltu    t0, a3, t0
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lprop_loop
    ret

    .align 1
cswap32:
    li      t1, 8
    .balign 4
.Lcsw_loop:
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    xor     a5, a3, a4
    and     a5, a5, s0
    xor     a3, a3, a5
    xor     a4, a4, a5
    sw      a3, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    t1, t1, -1
    .option norvc
    bnez    t1, .Lcsw_loop
    .option rvc
    ret

    .balign 4
fe_freeze:
    addi    sp, sp, -36
    sw      ra, 32(sp)
    lw      a5, 28(a0)
    srli    t0, a5, 31
    slli    a5, a5, 1
    srli    a5, a5, 1
    sw      a5, 28(a0)
    jal     ra, .Lfrz_mul19_prop

    li      t0, 19
    mv      gp, a0
    mv      tp, sp
    li      t1, 8
.Lfrz_p2:
    lw      a3, 0(gp)
    add     a4, a3, t0
    sltu    t0, a4, t0
    sw      a4, 0(tp)
    addi    gp, gp, 4
    addi    tp, tp, 4
    addi    t1, t1, -1
    bnez    t1, .Lfrz_p2

    srai    s0, a4, 31
    slli    a4, a4, 1
    srli    a4, a4, 1
    sw      a4, -4(tp)

    mv      a1, sp
    jal     ra, cswap32
    addi    a0, a0, -32
    lw      ra, 32(sp)
    addi    sp, sp, 36
    ret
#endif

/* ============================================================================
 * 100% 0-mis32 Ping-Pong WMAC_PP 4-Limb Sliding-Window fe_mul (72 B stack!)
 * ============================================================================ */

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

    .balign 4
#ifdef MUL_A_FIFO
fe_mul_a_fifo:
    li      a1, 0               /* 2B (0->2) */
    j       fe_mul              /* 2B (2->0) */
.Lmul_pop1:
    mv      s0, MUL_A_FIFO      /* 2B (0->2) */
    mv      s1, MUL_A_FIFO      /* 2B (2->0) */
    mv      gp, MUL_A_FIFO      /* 2B (0->2) */
    mv      tp, MUL_A_FIFO      /* 2B (2->0) */
    j       .Lmul_p1_go         /* 2B (0->2) -> fe_sqr lands at pc%4==2, fe_mul at pc%4==0! */
#else
    c.nop                       /* fe_sqr at pc%4==2 falls straight into fe_mul at pc%4==0! */
#endif
fe_sqr:
    mv      a2, a1              /* 2B (2->0) */
fe_mul:
    addi    sp, sp, -64         /* 2B c.addi16sp (0->2) */
    sw      ra, 48(sp)          /* 2B (2->0) */
    sw      a0, 52(sp)          /* 2B (0->2) */
    sw      a1, 56(sp)          /* 2B (2->0) */
#ifdef MUL_A_FIFO
#ifdef MUL_FAST_J0
    li      a0, 2               /* 2B (0->2) */
#else
    li      t0, 0               /* 2B (0->2) */
#endif
    beqz    a1, .Lmul_pop1      /* 2B c.beqz (2->0) */
#endif
    lw      s0,  0(a1)          /* 2B (0->2) */
    lw      s1,  4(a1)          /* 2B (2->0) */
    lw      gp,  8(a1)          /* 4B (0) */
    lw      tp, 12(a1)          /* 4B (0) */
.Lmul_p1_go:
#ifdef MUL_FAST_J0
    /* Peeled j = 0 (t0=t1=t2=x26=0 -> saves 18 insns / ~72 cyc per fe_mul, 0 mis32!) */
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
#ifndef MUL_A_FIFO
    .option norvc
    li      a0, 2               /* 4B (0->0) */
    .option rvc
#endif
.Lp1_loop:
    P1_STEP  4,  4, t1,  t2,  x26, t0
    P1_STEP  8,  8, t2,  x26, t0,  t1
    P1_STEP 12, 12, x26, t0,  t1,  t2
    addi    a0, a0, -1          /* 2B (0->2) */
    beqz    a0, .Lp1_done       /* 2B (2->0) */
    P1_STEP 16, 16, t0,  t1,  t2,  x26
    addi    a2, a2, 16          /* 2B (0->2) */
    addi    a1, a1, 16          /* 2B (2->0) */
    .option norvc
    j       .Lp1_loop           /* 4B (0->0) keeps .Lp1_done at pc%4==0! */
    .option rvc
.Lp1_done:
    sw      t0, 32(sp)          /* 2B (0->2) */
    sw      t1, 36(sp)          /* 2B (2->0) */
    sw      t2, 40(sp)          /* 2B (0->2) */
    sw      x26, 44(sp)         /* 2B (2->0) */

    addi    a2, a2, -16         /* 2B c.addi (0->2) */
    lw      a1, 56(sp)          /* 2B (2->0) */
#else
#ifndef MUL_A_FIFO
    li      t0, 0               /* 2B (0->2) */
    li      t1, 0               /* 2B (2->0) */
    li      t2, 0               /* 2B (0->2) */
    li      x26, 0              /* 2B (2->0) */
    mv      a1, sp              /* 2B (0->2) */
    li      a0, 2               /* 2B (2->0) */
#else
    li      t1, 0               /* 2B (0->2) */
    li      t2, 0               /* 2B (2->0) */
    li      x26, 0              /* 2B (0->2) */
    mv      a1, sp              /* 2B (2->0) */
    .option norvc
    li      a0, 2               /* 4B (0) */
    .option rvc
#endif
.Lp1_loop:
    P1_STEP  0,  0, t0,  t1,  t2,  x26
    P1_STEP  4,  4, t1,  t2,  x26, t0
    P1_STEP  8,  8, t2,  x26, t0,  t1
    P1_STEP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16          /* 2B (0->2) */
    addi    a1, a1, 16          /* 2B (2->0) */
    .option norvc
    addi    a0, a0, -1          /* 4B (0) */
    .option rvc
    bnez    a0, .Lp1_loop       /* 4B (0) */
    sw      t0, 32(sp)          /* 2B (0->2) */
    sw      t1, 36(sp)          /* 2B (2->0) */
    sw      t2, 40(sp)          /* 2B (0->2) */
    sw      x26, 44(sp)         /* 2B (2->0) */

    addi    a2, a2, -32         /* 2B c.addi (0->2) */
    lw      a1, 56(sp)          /* 2B (2->0) */
#endif
#ifdef MUL_A_FIFO
    beqz    a1, .Lmul_pop2      /* 4B (0) */
#endif
    lw      s0, 16(a1)          /* 2B (0->2) */
    lw      s1, 20(a1)          /* 2B (2->0) */
    lw      gp, 24(a1)          /* 4B (0) */
    lw      tp, 28(a1)          /* 4B (0) */
.Lmul_p2_go:
    li      t0, 0               /* 2B (0->2) */
    li      t1, 0               /* 2B (2->0) */
    li      t2, 0               /* 2B (0->2) */
    li      x26, 0              /* 2B (2->0) */
    li      a0, 2               /* 2B (0->2) */
    addi    a1, sp, 16          /* 2B c.addi4spn (2->0) -> .Lp2_loop at pc%4==0 (0 mis32!) */
.Lp2_loop:
    P2_STEP  0,  0, t0,  t1,  t2,  x26
    P2_STEP  4,  4, t1,  t2,  x26, t0
    P2_STEP  8,  8, t2,  x26, t0,  t1
    P2_STEP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16          /* 2B (0->2) */
    addi    a1, a1, 16          /* 2B (2->0) */
    .option norvc
    addi    a0, a0, -1          /* 4B (0) */
    .option rvc
    bnez    a0, .Lp2_loop       /* 4B (0) */
    mv      gp, t0              /* 2B (0->2) t[12] live in gp! */
    mv      x27, t1             /* 2B (2->0) t[13] live in x27! */
    mv      t1, t2              /* 2B (0->2) t[14] live in t1! */
    mv      a3, x26             /* 2B (2->0) hi[7] straight to a3! */
    lw      a0, 52(sp)          /* 2B (0->2) */
    lw      ra, 48(sp)          /* 2B (2->0) */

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
#ifdef RED_UNROLL7
    RED_A 0                     /* 0->2 */
    RED_B 1                     /* 2->0 */
    RED_A 2                     /* 0->2 */
    RED_B 3                     /* 2->0 */
    RED_STEP_REG 4, gp          /* 0->0 */
    RED_STEP_REG 5, x27         /* 0->0 */
    RED_STEP_REG 6, t1          /* 0->0 */
    add     a2, a2, t0          /* 2B (0->2) */
    sw      a2, 28(a0)          /* 2B (2->0) */
    addi    sp, sp, 64          /* 2B c.addi16sp (0->2) */
#elif defined(RED_2X_REG)
    mv      a1, sp              /* 2B (0->2) */
    mv      a3, a0              /* 2B (2->0) preserve a0! */
    addi    tp, sp, 16          /* 4B (0) */
.Lred_2x:
    lw      a5, 32(a1)          /* 2B (0->2) */
    lw      a4,  0(a1)          /* 2B (2->0) */
    mul     t2, a5, s0          /* 4B (0) */
    mulhu   s1, a5, s0          /* 4B (0) */
    add     t2, t2, t0          /* 2B (0->2) */
    add     a4, a4, t2          /* 2B (2->0) */
    sltu    t0, t2, t0          /* 4B (0) */
    sltu    t2, a4, t2          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, t2          /* 2B (2->0) */
    sw      a4,  0(a3)          /* 2B (0->2) */
    lw      a5, 36(a1)          /* 2B (2->0) */
    mul     t2, a5, s0          /* 4B (0) */
    mulhu   s1, a5, s0          /* 4B (0) */
    lw      a4,  4(a1)          /* 2B (0->2) */
    add     t2, t2, t0          /* 2B (2->0) */
    sltu    t0, t2, t0          /* 4B (0) */
    add     a4, a4, t2          /* 2B (0->2) */
    sw      a4,  4(a3)          /* 2B (2->0) */
    sltu    t2, a4, t2          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, t2          /* 2B (2->0) */
    addi    a1, a1, 8           /* 2B (0->2) */
    addi    a3, a3, 8           /* 2B (2->0) */
    bne     a1, tp, .Lred_2x    /* 4B (0) */
    RED_STEP_REG 4, gp          /* 0->0 */
    RED_STEP_REG 5, x27         /* 0->0 */
    RED_STEP_REG 6, t1          /* 0->0 */
    add     a2, a2, t0          /* 2B (0->2) */
    sw      a2, 28(a0)          /* 2B (2->0) */
    addi    sp, sp, 64          /* 2B c.addi16sp (0->2) */
#else
    mv      a1, sp              /* 2B (0->2) */
    mv      a3, a0              /* 2B (2->0) preserve a0! */
    addi    tp, sp, 16          /* 4B (0) */
.Lred_1x:
    lw      a5, 32(a1)          /* 2B (0->2) */
    lw      a4,  0(a1)          /* 2B (2->0) */
    mul     t2, a5, s0          /* 4B (0) */
    mulhu   s1, a5, s0          /* 4B (0) */
    add     t2, t2, t0          /* 2B (0->2) */
    add     a4, a4, t2          /* 2B (2->0) */
    sltu    t0, t2, t0          /* 4B (0) */
    sltu    t2, a4, t2          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, t2          /* 2B (2->0) */
    sw      a4,  0(a3)          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    addi    a3, a3, 4           /* 2B (0->2) */
    .balign 4
    bne     a1, tp, .Lred_1x    /* 4B (0) */
    RED_STEP_REG 4, gp          /* 0->0 */
    RED_STEP_REG 5, x27         /* 0->0 */
    RED_STEP_REG 6, t1          /* 0->0 */
    add     a2, a2, t0          /* 2B (0->2) */
    sw      a2, 28(a0)          /* 2B (2->0) */
    addi    sp, sp, 64          /* 2B c.addi16sp (0->2) */
#endif
    ret                         /* 2B */

#ifdef MUL_A_FIFO
    .align 1
.Lmul_pop2:
    mv      s0, MUL_A_FIFO
    mv      s1, MUL_A_FIFO
    mv      gp, MUL_A_FIFO
    mv      tp, MUL_A_FIFO
#ifdef MUL_A_FIFO_EV
    li      t0, MUL_A_FIFO_EV
    mv      x28, t0
#endif
    j       .Lmul_p2_go
#endif

/* ============================================================================
 * Phase 4 SafeGCD Primitives (b30-centered single-pass de, sg_limb0, local fg)
 * ============================================================================ */

#ifdef NEED_SAFEGCD_DE_COMPACT
/* Compact single-pass b30-centered sg_update_de (~140 B, 0 B stack, preserves a0, in-place safe!) */
    .align 1
sg_update_de:
    li      t0, 0
    li      t1, 8
.Lde_loop:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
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
    sw      a5, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Lde_loop

    addi    a0, a0, -32
    mv      s0, t0
    srli    a3, a5, 31
    slli    s0, s0, 1
    or      s0, s0, a3          /* q0 = (t0 << 1) | b31 */
    slli    a5, a5, 1
    xori    a3, a5, -1          /* bit 31 = 1 - b30 = add_p */
    srli    a3, a3, 31          /* add_p (2B c.srli!) */
    sub     s0, s0, a3          /* q = q0 - add_p */
    srli    a5, a5, 1           /* a5 & 0x7fffffff */
    slli    a3, a3, 31          /* add_p << 31 */
    or      a5, a5, a3
    sw      a5, 28(a0)

    li      a3, 19
    mul     a4, s0, a3          /* lo(19*q) */
    mulh    a5, s0, a3          /* hi(19*q) */

    mv      a1, a0
    li      t0, 0
    li      a2, 8
.Lde_addm:
    lw      a3, 0(a1)
    add     a3, a3, a4
    sltu    tp, a3, a4
    add     a3, a3, t0
    sw      a3, 0(a1)
    sltu    t0, a3, t0
    add     t0, t0, tp
    mv      a4, a5
    srai    a5, a5, 31          /* 2B c.srai: hi -> sign_ext -> sign_ext! */
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lde_addm
    ret
#endif

#ifdef NEED_SAFEGCD_DIVSTEPS
.macro DIVSTEP2_SWAR
    slli    a3, a2, 31          /* 4B (0) */
    srai    a4, a0, 31          /* 4B (0) */
    srai    a3, a3, 31          /* 2B (0->2) */
    and     a4, a4, a3          /* 2B (2->0) */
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
    li      s0, 1               /* 2B (0->2) */
    lui     s1, 16              /* 2B (2->0) */
    beqz    t2, .Lds_s5         /* 4B (0) */
    DIVSTEP2_SWAR               /* 0 */
    DIVSTEP2_SWAR               /* 1 */
    DIVSTEP2_SWAR               /* 2 */
    DIVSTEP2_SWAR               /* 3 */
    DIVSTEP2_SWAR               /* 4 */
.Lds_s5:
    DIVSTEP2_SWAR               /* 5 */
    DIVSTEP2_SWAR               /* 6 */
    DIVSTEP2_SWAR               /* 7 */
    DIVSTEP2_SWAR               /* 8 */
    DIVSTEP2_SWAR               /* 9 */
    DIVSTEP2_SWAR               /* 10 */
    DIVSTEP2_SWAR               /* 11 */
    DIVSTEP2_SWAR               /* 12 */
    DIVSTEP2_SWAR               /* 13 */
    DIVSTEP2_SWAR               /* 14 */

    lui     a4, 6               /* 2B (0->2) */
    mv      a5, s1              /* 2B (2->0) */
    add     a3, s0, a4          /* 4B (0) */
    slli    a3, a3, 16          /* 2B (0->2) */
    srli    a3, a3, 16          /* 2B (2->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sub     s0, s0, a3          /* 2B (2->0) */
    lui     gp, 0x60000         /* 4B (0) */
    add     s0, s0, gp          /* 2B (0->2) */
    srli    s0, s0, 16          /* 2B (2->0) */
    sub     s0, s0, a4          /* 2B (0->2) */

    slli    a5, a5, 16          /* 2B (2->0) */
    srai    a5, a5, 16          /* 2B (0->2) */
    sub     s1, s1, a5          /* 2B (2->0) */
    srai    s1, s1, 16          /* 2B (0->2) */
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

/* Compact local in-place sg_update_fg (~116 B, 0 B stack, hidden behind C2's 2727-cyc divsteps_n!) */
    .align 1
sg_update_fg:
    li      t0, 0
    li      t2, -1
.Lfg_loop:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    beqz    t1, .Lfg_top_h
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
.Lfg_join:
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
    mul     a3, s1, a4
    mulh    tp, s1, a4
    j       .Lfg_join
#endif
