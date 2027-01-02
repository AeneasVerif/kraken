/*
 * Lightweight Fast 0-mis32 fe_add / fe_sub / fe_halve / .Lcsub_p_reg (NO unused .Lmont_red8!)
 * Saves ~520 B of SRAM on distributed master cores that use fused .Lmont_red8_fifo3/.Lmont_red8_sqr6.
 * Strict compliance: 0 std errata, 0 ext errata, 0 OOB, 0-mis32, constant-time.
 */
#ifndef P256_DIST_ADDSUB_INC
#define P256_DIST_ADDSUB_INC

#ifndef NO_FE_HALVE
    .balign 4
fe_halve:
    .option norvc
    lw      a5, 0(a1)
    andi    t0, a5, 1
    neg     t0, t0
    add     a5, a5, t0
    sltu    t1, a5, t0

    .irp off, 4, 8
    lw      a3, \off(a1)
    add     a3, a3, t1
    sltu    s0, a3, t1
    add     a3, a3, t0
    sltu    t1, a3, t0
    add     t1, t1, s0
    srli    a5, a5, 1
    slli    a4, a3, 31
    or      a5, a5, a4
    sw      a5, (\off-4)(a0)
    mv      a5, a3
    .endr

    .irp off, 12, 16, 20
    .option rvc
    lw      a3, \off(a1)        /* 2B c.lw avoids BUG2 on off=20! */
    mv      a4, a3              /* 2B -> 0-mis32 pair! */
    .option norvc
    add     a3, a4, t1
    sltu    t1, a3, t1
    srli    a5, a5, 1
    slli    a4, a3, 31
    or      a5, a5, a4
    sw      a5, (\off-4)(a0)
    mv      a5, a3
    .endr

    andi    s1, t0, 1
    lw      a3, 24(a1)
    add     a3, a3, t1
    sltu    s0, a3, t1
    add     a3, a3, s1
    sltu    t1, a3, s1
    add     t1, t1, s0
    srli    a5, a5, 1
    slli    a4, a3, 31
    or      a5, a5, a4
    sw      a5, 20(a0)
    mv      a5, a3

    lw      a3, 28(a1)
    add     a3, a3, t1
    sltu    s0, a3, t1
    add     a3, a3, t0
    sltu    t1, a3, t0
    add     t1, t1, s0
    srli    a5, a5, 1
    slli    a4, a3, 31
    or      a5, a5, a4
    sw      a5, 24(a0)

    srli    a3, a3, 1
    slli    t1, t1, 31
    or      a3, a3, t1
    sw      a3, 28(a0)
    .option rvc
    ret
#endif /* NO_FE_HALVE */

#ifndef NO_FE_SUB
.macro DP256_SUB_REG reg, off
    lw      a3, \off(a1)        /* 2B */
    lw      a4, \off(a2)        /* 2B */
    sltu    a5, a3, t0          /* 4B */
    sub     a3, a3, t0          /* 4B */
    sltu    t0, a3, a4          /* 4B */
    sub     \reg, a3, a4        /* 4B */
    .option norvc
    add     t0, t0, a5          /* 4B */
    .option rvc
.endm

    .balign 4
fe_sub:
    .option rvc
    lw      a3, 0(a1)           /* 2B */
    lw      a4, 0(a2)           /* 2B */
    sltu    t0, a3, a4          /* 4B */
    sub     s0, a3, a4          /* 4B */
    DP256_SUB_REG s1,   4
    DP256_SUB_REG gp,   8
    DP256_SUB_REG tp,  12
    DP256_SUB_REG x26, 16
    DP256_SUB_REG x27, 20
    lw      a3, 24(a1)          /* 2B */
    lw      a4, 24(a2)          /* 2B */
    sltu    a5, a3, t0          /* 4B */
    sub     a3, a3, t0          /* 4B */
    sltu    t0, a3, a4          /* 4B */
    .option norvc
    sub     a3, a3, a4
    add     t0, t0, a5
    mv      a5, a3
    .option rvc
    lw      a1, 28(a1)          /* 2B */
    lw      a2, 28(a2)          /* 2B */
    sltu    a4, a1, t0          /* 4B */
    sub     a1, a1, t0          /* 4B */
    sltu    t0, a1, a2          /* 4B */
    sub     a2, a1, a2          /* 4B */
    .option norvc
    add     t0, t0, a4
    mv      a1, a5
.Lfe_sub_cadd_p:
    /* 0-mis32 2B-paired conditional add of t0 * P256_P + store to 0..28(a0) */
    .option norvc
    sltu    t1, s0, t0
    sub     s0, s0, t0
    sw      s0, 0(a0)
    sltu    a3, s1, t1
    sub     s1, s1, t1
    .option rvc
    sw      s1, 4(a0)           /* 2B */
    mv      t1, a3              /* 2B -> genuine 2B+2B pair! */
    .option norvc
    sltu    a3, gp, t1
    sub     gp, gp, t1
    sub     t1, t0, a3
    sw      gp, 8(a0)
    add     a3, tp, t1
    sltu    t1, a3, t1
    sw      a3, 12(a0)
    add     a3, x26, t1
    sltu    t1, a3, t1
    sw      a3, 16(a0)
    add     a3, x27, t1
    sltu    t1, a3, t1
    .option rvc
    sw      a3, 20(a0)          /* 2B */
    add     a1, a1, t1          /* 2B -> genuine 2B+2B pair! */
    .option norvc
    sltu    a3, a1, t1
    .option rvc
    add     a1, a1, t0          /* 2B */
    sw      a1, 24(a0)          /* 2B -> genuine 2B+2B pair! */
    .option norvc
    sltu    t1, a1, t0
    .option rvc
    add     t1, t1, a3          /* 2B */
    add     a2, a2, t1          /* 2B -> genuine 2B+2B pair! */
    .option norvc
    sub     a2, a2, t0
    sw      a2, 28(a0)
    .option rvc
    ret
#endif /* NO_FE_SUB */

#ifndef NO_FE_ADD
.macro DP256_ADD_REG reg, off
    lw      a3, \off(a1)        /* 2B */
    lw      a4, \off(a2)        /* 2B */
    .option norvc
    add     a4, a4, t0          /* 4B */
    .option rvc
    sltu    a5, a4, t0          /* 4B */
    .option norvc
    add     \reg, a3, a4        /* 4B */
    .option rvc
    sltu    t0, \reg, a4        /* 4B */
    .option norvc
    add     t0, t0, a5          /* 4B */
    .option rvc
.endm

    .balign 4
fe_add:
#ifdef FE_ADD_COMPACT_256
    /* Ultra-compact ~440-cyc fe_add -> [0, 2^256) (saves ~160 B on C0, 100% hidden behind C1's fe_sub!) */
    .option rvc
    li      t0, 0
    li      t1, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    .option norvc
    add     a4, a4, t0
    sltu    a5, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    .option rvc
    add     t0, t0, a5
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t1, t1, -1
    .option norvc
    bnez    t1, 1b
    addi    a0, a0, -32
    /* Load into regs (s0..a2), jump to .Lcsub_p_sub_only (t0 in {0, 1}!) */
    .option rvc
    lw      s0,  0(a0)
    lw      s1,  4(a0)
    .option norvc
    lw      gp,  8(a0)
    lw      tp, 12(a0)
    lw      x26, 16(a0)
    .option rvc
    lw      a3, 20(a0)
    mv      x27, a3
    lw      a1, 24(a0)
    lw      a2, 28(a0)
    j       .Lcsub_p_sub_only
#else
    .option rvc
    lw      a3, 0(a1)           /* 2B */
    lw      a4, 0(a2)           /* 2B */
    .option norvc
    add     s0, a3, a4          /* 4B */
    .option rvc
    sltu    t0, s0, a4          /* 4B */
    DP256_ADD_REG s1,   4
    DP256_ADD_REG gp,   8
    DP256_ADD_REG tp,  12
    DP256_ADD_REG x26, 16
    DP256_ADD_REG x27, 20
    lw      a3, 24(a1)          /* 2B */
    lw      a4, 24(a2)          /* 2B */
    .option norvc
    add     a4, a4, t0
    sltu    t1, a4, t0
    add     a5, a3, a4
    sltu    t0, a5, a4
    add     t0, t0, t1
    .option rvc
    lw      a1, 28(a1)          /* 2B */
    lw      a2, 28(a2)          /* 2B */
    .option norvc
    add     a2, a2, t0
    sltu    t1, a2, t0
    add     a2, a1, a2
    sltu    t0, a2, a1
    add     a4, t0, t1
    mv      a1, a5
#ifdef FE_ADD_LAZY_256
    mv      t0, a4
    .option rvc
    j       .Lcsub_p_sub_only
#else
    .option rvc
    /* Fall straight into .Lcsub_p_reg! */
#endif
#endif /* FE_ADD_COMPACT_256 */
#endif /* NO_FE_ADD */

    .balign 4
.Lcsub_p_reg:
#ifndef NO_CSUB_CMP
    .option norvc
    and     a3, s0, s1
    and     a3, a3, gp
    addi    a3, a3, 1
    seqz    t0, a3
    or      a3, tp, x26
    or      a3, a3, x27
    or      t0, t0, a3
    snez    t0, t0
    add     a3, a1, t0
    sltu    t1, a3, t0
    .option rvc
    li      a5, -2              /* 2B */
    add     a3, a3, a5          /* 2B */
    .option norvc
    sltu    a5, a3, a5
    or      t0, t1, a5
    add     a3, a2, t0
    sltu    t0, a3, t0
    or      t0, t0, a4
#ifdef CSUB_TEE_FIFO
    /* Subtract (P256_P & t0), store to 0..28(a0) AND tee-stream directly to CSUB_TEE_FIFO! */
    add     s0, s0, t0
    sltu    t1, s0, t0
    .option rvc
    sw      s0, 0(a0)           /* 2B */
    mv      CSUB_TEE_FIFO, s0   /* 2B -> genuine 2B+2B pair! */
    .option norvc
    add     s1, s1, t1
    sltu    t1, s1, t1
    .option rvc
    sw      s1, 4(a0)           /* 2B */
    mv      CSUB_TEE_FIFO, s1   /* 2B */
    .option norvc
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1
    sw      gp, 8(a0)
    mv      CSUB_TEE_FIFO, gp
    sub     a3, tp, t1
    sltu    t1, tp, t1
    .option rvc
    sw      a3, 12(a0)          /* 2B */
    mv      CSUB_TEE_FIFO, a3   /* 2B */
    .option norvc
    sub     a3, x26, t1
    sltu    t1, x26, t1
    .option rvc
    sw      a3, 16(a0)          /* 2B */
    mv      CSUB_TEE_FIFO, a3   /* 2B */
    .option norvc
    sub     a3, x27, t1
    sltu    t1, x27, t1
    .option rvc
    sw      a3, 20(a0)          /* 2B */
    mv      CSUB_TEE_FIFO, a3   /* 2B */
    .option norvc
    add     t1, t0, t1
    sub     a3, a1, t1
    sltu    t1, a1, t1
    .option rvc
    sw      a3, 24(a0)          /* 2B */
    mv      CSUB_TEE_FIFO, a3   /* 2B */
    .option norvc
    sub     t0, t0, t1
    .option rvc
    add     a2, a2, t0          /* 2B */
    sw      a2, 28(a0)          /* 2B */
    mv      CSUB_TEE_FIFO, a2   /* 2B */
    ret                         /* 2B -> 0-mis32! */
    .balign 4
#endif
#endif

.Lcsub_p_sub_only:
    /* Subtract (P256_P & t0) for t0 in {0, 1}, store to 0..28(a0), return! */
    add     s0, s0, t0
    sltu    t1, s0, t0
    .option rvc
    sw      s0, 0(a0)           /* 2B */
    add     s1, s1, t1          /* 2B */
    sltu    t1, s1, t1          /* 4B */
    sw      s1, 4(a0)           /* 2B */
    add     gp, gp, t1          /* 2B */
    sltu    t1, gp, t1          /* 4B */
    .option norvc
    sub     t1, t0, t1
    sw      gp, 8(a0)
    sub     a3, tp, t1
    sltu    t1, tp, t1
    sw      a3, 12(a0)
    sub     a3, x26, t1
    sltu    t1, x26, t1
    sw      a3, 16(a0)
    sub     a3, x27, t1
    sltu    t1, x27, t1
    .option rvc
    sw      a3, 20(a0)          /* 2B c.sw */
    add     t1, t0, t1          /* 2B */
    .option norvc
    sub     a3, a1, t1
    sltu    t1, a1, t1
    sw      a3, 24(a0)
    sub     t0, t0, t1
    .option rvc
    add     a2, a2, t0          /* 2B */
    sw      a2, 28(a0)          /* 2B */
    .option norvc
    ret

/* ============================================================================
 * fe_double(a0=out, a1=x): out = 2*x mod P256_P, strictly [0, p), 0-mis32, ~335 cyc!
 * ============================================================================ */
#ifdef NEED_FE_DOUBLE
    .balign 4
fe_double:
    .option norvc
    lw      a3,  0(a1)
    slli    s0, a3, 1
    srli    t0, a3, 31
    lw      a3,  4(a1)
    slli    s1, a3, 1
    or      s1, s1, t0
    srli    t0, a3, 31
    lw      a3,  8(a1)
    slli    gp, a3, 1
    or      gp, gp, t0
    srli    t0, a3, 31
    lw      a3, 12(a1)
    slli    tp, a3, 1
    or      tp, tp, t0
    srli    t0, a3, 31
    lw      a3, 16(a1)
    slli    x26, a3, 1
    or      x26, x26, t0
    srli    t0, a3, 31
    .option rvc
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2 on off=20! */
    mv      a4, a3              /* 2B -> 0-mis32 pair! */
    .option norvc
    slli    x27, a4, 1
    or      x27, x27, t0
    srli    t0, a4, 31
    lw      a3, 24(a1)
    slli    a4, a3, 1
    or      a5, a4, t0          /* L6 -> a5 */
    srli    t0, a3, 31
    lw      a3, 28(a1)
    slli    a2, a3, 1
    or      a2, a2, t0          /* L7 -> a2 */
    srli    a4, a3, 31          /* carry in {0, 1} -> a4 */
    .option rvc
    mv      a1, a5              /* 2B: L6 -> a1 */
    j       .Lcsub_p_reg        /* 2B */
#endif /* NEED_FE_DOUBLE */

/* ============================================================================
 * fe_sub_triple_256(a0=out, a1=x, a2=y): out = 3*(x - y) mod P256_P in [0, 2^256)
 *   Safe input to fe_mul_2c(out, b) whenever b < P256_P!
 *   2B-paired 0-mis32 1-pass sub -> mul3 -> (-c*P) -> (-u8*P)!
 * ============================================================================ */
.macro DSTR_MUL3_STEP reg
    .option norvc
    mul     a3, \reg, a5
    mulhu   a4, \reg, a5
    .option rvc
    add     a3, a3, t0          /* 2B */
    mv      \reg, a3            /* 2B -> genuine 2B+2B pair! */
    .option norvc
    sltu    t0, a3, t0
    add     t0, t0, a4
.endm

#ifdef NEED_FE_SUB_TRIPLE

    .balign 4
fe_sub_triple_256:
    /* Step 1: d = (x - y) mod P256_P in regs (s0,s1,gp,tp,x26,x27,a1,a2), 0 stores! */
    .option rvc
    lw      a3, 0(a1)           /* 2B */
    lw      a4, 0(a2)           /* 2B */
    .option norvc
    sltu    t0, a3, a4
    sub     s0, a3, a4
    DP256_SUB_REG s1,   4
    DP256_SUB_REG gp,   8
    DP256_SUB_REG tp,  12
    DP256_SUB_REG x26, 16
    DP256_SUB_REG x27, 20
    .option rvc
    lw      a3, 24(a1)          /* 2B */
    lw      a4, 24(a2)          /* 2B */
    .option norvc
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    .option rvc
    add     t0, t0, a5          /* 2B */
    mv      a5, a3              /* 2B */
    lw      a1, 28(a1)          /* 2B */
    lw      a2, 28(a2)          /* 2B */
    .option norvc
    sltu    a4, a1, t0
    sub     a1, a1, t0
    sltu    t0, a1, a2
    sub     a2, a1, a2
    .option rvc
    add     t0, t0, a4          /* 2B: borrow in {0, 1} */
    mv      a1, a5              /* 2B */
    .option norvc

    /* Conditionally add t0 * P256_P in regs! */
    sltu    t1, s0, t0
    sub     s0, s0, t0
    sltu    a3, s1, t1
    sub     s1, s1, t1
    sltu    a4, gp, a3
    sub     gp, gp, a3
    sub     t1, t0, a4
    add     tp, tp, t1
    sltu    t1, tp, t1
    add     x26, x26, t1
    sltu    t1, x26, t1
    add     x27, x27, t1
    sltu    t1, x27, t1
    add     a1, a1, t1
    sltu    a3, a1, t1
    add     a1, a1, t0
    sltu    t1, a1, t0
    .option rvc
    add     t1, t1, a3          /* 2B */
    add     a2, a2, t1          /* 2B */
    .option norvc
    sub     a2, a2, t0

    /* Step 2: t = 3 * d via hardware mul/mulhu (5 insns/limb!), top carry c in t0 ({0, 1, 2})! */
    li      a5, 3
    mul     a3, s0, a5
    mulhu   t0, s0, a5
    mv      s0, a3
    DSTR_MUL3_STEP s1
    DSTR_MUL3_STEP gp
    DSTR_MUL3_STEP tp
    DSTR_MUL3_STEP x26
    DSTR_MUL3_STEP x27
    DSTR_MUL3_STEP a1
    DSTR_MUL3_STEP a2
    /* Step 3: t' = t - c*P = t_lo + c*(2^256 - P) in [0, 2P), u8 -> t0 in {0, 1}! */
    add     s0, s0, t0
    sltu    t1, s0, t0
    add     s1, s1, t1
    sltu    t1, s1, t1
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1          /* b = c - k in {0, 1, 2} */
    sltu    a3, tp, t1
    sub     tp, tp, t1
    sltu    a4, x26, a3
    sub     x26, x26, a3
    sltu    a3, x27, a4
    sub     x27, x27, a4
    add     t1, t0, a3          /* sub6 = c + b in {0, 1, 2, 3} */
    sltu    a3, a1, t1
    sub     a1, a1, t1
    sub     t1, t0, a3          /* add7 = c - b in {0, 1, 2} */
    add     a2, a2, t1
    sltu    t0, a2, t1          /* u8 in {0, 1}! */

    /* Step 4: Subtract u8 * P ONLY (skipping >= P compare!) -> strictly [0, 2^256)! */
    .option rvc
    j       .Lcsub_p_sub_only
#endif /* NEED_FE_SUB_TRIPLE */

#endif /* P256_DIST_ADDSUB_INC */
