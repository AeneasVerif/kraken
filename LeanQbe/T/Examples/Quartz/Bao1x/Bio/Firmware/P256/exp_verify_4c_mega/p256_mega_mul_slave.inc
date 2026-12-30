/*
 * Fast 0-mis32 2-Loop fe_mul_2c_slave / fe_mul_2c_nodisp_slave (~476 B vs 1,120 B unrolled!)
 *   - 0-mis32 aligned hot loops, uses free reg a1 as Pass 1b store ptr (0 stack reload!)
 *   - Pass 1a: j=0..3 -> DIST_FIFO; Pass 1b: j=4..7 -> 32..44(sp); Pass 2: a[7]*b[0..7] -> DIST_FIFO
 */
#ifndef P256_MEGA_MUL_SLAVE_INC
#define P256_MEGA_MUL_SLAVE_INC

.macro CM2_ROW7_REG b_off, pa_reg
    .option norvc
    lw      a0, \b_off(a2)
    mul     a3, s0, a0
    mulhu   a5, s0, a0
    add     a3, a3, \pa_reg
    sltu    a4, a3, \pa_reg
    add     a3, a3, ra
    sltu    ra, a3, ra
    .option rvc
    mv      DIST_FIFO, a3       /* 2B */
    add     a5, a5, a4          /* 2B -> 0-mis32 pair! */
    .option norvc
    add     ra, a5, ra
.endm

    .balign 4
fe_mul_2c_slave:
    .option rvc
    addi    sp, sp, -64         /* 2B */
    sw      ra, 52(sp)          /* 2B */
    mv      s0, DIST_FIFO       /* 2B: a[3] */
    mv      s1, DIST_FIFO       /* 2B: a[4] */
    mv      gp, DIST_FIFO       /* 2B: a[5] */
    mv      tp, DIST_FIFO       /* 2B: a[6] */
    .option norvc
    sw      DIST_FIFO, 48(sp)   /* a[7] */
    DIST_POP8 DIST_FIFO, sp
#ifdef MEGA_SLAVE_ACK_BIT
    .option norvc
    li      a3, MEGA_SLAVE_ACK_BIT
    .option rvc
    mv      x28, a3             /* ack master: 13w input drained, F empty for P_hi! */
#endif
    .option rvc
    mv      a2, sp              /* 2B */
    j       .Lcm2s_body         /* 2B */

    .balign 4
fe_mul_2c_nodisp_slave:
    .option rvc
    addi    sp, sp, -64         /* 2B */
    sw      ra, 52(sp)          /* 2B */
    lw      s0, 12(a1)          /* 2B */
    lw      s1, 16(a1)          /* 2B */
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2! */
    mv      gp, a3              /* 2B */
    .option norvc
    lw      tp, 24(a1)
    lw      a3, 28(a1)
    sw      a3, 48(sp)

    .option rvc
    .balign 4
.Lcm2s_body:
    .option rvc
    li      t1, 0               /* 2B */
    li      t2, 0               /* 2B */
    li      x26, 0              /* 2B */
    li      t0, 0               /* 2B */
    sw      a2, 56(sp)          /* 2B */
    li      x27, 4              /* 2B -> 0-mis32! */
    .balign 4
.Lcm2s_p1a:
    .option norvc
    lw      a0, 0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, t1          /* 2B */
    mv      DIST_FIFO, a3       /* 2B */
    .option norvc
    sltu    a5, a3, t1
    add     ra, ra, a5
    DWMAC_A0 s1, t2, ra, a4
    DWMAC_A0 gp, x26, a4, ra
    DWMAC_A0 tp, t0, ra, a4
    .option rvc
    mv      t1, t2              /* 2B */
    mv      t2, x26             /* 2B */
    mv      x26, t0             /* 2B */
    mv      t0, a4              /* 2B */
    addi    a2, a2, 4           /* 2B */
    addi    x27, x27, -1        /* 2B */
    .option norvc
    bnez    x27, .Lcm2s_p1a

    /* Pass 1b: j = 4..7 -> store P_a[4..7] at 32..44(sp) via free reg a1! */
    addi    a1, sp, 32
    .option rvc
    li      x27, 4              /* 2B */
    c.nop                       /* 2B -> 0-mis32! */
    .balign 4
.Lcm2s_p1b:
    .option norvc
    lw      a0, 0(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, t1          /* 2B */
    sw      a3, 0(a1)           /* 2B c.sw! */
    .option norvc
    sltu    a5, a3, t1
    add     ra, ra, a5
    DWMAC_A0 s1, t2, ra, a4
    DWMAC_A0 gp, x26, a4, ra
    DWMAC_A0 tp, t0, ra, a4
    .option rvc
    mv      t1, t2              /* 2B */
    mv      t2, x26             /* 2B */
    mv      x26, t0             /* 2B */
    mv      t0, a4              /* 2B */
    addi    a2, a2, 4           /* 2B */
    addi    a1, a1, 4           /* 2B */
    addi    x27, x27, -1        /* 2B */
    c.nop                       /* 2B -> 0-mis32! */
    .option norvc
    bnez    x27, .Lcm2s_p1b

    /* Pass 2: a[7] * b[0..7] + P_a[4..11] -> DIST_FIFO */
    .option rvc
    lw      s0, 48(sp)          /* 2B */
    lw      a2, 56(sp)          /* 2B */
    li      ra, 0               /* 2B */
    li      x27, 4              /* 2B */
    .option norvc
    addi    gp, sp, 32
    .balign 4
.Lcm2s_p2a:
    .option rvc
    lw      a0, 0(a2)           /* 2B */
    addi    a2, a2, 4           /* 2B */
    .option norvc
    lw      a4, 0(gp)
    mul     a3, s0, a0
    mulhu   a5, s0, a0
    add     a3, a3, a4
    sltu    a4, a3, a4
    add     a3, a3, ra
    sltu    ra, a3, ra
    .option rvc
    mv      DIST_FIFO, a3       /* 2B */
    add     a5, a5, a4          /* 2B */
    .option norvc
    add     ra, a5, ra
    .option rvc
    addi    gp, gp, 4           /* 2B */
    addi    x27, x27, -1        /* 2B */
    .option norvc
    bnez    x27, .Lcm2s_p2a

    CM2_ROW7_REG  0, t1
    CM2_ROW7_REG  4, t2
    CM2_ROW7_REG  8, x26
    CM2_ROW7_REG 12, t0
    .option rvc
    mv      DIST_FIFO, ra       /* 2B: P_hi[12] */
    lw      ra, 52(sp)          /* 2B */
    addi    sp, sp, 64          /* 2B */
    ret                         /* 2B */

#endif /* P256_MEGA_MUL_SLAVE_INC */
