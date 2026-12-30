/*
 * Spin-off E18 Option X: 0-Race Event-Synchronized 1x-Looped fe_mul_2c_master
 *   - Shared by Core 0 (F0=x16, full Mode 0/1/2 + disp/nodisp) and Core 2 (F1=x17, MEGA_MASTER_SIMPLE)
 *   - Exact hardware event barriers (x27/x28/x29/x30) around EVERY bidirectional FIFO turnaround
 *   - Bug 3 fixed: .Lc0x_mul3 exits via .Lcsub_p_reg (strictly [0, P), zero A >= P overflow!)
 */
#ifndef P256_MEGA_MUL_C0_INC
#define P256_MEGA_MUL_C0_INC

.macro C0_FUSE_ADD3_MEM sp_off
    .option rvc
    lw      a4, \sp_off(sp)     /* 2B c.lwsp */
    add     a4, a4, t1          /* 2B */
    .option norvc
    sltu    ra, a4, t1
    add     a3, a4, DIST_FIFO
    sltu    t1, a3, a4
    add     t1, t1, ra
.endm

.macro C0_MUL3_ROT off_b, off_sp, w0, w1, w2
    .option norvc
    lw      a0, \off_b(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a3, a3, \w0
    sw      a3, \off_sp(tp)
    sltu    a5, a3, \w0
    add     ra, ra, a5
    DWMAC_A0 s1, \w1, ra, a4
    DWMAC_A0 gp, \w2, a4, \w0
.endm

.macro C0_DSTR_MUL3_STEP reg
    .option norvc
    mul     a3, \reg, a5
    mulhu   a4, \reg, a5
    .option rvc
    add     a3, a3, t0
    mv      \reg, a3
    .option norvc
    sltu    t0, a3, t0
    add     t0, t0, a4
.endm

/* Mode bits in 56(sp):
 *   bit 2 (4): need_wait before popping P_hi[0] (always 1 for dispatch; 1 on C2 nodisp too)
 *   bits [1:0]: 0 = normal (.Lcsub_p_reg), 1 = fused *3 -> [0, P), 2 = fused subfifo */
    .balign 4
fe_mul_2c_master:
    DIST_PUSH_HI5 DIST_FIFO, a1
    DIST_PUSH8    DIST_FIFO, a2
    .option rvc
    li      t0, 4
    j       .Lc0x_entry
    .balign 4
fe_mul_2c_nodisp_master:
    .option rvc
#ifdef MEGA_MASTER_SIMPLE
    li      t0, 4               /* C2 nodisp always follows C2->C3 push (D0 or Z1[3..7]) */
#else
    li      t0, 0
    j       .Lc0x_entry
    .balign 4
fe_mul_2c_nodisp_mul3_master:
    .option rvc
    li      t0, 1
    j       .Lc0x_entry
    .balign 4
fe_mul_2c_nodisp_subfifo_master:
    .option rvc
    li      t0, 2
    j       .Lc0x_entry
    .balign 4
fe_mul_2c_disp_subfifo_master:
    DIST_PUSH_HI5 DIST_FIFO, a1
    DIST_PUSH8    DIST_FIFO, a2
    .option rvc
    li      t0, 6               /* dispatch (wait=4) + subfifo (2) */
#endif
    .balign 4
.Lc0x_entry:
    .option rvc
    addi    sp, sp, -64         /* 0..43=P_lo[0..10], 44=ra, 48=a0, 56=mode */
    sw      t0, 56(sp)
    sw      ra, 44(sp)
    sw      a0, 48(sp)
    lw      s0,  0(a1)
    .option norvc
    lw      s1,  4(a1)
    lw      gp,  8(a1)

    /* Compact 1x-unrolled 8-iter loop for a[0..2] * b[0..7] -> P_lo[0..10] */
    li      t1, 0
    li      t2, 0
    li      t0, 0
    mv      tp, sp
    li      x26, 8
    .option rvc
    .balign 4
.Lc0x_lp:
    C0_MUL3_ROT  0,  0, t1, t2, t0
    .option rvc
    mv      a3, t2
    mv      t2, t0
    mv      t0, t1
    mv      t1, a3
    addi    a2, a2, 4
    addi    tp, tp, 4
    addi    x26, x26, -1
    c.nop
    .option norvc
    bnez    x26, .Lc0x_lp

    sw      t1, 32(sp)          /* P_lo[8] */
    sw      t2, 36(sp)          /* P_lo[9] */
    sw      t0, 40(sp)          /* P_lo[10] */

    /* Hardware event barrier before popping P_hi[0..12] whenever master pushed inputs */
    lw      a3, 56(sp)
    andi    a3, a3, 4
    beqz    a3, .Lc0x_red8
    li      x27, MEGA_MASTER_WAIT_BIT
    mv      a3, x30
    mv      x29, x27

    /* Exact 0-mis32 unrolled .Lmont_red8_fifo3 */
    .option rvc
    .balign 4
.Lc0x_red8:
    .option rvc
    lw      s0,  0(sp)
    lw      s1,  4(sp)
    lw      gp,  8(sp)
    lw      a4, 12(sp)
    .option norvc
    add     a3, a4, DIST_FIFO
    sltu    t1, a3, a4
    add     tp, a3, s0
    sltu    t0, tp, s0

    C0_FUSE_ADD3_MEM 16
    add     x26, a3, s1
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    add     t0, t0, a4

    C0_FUSE_ADD3_MEM 20
    add     x27, a3, gp
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4

    C0_FUSE_ADD3_MEM 24
    add     a1, a3, tp
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5
    add     a1, a1, t0
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4

    C0_FUSE_ADD3_MEM 28
    sub     a2, a3, s0
    sltu    a5, a3, s0
    li      a4, 1
    sub     a5, a4, a5
    add     a2, a2, x26
    sltu    a4, a2, x26
    .option rvc
    add     a5, a5, a4
    add     a2, a2, s1
    .option norvc
    sltu    a4, a2, s1
    .option rvc
    add     a5, a5, a4
    add     a2, a2, t0
    .option norvc
    sltu    t0, a2, t0
    add     t0, t0, a5

    C0_FUSE_ADD3_MEM 32
    not     a5, s1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     a3, a3, gp
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     t0, t0, a4
    add     s0, s0, a3
    .option norvc
    sltu    a4, s0, a3
    add     t0, t0, a4

    C0_FUSE_ADD3_MEM 36
    not     a5, gp
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     a3, a3, tp
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     t0, t0, a4
    add     s1, s1, a3
    .option norvc
    sltu    a4, s1, a3
    add     t0, t0, a4

    C0_FUSE_ADD3_MEM 40
    not     a5, tp
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x26
    .option norvc
    sltu    a4, a3, x26
    .option rvc
    add     t0, t0, a4
    add     gp, gp, a3
    .option norvc
    sltu    a4, gp, a3
    add     t0, t0, a4

    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, x26
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     tp, tp, a3
    .option norvc
    sltu    a4, tp, a3
    add     t0, t0, a4

    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, x27
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     x26, x26, a3
    .option norvc
    sltu    a4, x26, a3
    add     t0, t0, a4

    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, a1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     x27, x27, a3
    .option norvc
    sltu    a4, x27, a3
    add     t0, t0, a4

    add     a3, t1, DIST_FIFO
    sltu    t1, a3, t1
    not     a5, a2
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, a3
    .option norvc
    sltu    a4, a1, a3
    add     t0, t0, a4

    add     a3, t1, DIST_FIFO
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4
    addi    a2, a2, -1
    .option norvc
    sub     a4, t0, a5

    .option rvc
    lw      ra, 44(sp)
    lw      a0, 48(sp)
#ifdef MEGA_MASTER_SIMPLE
    addi    sp, sp, 64
    /* Master finished popping P_hi[12]: acknowledge slave (F1 empty, C2->C3 ready)! */
    .option norvc
    li      a3, MEGA_MASTER_ACK_BIT
    .option rvc
    mv      x28, a3
    j       .Lcsub_p_reg
#else
    lw      a5, 56(sp)
    addi    sp, sp, 64
    andi    a5, a5, 3
    li      a3, 2
    beq     a5, a3, .Lc0x_subfifo
    /* Non-subfifo (mode 0 or 1): master finished popping P_hi[12], acknowledge C1! */
    .option norvc
    li      a3, MEGA_MASTER_ACK_BIT
    .option rvc
    mv      x28, a3
    beqz    a5, .Lcsub_p_reg
    j       .Lc0x_mul3

    /* Mode 2: Fused (MontRed(a*b) - pop(DIST_FIFO)) mod P -> 0..28(a0) */
.Lc0x_subfifo:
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
    li      a5, -2
    add     a3, a3, a5
    .option norvc
    sltu    a5, a3, a5
    or      t0, t1, a5
    add     a3, a2, t0
    sltu    t0, a3, t0
    or      t0, t0, a4
    add     s0, s0, t0
    sltu    t1, s0, t0
    add     s1, s1, t1
    sltu    t1, s1, t1
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1
    sltu    a3, tp, t1
    sub     tp, tp, t1
    sltu    a4, x26, a3
    sub     x26, x26, a3
    sltu    a3, x27, a4
    sub     x27, x27, a4
    add     t1, t0, a3
    sltu    a3, a1, t1
    sub     a1, a1, t1
    sub     t0, t0, a3
    .option rvc
    add     a2, a2, t0
    mv      a4, DIST_FIFO
    .option norvc
    sltu    t0, s0, a4
    sub     s0, s0, a4
    mv      a4, DIST_FIFO
    .irp reg, s1, gp, tp, x26, x27, a1
    sltu    a5, \reg, t0
    sub     \reg, \reg, t0
    sltu    t0, \reg, a4
    sub     \reg, \reg, a4
    .option rvc
    add     t0, t0, a5
    mv      a4, DIST_FIFO
    .option norvc
    .endr
    sltu    a5, a2, t0
    sub     a2, a2, t0
    sltu    t0, a2, a4
    sub     a2, a2, a4
    .option rvc
    add     t0, t0, a5
    /* Master finished popping subfifo[7]: acknowledge C1 (F0 empty, C0->C1 ready)! */
    .option norvc
    li      a3, MEGA_MASTER_ACK_BIT
    .option rvc
    mv      x28, a3
    j       .Lfe_sub_cadd_p

    /* Mode 1: Fused 3 * U mod P STRICTLY in [0, P) (Bug 3 fix: exits via .Lcsub_p_reg!) */
    .option rvc
    .balign 4
.Lc0x_mul3:
    .option norvc
    mv      t2, a4
    li      a5, 3
    mul     a3, s0, a5
    mulhu   t0, s0, a5
    mv      s0, a3
    C0_DSTR_MUL3_STEP s1
    C0_DSTR_MUL3_STEP gp
    C0_DSTR_MUL3_STEP tp
    C0_DSTR_MUL3_STEP x26
    C0_DSTR_MUL3_STEP x27
    C0_DSTR_MUL3_STEP a1
    C0_DSTR_MUL3_STEP a2
    slli    a3, t2, 1
    add     a3, a3, t2
    add     t0, t0, a3
    add     s0, s0, t0
    sltu    t1, s0, t0
    add     s1, s1, t1
    sltu    t1, s1, t1
    add     gp, gp, t1
    sltu    t1, gp, t1
    sub     t1, t0, t1
    sltu    a3, tp, t1
    sub     tp, tp, t1
    sltu    a4, x26, a3
    sub     x26, x26, a3
    sltu    a3, x27, a4
    sub     x27, x27, a4
    add     t1, t0, a3
    sltu    a3, a1, t1
    sub     a1, a1, t1
    sub     t1, t0, a3
    add     a2, a2, t1
    sltu    a4, a2, t1
    .option rvc
    j       .Lcsub_p_reg
#endif

#endif /* P256_MEGA_MUL_C0_INC */
