/* Core 2 (Opt v1): Ed25519 3-Core Signed 2x6-Comb (w=6, t=2, d=22), 7-Wave Zero-Bubble Schedule */
#define NO_FE_ADDSUB
/* #define RED_UNROLL7 */
#define FE_DBL_COMPACT
#define DIVSTEPS_2X
#define MUL_A_FIFO x18
#define NEED_SAFEGCD_DIVSTEPS
#define NEED_TABLE_2DXY
#define NEED_CONST_INV2
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "ed25519_3core_common.inc"

    .align 1
c2_push_x18_7f:
    lw      a4, 28(a0)
    mv      x18, a4
    mv      a2, a0
    li      a1, 7
    j       91f
    .align 1
c2_push_x18:
    FIFO_PUSH_C x18, a0
    ret
    .align 1
c2_pop_x19:
    FIFO_POP_C x19, a0
    ret
    .align 1
c2_push_x19:
    FIFO_PUSH_C x19, a0
    ret
    .align 1
c2_wait_ev:
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret

    .align 1
c2_tbl_a2:
    andi    a3, a4, 0x7ff
    addi    a2, a3, %lo(tbl_2dxy)
    ret

/* c2_add_prefold7: a3=opA[7], a4=opB[7] -> t0=19*c7, a5=t1=lim7_base, s1=19, a0=sp+32, s0=7; preserves a4! */
    .balign 4
c2_add_prefold7:
    add     a5, a3, a4
    sltu    t0, a5, a4
    srli    a3, a5, 31
    slli    t0, t0, 1
    slli    a5, a5, 1
    or      t0, t0, a3
    li      s1, 19
    srli    a5, a5, 1
    mul     t0, t0, s1
    addi    a0, sp, 32
    li      s0, 7
    mv      t1, a5
    ret

/* c2_madd_fg: a4 = cmd, 0(sp) = D, 64(sp) = C */
    .balign 4
c2_madd_fg:
    srai    x26, a4, 31
    sw      ra, 100(sp)
    lw      a3, 28(sp)
    lw      a4, 92(sp)
    jal     ra, c2_add_prefold7
    lw      a3, 28(sp)
    mv      a0, sp
    sltu    s0, a3, a4
    sub     a3, a3, a4
    slli    s0, s0, 1
    srli    a4, a3, 31
    sub     s0, s0, a4
    addi    s0, s0, 1
    mul     s0, s0, s1
    lui     t2, 0x80000
    or      t2, t2, a3
    li      x27, 7
    c.nop
.Lfg_loop:
    lw      a3, 0(a0)
    lw      a4, 64(a0)
    add     a5, a4, t0
    sltu    tp, a5, t0
    add     s1, a3, a5
    sltu    a5, s1, a5
    add     t0, tp, a5
    sltu    gp, a3, s0
    sw      s1, 64(a0)
    sub     a3, a3, s0
    sltu    s0, a3, a4
    sub     a3, a3, a4
    sw      a3, 32(a0)
    .option norvc
    add     s0, s0, gp
    .option rvc
.Lfg_push:
    xor     a4, a3, s1
    and     a4, a4, x26
    xor     a3, a3, a4
    xor     s1, s1, a4
    mv      x18, a3
    mv      x19, s1
    addi    a0, a0, 4
    addi    x27, x27, -1
    bgtz    x27, .Lfg_loop
    bltz    x27, .Lfg_mul
    add     s1, t1, t0
    sub     a3, t2, s0
    sw      a3, 32(a0)
    sw      s1, 64(a0)
    j       .Lfg_push
.Lfg_mul:
    li      a0, 1
    mv      x28, a0             /* set ev0 (F -> x18 ready) */
    li      a0, 4
    mv      x28, a0             /* set ev2 (G -> x19 ready; staggered from ev0!) */
    mv      a0, sp
    addi    a1, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_mul
    lw      ra, 100(sp)
    ret

    .align 1
main:
    addi    sp, sp, -112

    /* === j = 21 Direct 1-Mul Init === */
    mv      a4, x19
    sw      a4, 104(sp)
    addi    a2, sp, 32
    li      a1, 8
1:
    mv      a4, x18
    sw      a4, 0(a2)
    addi    a2, a2, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    addi    a0, sp, 64
    jal     ra, c2_pop_x19

    mv      a0, sp
    addi    a1, sp, 32
    jal     ra, fe_dbl
    jal     ra, c2_push_x18
    li      a3, 1
    mv      x28, a3
    addi    a1, sp, 64
    jal     ra, fe_dbl
    jal     ra, c2_push_x19
    li      a3, 2
    mv      x28, a3

    addi    a0, sp, 32
    mv      a1, a0
    addi    a2, sp, 64
    jal     ra, fe_mul

    li      a3, 8
    sw      a3, 0(sp)
    addi    a0, sp, 4
    li      a1, 7
1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    li      a0, 21
    sw      a0, 96(sp)
    j       .Lc2_madd_lo

    .align 1
.Lc2_loop:
    /* === W0: S0 = pop(X0 <- x18) + pop(Y0 <- x19) -> 32(sp), S = S0^2 -> 32(sp), push S (7f!) -> x18 (C0)! === */
    mv      a3, x18
    mv      a4, x19
    jal     ra, c2_add_prefold7
1:
    mv      a3, x18
    mv      a4, x19
    add     a4, a4, t0
    sltu    s1, a4, t0
    add     a3, a3, a4
    sw      a3, 0(a0)
    sltu    t0, a3, a4
    add     t0, t0, s1
    addi    a0, a0, 4
    addi    s0, s0, -1
    bnez    s0, 1b
    add     a5, a5, t0
    sw      a5, 0(a0)
    addi    a0, a0, -28
    mv      a1, a0
    jal     ra, fe_sqr
    jal     ra, c2_push_x18_7f
    li      a3, 1
    mv      x28, a3             /* set ev0 (S ready on x18; preserves a0=sp+32!) */

    /* === W1: Z2 = Z0^2 -> 32(sp); W1->W2 FUSED single-pass F' = 2*Z2 + pop(G'<-x19) -> x16, mem -> x19! === */
    mv      a1, sp
    jal     ra, fe_sqr
    lw      a3, 60(sp)          /* Z2[7] */
    mv      a4, x19             /* G'[7] */
    srli    t0, a3, 30          /* top2(2*Z2[7]) in 0..3 */
    slli    a3, a3, 2
    srli    a3, a3, 1           /* (2*Z2[7]) & 0x7fffffff */
    srli    s1, a4, 31          /* bit31(G'[7]) in 0..1 */
    slli    a4, a4, 1
    srli    a4, a4, 1           /* G'[7] & 0x7fffffff */
    add     a5, a3, a4          /* < 2^32 */
    srli    a3, a5, 31          /* carry bit */
    add     t0, t0, s1
    add     t0, t0, a3          /* top in 0..5 */
    slli    a5, a5, 1
    li      s1, 19
    mul     t0, t0, s1          /* 19*top in 0..95 */
    srli    a5, a5, 1           /* rem7 < 2^31 */
    addi    a0, sp, 32
    li      s0, 7
    .balign 4
1:
    lw      a3, 0(a0)           /* 2B (0->2) Z2[i] */
    mv      a4, x19             /* 2B (2->0) G'[i] */
    srli    s1, a3, 31          /* 4B (0) dbl_carry */
    slli    a3, a3, 1           /* 2B (0->2) 2*Z2[i] lo */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0) c1 */
    add     a3, a3, a4          /* 2B (0->2) */
    mv      x16, a3             /* 2B (2->0) */
    sltu    a4, a3, a4          /* 4B (0) c2 */
    sw      a3, 0(a0)           /* 2B (0->2) save F'[i] until G'<-x19 is drained! */
    add     t0, t0, s1          /* 2B (2->0) */
    add     t0, t0, a4          /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    addi    s0, s0, -1          /* 2B (0->2) */
    bnez    s0, 1b              /* 2B (2->0) */
    add     a5, a5, t0
    sw      a5, 0(a0)
    mv      x16, a5
    addi    a0, sp, 32
    jal     ra, c2_push_x19     /* push F'[0..7] -> x19 AFTER G'<-x19 drained! */
    mv      a4, x17
    mv      a3, x17
    sw      a4, 100(sp)
    sw      a3, 104(sp)
    li      a0, 4
    mv      x28, a0

    /* === W2: C_h = T1(<-x18) * tbl_2dxy[cmd_hi] -> 64(sp) === */
    jal     ra, c2_tbl_a2
    addi    a0, sp, 64
    jal     ra, fe_mul_a_fifo

    /* === W2->W3 + W3: wait ev3, D_h = 2*pop(Z1<-x19) -> 0(sp), c2_madd_fg(cmd_hi) -> Z2h(0(sp)) === */
    li      a0, 8
    jal     ra, c2_wait_ev      /* wait ev3 (C1 drained F' & pushed Z1 -> x19) */
    mv      a0, sp
    li      a1, 0
    jal     ra, fe_dbl
    lw      a4, 100(sp)
    jal     ra, c2_madd_fg

    /* === W4: wait ev1 (mask=2), pop H_h<-x19 -> 64(sp), wait ev4 (mask=16), T2 = E_h(<-x18) * H_h(64) -> 32(sp) === */
    li      a0, 2
    jal     ra, c2_wait_ev
    addi    a0, sp, 64
    jal     ra, c2_pop_x19
    mv      a2, a0
    li      a0, 16
    jal     ra, c2_wait_ev      /* wait ev4 (C0 pushed E_h -> x18; preserves a2!) */
    addi    a0, sp, 32
    jal     ra, fe_mul_a_fifo

    mv      a0, sp
    mv      a1, sp
    jal     ra, fe_dbl

.Lc2_madd_lo:
    /* === W5: C_l = T2(32) * tbl_2dxy[cmd_lo] -> 64(sp) === */
    lw      a4, 104(sp)
    jal     ra, c2_tbl_a2
    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_mul

    /* === W5->W6 + W6: c2_madd_fg(cmd_lo) -> Z3 at 0(sp)! === */
    lw      a4, 104(sp)
    jal     ra, c2_madd_fg
    li      a0, 16
    jal     ra, c2_wait_ev      /* wait ev4 (C0 drained F_l <- x18) */
    li      a0, 2
    jal     ra, c2_wait_ev      /* wait ev1 (C1 drained G_l <- x19) */

    /* Loop control: j-- */
    lw      t0, 96(sp)
    addi    t0, t0, -1
    sw      t0, 96(sp)
    bgez    t0, .Lc2_loop

    /* === Phase 4: Pure SWAR divstep2 Master === */
    lw      a5, 28(sp)
    slli    a4, a5, 1
    srli    a4, a4, 1
    sw      a4, 28(sp)
    srai    a5, a5, 31
    andi    a5, a5, 19
    mv      t0, a5
    mv      a0, sp
    li      a5, 8
.Lc2_sg_z:
    lw      a4, 0(a0)
    add     a4, a4, t0
    sltu    t0, a4, t0
    sw      a4, 0(a0)
    mv      x17, a4
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, .Lc2_sg_z

    lui     a2, %hi(const_inv2_590)
    addi    a2, a2, %lo(const_inv2_590)
    li      a1, 8
1:
    lw      a4, 0(a2)
    mv      x16, a4
    addi    a2, a2, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    li      a0, -1
    li      a1, -19
    lw      a2, 0(sp)
    li      t2, 20

.Lc2_sg_loop:
    addi    t2, t2, -1
    jal     ra, divsteps_n

    mv      x16, s0
    mv      x16, s1
    mv      x16, t0
    mv      x16, t1
    mv      x17, s0
    mv      x17, s1
    mv      x17, t0
    mv      x17, t1

    beqz    t2, .Lc2_done

    mv      a1, x18
    mv      a2, x18
    j       .Lc2_sg_loop

.Lc2_done:
    j       .Lc2_done

#include "ed25519_3core_tables.inc"
