/* Core 1 (Opt v1): Ed25519 3-Core Signed 2x6-Comb (w=6, t=2, d=22), 7-Wave Zero-Bubble Schedule */
#define FE_ADDSUB_FIFO
#define FIFO_POP_REG  x17
#define FIFO_PUSH_REG x16
#define MUL_A_FIFO    x19
/* #define RED_UNROLL7 */
#define NEED_SAFEGCD_FG
#define NEED_TABLE_YPX
#define NEED_CONST_L
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "ed25519_3core_common.inc"

    .align 1
c1_pop_x17:
    FIFO_POP_2X x17, a0
    ret
    .align 1
c1_push_x19_7f:
    lw      a4, 28(a0)
    mv      x19, a4
    lw      a4, 0(a0)
    mv      x19, a4
    addi    a2, a0, 4
    li      a1, 3
    j       93f
    .align 1
c1_push_x19:
    FIFO_PUSH_2X x19, a0
    ret
    .align 1
c1_pop_x19:
    FIFO_POP_2X x19, a0
    ret
    .align 1
c1_wait_ev:
    c.nop
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret

    .balign 4
c1_addsub_ct:
    bltz    a4, 2f
    c.nop
    j       fe_add_fifo
2:  j       fe_sub_ba_fifo

/* c1_madd_core: a4 = cmd -> computes U1, M1 = U1*tbl_ypx[cmd], H -> 32(sp) (64(sp) & 136(sp) dead!) */
    .align 1
c1_madd_core:
    sw      ra, 136(sp)
    sw      a4, 64(sp)
    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, c1_addsub_ct
    lw      a4, 64(sp)
    andi    a3, a4, 0x7ff
    addi    a2, a3, %lo(tbl_ypx)
    mv      a1, a0
    jal     ra, fe_mul
    lw      a4, 64(sp)
    mv      a1, a0
    lw      ra, 136(sp)
    j       c1_addsub_ct

    .align 1
c1_get_both_cmds:
    li      a1, 1
    addi    tp, sp, 96
.Lcmd_outer:
    lw      a2, 132(sp)
    beqz    a1, 1f
    addi    a2, a2, 132
1:
    addi    a2, a2, 110
    li      a0, 0
    li      a5, 6
.Lcmd_bit:
    srli    a3, a2, 5
    slli    a3, a3, 2
    add     a3, a3, tp
    lw      a4, 0(a3)
    slli    a0, a0, 1
    srl     a4, a4, a2
    andi    a4, a4, 1
    or      a0, a0, a4
    addi    a2, a2, -22
    addi    a5, a5, -1
    bnez    a5, .Lcmd_bit
    srli    a3, a0, 5
    addi    a3, a3, -1
    xor     a0, a0, a3
    andi    a0, a0, 31
    slli    a0, a0, 5
    slli    a2, a1, 10
    or      a0, a0, a2
    slli    a3, a3, 31
    or      a0, a0, a3
    beqz    a1, 2f
    sw      a0, 136(sp)
    li      a1, 0
    j       .Lcmd_outer
2:
    sw      a0, 140(sp)
    lw      a4, 136(sp)
    ret

    .align 2
main:
    addi    sp, sp, -144

    /* Pop scalar r (32 B) <- x17 (Core 0) -> b[0..7] at 96(sp) */
    addi    a0, sp, 96
    jal     ra, c1_pop_x17

    /* Fused CT odd-adjust + >> 1: k = r + ((r&1)-1)&L, b[0..7] = k>>1, b[8] = 128! */
    lw      s0, 96(sp)
    andi    s0, s0, 1
    addi    s0, s0, -1
    lui     a1, %hi(const_L)
    addi    a1, a1, %lo(const_L)
    li      t0, 0
    li      a2, 8
.Lc1_odd:
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    and     a4, a4, s0
    add     a3, a3, a4
    sltu    s1, a3, a4
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     t0, t0, s1
    slli    a4, a3, 31
    or      gp, gp, a4
    sw      gp, -4(a0)
    srli    gp, a3, 1
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lc1_odd
    slli    t0, t0, 31
    or      gp, gp, t0
    sw      gp, 124(sp)
    li      a3, 128
    sw      a3, 128(sp)

    /* === j = 21 Direct 1-Mul Init (hi(21) has neg == 0 ALWAYS) === */
    li      a0, 21
    sw      a0, 132(sp)
    jal     ra, c1_get_both_cmds
    mv      x16, a4
    mv      x16, a0
    mv      x19, a0

    addi    a1, a4, %lo(tbl_ypx)
    addi    a0, sp, 32          /* fused ypx->x16, ymx<-x17, 32(sp) = H_init = ypx + ymx */
    jal     ra, fe_add_fifo
    jal     ra, c1_push_x19     /* H_init -> C2 */
    li      a0, 2               /* wait ev1 (C2 pushed Y2 = 2*H_init -> x19) */
    jal     ra, c1_wait_ev
    mv      a0, sp
    jal     ra, c1_pop_x19      /* Y2 -> 0(sp) */

    j       .Lc1_madd_lo

    .balign 4
.Lc1_loop:
    /* === W0: push Y0 (limb-7-first!) -> x19 (C2), B = Y0^2 -> 0(sp) === */
    mv      a0, sp
    jal     ra, c1_push_x19_7f
    mv      a1, sp
    jal     ra, fe_sqr

    /* === W0->W1: fused B<->A -> G'=A-B (64(sp)); pop H'<-x17 (C0) -> 32(sp); THEN push G'->x19! === */
    addi    a0, sp, 64
    mv      a1, sp
    jal     ra, fe_sub_ba_fifo
    addi    a0, sp, 32
    jal     ra, c1_pop_x17
    addi    a0, sp, 64
    jal     ra, c1_push_x19_7f

    /* === W1: Y1 = G' * H' -> 0(sp) === */
    mv      a0, sp
    addi    a1, sp, 64
    addi    a2, sp, 32
    jal     ra, fe_mul

    /* === W1->W2 (100% HIDDEN while waiting for F' from C2!): compute cmd_hi(j), cmd_lo(j) -> x17 (C2) === */
    jal     ra, c1_get_both_cmds
    mv      x17, a4
    mv      x17, a0

    /* Wait ev2 (C2 popped G'<-x19 and pushed F'->x19), then W2: Z1 = F'(<-x19) * G'(64(sp)) -> 32(sp) */
    li      a0, 4
    jal     ra, c1_wait_ev
    addi    a0, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_mul_a_fifo

    /* Push cmd_hi, cmd_lo -> x16 (C0) BEFORE pushing Z1 -> x19 (wakes C0 immediately!) */
    lw      a4, 136(sp)
    lw      a3, 140(sp)
    mv      x16, a4
    mv      x16, a3
    jal     ra, c1_push_x19_7f  /* Z1 (limb-7-first!) -> C2 */
    li      a0, 8
    mv      x28, a0             /* set ev3 (Z1 ready on x19) */

    /* === W2->W4 (madd_hi): c1_madd_core -> H_h(32(sp)) === */
    lw      a4, 136(sp)
    jal     ra, c1_madd_core
    li      a0, 4
    jal     ra, c1_wait_ev      /* wait ev2 (C2 pushed G_h -> x19) */
    addi    a0, sp, 64
    jal     ra, c1_pop_x19
    addi    a0, sp, 32
    jal     ra, c1_push_x19
    li      a0, 2
    mv      x28, a0

    /* === W4: Y2 = G_h * H_h -> 0(sp) === */
    mv      a0, sp
    addi    a1, sp, 64
    addi    a2, sp, 32
    jal     ra, fe_mul

.Lc1_madd_lo:
    /* === W5 + W6 (madd_lo): c1_madd_core -> H_l(32(sp)), Y3 = G_l(<-x19) * H_l -> 0(sp) === */
    lw      a4, 140(sp)
    jal     ra, c1_madd_core
    li      a0, 4
    jal     ra, c1_wait_ev      /* wait ev2 (C2 pushed G_l -> x19) */
    mv      a0, sp
    addi    a2, sp, 32
    jal     ra, fe_mul_a_fifo
    li      a0, 2
    mv      x28, a0             /* set ev1 (G_l drained from x19) */

    /* Loop control: j-- */
    lw      t0, 132(sp)
    addi    t0, t0, -1
    sw      t0, 132(sp)
    bgez    t0, .Lc1_loop

    /* === Phase 4: Pipelined 3-Core SafeGCD (preloaded f0,g0,f1,g1 -> zero loads on critical path!) === */
    addi    sp, sp, -48
    addi    a0, sp, 116
    jal     ra, c1_pop_x17
    sw      zero, 148(sp)

    li      a3, -19
    sw      a3,  80(sp)
    li      a3, -1
    addi    a0, sp, 84
    li      a1, 6
1:  sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    srli    a3, a3, 1
    sw      a3, 108(sp)
    sw      zero, 112(sp)

    li      x26, 20

.Lc1_sg_loop:
    /* Preload f[0], g[0], f[1], g[1] WHILE WAITING for C2's u,v,q,r! */
    lw      t0,  80(sp)
    lw      t1, 116(sp)
    lw      t2,  84(sp)
    lw      a0, 120(sp)

    mv      s0, x17             /* u <- C2 */
    mv      s1, x17             /* v <- C2 */
    mv      x27, x17            /* q <- C2 */
    mv      a2, x17             /* r <- C2 (kept in a2 across sg_limb0_reg!) */

    addi    x26, x26, -1
    beqz    x26, .Lc1_sg_last

    /* Zero-load sg_limb0_reg for f_new[0] & g_new[0] -> x18 (wakes C2 IMMEDIATELY!) */
    jal     ra, sg_limb0_reg
    mv      x18, a3             /* f_new[0] -> C2 */
    sw      s0, 152(sp)         /* save u (only 1 store before g_new[0]!) */
    sw      s1, 156(sp)         /* save v */
    mv      s0, x27
    mv      s1, a2
    jal     ra, sg_limb0_reg
    mv      x18, a3             /* g_new[0] -> C2 (C2 starts next divsteps_n NOW!) */
    sw      a2, 40(sp)          /* save r (hidden behind C2!) */

    lw      s0, 152(sp)
    lw      s1, 156(sp)
    mv      a0, sp
    jal     ra, sg_update_fg8

    mv      s0, x27
    lw      s1, 40(sp)
    addi    a0, sp, 116
    jal     ra, sg_update_fg8

    li      a3, 9
    mv      a0, sp
    addi    a1, sp, 80
.Lc1_sg_cpy:
    lw      a4, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a3, a3, -1
    bnez    a3, .Lc1_sg_cpy
    j       .Lc1_sg_loop

.Lc1_sg_last:
    li      t1, 2
    mv      a0, sp
    jal     ra, sg_update_fg
    mv      x16, a5             /* f_sign -> C0 */
    addi    sp, sp, 48

    /* === Phase 5: pop z_inv <- x17 (C0), y = Y * z_inv -> x16 === */
    addi    a0, sp, 32
    jal     ra, c1_pop_x17
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul
    FIFO_PUSH_C x16, a0

.Lc1_done:
    j       .Lc1_done

    .balign 16
#include "ed25519_3core_tables.inc"
