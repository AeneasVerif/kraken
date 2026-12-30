/* Core 3: Ed25519 4-Core Coordinate-Parallel 2x6-Comb (d=22) — Round 8
 * Owns: T coordinate, T_2dxy (2,048 B), safegcd g worker (in-place streaming)
 * NO fe_freeze, NO cswap32, NO Phase 5 (all offloaded to Core 2!)
 * Stack: 72 B Phase 1 (+72 B fe_mul = 144 B peak!), 88 B Phase 4 (0 B leaf)
 */
#define NO_FE_ADD
#define NO_FE_SUB
#define MUL_FAST_J0
#define NEED_SAFEGCD_FG
#define NEED_TABLE_2DXY
#define MUL_A_FIFO x17
#define MUL_A_FIFO_EV 8
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* Placed at 0x0006 (pc%4==2) -> 10 B ends at 0x0010 (pc%4==0), eliminating 2B pad! */
c3_wait_ev:
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret

#include "ed25519_4core_common.inc"

    .align 1
c3_pop_x19:
    li      a1, 8
1:  mv      a4, x19
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret
    .align 1
c3_pop_x16:
    li      a1, 4
1:  mv      a4, x16
    sw      a4, 0(a0)
    mv      a4, x16
    sw      a4, 4(a0)
    addi    a0, a0, 8
    addi    a1, a1, -1
    bnez    a1, 1b
    ret
    .align 1
c3_push_x18:
    li      a1, 2
1:  lw      a4,  0(a0)
    mv      x18, a4
    lw      a4,  4(a0)
    mv      x18, a4
    lw      a4,  8(a0)
    mv      x18, a4
    lw      a4, 12(a0)
    mv      x18, a4
    addi    a0, a0, 16
    addi    a1, a1, -1
    bnez    a1, 1b
    ret

/* 0-mis32 Single-Pass Pre-Fold Duff's-2x FIFO-fused X(<-x18) + Y(<-x19) -> out(a0), limb-7-first! */
.macro C3_ADD_STEP off
    mv      a3, x18             /* 2B (0->2) */
    mv      a4, x19             /* 2B (2->0) */
    add     a4, a4, t0          /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t0, a4, t0          /* 4B (0) */
    sltu    s1, a3, a4          /* 4B (0) */
    sw      a3, \off(a0)        /* 2B (0->2) */
    add     t0, t0, s1          /* 2B (2->0) */
.endm

    .balign 4
c3_add_x18_x19:
    mv      a3, x18             /* 2B (0->2) X[7] */
    mv      a4, x19             /* 2B (2->0) Y[7] */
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
    li      s0, 4               /* 2B (2->0) */
    .option norvc
    j       .Lc3add_s1          /* 4B (0->0) */
    .option rvc
.Lc3add_2x:
    C3_ADD_STEP 0               /* 20B (0->0) */
.Lc3add_s1:
    C3_ADD_STEP 4               /* 20B (0->0) */
    addi    a0, a0, 8           /* 2B (0->2) */
    addi    s0, s0, -1          /* 2B (2->0) */
    bnez    s0, .Lc3add_2x      /* 2B (0->2) */
    add     a5, a5, t0          /* 2B (2->0) */
    sw      a5, 0(a0)           /* 2B (0->2) */
    addi    a0, a0, -28         /* 2B (2->0) */
    ret                         /* 2B (0->2) */

/* Compact 1x-looped Single-Pass Pre-Fold Fused: E_neg(a0, ->x17) = S(a0) - pop(H'<-x19 -> a2), limb-7-first! */
    .align 1
c3_sub_pop_x19_push_x17:
    lw      a3, 28(a0)          /* S[7] */
    mv      a4, x19             /* H'[7] */
    sltu    s0, a3, a4
    sub     a3, a3, a4
    sw      a4, 28(a2)          /* store H'[7] */
    srli    s1, a3, 31
    slli    s0, s0, 1
    sub     s0, s0, s1
    li      s1, 19
    addi    s0, s0, 1
    mul     s0, s0, s1
    lui     t0, 0x80000
    or      t0, t0, a3
    li      a5, 7
.Lc3sub_1x:
    lw      a3, 0(a0)           /* S[i] */
    mv      a4, x19             /* H'[i] */
    sltu    s1, a3, s0
    sub     a3, a3, s0
    sw      a4, 0(a2)           /* store H'[i] */
    sltu    s0, a3, a4
    sub     a3, a3, a4          /* E_neg[i] */
    sw      a3, 0(a0)           /* store E_neg[i] */
    mv      x17, a3             /* push E_neg[i] -> C0 */
    add     s0, s0, s1
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, .Lc3sub_1x
    sub     a5, t0, s0          /* E_neg[7] */
    sw      a5, 0(a0)
    mv      x17, a5
    addi    a0, a0, -28
    ret

/* c3_madd_s1: pop cmd<-x19, compute C = T * tbl_2dxy[cmd & 0x7ff], push C->x18 */
    .align 1
c3_madd_s1:
    sw      ra, 68(sp)
    li      a0, 512             /* wait ev9 (C2 pushed cmd -> x19; C1 drained G <- x19!) */
    jal     ra, c3_wait_ev
    mv      a4, x19             /* cmd <- C2 */
    andi    a3, a4, 0x7ff
    addi    a2, a3, %lo(tbl_2dxy)/* tbl_2dxy < 2048 -> single 4B addi! */
    addi    a0, sp, 32          /* buf0 = C = T * 2dxy */
    mv      a1, sp
    jal     ra, fe_mul
    lw      ra, 68(sp)
    j       c3_push_x18         /* tail-call: a0 still sp+32 = C -> C2 */

    .align 1
main:
    addi    sp, sp, -72

    /* === j = 21 Init: wait ev0, pop E<-x18 -> 32(sp), H<-x19 -> 0(sp), signal ev2, T = E*H === */
    li      a0, 1
    jal     ra, c3_wait_ev
    addi    a0, sp, 32
    FIFO_POP_C x18, a0
    mv      a0, sp
    jal     ra, c3_pop_x19
    li      a0, 4               /* signal ev2 (x18, x19 empty) */
    mv      x28, a0
    mv      a0, sp              /* T = E * H */
    addi    a1, sp, 32
    mv      a2, sp
    jal     ra, fe_mul

    /* j = 21 madd_lo (Stage 1 only!) */
    jal     ra, c3_madd_s1

    /* === Main 2x6-Comb Loop: j = 20 down to 0 (21 iters) === */
    li      a0, 21
    sw      a0, 64(sp)
.Lc3_loop:
    /* pt_dbl */
    li      a0, 1               /* wait ev0 (C0 pushed X->x18) & clear */
    jal     ra, c3_wait_ev
    li      a0, 2               /* wait ev1 (C1 pushed Y->x19) & clear */
    jal     ra, c3_wait_ev
    addi    a0, sp, 32          /* buf0 = X + Y (single-pass pre-fold FIFO-fused!) */
    jal     ra, c3_add_x18_x19
    li      a3, 8               /* signal ev3 to C2 (X 100% popped from x18!) */
    mv      x28, a3
    mv      a1, a0              /* buf0 = S = (X + Y)^2 */
    jal     ra, fe_sqr

    addi    a0, sp, 32          /* fused E_neg(sp+32, ->x17) = S - pop(H'<-x19 -> 0(sp))! */
    mv      a2, sp
    jal     ra, c3_sub_pop_x19_push_x17

    mv      a0, sp              /* T_new = E_neg * H' = -T' */
    addi    a1, sp, 32
    mv      a2, sp
    jal     ra, fe_mul

    /* madd_hi (Stage 1 + Stage 2 T' = H * E with zero-copy H <- x17!) */
    jal     ra, c3_madd_s1
    li      a0, 1               /* wait ev0 (C0 pushed E->x16) & clear */
    jal     ra, c3_wait_ev
    addi    a0, sp, 32
    jal     ra, c3_pop_x16
    li      a0, 2               /* wait ev1 (C1 pushed H->x17) & clear */
    jal     ra, c3_wait_ev
    mv      a0, sp              /* T' = H (popped directly <- x17!) * E (sp+32) */
    addi    a2, sp, 32
    jal     ra, fe_mul_a_fifo

    /* madd_lo (Stage 1 only!) */
    jal     ra, c3_madd_s1

    lw      a0, 64(sp)
    addi    a0, a0, -1
    sw      a0, 64(sp)
    bnez    a0, .Lc3_loop

    /* === Phase 4: Pipelined 4-Core SafeGCD (owns BOTH f & g locally; 136 B frame == Phase 1 peak!) ===
     *   0..35(sp)=f_new, 36..71(sp)=f, 72..107(sp)=g, 108=u, 112=v, 116=q, 120=r, 124=iter, 128=n */
    addi    sp, sp, -64
    li      a0, 8               /* wait ev3 (Z_folded ready on x19) & clear */
    jal     ra, c3_wait_ev
    addi    a0, sp, 72
    jal     ra, c3_pop_x19      /* pop Z_folded <- C2 -> g[0..7] */
    sw      zero, 104(sp)       /* g[8] = 0 */

    /* f = p at 36..71(sp) */
    li      a3, -19
    sw      a3, 36(sp)
    li      a3, -1
    sw      a3, 40(sp)
    sw      a3, 44(sp)
    sw      a3, 48(sp)
    sw      a3, 52(sp)
    sw      a3, 56(sp)
    sw      a3, 60(sp)
    srli    a3, a3, 1
    sw      a3, 64(sp)
    sw      zero, 68(sp)

    li      a0, 20
    sw      a0, 124(sp)         /* iter = 20 */

.Lc3_sg_loop:
    mv      s0, x19             /* u <- C2 */
    mv      s1, x19             /* v <- C2 */
    lw      t0, 124(sp)
    addi    t0, t0, -1
    sw      t0, 124(sp)         /* rem = 19..0 */
    beqz    t0, .Lc3_sg_last

    /* Fast-path sg_limb0 IMMEDIATELY (wakes C2 ~40 cyc earlier!) */
    addi    a1, sp, 36
    addi    a2, sp, 72
    jal     ra, sg_limb0
    mv      x18, a3             /* f_new[0] -> C2 */
    sw      s0, 108(sp)
    sw      s1, 112(sp)
    mv      s0, x19             /* q <- C2 */
    mv      s1, x19             /* r <- C2 */
    jal     ra, sg_limb0
    mv      x18, a3             /* g_new[0] -> C2 (C2 starts next divsteps_n NOW!) */
    sw      s0, 116(sp)
    sw      s1, 120(sp)

    /* Full f_new & g_new (100% hidden behind C2's divsteps_n!) */
    lw      a3, 124(sp)
    srli    t1, a3, 1
    addi    t1, t1, 2
    li      a4, 8
    blt     t1, a4, 1f
    li      t1, 8
1:
    sw      t1, 128(sp)
    lw      s0, 108(sp)
    lw      s1, 112(sp)
    mv      a0, sp              /* f_new -> 0(sp) */
    addi    a1, sp, 36
    addi    a2, sp, 72
    jal     ra, sg_update_fg

    lw      t1, 128(sp)
    lw      s0, 116(sp)
    lw      s1, 120(sp)
    addi    a0, sp, 72          /* g_new in-place -> 72(sp)! */
    addi    a1, sp, 36
    mv      a2, a0
    jal     ra, sg_update_fg

    /* Copy f_new[0..n] -> f[0..n] */
    lw      t1, 128(sp)
    addi    t1, t1, 1
    mv      a0, sp
    addi    a1, sp, 36
.Lc3_sg_cpy:
    lw      a4, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    t1, t1, -1
    bnez    t1, .Lc3_sg_cpy
    j       .Lc3_sg_loop

.Lc3_sg_last:
    /* rem == 0: compute f_new (n = 2) -> push f_new[2] sign (a5) -> x19 (C2)! */
    li      t1, 2
    mv      a0, sp
    addi    a1, sp, 36
    addi    a2, sp, 72
    jal     ra, sg_update_fg
    mv      x19, a5             /* f_sign -> C2 via x19 */
    li      a0, 8               /* signal ev3 (f_sign ready on x19 for C2) */
    mv      x28, a0

.Lc3_done:
    j       .Lc3_done

#include "ed25519_4core_tables.inc"
