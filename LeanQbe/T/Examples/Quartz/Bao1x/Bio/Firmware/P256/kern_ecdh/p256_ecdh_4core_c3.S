/*
 * Core 3 (4-Core Coordinate-Parallel Pipelined 2Y-Scaled Jacobian w=4 P-256 ECDH):
 *   Team B Master (M2H=x19, H2M=x18) + Z/Zsq/Y4/A/h[2..7] Owner + Single-Writer x29!
 *   - Runs FE_SQR_COMPACT + 2x fe_mul2 (sharing .Lmont_red8_lazy!), add/sub/mul3/freeze (NO fe_dbl, NO fe_halve!)
 *   - ZERO SafeGCD code (just freezes Z -> F0 (C1) and pops invZ <- F3 (C2)!)
 */

#include "p256_ecdh_4core_sync.inc"

.equ S_SH,       0
.equ S_WIN,      4
.equ S_IT,       8
.equ S_RA1,      12
.equ S_RA2,      16
.equ S_ZEROQ,    20
.equ S_ZEROP,    24
.equ S_EQ,       28
.equ S_HTBL,     32
.equ S_ZORIG,    32
.equ S_ZSQORIG,  64
.equ S_Z3,       96
.equ S_ZFIN,     128
.equ S_TMP3,     160
.equ S_Z,        224
.equ S_ZSQ,      256
.equ S_Y4,       288
.equ S_A,        320
.equ S_T1,       352
.equ S_T2,       384

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    addi    sp, sp, -416
    sw      zero, S_SH(sp)

    li      a3, EV_INIT
    mv      x27, a3
    mv      a3, x30
    nop                         /* 2B c.nop: do NOT clear EV_INIT before C1/C2 wake (bit 0 unused after init!) */

    /* 1. to_mont(Py) -> Z_cur = 2*Py_m -> F3 (C1), set EV_B, sync_all */
    POP_F2  S_T1
    addi    a0, sp, S_Z
    addi    a1, sp, S_T1
    la      a2, const_r2_mod_p
    jal     ra, fe_mul2
    addi    a0, sp, S_Z
    addi    a1, sp, S_Z
    mv      a2, a1
    jal     ra, fe_add          /* 2*Py_m via fe_add (0 main-loop cost, saves -180B!) */
    PUSH_F3 S_Z
    li      a3, EV_B
    jal     ra, ev_set
    jal     ra, sync_all_c3

    /* 2. 2Y-CoZ DBLU */
    addi    a0, sp, S_T1        /* D = (2*y)^2 */
    addi    a1, sp, S_Z
    jal     ra, fe_sqr
    addi    a0, sp, S_T2        /* Y1p = D^2 */
    addi    a1, sp, S_T1
    jal     ra, fe_sqr
    PUSH_F2 S_T1
    PUSH_F3 S_T2
    li      a3, EV_B
    jal     ra, ev_set
    jal     ra, sync_all_c3

    /* 3. 6x 2Y-CoZ ZADDU (i = 0..5 -> h_tbl[0..5] at 32..223(sp)) */
    sw      zero, S_WIN(sp)
.Lc3_zaddu_lp:
    lw      a3, S_WIN(sp)
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a0, sp, a3
    jal     ra, pop8_f2
    POP_F2  S_T2                /* Qx <- F2 (avoids F3 while C2 is in helper!) */
    lw      a3, S_WIN(sp)
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a2, sp, a3
    addi    a0, sp, S_Z
    addi    a1, sp, S_Z
    jal     ra, fe_mul2
    li      a3, EV_B
    jal     ra, ev_set

    POP_F2  S_T1                /* C <- F2 */
    addi    a0, sp, S_A         /* W2 = Qx * C */
    addi    a1, sp, S_T2
    addi    a2, sp, S_T1
    jal     ra, fe_mul2
    PUSH_F3 S_A
    li      a3, EV_C
    jal     ra, ev_set

    POP_F2  S_T1                /* D <- F2 */
    li      a3, EV_X
    jal     ra, ev_set
    POP_F2  S_T2                /* Qy <- F2 (C1; avoids F3!) */
    li      a3, EV_Y4
    jal     ra, ev_set          /* wake C2 for T helper (C0 drained W2 <- F3!) */
    addi    a0, sp, S_A         /* T = Qy * D */
    addi    a1, sp, S_T2
    addi    a2, sp, S_T1
    jal     ra, fe_mul2
    addi    a0, sp, S_T1        /* Qy_new = 2*T via fe_add */
    addi    a1, sp, S_A
    mv      a2, a1
    jal     ra, fe_add
    PUSH_F2 S_A
    PUSH_F3 S_T1
    jal     ra, sync_all_c3

    lw      a0, S_WIN(sp)
    addi    a0, a0, 1
    sw      a0, S_WIN(sp)
    li      a1, 6
    blt     a0, a1, .Lc3_zaddu_lp

    /* 4. SafeGCD #1 (freeze Z -> F0 (C1); pop invZ <- F3 (C2)!) */
    jal     ra, run_sg_c3

    /* 5. 7x Backward Affine Normalization (i = 5 down to -1) */
    li      a0, 5
    sw      a0, S_WIN(sp)
.Lc3_bwd_lp:
    addi    a0, sp, S_ZSQ
    addi    a1, sp, S_Z
    jal     ra, fe_sqr
    PUSH_F1 S_ZSQ               /* invZ2 -> F1 (C0; avoids F0 while C1 enters helper!) */
    li      a3, EV_B
    jal     ra, ev_set

    addi    a0, sp, S_Y4        /* invZ3 = invZ2 * invZ */
    addi    a1, sp, S_ZSQ
    addi    a2, sp, S_Z
    jal     ra, fe_mul2
    li      a3, EV_C
    jal     ra, ev_set
    li      a3, EV_Y4
    jal     ra, ev_wait
    PUSH_F0 S_Y4
    li      a3, EV_M2
    jal     ra, ev_set

    lw      a3, S_WIN(sp)
    bltz    a3, 1f
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a2, sp, a3
    addi    a0, sp, S_Z
    addi    a1, sp, S_Z
    jal     ra, fe_mul2
1:  li      a3, EV_D
    jal     ra, ev_wait
    jal     ra, c3_adv_set_a

    lw      a0, S_WIN(sp)
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    li      a1, -1
    bge     a0, a1, .Lc3_bwd_lp

    /* 6. Window 64 Init */
    mv      a3, x18
    la      a0, const_r_mod_p
    addi    a1, sp, S_Z
    addi    a2, sp, S_ZSQ
    li      t0, 8
1:  lw      a4, 0(a0)
    and     a4, a4, a3
    sw      a4, 0(a1)
    sw      a4, 0(a2)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t0, t0, -1
    bnez    t0, 1b
    jal     ra, sync_all_c3

    /* 7. Main Loop: win = 63 down to 0 */
    li      a0, 63
    sw      a0, S_WIN(sp)
.Lc3_win_lp:
    li      a0, 4
    jal     ra, do_dbl_n_c3
    jal     ra, do_madd_2y_c3

    lw      a0, S_WIN(sp)
    beqz    a0, .Lc3_win0_eq
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    j       .Lc3_win_lp

    /* 8. Window 0 R == Q check */
.Lc3_win0_eq:
    mv      a3, x18             /* r_zero <- F2 (C1) */
    sw      a3, S_EQ(sp)
    addi    a0, sp, S_Z3
    mv      a1, a0
    jal     ra, fe_freeze
    addi    a0, sp, S_Z3
    jal     ra, is_zero_mask
    lw      a3, S_EQ(sp)
    and     a0, a0, a3
    lw      a3, S_ZEROP(sp)
    not     a3, a3
    and     a0, a0, a3
    lw      a3, S_ZEROQ(sp)
    not     a3, a3
    and     a0, a0, a3
    sw      a0, S_EQ(sp)
    mv      x17, a0             /* eq -> F1 (C0) */

    addi    a0, sp, S_Z
    addi    a1, sp, S_ZFIN
    jal     ra, copy8
    addi    a0, sp, S_ZORIG
    addi    a1, sp, S_Z
    jal     ra, copy8
    addi    a0, sp, S_ZSQORIG
    addi    a1, sp, S_ZSQ
    jal     ra, copy8
    jal     ra, sync_all_c3

    li      a0, 1
    jal     ra, do_dbl_n_c3

    lw      t0, S_EQ(sp)
    not     t0, t0
    addi    a0, sp, S_Z
    addi    a1, sp, S_ZFIN
    jal     ra, cmov8

    /* 9. Final SafeGCD #2 */
    jal     ra, run_sg_c3

    /* 10. d2 = d_fin^2 -> F1 (C0), set EV_B, spin */
    addi    a0, sp, S_ZSQ
    addi    a1, sp, S_Z
    jal     ra, fe_sqr
    PUSH_F1 S_ZSQ               /* d2 -> F1 (C0; avoids F0 while C1 enters helper!) */
    li      a3, EV_B
    jal     ra, ev_set
.Lc3_done:
    j       .Lc3_done

/* ============================================================================
 * Helpers: run_sg_c3, calc_A_pre_c3, do_dbl_n_c3, do_madd_2y_c3
 * ============================================================================ */
    .balign 4
run_sg_c3:
    sw      ra, S_RA1(sp)
    addi    a0, sp, S_T1
    addi    a1, sp, S_Z
    jal     ra, fe_freeze
    PUSH_F0 S_T1                /* frozen Z -> F0 (C1) */
    POP_F1  S_Z                 /* invZ <- F1 (C2)! 100% permanent SPSC! */
    lw      ra, S_RA1(sp)
    j       sync_all_c3

    /* Computes S_A = S_T1 + S_ZSQ, S_T1 = 3*(S_T1 - S_ZSQ) via 2x fe_add */
    .balign 4
calc_A_pre_c3:
    sw      ra, S_RA2(sp)
    addi    a0, sp, S_A
    addi    a1, sp, S_T1
    addi    a2, sp, S_ZSQ
    jal     ra, fe_add
    addi    a0, sp, S_T1
    addi    a1, sp, S_T1
    addi    a2, sp, S_ZSQ
    jal     ra, fe_sub
    addi    a0, sp, S_TMP3
    addi    a1, sp, S_T1
    mv      a2, a1
    jal     ra, fe_add
    addi    a0, sp, S_T1
    addi    a1, sp, S_T1
    addi    a2, sp, S_TMP3
    jal     ra, fe_add
    lw      ra, S_RA2(sp)
    ret

    .balign 4
do_dbl_n_c3:
    sw      ra, S_RA1(sp)
    sw      a0, S_IT(sp)
    POP_F2  S_T1                /* X <- F2 */
    POP_F1  S_T2                /* Y' <- F1 */
    jal     ra, calc_A_pre_c3
    addi    a0, sp, S_A         /* A_0 = M2 (C3+C2) */
    addi    a1, sp, S_A
    addi    a2, sp, S_T1
    jal     ra, fe_mul2
    PUSH_F1 S_A                 /* A_0 -> F1 (C0; avoids async F0 race with C1 fe_mul2_helper!) */
    jal     ra, c3_adv_set_a

.Ldbl3_lp:
    addi    a0, sp, S_Z         /* Z_new = Y' * Z */
    addi    a1, sp, S_T2
    addi    a2, sp, S_Z
    jal     ra, fe_mul2
    PUSH_F3 S_Z
    li      a3, EV_B
    jal     ra, ev_set

    POP_F2  S_T1                /* D <- F2 */
    li      a3, EV_C
    jal     ra, ev_set
    addi    a0, sp, S_Y4        /* Y4 = D^2 */
    addi    a1, sp, S_T1
    jal     ra, fe_sqr

    POP_F2  S_ZSQ               /* Zsq_new <- F2 */
    PUSH_F3 S_Y4                /* Y4 -> F3 (C1) */
    li      a3, EV_X
    jal     ra, ev_set
    POP_F2  S_T1                /* X_new <- F2 */

    lw      a3, S_IT(sp)
    addi    a3, a3, -1
    sw      a3, S_IT(sp)
    beqz    a3, .Ldbl3_skip_m2

    jal     ra, calc_A_pre_c3
    li      a3, EV_Y4
    jal     ra, ev_wait
    addi    a0, sp, S_A         /* A_new = M2 */
    addi    a1, sp, S_A
    addi    a2, sp, S_T1
    jal     ra, fe_mul2
    j       .Ldbl3_end_iter

.Ldbl3_skip_m2:
    li      a3, EV_Y4
    jal     ra, ev_wait

.Ldbl3_end_iter:
    li      a3, EV_M2
    jal     ra, ev_set
    li      a3, EV_D
    jal     ra, ev_wait
    lw      a3, S_IT(sp)
    beqz    a3, 1f
    POP_F2  S_T2                /* Y'_new <- F2 (C1) */
    PUSH_F1 S_A                 /* A_new -> F1 (C0; avoids async F0 race with C1 fe_mul2_helper!) */
1:  jal     ra, c3_adv_set_a
    lw      a3, S_IT(sp)
    bnez    a3, .Ldbl3_lp

    lw      ra, S_RA1(sp)
    ret

    .balign 4
do_madd_2y_c3:
    sw      ra, S_RA1(sp)
    addi    a0, sp, S_Z
    addi    a1, sp, S_ZORIG
    jal     ra, copy8
    addi    a0, sp, S_ZSQ
    addi    a1, sp, S_ZSQORIG
    jal     ra, copy8

    addi    a0, sp, S_T1
    addi    a1, sp, S_Z
    jal     ra, fe_freeze
    addi    a0, sp, S_T1
    jal     ra, is_zero_mask
    sw      a0, S_ZEROP(sp)
    mv      a3, x18             /* zeroQ <- F2 */
    sw      a3, S_ZEROQ(sp)
    mv      x17, a0             /* zeroP -> F1 */
    PUSH_F1 S_ZSQ

    addi    a0, sp, S_Y4        /* Z1_3 */
    addi    a1, sp, S_Z
    addi    a2, sp, S_ZSQ
    jal     ra, fe_mul2
    PUSH_F3 S_Y4                /* Z1_3 -> F3 (C0; C2 is waiting on EV_C!) */
    li      a3, EV_B
    jal     ra, ev_set
    POP_F2  S_T1                /* H2 <- F2 (proves C0 drained Z1_3 <- F3!) */
    li      a3, EV_C
    jal     ra, ev_set          /* wake C2 for Wave 2 Z3! */

    addi    a0, sp, S_Z3        /* Z3 = H2 * Z1 */
    addi    a1, sp, S_T1
    addi    a2, sp, S_Z
    jal     ra, fe_mul2
    PUSH_F3 S_Z3

    POP_F2  S_ZSQ               /* Zsq_out <- F2 */
    jal     ra, c3_adv_set_a    /* Fresh bank for Waves 4-5! */

    POP_F2  S_T1                /* X1 <- F2 */
    POP_F2  S_T2                /* I <- F2 */
    addi    a0, sp, S_A         /* V = X1 * I */
    addi    a1, sp, S_T1
    addi    a2, sp, S_T2
    jal     ra, fe_mul2
    PUSH_F3 S_A                 /* V -> F3 (C0; C2 is waiting on EV_C!) */
    li      a3, EV_B
    jal     ra, ev_set

    POP_F2  S_T1                /* J <- F2 */
    POP_F2  S_T2                /* Y1' <- F2 (proves C0 drained V <- F3!) */
    li      a3, EV_C
    jal     ra, ev_set          /* wake C2 for Wave 5 P2! */
    addi    a0, sp, S_A         /* P2 = J * Y1' */
    addi    a1, sp, S_T1
    addi    a2, sp, S_T2
    jal     ra, fe_mul2
    PUSH_F2 S_A
    li      a3, EV_P2
    jal     ra, ev_set
    li      a3, EV_D
    jal     ra, ev_wait
    jal     ra, c3_adv_set_a

    addi    a0, sp, S_Z3
    addi    a1, sp, S_Z
    jal     ra, copy8
    lw      a3, S_ZEROP(sp)
    lw      a4, S_ZEROQ(sp)
    not     a5, a4
    and     t0, a3, a5
    sw      t0, S_EQ(sp)
    addi    a0, sp, S_Z
    la      a1, const_r_mod_p
    jal     ra, cmov8
    lw      t0, S_EQ(sp)
    addi    a0, sp, S_ZSQ
    la      a1, const_r_mod_p
    jal     ra, cmov8
    lw      t0, S_ZEROQ(sp)
    addi    a0, sp, S_Z
    addi    a1, sp, S_ZORIG
    jal     ra, cmov8
    lw      t0, S_ZEROQ(sp)
    addi    a0, sp, S_ZSQ
    addi    a1, sp, S_ZSQORIG
    jal     ra, cmov8

    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * Compact FIFO & Event Subroutines + Libraries
 * ============================================================================ */
    DEF_PUSH8 push8_f0, x16
    DEF_PUSH8 push8_f1, x17
    DEF_PUSH8 push8_f2, x18
    DEF_PUSH8 push8_f3, x19
    DEF_POP8  pop8_f1,  x17
    DEF_POP8  pop8_f2,  x18

    .balign 4
ev_wait:
    lw      a4, S_SH(sp)
    sll     a3, a3, a4
    mv      x27, a3
    mv      a3, x30
    ret

    .balign 4
ev_set:
    lw      a4, S_SH(sp)
    sll     a3, a3, a4
    mv      x28, a3
    ret

    .balign 4
c3_adv_set_a:
    EV_C3_ADV_CLR_SET_A
    ret

    .balign 4
sync_all_c3:
    sw      ra, S_RA2(sp)
    li      a3, EV_M2
    jal     ra, ev_set
    li      a3, EV_D
    jal     ra, ev_wait
    lw      ra, S_RA2(sp)
    j       c3_adv_set_a

    .balign 4
copy8:
    li      a2, 8
    j       copy_w
cmov8:
    li      a2, 8
    j       cmov_w

#define FE_NO_HALVE
#define FE_NO_MUL
#define FE_SQR_COMPACT
#define FE_INCLUDE_FREEZE
#include "exp_lazy_mont/p256_field_lazy.inc"

#define MUL2_MASTER
#define M2H_FIFO x19
#define H2M_FIFO x18
#include "p256_ecdh_4core_mul2.inc"

#define NEED_IS_ZERO_MASK
#include "p256_ecdh_3core_helpers.inc"

    .section .rodata
    .balign 4
const_r_mod_p:
    .word 0x00000001, 0x00000000, 0x00000000, 0xffffffff
    .word 0xffffffff, 0xffffffff, 0xfffffffe, 0x00000000
const_r2_mod_p:
    .word 0x00000003, 0x00000000, 0xffffffff, 0xfffffffb
    .word 0xfffffffe, 0xffffffff, 0xfffffffd, 0x00000004
