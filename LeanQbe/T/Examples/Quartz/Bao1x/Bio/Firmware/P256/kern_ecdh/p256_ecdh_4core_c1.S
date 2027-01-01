/*
 * Core 1 (4-Core Coordinate-Parallel Pipelined 2Y-Scaled Jacobian w=4 P-256 ECDH):
 *   Team A Helper (M2H=x16, H2M=x17) + Y' / tbl_y2'[0..7] Owner + SafeGCD (f, g) Worker!
 *   - Runs FE_SQR_COMPACT + 2x fe_mul2_helper + fe_sub/dbl/freeze/cneg (NO fe_add, NO fe_halve, NO fe_mul!)
 *   - SafeGCD (f, g) pairs with C2 (divsteps_n + d, e): F3 (C2->C1 u,v,q,r), F2 (C1->C2 g0,f0',g0',f_sign)
 */

#include "p256_ecdh_4core_sync.inc"

.equ S_SH,      0
.equ S_WIN,     4
.equ S_ZEROQ,   8
.equ S_ZEROP,   12
.equ S_RA1,     16
.equ S_IT,      20
.equ S_RA2,     24
.equ S_SG_NU,   28
.equ S_SG_U,    8
.equ S_SG_V,    12
.equ S_SG_Q,    20
.equ S_SG_R,    24
.equ S_SG_REM,  4
.equ S_TBL,     32
.equ S_Y,       288
.equ S_QY,      320
.equ S_T0,      352
.equ S_T1,      384
.equ S_T2,      416
.equ S_YORIG,   448

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    addi    sp, sp, -480
    sw      zero, S_SH(sp)

    /* Wait EV_INIT (C0 drained F0, F1, F2) */
    li      a3, EV_INIT
    mv      x27, a3
    mv      a3, x30

    /* 1. to_mont(Px) helper, wait EV_B, pop Y2_m <- F3 (C3), freeze -> tbl_y2'[0] */
    jal     ra, fe_mul2_helper
    li      a3, EV_B
    jal     ra, ev_wait
    POP_F3  S_Y
    addi    a0, sp, S_TBL
    addi    a1, sp, S_Y
    jal     ra, fe_freeze
    jal     ra, sync_all_c1

    /* 2. 2Y-CoZ DBLU */
    li      a3, EV_B
    jal     ra, ev_wait
    jal     ra, fe_mul2_helper
    POP_F3  S_QY                /* Y1p <- F3 */
    jal     ra, fe_mul2_helper
    POP_F0  S_T0                /* P <- F0 */
    addi    a0, sp, S_T0
    addi    a1, sp, S_T0
    jal     ra, fe_dbl
    addi    a0, sp, S_Y         /* Y2p = 2*P - Y1p */
    addi    a1, sp, S_T0
    addi    a2, sp, S_QY
    jal     ra, fe_sub
    addi    a0, sp, S_Y
    addi    a1, sp, (S_TBL + 32)
    jal     ra, copy8
    jal     ra, sync_all_c1

    /* 3. 6x 2Y-CoZ ZADDU (i = 2..7) */
    li      a0, 2
    sw      a0, S_WIN(sp)
.Lc1_zaddu_lp:
    addi    a0, sp, S_T0        /* Rp = Pcy - Qy */
    addi    a1, sp, S_Y
    addi    a2, sp, S_QY
    jal     ra, fe_sub
    addi    a0, sp, S_T1        /* Rp2 = Rp^2 */
    addi    a1, sp, S_T0
    jal     ra, fe_sqr

    li      a3, EV_B
    jal     ra, ev_wait
    jal     ra, fe_mul2_helper

    li      a3, EV_C
    jal     ra, ev_wait
    PUSH_F1 S_T1
    PUSH_F1 S_T0
    li      a3, EV_X
    jal     ra, ev_wait
    PUSH_F2 S_QY                /* Qy -> F2 (C3; avoids F3 while C2 is in helper!) */
    jal     ra, fe_mul2_helper
    POP_F0  S_T0                /* U <- F0 */

    li      a3, EV_M2
    jal     ra, ev_wait
    POP_F2  S_T1                /* T <- F2 */
    POP_F3  S_QY                /* Qy_new <- F3 */
    addi    a0, sp, S_T0
    addi    a1, sp, S_T0
    addi    a2, sp, S_T1
    jal     ra, fe_sub
    addi    a0, sp, S_Y
    addi    a1, sp, S_T0
    jal     ra, fe_dbl
    lw      a3, S_WIN(sp)
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a1, sp, a3
    addi    a0, sp, S_Y
    jal     ra, copy8
    li      a3, EV_D
    jal     ra, ev_set
    jal     ra, ev_adv_wait_a

    lw      a0, S_WIN(sp)
    addi    a0, a0, 1
    sw      a0, S_WIN(sp)
    li      a1, 8
    blt     a0, a1, .Lc1_zaddu_lp

    /* 4. Parallel SafeGCD #1 (f, g worker!) */
    jal     ra, safegcd_fg_c1
    jal     ra, sync_all_c1

    /* 5. 7x Backward Affine Normalization */
    li      a0, 7
    sw      a0, S_WIN(sp)
.Lc1_bwd_lp:
    li      a3, EV_B
    jal     ra, ev_wait
    jal     ra, fe_mul2_helper
    li      a3, EV_C
    jal     ra, ev_wait
    li      a3, EV_Y4
    jal     ra, ev_set
    li      a3, EV_M2
    jal     ra, ev_wait
    POP_F0  S_T0                /* invZ3 <- F0 (C3; F0 now 100% empty!) */
    PUSH_F1 S_T0                /* invZ3 -> F1 (C0) */
    lw      a3, S_WIN(sp)
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a0, sp, a3
    jal     ra, push8_f1        /* Y_i' -> F1 (C0) */
    jal     ra, fe_mul2_helper  /* y_i' = Y_i' * invZ3 */
    POP_F0  S_T0
    lw      a3, S_WIN(sp)
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a0, sp, a3
    addi    a1, sp, S_T0
    jal     ra, fe_freeze
    li      a3, EV_D
    jal     ra, ev_set
    jal     ra, ev_adv_wait_a

    lw      a0, S_WIN(sp)
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    bgtz    a0, .Lc1_bwd_lp

    /* 6. Window 64 Init */
    mv      a3, x16
    addi    a0, sp, S_TBL
    addi    a1, sp, S_Y
    li      a2, 8
1:  lw      a4, 0(a0)
    and     a4, a4, a3
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    jal     ra, sync_all_c1

    /* 7. Main Loop: win = 63 down to 0 */
    li      a0, 63
    sw      a0, S_WIN(sp)
.Lc1_win_lp:
    li      a0, 4
    li      a1, 1
    jal     ra, do_dbl_n_c1
    jal     ra, do_madd_2y_c1

    lw      a0, S_WIN(sp)
    beqz    a0, .Lc1_win0_eq
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    j       .Lc1_win_lp

    /* 8. Window 0 R == Q check */
.Lc1_win0_eq:
    addi    a0, sp, S_T1        /* r */
    mv      a1, a0
    jal     ra, fe_freeze
    addi    a0, sp, S_T1
    jal     ra, is_zero_mask
    mv      x18, a0             /* r_zero -> F2 (C3) */
    addi    a0, sp, S_YORIG
    addi    a1, sp, S_Y
    jal     ra, copy8
    jal     ra, sync_all_c1

    li      a0, 1
    li      a1, 0
    jal     ra, do_dbl_n_c1

    /* 9. Final SafeGCD #2 */
    jal     ra, safegcd_fg_c1
    jal     ra, sync_all_c1

    /* 10. Final shared_x helper */
    li      a3, EV_B
    jal     ra, ev_wait
    jal     ra, fe_mul2_helper
.Lc1_done:
    j       .Lc1_done

/* ============================================================================
 * do_dbl_n_c1(a0 = N, a1 = do_scan)
 * ============================================================================ */
    .balign 4
do_dbl_n_c1:
    sw      ra, S_RA1(sp)
    sw      a0, S_IT(sp)
    beqz    a1, .Ldbl1_noscan

    mv      gp, x16
    mv      a4, x16
    mv      a5, x16
    sw      gp, S_ZEROP(sp)
    sw      a4, S_RA2(sp)
    sw      a5, S_ZEROQ(sp)
    PUSH_F1 S_Y

    addi    a0, sp, S_QY
    li      a1, 8
    jal     ra, zero_w
    li      s0, 1
    addi    s1, sp, S_TBL
    lw      gp, S_ZEROP(sp)
.Lscan_c1_lp:
    xor     a3, s0, gp
    seqz    a3, a3
    neg     t0, a3
    addi    a0, sp, S_QY
    mv      a1, s1
    jal     ra, cmov8
    addi    s1, s1, 32
    addi    s0, s0, 1
    li      a3, 9
    blt     s0, a3, .Lscan_c1_lp
    addi    a0, sp, S_QY
    mv      a1, a0
    lw      a2, S_RA2(sp)
    jal     ra, fe_cneg_p
    j       .Ldbl1_wait_a0

.Ldbl1_noscan:
    PUSH_F1 S_Y

.Ldbl1_wait_a0:
    jal     ra, ev_adv_wait_a

.Ldbl1_lp:
    addi    a0, sp, S_T0        /* D = (Y')^2 */
    addi    a1, sp, S_Y
    jal     ra, fe_sqr

    li      a3, EV_B
    jal     ra, ev_wait
    PUSH_F2 S_T0
    PUSH_F1 S_T0

    jal     ra, fe_mul2_helper
    li      a3, EV_X
    jal     ra, ev_wait
    POP_F3  S_T1                /* Y4 <- F3 */
    li      a3, EV_Y4
    jal     ra, ev_set

    jal     ra, fe_mul2_helper
    POP_F0  S_T2                /* P <- F0 */
    addi    a0, sp, S_T2
    addi    a1, sp, S_T2
    jal     ra, fe_dbl
    addi    a0, sp, S_Y
    addi    a1, sp, S_T2
    addi    a2, sp, S_T1
    jal     ra, fe_sub

    li      a3, EV_M2
    jal     ra, ev_wait
    lw      a3, S_IT(sp)
    addi    a3, a3, -1
    sw      a3, S_IT(sp)
    beqz    a3, 1f
    PUSH_F2 S_Y
1:  li      a3, EV_D
    jal     ra, ev_set
    jal     ra, ev_adv_wait_a
    lw      a3, S_IT(sp)
    bnez    a3, .Ldbl1_lp

    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * do_madd_2y_c1
 * ============================================================================ */
    .balign 4
do_madd_2y_c1:
    sw      ra, S_RA1(sp)
    addi    a0, sp, S_Y
    addi    a1, sp, S_YORIG
    jal     ra, copy8
    mv      a3, x16
    sw      a3, S_ZEROP(sp)

    jal     ra, fe_mul2_helper

    li      a3, EV_B
    jal     ra, ev_wait
    PUSH_F1 S_QY

    jal     ra, fe_mul2_helper
    POP_F0  S_T0                /* S2' <- F0 */
    addi    a0, sp, S_T1        /* r = S2' - Y1' (kept in S_T1!) */
    addi    a1, sp, S_T0
    addi    a2, sp, S_Y
    jal     ra, fe_sub

    addi    a0, sp, S_T0        /* r2 = r^2 */
    addi    a1, sp, S_T1
    jal     ra, fe_sqr

    /* Wave 4: fresh bank EV_A; J helper */
    jal     ra, ev_adv_wait_a
    jal     ra, fe_mul2_helper

    /* Handoff 4 -> 5: wait EV_B (fresh bank!); push r2, r, Y1' -> F1 (C0) */
    li      a3, EV_B
    jal     ra, ev_wait
    PUSH_F1 S_T0
    PUSH_F1 S_T1
    PUSH_F1 S_Y

    jal     ra, fe_mul2_helper
    POP_F0  S_T2                /* P1 <- F0 */
    li      a3, EV_P2
    jal     ra, ev_wait
    POP_F2  S_T0                /* P2 <- F2 */
    addi    a0, sp, S_T2
    addi    a1, sp, S_T2
    addi    a2, sp, S_T0
    jal     ra, fe_sub
    addi    a0, sp, S_Y
    addi    a1, sp, S_T2
    jal     ra, fe_dbl
    li      a3, EV_D
    jal     ra, ev_set
    jal     ra, ev_adv_wait_a

    lw      a3, S_ZEROP(sp)
    lw      a4, S_ZEROQ(sp)
    not     a5, a4
    and     t0, a3, a5
    addi    a0, sp, S_Y
    addi    a1, sp, S_QY
    jal     ra, cmov8
    lw      t0, S_ZEROQ(sp)
    addi    a0, sp, S_Y
    addi    a1, sp, S_YORIG
    jal     ra, cmov8

    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * safegcd_fg_c1: pairs directly with C2 (divsteps_n + d, e)!
 *   Input Z <- F0 (C3). Permanent SPSC during SafeGCD: F3 (C2->C1), F2 (C1->C2)
 * ============================================================================ */
    .balign 4
safegcd_fg_c1:
    sw      ra, S_RA1(sp)
    POP_F0  388                 /* g[0..7] <- F0 (C3) at 388..419(sp), g[8]=420 */
    sw      zero, 420(sp)
    lw      a3, 388(sp)
    mv      x18, a3             /* g0 -> F2 (C2) */

    addi    a0, sp, 352         /* f = P256_P at 352..387(sp) */
    li      a3, -1
    .option rvc
    sw      a3,  0(a0)
    sw      a3,  4(a0)
    sw      a3,  8(a0)
    sw      zero, 12(a0)
    sw      zero, 16(a0)
    sw      zero, 20(a0)
    li      a4, 1
    sw      a4, 24(a0)
    sw      a3, 28(a0)
    sw      zero, 32(a0)

    li      a3, 20
    sw      a3, S_SG_REM(sp)
    .balign 4
.Lsg1_lp:
    mv      s0, x19
    mv      s1, x19
    lw      t0, S_SG_REM(sp)
    addi    t0, t0, -1
    sw      t0, S_SG_REM(sp)
    beqz    t0, .Lsg1_last

    mv      a3, x19
    mv      a4, x19
    sw      s0, S_SG_U(sp)
    sw      s1, S_SG_V(sp)
    sw      a3, S_SG_Q(sp)
    sw      a4, S_SG_R(sp)

    addi    a1, sp, 352
    addi    a2, sp, 388
    jal     ra, sg_limb0
    mv      x18, a3
    lw      s0, S_SG_Q(sp)
    lw      s1, S_SG_R(sp)
    jal     ra, sg_limb0
    mv      x18, a3

    lw      t0, S_SG_REM(sp)
    addi    t1, t0, 1
    li      a4, 2
    bge     t1, a4, 1f
    li      t1, 2
1:  li      a4, 8
    ble     t1, a4, 2f
    li      t1, 8
2:  sw      t1, S_SG_NU(sp)

    lw      s0, S_SG_U(sp)
    lw      s1, S_SG_V(sp)
    addi    a0, sp, 424
    addi    a1, sp, 352
    addi    a2, sp, 388
    jal     ra, sg_update_fg

    lw      t1, S_SG_NU(sp)
    lw      s0, S_SG_Q(sp)
    lw      s1, S_SG_R(sp)
    addi    a0, sp, 388
    addi    a1, sp, 352
    mv      a2, a0
    jal     ra, sg_update_fg

    addi    a0, sp, 424
    addi    a1, sp, 352
    lw      a2, S_SG_NU(sp)
    addi    a2, a2, 1
    jal     ra, copy_w
    j       .Lsg1_lp

.Lsg1_last:
    li      t1, 2
    addi    a0, sp, 424
    addi    a1, sp, 352
    addi    a2, sp, 388
    jal     ra, sg_update_fg
    mv      x18, a5
    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * Compact FIFO & Event Subroutines + Libraries
 * ============================================================================ */
    DEF_PUSH8 push8_f1, x17
    DEF_PUSH8 push8_f2, x18
    DEF_POP8  pop8_f0,  x16
    DEF_POP8  pop8_f2,  x18
    DEF_POP8  pop8_f3,  x19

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
ev_adv_wait_a:
    EV_ADV_WAIT_A
    ret

    .balign 4
sync_all_c1:
    sw      ra, S_RA2(sp)
    li      a3, EV_M2
    jal     ra, ev_wait
    li      a3, EV_D
    jal     ra, ev_set
    lw      ra, S_RA2(sp)
    j       ev_adv_wait_a

    .balign 4
copy8:
    li      a2, 8
    j       copy_w
cmov8:
    li      a2, 8
    j       cmov_w

#define FE_NO_HALVE
#define FE_NO_MUL
#define FE_NO_ADD
#define FE_SQR_COMPACT
#define FE_INCLUDE_DBL
#define FE_INCLUDE_FREEZE
#define FE_INCLUDE_CNEG
#include "exp_lazy_mont/p256_field_lazy.inc"

#define MUL2_HELPER
#define M2H_FIFO x16
#define H2M_FIFO x17
#include "p256_ecdh_4core_mul2.inc"

#define NEED_ZERO_W
#define NEED_IS_ZERO_MASK
#define NEED_SG_LIMB0
#define NEED_SG_UPDATE_FG
#include "p256_ecdh_3core_helpers.inc"
