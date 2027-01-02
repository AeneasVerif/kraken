/*
 * Core 2 (4-Core Coordinate-Parallel Pipelined 2Y-Scaled Jacobian w=4 P-256 ECDH):
 *   Team B Helper (M2H=x19, H2M=x18) + FE_SQR_COMPACT (Z^2) + SafeGCD (divsteps_n + d, e) Master!
 *   - SafeGCD pairs directly with C1 (f, g): F3 (C2->C1 u,v,q,r), F2 (C1->C2 g0,f0',g0',f_sign), F3 (C2->C3 final invZ)
 */

#include "p256_ecdh_4core_sync.inc"

.equ S_Z,       0
.equ S_ZSQ,     32
.equ S_DNEW,    64
.equ S_SH,      96
.equ S_WIN,     100
.equ S_IT,      104
.equ S_RA1,     108
.equ S_SG_M,    112
.equ S_SG_F0,   120
.equ S_SG_G0,   124
.equ S_SG_Q,    128
.equ S_SG_R,    132
.equ S_SG_REM,  136

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    addi    sp, sp, -160
    sw      zero, S_SH(sp)

    li      a3, EV_INIT
    mv      x27, a3
    mv      a3, x30

    /* 1. to_mont(Py) helper -> sync_all */
    jal     ra, fe_mul2_helper
    jal     ra, ev_adv_wait_a

    /* 2. DBLU: idle -> sync_all */
    jal     ra, ev_adv_wait_a

    /* 3. 6x ZADDU: 3 fe_mul2_helper calls per iter (guarded against non-mul F3 traffic!) */
    li      a0, 6
    sw      a0, S_WIN(sp)
.Lc2_zaddu_lp:
    jal     ra, fe_mul2_helper
    li      a3, EV_B
    jal     ra, ev_wait
    jal     ra, fe_mul2_helper
    li      a3, EV_Y4
    jal     ra, ev_wait
    jal     ra, fe_mul2_helper
    jal     ra, ev_adv_wait_a
    lw      a0, S_WIN(sp)
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    bnez    a0, .Lc2_zaddu_lp

    /* 4. Parallel SafeGCD #1 (divsteps_n + d, e with e0_mont = 2^-88!) */
    li      a0, 0
    jal     ra, safegcd_de_c2
    jal     ra, ev_adv_wait_a

    /* 5. 7x Backward Affine Normalization */
    li      a0, 7
    sw      a0, S_WIN(sp)
.Lc2_bwd_lp:
    jal     ra, fe_mul2_helper
    lw      a0, S_WIN(sp)
    li      a1, 1
    beq     a0, a1, 1f
    jal     ra, fe_mul2_helper
1:  jal     ra, ev_adv_wait_a
    lw      a0, S_WIN(sp)
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    bgtz    a0, .Lc2_bwd_lp

    /* 6. Window 64 Init -> sync_all */
    jal     ra, ev_adv_wait_a

    /* 7. Main Loop: win = 63 down to 0 */
    li      a0, 63
    sw      a0, S_WIN(sp)
.Lc2_win_lp:
    li      a0, 4
    jal     ra, do_dbl_n_c2
    jal     ra, do_madd_2y_c2

    lw      a0, S_WIN(sp)
    beqz    a0, .Lc2_win0_eq
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    j       .Lc2_win_lp

    /* 8. Window 0 R == Q */
.Lc2_win0_eq:
    jal     ra, ev_adv_wait_a
    li      a0, 1
    jal     ra, do_dbl_n_c2

    /* 9. Final SafeGCD #2 (e0_fin = 2^-216!) */
    li      a0, 1
    jal     ra, safegcd_de_c2
    jal     ra, ev_adv_wait_a

    /* 10. Freeze C0's final shared_x (pop <- F2, fe_freeze, push -> F2 host, ack -> F1 C0!) */
    li      a3, EV_B
    jal     ra, ev_wait
    POP_F2  S_Z
    mv      a0, sp
    mv      a1, sp
    jal     ra, fe_freeze
    PUSH_F2 S_Z
    mv      x17, zero           /* ack -> F1 (C0 now writes cycles -> F3 and halts!) */

.Lc2_done:
    j       .Lc2_done

/* ============================================================================
 * do_dbl_n_c2(a0 = N)
 * ============================================================================ */
    .balign 4
do_dbl_n_c2:
    sw      ra, S_RA1(sp)
    sw      a0, S_IT(sp)
    jal     ra, fe_mul2_helper
    jal     ra, ev_adv_wait_a

.Ldbl2_lp:
    jal     ra, fe_mul2_helper
    POP_F3  S_Z
    addi    a0, sp, S_ZSQ
    mv      a1, sp
    jal     ra, fe_sqr

    li      a3, EV_C
    jal     ra, ev_wait
    PUSH_F2 S_ZSQ

    /* Wave 3: wait EV_Y4 (C1 popped Y4 <- F3!), then if it > 1 run M2 helper */
    lw      a3, S_IT(sp)
    addi    a3, a3, -1
    sw      a3, S_IT(sp)
    beqz    a3, 1f
    li      a3, EV_Y4
    jal     ra, ev_wait
    jal     ra, fe_mul2_helper
1:  jal     ra, ev_adv_wait_a
    lw      a3, S_IT(sp)
    bnez    a3, .Ldbl2_lp

    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * do_madd_2y_c2
 * ============================================================================ */
    .balign 4
do_madd_2y_c2:
    sw      ra, S_RA1(sp)
    jal     ra, fe_mul2_helper  /* Wave 1: Z1_3 */
    li      a3, EV_C
    jal     ra, ev_wait         /* C0 drained Z1_3 <- F3! */
    jal     ra, fe_mul2_helper  /* Wave 2: Z3 */
    POP_F3  S_Z
    addi    a0, sp, S_ZSQ
    mv      a1, sp
    jal     ra, fe_sqr
    PUSH_F2 S_ZSQ
    jal     ra, ev_adv_wait_a   /* Fresh bank for Waves 4-5! */
    jal     ra, fe_mul2_helper  /* Wave 4: V */
    li      a3, EV_C
    jal     ra, ev_wait         /* C0 drained V <- F3! */
    jal     ra, fe_mul2_helper  /* Wave 5: P2 */
    jal     ra, ev_adv_wait_a
    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * safegcd_de_c2(a0 = mode: 0 -> e0_mont, 1 -> e0_fin)
 *   Pairs directly with C1 (f, g): F3 (C2->C1 u,v,q,r), F2 (C1->C2 g0,f0',g0',f_sign),
 *   then after C1 sends f_sign -> F2 (proving C1 drained F3!), pushes invZ -> F3 (C2->C3)!
 * ============================================================================ */
    .balign 4
safegcd_de_c2:
    sw      ra, S_RA1(sp)
    la      a4, const_e0_mont
    beqz    a0, 1f
    la      a4, const_e0_fin
1:  sw      a4, S_SG_Q(sp)
    mv      a0, sp
    li      a1, 8
    jal     ra, zero_w
    lw      a0, S_SG_Q(sp)
    addi    a1, sp, 32
    li      a2, 8
    jal     ra, copy_w

    mv      a2, x18             /* g0 <- F2 (C1) */
    sw      a2, S_SG_G0(sp)
    li      a3, -1
    sw      a3, S_SG_M(sp)
    sw      a3, S_SG_F0(sp)
    li      a3, 20
    sw      a3, S_SG_REM(sp)

    .balign 4
.Lsg2_lp:
    lw      a0, S_SG_M(sp)
    lw      a1, S_SG_F0(sp)
    lw      a2, S_SG_G0(sp)
    li      t2, 3
    jal     ra, divsteps_n      /* a0=m', s0=u, s1=v, t0=q, t1=r */
    sw      a0, S_SG_M(sp)
    sw      t0, S_SG_Q(sp)
    sw      t1, S_SG_R(sp)

    mv      x19, s0             /* u -> F3 (C1) */
    mv      x19, s1             /* v -> F3 (C1) */

    lw      a3, S_SG_REM(sp)
    addi    a3, a3, -1
    sw      a3, S_SG_REM(sp)
    beqz    a3, .Lsg2_last

    mv      x19, t0             /* q -> F3 (C1) */
    mv      x19, t1             /* r -> F3 (C1) */

    addi    a0, sp, 64
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, sg_update_de_p

    lw      s0, S_SG_Q(sp)
    lw      s1, S_SG_R(sp)
    addi    a0, sp, 32
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, sg_update_de_p

    addi    a0, sp, 64
    mv      a1, sp
    li      a2, 8
    jal     ra, copy_w

    mv      a1, x18             /* f0' <- F2 (C1) */
    mv      a2, x18             /* g0' <- F2 (C1) */
    sw      a1, S_SG_F0(sp)
    sw      a2, S_SG_G0(sp)
    j       .Lsg2_lp

.Lsg2_last:
    addi    a0, sp, 64
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, sg_update_de_p

    addi    a0, sp, 64
    mv      a1, a0
    jal     ra, fe_freeze

    mv      a2, x18             /* f_sign <- F2 (C1; proves C1 drained F3!) */
    srli    a2, a2, 31
    mv      a0, sp
    addi    a1, sp, 64
    jal     ra, fe_cneg_p

    PUSH_F1 S_Z                 /* invZ -> F1 (C3)! 100% permanent SPSC! */
    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * Compact FIFO & Event Subroutines + Libraries
 * ============================================================================ */
    DEF_PUSH8 push8_f1, x17
    DEF_PUSH8 push8_f2, x18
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
ev_adv_wait_a:
    EV_ADV_WAIT_A
    ret

#define FE_NO_HALVE
#define FE_NO_MUL
#define FE_NO_ADDSUB_BASE
#define FE_INCLUDE_FREEZE
#define FE_INCLUDE_CNEG
#include "exp_lazy_mont/p256_field_lazy.inc"

#define MUL2_HELPER
#define M2H_FIFO x19
#define H2M_FIFO x18
#include "p256_ecdh_4core_mul2.inc"

#define SAFEGCD_SELECTIVE
#define NEED_SAFEGCD_DIVSTEPS
#define NEED_SAFEGCD_DE_P
#include "p256_safegcd.inc"

#define NEED_ZERO_W
#include "p256_ecdh_3core_helpers.inc"

    .section .rodata
    .balign 4
const_e0_mont:
    .word 0x00000100, 0x00000000, 0x00000000, 0x00000100
    .word 0xffffff00, 0x000000ff, 0x00000000, 0x00000000
const_e0_fin:
    .word 0xffffff00, 0x000000ff, 0x00000300, 0xffffff00
    .word 0x000000ff, 0x00000200, 0xfffffe00, 0x000001ff
