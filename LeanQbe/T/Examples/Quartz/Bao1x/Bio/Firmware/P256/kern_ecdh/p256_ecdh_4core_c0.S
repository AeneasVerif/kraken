/*
 * Core 0 (4-Core Coordinate-Parallel Pipelined 2Y-Scaled Jacobian w=4 P-256 ECDH):
 *   Team A Master (M2H=x16, H2M=x17):
 *   - Owns k, X, tbl_x[0..7] (1P..8P affine x in Mont)
 *   - Runs FE_SQR_COMPACT + 2x fe_mul2 (sharing .Lmont_red8_lazy!), fe_sub/dbl/freeze (NO fe_add, NO fe_halve!)
 *   - ZERO SafeGCD code (C2/C1 run parallel SafeGCD while C0 waits!)
 *   - Host I/O: pops k <- F0, Px <- F1; pushes shared_x -> F2, x31 cycles -> F3, halts!
 */

#include "p256_ecdh_4core_sync.inc"

.equ S_SH,     0
.equ S_TSTART, 4
.equ S_WIN,    8
.equ S_ZEROQ,  12
.equ S_ZEROP,  16
.equ S_RA1,    20
.equ S_IT,     24
.equ S_TBL,    32
.equ S_K,      288
.equ S_X,      320
.equ S_A,      352
.equ S_T0,     384
.equ S_T1,     416
.equ S_T2,     448
.equ S_QX,     480
.equ S_XORIG,  512

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    addi    sp, sp, -544
    mv      a0, x31
    sw      a0, S_TSTART(sp)
    sw      zero, S_SH(sp)

    /* Pop k <- F0, Px_raw <- F1, Py_raw <- F2 BEFORE EV_INIT (100% race-free startup!) */
    POP_F0  S_K
    POP_F1  S_T0
    POP_F2  S_T1
    li      a3, EV_INIT
    mv      x28, a3

    /* 1. Push Py_raw -> F2 (C3), and to_mont(Px): tbl_x[0] = Px_raw * R2_MOD_P (C0+C1) */
    PUSH_F2 S_T1
    addi    a0, sp, S_TBL       /* tbl_x[0] = 32(sp) */
    addi    a1, sp, S_T0
    la      a2, const_r2_mod_p
    jal     ra, fe_mul2
    jal     ra, ev_adv_wait_a

    /* 2. 2Y-CoZ DBLU: Mm = 3*(x^2 - 1) = 2*S - (0 - S) (ZERO fe_add!), Mm2 = Mm^2 */
    addi    a0, sp, S_T0        /* x^2 */
    addi    a1, sp, S_TBL
    jal     ra, fe_sqr
    addi    a0, sp, S_T0        /* S = x^2 - 1 */
    addi    a1, sp, S_T0
    la      a2, const_r_mod_p
    jal     ra, fe_sub
    addi    a0, sp, S_T2        /* 0 */
    li      a1, 8
    jal     ra, zero_w
    addi    a0, sp, S_T2        /* -S = 0 - S */
    addi    a1, sp, S_T2
    addi    a2, sp, S_T0
    jal     ra, fe_sub
    addi    a0, sp, S_T1        /* 2*S */
    addi    a1, sp, S_T0
    jal     ra, fe_dbl
    addi    a0, sp, S_T0        /* Mm = 2*S - (-S) = 3*S */
    addi    a1, sp, S_T1
    addi    a2, sp, S_T2
    jal     ra, fe_sub
    addi    a0, sp, S_T2        /* Mm2 = Mm^2 */
    addi    a1, sp, S_T0
    jal     ra, fe_sqr

    li      a3, EV_B
    jal     ra, ev_wait
    POP_F2  S_T1                /* D <- F2 */
    addi    a0, sp, S_A         /* Qx = X1p = Px_m * D */
    addi    a1, sp, S_TBL
    addi    a2, sp, S_T1
    jal     ra, fe_mul2

    addi    a0, sp, S_T1        /* 2*X1p */
    addi    a1, sp, S_A
    jal     ra, fe_dbl
    addi    a0, sp, S_X         /* X2 = Mm2 - 2*X1p */
    addi    a1, sp, S_T2
    addi    a2, sp, S_T1
    jal     ra, fe_sub
    addi    a0, sp, S_T1        /* dX = X1p - X2 */
    addi    a1, sp, S_A
    addi    a2, sp, S_X
    jal     ra, fe_sub
    addi    a0, sp, S_T1        /* P = Mm * dX */
    addi    a1, sp, S_T0
    addi    a2, sp, S_T1
    jal     ra, fe_mul2
    PUSH_F0 S_T1                /* P -> F0 (C1) */
    addi    a0, sp, S_X
    addi    a1, sp, (S_TBL + 32)
    jal     ra, copy8
    jal     ra, ev_adv_wait_a

    /* 3. 6x 2Y-CoZ ZADDU (i = 2..7 -> tbl_x[2..7]) */
    li      a0, 2
    sw      a0, S_WIN(sp)
.Lc0_zaddu_lp:
    addi    a0, sp, S_T0
    addi    a1, sp, S_X
    addi    a2, sp, S_A
    jal     ra, fe_sub
    addi    a0, sp, S_T0
    addi    a1, sp, S_T0
    jal     ra, fe_dbl
    PUSH_F2 S_T0                /* h2 -> F2 (C3) */
    PUSH_F2 S_A                 /* Qx -> F2 (C3; avoids F3 while C2 is in helper!) */
    addi    a0, sp, S_T2        /* C = h2^2 */
    addi    a1, sp, S_T0
    jal     ra, fe_sqr

    li      a3, EV_B
    jal     ra, ev_wait
    PUSH_F2 S_T2                /* C -> F2 (C3) */
    addi    a0, sp, S_T0        /* W1 = Pcx * C */
    addi    a1, sp, S_X
    addi    a2, sp, S_T2
    jal     ra, fe_mul2

    li      a3, EV_C
    jal     ra, ev_wait
    POP_F3  S_T1                /* W2 <- F3 */
    addi    a0, sp, S_T2        /* D = W1 - W2 */
    addi    a1, sp, S_T0
    addi    a2, sp, S_T1
    jal     ra, fe_sub
    PUSH_F2 S_T2                /* D -> F2 (C3) */
    POP_F1  S_QX                /* Rp2 <- F1 (C1) */
    addi    a0, sp, S_X         /* X3 = Rp2 - W2 - W1 */
    addi    a1, sp, S_QX
    addi    a2, sp, S_T1
    jal     ra, fe_sub
    addi    a0, sp, S_X
    addi    a1, sp, S_X
    addi    a2, sp, S_T0
    jal     ra, fe_sub
    addi    a0, sp, S_T2        /* dW = W2 - X3 */
    addi    a1, sp, S_T1
    addi    a2, sp, S_X
    jal     ra, fe_sub
    POP_F1  S_XORIG             /* Rp <- F1 (C1) */
    addi    a0, sp, S_T0        /* U = Rp * dW */
    addi    a1, sp, S_XORIG
    addi    a2, sp, S_T2
    jal     ra, fe_mul2
    PUSH_F0 S_T0                /* U -> F0 (C1) */

    addi    a0, sp, S_T1
    addi    a1, sp, S_A
    jal     ra, copy8
    lw      a3, S_WIN(sp)
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a1, sp, a3
    addi    a0, sp, S_X
    jal     ra, copy8
    jal     ra, ev_adv_wait_a

    lw      a0, S_WIN(sp)
    addi    a0, a0, 1
    sw      a0, S_WIN(sp)
    li      a1, 8
    blt     a0, a1, .Lc0_zaddu_lp

    /* 4. Wait for SafeGCD #1 */
    jal     ra, ev_adv_wait_a

    /* 5. 7x Backward Affine Normalization (i = 7 down to 1) */
    li      a0, 7
    sw      a0, S_WIN(sp)
.Lc0_bwd_lp:
    li      a3, EV_B
    jal     ra, ev_wait
    POP_F1  S_T0                /* invZ2 <- F1 (C3; avoids F0 while C1 enters helper!) */
    lw      a3, S_WIN(sp)
    addi    a3, a3, 1
    slli    a3, a3, 5
    add     a0, sp, a3
    mv      a1, a0
    addi    a2, sp, S_T0
    jal     ra, fe_mul2

    li      a3, EV_M2
    jal     ra, ev_wait
    POP_F1  S_T0                /* invZ3 <- F1 (relayed by C1!) */
    POP_F1  S_T1                /* Y_i' <- F1 (C1) */
    addi    a0, sp, S_T1
    addi    a1, sp, S_T1
    addi    a2, sp, S_T0
    jal     ra, fe_mul2
    PUSH_F0 S_T1                /* y_i' -> F0 (C1) */
    jal     ra, ev_adv_wait_a

    lw      a0, S_WIN(sp)
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    bgtz    a0, .Lc0_bwd_lp

    /* 6. Window 64 Init */
    lw      a3, (S_K + 28)(sp)
    srai    a3, a3, 31
    mv      x16, a3
    mv      x18, a3
    addi    a0, sp, S_TBL
    addi    a1, sp, S_X
    li      a2, 8
1:  lw      a4, 0(a0)
    and     a4, a4, a3
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    jal     ra, ev_adv_wait_a

    /* 7. Main Loop: win = 63 down to 0 */
    li      a0, 63
    sw      a0, S_WIN(sp)
.Lc0_win_lp:
    li      a0, 4
    li      a1, 1
    jal     ra, do_dbl_n_c0
    jal     ra, do_madd_2y_c0

    lw      a0, S_WIN(sp)
    beqz    a0, .Lc0_win0_eq
    addi    a0, a0, -1
    sw      a0, S_WIN(sp)
    j       .Lc0_win_lp

    /* 8. Window 0 R == Q doubling exception */
.Lc0_win0_eq:
    mv      a3, x17             /* eq <- F1 (C3) */
    sw      a3, S_ZEROP(sp)
    addi    a0, sp, S_X
    addi    a1, sp, S_QX
    jal     ra, copy8
    addi    a0, sp, S_XORIG
    addi    a1, sp, S_X
    jal     ra, copy8
    jal     ra, ev_adv_wait_a

    li      a0, 1
    li      a1, 0
    jal     ra, do_dbl_n_c0

    lw      t0, S_ZEROP(sp)
    not     t0, t0
    addi    a0, sp, S_X
    addi    a1, sp, S_QX
    jal     ra, cmov8

    /* 9. Wait for Final SafeGCD #2 */
    jal     ra, ev_adv_wait_a

    /* 10. shared_x = fe_mul2(X_final, d2) -> F2 (C2 freezes & pushes to host!), wait ack <- F1, cycles -> F3, halt! */
    li      a3, EV_B
    jal     ra, ev_wait
    POP_F1  S_T0                /* d2 <- F1 (C3; avoids F0 while C1 enters helper!) */
    addi    a0, sp, S_X
    addi    a1, sp, S_X
    addi    a2, sp, S_T0
    jal     ra, fe_mul2

    PUSH_F2 S_X                 /* raw lazy shared_x -> F2 (C2 freezes & pushes to host FIFO2!) */
    mv      a3, x17             /* wait 1-word ack <- F1 (C2 done pushing host FIFO2!) */
    mv      a0, x31
    lw      a1, S_TSTART(sp)
    sub     a0, a0, a1
    slli    a0, a0, 2
    srli    a0, a0, 2
    mv      x19, a0
    .hword  0x0000

/* ============================================================================
 * do_dbl_n_c0(a0 = N, a1 = do_scan)
 * ============================================================================ */
    .balign 4
do_dbl_n_c0:
    sw      ra, S_RA1(sp)
    sw      a0, S_IT(sp)
    beqz    a1, .Ldbl0_noscan

    lw      a0, S_WIN(sp)
    slli    a0, a0, 2
    addi    a0, a0, -1
    bgez    a0, 1f
    lw      a3, S_K(sp)
    slli    a3, a3, 1
    j       2f
1:  srli    a4, a0, 5
    andi    a5, a0, 31
    slli    a4, a4, 2
    addi    a2, sp, S_K
    add     a4, a2, a4
    lw      a3, 0(a4)
    srl     a3, a3, a5
    li      t0, 27
    ble     a5, t0, 2f
    lw      t1, 4(a4)
    li      t0, 32
    sub     t0, t0, a5
    sll     t1, t1, t0
    or      a3, a3, t1
2:  andi    a3, a3, 31
    srli    a4, a3, 4
    neg     a5, a4
    li      t0, 31
    sub     t0, t0, a3
    xor     t0, t0, a3
    and     t0, t0, a5
    xor     a3, a3, t0
    addi    a3, a3, 1
    srli    a3, a3, 1
    seqz    t0, a3
    neg     t0, t0
    sw      t0, S_ZEROQ(sp)
    mv      x16, a3
    mv      x16, a4
    mv      x16, t0
    sw      a3, S_ZEROP(sp)
    PUSH_F2 S_X

    addi    a0, sp, S_QX
    li      a1, 8
    jal     ra, zero_w
    li      s0, 1
    addi    s1, sp, S_TBL
    lw      gp, S_ZEROP(sp)
.Lscan_c0_lp:
    xor     a3, s0, gp
    seqz    a3, a3
    neg     t0, a3
    addi    a0, sp, S_QX
    mv      a1, s1
    jal     ra, cmov8
    addi    s1, s1, 32
    addi    s0, s0, 1
    li      a3, 9
    blt     s0, a3, .Lscan_c0_lp
    j       .Ldbl0_wait_a0

.Ldbl0_noscan:
    PUSH_F2 S_X

.Ldbl0_wait_a0:
    jal     ra, ev_adv_wait_a

.Ldbl0_lp:
    POP_F1  S_A                 /* A <- F1 (C3; avoids async F0 race with C1 fe_mul2_helper!) */
    addi    a0, sp, S_T0        /* A2 = A^2 */
    addi    a1, sp, S_A
    jal     ra, fe_sqr

    POP_F1  S_T1                /* D <- F1 */
    addi    a0, sp, S_T1        /* Sp = D * X */
    addi    a1, sp, S_T1
    addi    a2, sp, S_X
    jal     ra, fe_mul2
    addi    a0, sp, S_T2        /* 2*Sp */
    addi    a1, sp, S_T1
    jal     ra, fe_dbl
    addi    a0, sp, S_X         /* X_new = A2 - 2*Sp */
    addi    a1, sp, S_T0
    addi    a2, sp, S_T2
    jal     ra, fe_sub

    li      a3, EV_X
    jal     ra, ev_wait
    PUSH_F2 S_X
    addi    a0, sp, S_T2        /* dX = Sp - X_new */
    addi    a1, sp, S_T1
    addi    a2, sp, S_X
    jal     ra, fe_sub

    addi    a0, sp, S_T0        /* P = A * dX */
    addi    a1, sp, S_A
    addi    a2, sp, S_T2
    jal     ra, fe_mul2
    PUSH_F0 S_T0

    jal     ra, ev_adv_wait_a
    lw      a0, S_IT(sp)
    addi    a0, a0, -1
    sw      a0, S_IT(sp)
    bnez    a0, .Ldbl0_lp

    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * do_madd_2y_c0
 * ============================================================================ */
    .balign 4
do_madd_2y_c0:
    sw      ra, S_RA1(sp)
    addi    a0, sp, S_X
    addi    a1, sp, S_XORIG
    jal     ra, copy8
    lw      a3, S_ZEROQ(sp)
    mv      x18, a3
    mv      a4, x17
    sw      a4, S_ZEROP(sp)
    mv      x16, a4             /* zeroP -> F0 (C1) BEFORE POP_F1 clobbers a4! */
    POP_F1  S_T0                /* Z1Z1 <- F1 */

    addi    a0, sp, S_T1        /* U2 = qx * Z1Z1 */
    addi    a1, sp, S_QX
    addi    a2, sp, S_T0
    jal     ra, fe_mul2
    addi    a0, sp, S_T1        /* H = U2 - X1 */
    addi    a1, sp, S_T1
    addi    a2, sp, S_X
    jal     ra, fe_sub
    addi    a0, sp, S_T2        /* H2 = 2*H */
    addi    a1, sp, S_T1
    jal     ra, fe_dbl

    li      a3, EV_B
    jal     ra, ev_wait
    POP_F3  S_T0                /* Z1_3 <- F3 */
    PUSH_F2 S_T2                /* H2 -> F2 */
    POP_F1  S_A                 /* qy' <- F1 */

    addi    a0, sp, S_A         /* S2' = qy' * Z1_3 */
    addi    a1, sp, S_A
    addi    a2, sp, S_T0
    jal     ra, fe_mul2
    PUSH_F0 S_A                 /* S2' -> F0 */

    addi    a0, sp, S_T0        /* I = H2^2 */
    addi    a1, sp, S_T2
    jal     ra, fe_sqr

    /* Wave 4: wait fresh bank EV_A; push X1, I -> F2 (C3); J = H * I (C0+C1) */
    jal     ra, ev_adv_wait_a
    PUSH_F2 S_X
    PUSH_F2 S_T0
    addi    a0, sp, S_A         /* J = H * I */
    addi    a1, sp, S_T1
    addi    a2, sp, S_T0
    jal     ra, fe_mul2

    /* Handoff 4 -> 5: wait EV_B (fresh bank!); pop V<-F3; pop r2<-F1; X3, dV; pop r, Y1'<-F1; push J, Y1'->F2 */
    li      a3, EV_B
    jal     ra, ev_wait
    POP_F3  S_T1                /* V <- F3 */
    POP_F1  S_T0                /* r2 <- F1 */
    addi    a0, sp, S_T2        /* 2*V */
    addi    a1, sp, S_T1
    jal     ra, fe_dbl
    addi    a0, sp, S_X         /* X3 = r2 - J - 2*V */
    addi    a1, sp, S_T0
    addi    a2, sp, S_A
    jal     ra, fe_sub
    addi    a0, sp, S_X
    addi    a1, sp, S_X
    addi    a2, sp, S_T2
    jal     ra, fe_sub
    addi    a0, sp, S_T2        /* dV = V - X3 */
    addi    a1, sp, S_T1
    addi    a2, sp, S_X
    jal     ra, fe_sub
    POP_F1  S_T0                /* r <- F1 */
    POP_F1  S_T1                /* Y1' <- F1 */
    PUSH_F2 S_A                 /* J -> F2 */
    PUSH_F2 S_T1                /* Y1' -> F2 */

    addi    a0, sp, S_T0        /* P1 = r * dV */
    addi    a1, sp, S_T0
    addi    a2, sp, S_T2
    jal     ra, fe_mul2
    PUSH_F0 S_T0                /* P1 -> F0 */
    jal     ra, ev_adv_wait_a

    lw      a3, S_ZEROP(sp)
    lw      a4, S_ZEROQ(sp)
    not     a5, a4
    and     t0, a3, a5
    addi    a0, sp, S_X
    addi    a1, sp, S_QX
    jal     ra, cmov8
    lw      t0, S_ZEROQ(sp)
    addi    a0, sp, S_X
    addi    a1, sp, S_XORIG
    jal     ra, cmov8

    lw      ra, S_RA1(sp)
    ret

/* ============================================================================
 * Compact FIFO & Event Subroutines + Libraries
 * ============================================================================ */
    DEF_PUSH8 push8_f0, x16
    DEF_PUSH8 push8_f2, x18
    DEF_POP8  pop8_f0,  x16
    DEF_POP8  pop8_f1,  x17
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
#include "exp_lazy_mont/p256_field_lazy.inc"

#define MUL2_MASTER
#define M2H_FIFO x16
#define H2M_FIFO x17
#include "p256_ecdh_4core_mul2.inc"

#define NEED_ZERO_W
#include "p256_ecdh_3core_helpers.inc"

    .section .rodata
    .balign 4
const_r_mod_p:
    .word 0x00000001, 0x00000000, 0x00000000, 0xffffffff
    .word 0xffffffff, 0xffffffff, 0xfffffffe, 0x00000000
const_r2_mod_p:
    .word 0x00000003, 0x00000000, 0xffffffff, 0xfffffffb
    .word 0xfffffffe, 0xffffffff, 0xfffffffd, 0x00000004
