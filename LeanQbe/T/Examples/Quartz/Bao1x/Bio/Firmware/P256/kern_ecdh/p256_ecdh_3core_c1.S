/*
 * Core 1 (3-Core 2Y-Scaled Jacobian + 2Y-CoZ w=4 NIST P-256 ECDH, Lazy-Mont + FE_SQR_COMPACT 2,525 cyc!):
 *   Y'=2Y owner + tbl_y2'[1..8] + SafeGCD SWAR divsteps_n Master (ZERO fe_halve, fast 293-cyc fe_dbl!)
 *
 * Permanent Unidirectional SPSC FIFOs (after Event bit 0):
 *   F1 (x17): C0 -> C1 (read ONLY)
 *   F2 (x18): C1 -> C2 (write ONLY)
 *   F3 (x19): C1 -> C0 (write ONLY)
 */

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#define FE_MUL_COMPACT
#define FE_NO_HALVE
#define FE_NO_ADD
#define FE_SQR_COMPACT
#define FE_INCLUDE_DBL
#define FE_INCLUDE_FREEZE
#define FE_INCLUDE_CNEG
#include "exp_lazy_mont/p256_field_lazy.inc"

#define NEED_ZERO_W
#include "p256_ecdh_3core_helpers.inc"

    .option rvc
    .balign 4
copy8:
    li      a2, 8
    j       copy_w
cmov8:
    li      a2, 8
    j       cmov_w

/* Compact 1x-looped SWAR divsteps_n */
    .balign 4
divsteps_swar_15:
    li      s0, 1
    lui     s1, 16
    li      tp, 15
    .balign 4
.Lds1_c1:
    slli    a3, a2, 31
    srai    a4, a0, 31
    srai    a3, a3, 31
    and     a4, a4, a3
    xor     a0, a0, a4
    addi    a0, a0, -1
    and     a5, a1, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     gp, a1, a2
    and     gp, gp, a4
    xor     a1, a1, gp
    add     a2, a2, a5
    srai    a2, a2, 1
    and     a5, s0, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     a3, s0, s1
    and     a3, a3, a4
    xor     s0, s0, a3
    add     s1, s1, a5
    slli    s0, s0, 1
    addi    tp, tp, -1
    bnez    tp, .Lds1_c1
    lui     a5, 0x60000
    .option norvc
    lui     a4, 6
    .option rvc
    add     a3, s0, a4
    slli    a3, a3, 16
    srli    a3, a3, 16
    sub     a3, a3, a4
    sub     s0, s0, a3
    add     s0, s0, a5
    srli    s0, s0, 16
    sub     s0, s0, a4
    mv      a5, s1
    slli    a5, a5, 16
    srai    a5, a5, 16
    sub     s1, s1, a5
    srai    s1, s1, 16
    ret

    .balign 4
divsteps_n:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    jal     ra, divsteps_swar_15
    mv      x26, a3
    mv      x27, s0
    mv      t0, a5
    mv      t1, s1
    jal     ra, divsteps_swar_15
    mul     a4, a3, x26
    mul     gp, s0, t0
    mul     tp, a3, x27
    mul     a1, s0, t1
    add     a4, a4, gp
    add     tp, tp, a1
    mul     gp, a5, x27
    mul     t1, s1, t1
    mul     a1, a5, x26
    mul     t0, s1, t0
    add     t1, t1, gp
    add     t0, t0, a1
    mv      s0, a4
    mv      s1, tp
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

    .balign 4
pop128_f1:
    addi    a0, sp, 128
    j       pop_f1
pop32_f1:
    addi    a0, sp, 32
pop_f1:
    li      a3, 8
1:  mv      a4, x17
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    ret
    .balign 4
push_f2:
    li      a3, 8
1:  lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    ret
    .balign 4
push_f3:
    li      a3, 8
1:  lw      a4, 0(a0)
    mv      x19, a4
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    ret
    .balign 4
fwd_f1_f2:
    li      a2, 8
1:  mv      a3, x17
    mv      x18, a3
    addi    a2, a2, -1
    bnez    a2, 1b
    ret

/* Fast Zero-Stall 3-Core Pipelined 2Y-Jac Doubling on C1 (NO fwd_f1_f2 relay!) */
    .balign 4
do_dbl_n_c1:
    sw      ra, 188(sp)
    sw      a0, 164(sp)
.Ldbl_c1_lp:
    mv      a0, sp
    jal     ra, push_f2         /* Y' -> C2 immediately! */
    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, fe_sqr          /* D = (Y')^2 */
    addi    a0, sp, 32
    jal     ra, push_f3         /* D -> C0 */
    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_sqr          /* Y4 = D^2 */
    jal     ra, pop32_f1        /* A <- C0 */
    jal     ra, pop128_f1       /* dX <- C0 */
    mv      a0, sp
    addi    a1, sp, 128
    addi    a2, sp, 32
    jal     ra, fe_mul          /* A*dX */
    mv      a0, sp
    mv      a1, sp
    jal     ra, fe_dbl          /* 2*A*dX */
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, fe_sub          /* Y'_next = 2*A*dX - Y4 */

    lw      a3, 164(sp)
    addi    a3, a3, -1
    sw      a3, 164(sp)
    bnez    a3, .Ldbl_c1_lp
    lw      ra, 188(sp)
    ret

/* 3-Core Pipelined SafeGCD SWAR divsteps_n Master on C1 */
    .balign 4
safegcd_c1:
    sw      ra, 188(sp)
    li      a0, -1
    li      a1, -1
    mv      a2, x17
    li      a3, 20
    sw      a3, 164(sp)
    .balign 4
.Lsg_c1_lp:
    jal     ra, divsteps_n
    mv      x18, s0
    mv      x18, s1
    mv      x19, s0
    mv      x19, s1

    lw      a3, 164(sp)
    addi    a3, a3, -1
    sw      a3, 164(sp)
    beqz    a3, .Lsg_c1_last

    mv      x18, t0
    mv      x18, t1
    mv      x19, t0
    mv      x19, t1

    mv      a1, x17
    mv      a2, x17
    j       .Lsg_c1_lp

.Lsg_c1_last:
    mv      a3, x17
    mv      x18, a3
    lw      ra, 188(sp)
    ret

/* ============================================================================
 * Main Core 1 Entry
 * ============================================================================ */
    .balign 4
main:
    addi    sp, sp, -480

    li      a0, 1
    mv      x27, a0
    mv      a0, x30

    /* Phase 0: Pop Py <- F1 -> tbl_y2'[1] = freeze(2*Py_m) (192(sp)), push Z_cur = 2*Py_m -> C2! */
    addi    a0, sp, 192
    jal     ra, pop_f1
    addi    a0, sp, 192
    mv      a1, a0
    la      a2, const_r2_mod_p
    jal     ra, fe_mul
    addi    a0, sp, 192
    mv      a1, a0
    jal     ra, fe_dbl          /* 2*Py_m */
    addi    a0, sp, 192
    mv      a1, a0
    jal     ra, fe_freeze       /* canonical [0, P) for fe_cneg_p! */

    /* --- Phase 1a: 2Y-CoZ DBLU(P) on C1 (ZERO fe_halve!) --- */
    addi    a0, sp, 192
    jal     ra, push_f2         /* Z_cur = 2*Py_m -> C2 */

    addi    a0, sp, 32
    addi    a1, sp, 192
    jal     ra, fe_sqr          /* D2 = (2*Py_m)^2 */
    addi    a0, sp, 32
    jal     ra, push_f3         /* D2 -> C0 */

    mv      a0, sp
    addi    a1, sp, 32
    jal     ra, fe_sqr          /* Y1p = D2^2 (NO fe_halve!) */

    jal     ra, pop32_f1        /* Mm */
    jal     ra, pop128_f1       /* dX */
    addi    a0, sp, 224
    addi    a1, sp, 128
    addi    a2, sp, 32
    jal     ra, fe_mul          /* Mm*dX */
    addi    a0, sp, 224
    mv      a1, a0
    jal     ra, fe_dbl          /* 2*Mm*dX */
    addi    a0, sp, 224
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub          /* tbl_y2'[2] = Y2p */

    /* --- Phase 1b: 6x 2Y-CoZ ZADDU (i = 3..8) --- */
    addi    a3, sp, 224
    sw      a3, 160(sp)
.Lzaddu_c1:
    jal     ra, fwd_f1_f2       /* forward h2 -> C2 */

    addi    a0, sp, 32
    lw      a1, 160(sp)
    mv      a2, sp
    jal     ra, fe_sub          /* Rp = Pcy - Qy */
    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_sqr          /* Rp^2 */
    addi    a0, sp, 64
    jal     ra, push_f3         /* Rp^2 -> C0 */

    jal     ra, pop128_f1       /* D = W1 - W2 */
    addi    a0, sp, 64
    addi    a1, sp, 128
    mv      a2, sp
    jal     ra, fe_mul          /* T = Qy * D (saved in 64(sp)!) */
    mv      a0, sp
    addi    a1, sp, 64
    jal     ra, fe_dbl          /* Qy_new = 2*T -> 0(sp)! */

    jal     ra, pop128_f1       /* dW */
    lw      a0, 160(sp)
    addi    a0, a0, 32
    addi    a1, sp, 128
    addi    a2, sp, 32
    jal     ra, fe_mul          /* U = dW * Rp */
    lw      a0, 160(sp)
    addi    a0, a0, 32
    mv      a1, a0
    addi    a2, sp, 64
    jal     ra, fe_sub          /* U - T */
    lw      a0, 160(sp)
    addi    a0, a0, 32
    mv      a1, a0
    jal     ra, fe_dbl          /* Y3' = 2*(U - T) */

    lw      a3, 160(sp)
    addi    a3, a3, 32
    sw      a3, 160(sp)
    addi    a4, sp, 416
    bne     a3, a4, .Lzaddu_c1

    /* --- Phase 1c: Precomp 3-Core SafeGCD --- */
    jal     ra, safegcd_c1

    /* --- Phase 1d: Backward Affine Conv (i = 8 down to 2) + freeze tbl_y2'[i] --- */
    addi    a3, sp, 416
    sw      a3, 160(sp)
.Lconv_c1:
    jal     ra, pop128_f1       /* inv3 */
    lw      a0, 160(sp)
    mv      a1, a0
    addi    a2, sp, 128
    jal     ra, fe_mul
    lw      a0, 160(sp)
    mv      a1, a0
    jal     ra, fe_freeze
    lw      a3, 160(sp)
    addi    a3, a3, -32
    sw      a3, 160(sp)
    addi    a4, sp, 192
    bne     a3, a4, .Lconv_c1

    /* --- Phase 2: w=4 Signed Booth Main Loop --- */
    mv      a3, x17
    mv      x18, a3
    sw      a3, 168(sp)
    mv      a0, sp
    li      a1, 8
    jal     ra, zero_w
    lw      t0, 168(sp)
    mv      a0, sp
    addi    a1, sp, 192
    jal     ra, cmov8

    li      a3, 63
    sw      a3, 160(sp)
.Lwin_c1:
    c.nop
    c.nop
    li      a0, 4
    jal     ra, do_dbl_n_c1

    mv      a3, x17
    mv      s1, x17
    mv      x18, s1
    sw      a3, 168(sp)
    sw      s1, 172(sp)
    seqz    a3, s1
    neg     a3, a3
    sw      a3, 180(sp)

    /* CT scan tbl_y2'[1..8] -> qy' (96(sp)) using cmov8! */
    addi    a0, sp, 96
    li      a1, 8
    jal     ra, zero_w
    lw      s1, 172(sp)
    addi    s0, sp, 192
    li      gp, 1
.Lc1_ctscan:
    sub     t0, gp, s1
    seqz    t0, t0
    neg     t0, t0
    addi    a0, sp, 96
    mv      a1, s0
    jal     ra, cmov8
    addi    s0, s0, 32
    addi    gp, gp, 1
    li      a3, 9
    bne     gp, a3, .Lc1_ctscan

    addi    a0, sp, 96
    mv      a1, a0
    lw      a2, 168(sp)
    jal     ra, fe_cneg_p

    /* 3-Core 2Y-Jac MADD (8M+3S) on C1 */
    mv      a3, x17
    sw      a3, 176(sp)         /* zeroP_mask */

    addi    a0, sp, 96
    jal     ra, push_f2         /* qy' -> C2 */
    mv      a0, sp
    jal     ra, push_f2         /* Y1' -> C2 */

    jal     ra, pop32_f1        /* H <- C0 */
    jal     ra, fwd_f1_f2       /* forward H2 <- C0 -> C2! */

    jal     ra, pop128_f1       /* I <- C0 */
    addi    a0, sp, 64
    addi    a1, sp, 128
    addi    a2, sp, 32
    jal     ra, fe_mul          /* J = I*H */
    addi    a0, sp, 64
    jal     ra, push_f3         /* J -> C0 */

    addi    a0, sp, 64
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_mul          /* P2 = J*Y1' */

    jal     ra, pop128_f1       /* r <- C0 */
    jal     ra, pop32_f1        /* dV <- C0 */
    addi    a0, sp, 448
    addi    a1, sp, 32
    addi    a2, sp, 128
    jal     ra, fe_mul          /* P1 = dV*r */
    addi    a0, sp, 448
    mv      a1, a0
    addi    a2, sp, 64
    jal     ra, fe_sub          /* P1 - P2 */
    addi    a0, sp, 448
    mv      a1, a0
    jal     ra, fe_dbl          /* Y_out' = 2*(P1 - P2) */

    /* Merge zeroQ / zeroP into Y_out' (448(sp)) */
    addi    a0, sp, 448
    mv      a1, sp
    lw      t0, 180(sp)
    jal     ra, cmov8

    lw      t0, 176(sp)
    lw      a3, 180(sp)
    not     a3, a3
    and     t0, t0, a3
    addi    a0, sp, 448
    addi    a1, sp, 96
    jal     ra, cmov8

    lw      a3, 160(sp)
    beqz    a3, .Lc1_last_eq

    addi    a0, sp, 448
    mv      a1, sp
    jal     ra, copy8
    lw      a3, 160(sp)
    addi    a3, a3, -1
    sw      a3, 160(sp)
    j       .Lwin_c1

.Lc1_last_eq:
    mv      a3, x17
    sw      a3, 184(sp)
    addi    a0, sp, 448
    addi    a1, sp, 128
    jal     ra, copy8
    li      a0, 1
    jal     ra, do_dbl_n_c1
    lw      t0, 184(sp)
    not     t0, t0
    mv      a0, sp
    addi    a1, sp, 128
    jal     ra, cmov8

    /* --- Phase 3: Final 3-Core SafeGCD --- */
    jal     ra, safegcd_c1

.Lc1_done:
    j       .Lc1_done

    .section .rodata
    .balign 4
const_r2_mod_p:
    .word 0x00000003, 0x00000000, 0xffffffff, 0xfffffffb
    .word 0xfffffffe, 0xffffffff, 0xfffffffd, 0x00000004
