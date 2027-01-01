/*
 * Core 0 (3-Core 2Y-Scaled Jacobian + 2Y-CoZ w=4 NIST P-256 ECDH, Lazy-Mont + FE_SQR_COMPACT 2,525 cyc!):
 *   X-coordinate owner + Booth recoder + SafeGCD (f, g) owner + 2x-unrolled fe_mul!
 *
 * Permanent Unidirectional SPSC FIFOs (after Event bit 0):
 *   F0 (x16): C2 -> C0 (read ONLY)
 *   F1 (x17): C0 -> C1 (write ONLY)
 *   F2 (x18): C1 -> C2 (untouched by C0 until final shared_x -> host!)
 *   F3 (x19): C1 -> C0 (read ONLY; final x31 -> host after C0 pushes shared_x!)
 *
 * Stack Map (480 B frame + 80 B fe_mul = 560 B peak stack):
 *   0..31:    X (precomp: Qx=1P_coz; safegcd: f[0..8] at 0..35)
 *   32..63:   A / T0 (safegcd: g[0..8] at 36..71)
 *   64..95:   A2 / T1 (safegcd: f_new[0..8] at 72..107)
 *   96..127:  DX / X_out (safegcd: 108=u, 112=v, 116=q, 120=r, 124=n_u)
 *   128..159: qx / T2 (dX / H2)
 *   160..191: k (32 B; win0/final safegcd: saved X_out / X_final!)
 *   192..223: vars (192=start_cyc, 196=win/ptr, 200=cnt, 204=zeroP, 208=zeroQ, 212=eq, 216=ra_save, 220=rem)
 *   224..479: tbl_x[1..8] (8 x 32 B = 256 B)
 */

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#define FE_NO_MUL
#define FE_SQR_COMPACT
#define FE_NO_HALVE
#define FE_INCLUDE_FREEZE
#include "exp_lazy_mont/p256_field_lazy.inc"

#define NEED_ZERO_W
#define NEED_SG_UPDATE_FG
#include "p256_ecdh_3core_helpers.inc"

    .balign 4
fe_dbl:
    mv      a2, a1
    j       fe_add
copy8:
    li      a2, 8
    j       copy_w
cmov8:
    li      a2, 8
    j       cmov_w

/* Fast 0-mis32 single-loop 2x-unrolled 4-limb fe_mul (Pass 1 skips zero_w + lw/add via bltz a0! ~3,680 cyc!) */
.macro C0_WMAC ai, w_dst, c_in, c_out
    .option norvc
    mul     a3, \ai, x27
    mulhu   \c_out, \ai, x27
    .option rvc
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    .option rvc
    add     \c_out, \c_out, a5
    add     \c_out, \c_out, a3
.endm

.macro C0_STEP b_off, sp_off, w0, w1, w2, w3
    .option norvc
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    bltz    a0, 11f             /* Pass 1: a0 in {-4..-1} < 0 -> skip lw/add (ZERO zero_w!) */
    lw      a4, \sp_off(a1)
    add     a3, a3, a4
    sltu    a5, a3, a4
    .option rvc
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    .option norvc
    sltu    a4, a3, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a4
    j       12f
    .balign 4
11: .option rvc
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    .option norvc
    sltu    a4, a3, \w0
    add     ra, ra, a4
    .balign 4
12: C0_WMAC s1, \w1, ra, a4
    C0_WMAC gp, \w2, a4, ra
    C0_WMAC tp, \w3, ra, \w0
.endm

    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
    sw      a1, 72(sp)
    mv      a0, a1
    mv      a1, sp
    li      t2, -4              /* pass 1 count = -4..-1 (bltz -> skip lw/add!); pass 2 = 4..1! */
    .balign 4
.Lc0m_pass:
    .option norvc
    lw      s0,  0(a0)
    lw      s1,  4(a0)
    lw      gp,  8(a0)
    lw      tp, 12(a0)
    .option rvc
    mv      a0, t2
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    .balign 4
.Lc0m_2x:
    C0_STEP 0, 0, t0, t1, t2, x26
    C0_STEP 4, 4, t1, t2, x26, t0
    .option rvc
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    addi    a2, a2, 8
    addi    a1, a1, 8
    bgez    a0, 1f
    addi    a0, a0, 1
    bnez    a0, .Lc0m_2x
    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)
    lw      a0, 72(sp)
    addi    a0, a0, 16
    .option norvc
    addi    a2, a2, -32
    addi    a1, sp, 16
    .option rvc
    li      t2, 4               /* pass 2: a0 = 4, 3, 2, 1 >= 0! */
    j       .Lc0m_pass
1:  addi    a0, a0, -1
    bnez    a0, .Lc0m_2x
    sw      t0, 48(sp)
    sw      t1, 52(sp)
    sw      t2, 56(sp)
    mv      t2, x26
    .option norvc
    j       .Lmont_red8_lazy
    .option rvc

    .balign 4
pop32_f0:
    addi    a0, sp, 32
pop_f0:
    li      a3, 8
1:  mv      a4, x16
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    ret
    .balign 4
push128_f1:
    addi    a0, sp, 128
    j       push_f1
push32_f1:
    addi    a0, sp, 32
    j       push_f1
push64_f1:
    addi    a0, sp, 64
push_f1:
    li      a3, 8
1:  lw      a4, 0(a0)
    mv      x17, a4
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    ret
    .balign 4
pop128_f3:
    addi    a0, sp, 128
pop_f3:
    li      a3, 8
1:  mv      a4, x19
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    ret
    .balign 4
fwd_f0_f1:
    li      a2, 8
1:  mv      a3, x16
    mv      x17, a3
    addi    a2, a2, -1
    bnez    a2, 1b
    ret

/* Shared A = (0(sp) + 128(sp)) * 3*(0(sp) - 128(sp)) -> 32(sp) -> push F1 (used by BOTH DBLU & do_dbl_n_c0!) */
    .balign 4
calc_A_c0:
    c.nop
    sw      ra, 216(sp)
    addi    a0, sp, 64
    mv      a1, sp
    addi    a2, sp, 128
    jal     ra, fe_add          /* X + Zsq */
    addi    a0, sp, 96
    mv      a1, sp
    addi    a2, sp, 128
    jal     ra, fe_sub          /* X - Zsq */
    addi    a0, sp, 32
    addi    a1, sp, 96
    jal     ra, fe_dbl          /* 2*(X - Zsq) */
    addi    a0, sp, 96
    addi    a1, sp, 32
    addi    a2, sp, 96
    jal     ra, fe_add          /* 3*(X - Zsq) */
    addi    a0, sp, 32
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, fe_mul          /* A */
    jal     ra, push32_f1       /* A -> C1 */
    lw      ra, 216(sp)
    ret

/* Fast Zero-Stall 3-Core Pipelined 2Y-Jac Doubling on C0 (M2 + S4 + M3 -> ~11.8k cyc/DBL!) */
    .balign 4
do_dbl_n_c0:
    sw      ra, 220(sp)
    sw      a0, 200(sp)
.Ldbl_c0_lp:
    addi    a0, sp, 128
    jal     ra, pop_f0          /* Zsq <- C2 (already precomputed!) */
    jal     ra, calc_A_c0       /* A -> 32(sp) & F1 (C1) */
    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_sqr          /* A2 = A^2 */
    jal     ra, pop128_f3       /* D <- C1 (already ready!) */
    addi    a0, sp, 96
    addi    a1, sp, 128
    mv      a2, sp
    jal     ra, fe_mul          /* DX = D*X */
    addi    a0, sp, 128
    addi    a1, sp, 96
    jal     ra, fe_dbl
    mv      a0, sp
    addi    a1, sp, 64
    addi    a2, sp, 128
    jal     ra, fe_sub          /* X_next = A2 - 2*DX */
    addi    a0, sp, 128
    addi    a1, sp, 96
    mv      a2, sp
    jal     ra, fe_sub          /* dX = DX - X_next */
    jal     ra, push128_f1      /* dX -> C1 */

    lw      a3, 200(sp)
    addi    a3, a3, -1
    sw      a3, 200(sp)
    bnez    a3, .Ldbl_c0_lp
    lw      ra, 220(sp)
    ret

/* 3-Core Pipelined SafeGCD (f, g owner on C0; uses 0..127(sp)) */
    .balign 4
safegcd_c0:
    sw      ra, 216(sp)
    addi    a0, sp, 36
    jal     ra, pop_f0
    sw      zero, 68(sp)
    mv      a0, sp
    li      a1, 9
    jal     ra, zero_w
    li      a3, -1
    sw      a3, 0(sp)
    sw      a3, 4(sp)
    sw      a3, 8(sp)
    li      a4, 1
    sw      a4, 24(sp)
    sw      a3, 28(sp)

    lw      a3, 36(sp)
    mv      x17, a3

    li      a3, 20
    sw      a3, 220(sp)
    .balign 4
.Lsg_c0_lp:
    mv      s0, x19
    mv      s1, x19
    lw      t0, 220(sp)
    addi    t0, t0, -1
    sw      t0, 220(sp)
    beqz    t0, .Lsg_c0_last

    mv      a3, x19
    mv      a4, x19
    sw      a3, 116(sp)
    sw      a4, 120(sp)

    li      t1, 8
    addi    a0, sp, 72
    jal     ra, sg_fg_0_36

    li      t1, 8
    lw      s0, 116(sp)
    lw      s1, 120(sp)
    addi    a0, sp, 36
    jal     ra, sg_fg_0_36

    lw      a3, 72(sp)          /* f0' -> C1 */
    mv      x17, a3
    lw      a3, 36(sp)          /* g0' -> C1 */
    mv      x17, a3

    addi    a0, sp, 72
    mv      a1, sp
    li      a2, 9
    jal     ra, copy_w
    j       .Lsg_c0_lp

.Lsg_c0_last:
    li      t1, 2
    addi    a0, sp, 72
    jal     ra, sg_fg_0_36
    mv      x17, a5
    lw      ra, 216(sp)
    ret

    .balign 4
sg_fg_0_36:
    mv      a1, sp
    addi    a2, sp, 36
    j       sg_update_fg
zero8:
    li      a1, 8
    j       zero_w

/* ============================================================================
 * Main Core 0 Entry
 * ============================================================================ */
    .balign 4
main:
    addi    sp, sp, -480

    /* Phase 0: Pop k <- F0 -> 160(sp), Px <- F1 -> 224(sp), Py <- F2 -> 0(sp) */
    addi    a0, sp, 160
    jal     ra, pop_f0
    addi    a0, sp, 224
    li      a3, 8
1:  mv      a4, x17
    sw      a4, 0(a0)
    mv      a4, x18
    sw      a4, -224(a0)
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b

    mv      a3, x31
    sw      a3, 192(sp)
    li      a3, 1
    mv      x28, a3             /* ONLY mv x28 in entire 3-core kernel! */

    mv      a0, sp
    jal     ra, push_f1         /* forward Py -> C1 */

    addi    a0, sp, 224
    mv      a1, a0
    la      a2, const_r2_mod_p
    jal     ra, fe_mul

    /* --- Phase 1a: 2Y-CoZ DBLU(P) on C0: reuses calc_A_c0(Px, R) -> Mm in 32(sp) & F1! --- */
    addi    a0, sp, 224
    mv      a1, sp
    jal     ra, copy8
    la      a0, const_r_mod_p
    addi    a1, sp, 128
    jal     ra, copy8
    jal     ra, calc_A_c0       /* Mm = (Px+R)*3*(Px-R) -> 32(sp) & F1! */

    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_sqr          /* Mm^2 */

    jal     ra, pop128_f3       /* D2 <- C1 */
    mv      a0, sp
    addi    a1, sp, 128
    addi    a2, sp, 224
    jal     ra, fe_mul          /* Xp = D2*Px */

    addi    a0, sp, 96
    mv      a1, sp
    jal     ra, fe_dbl
    addi    a0, sp, 256
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, fe_sub          /* tbl_x[2] = X2 */
    addi    a0, sp, 96
    mv      a1, sp
    addi    a2, sp, 256
    jal     ra, fe_sub
    addi    a0, sp, 96
    jal     ra, push_f1         /* dX -> C1 */

    /* --- Phase 1b: 6x 2Y-CoZ ZADDU (i = 3..8, h2 = 2*(Pcx - Qx)!) --- */
    addi    a3, sp, 256
    sw      a3, 196(sp)
.Lzaddu_c0:
    c.nop
    c.nop
    c.nop
    addi    a0, sp, 32
    lw      a1, 196(sp)
    mv      a2, sp
    jal     ra, fe_sub          /* h */
    addi    a0, sp, 32
    mv      a1, a0
    jal     ra, fe_dbl          /* h2 = 2*h! */
    jal     ra, push32_f1       /* h2 -> C1 -> C2 */

    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_sqr          /* C = h2^2 */
    addi    a0, sp, 96
    lw      a1, 196(sp)
    addi    a2, sp, 64
    jal     ra, fe_mul          /* W1 = Pcx*C */
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, fe_mul          /* W2 = Qx*C (new Qx) */
    addi    a0, sp, 128
    addi    a1, sp, 96
    mv      a2, sp
    jal     ra, fe_sub          /* D = W1 - W2 */
    jal     ra, push128_f1      /* D -> C1 */

    addi    a0, sp, 64
    jal     ra, pop_f3          /* Rp^2 <- C1 */
    addi    a0, sp, 64
    mv      a1, a0
    addi    a2, sp, 96
    jal     ra, fe_sub
    lw      a0, 196(sp)
    addi    a0, a0, 32
    addi    a1, sp, 64
    mv      a2, sp
    jal     ra, fe_sub          /* X3 = Rp^2 - W1 - W2 */
    addi    a0, sp, 128
    mv      a1, sp
    lw      a2, 196(sp)
    addi    a2, a2, 32
    jal     ra, fe_sub          /* dW = W2 - X3 */
    jal     ra, push128_f1      /* dW -> C1 */

    lw      a3, 196(sp)
    addi    a3, a3, 32
    sw      a3, 196(sp)
    addi    a4, sp, 448
    bne     a3, a4, .Lzaddu_c0

    /* --- Phase 1c: Precomp 3-Core SafeGCD --- */
    jal     ra, safegcd_c0

    /* --- Phase 1d: Backward Affine Conv (i = 8 down to 2) --- */
    addi    a3, sp, 448
    sw      a3, 196(sp)
.Lconv_c0:
    jal     ra, pop32_f0        /* inv2 */
    jal     ra, fwd_f0_f1       /* forward inv3 -> C1 */
    lw      a0, 196(sp)
    mv      a1, a0
    addi    a2, sp, 32
    jal     ra, fe_mul

    lw      a3, 196(sp)
    addi    a3, a3, -32
    sw      a3, 196(sp)
    addi    a4, sp, 224
    bne     a3, a4, .Lconv_c0

    /* --- Phase 2: w=4 Signed Booth Main Loop --- */
    mv      a0, sp
    jal     ra, zero8
    lw      t0, 188(sp)
    srai    t0, t0, 31
    mv      x17, t0
    mv      a0, sp
    addi    a1, sp, 224
    jal     ra, cmov8

    li      a3, 63
    sw      a3, 196(sp)
.Lwin_c0:
    li      a0, 4
    jal     ra, do_dbl_n_c0

    /* Compact 5-bit Booth w=4 extract (saves -24B!) */
    lw      a0, 196(sp)
    slli    a0, a0, 2
    addi    a0, a0, -1
    bgez    a0, 1f
    lw      t0, 160(sp)
    slli    t0, t0, 1
    j       2f
1:  srli    a4, a0, 5
    andi    a5, a0, 31
    slli    a4, a4, 2
    addi    a2, sp, 160
    add     a4, a2, a4
    lw      t0, 0(a4)
    srl     t0, t0, a5
    li      a3, 27
    ble     a5, a3, 2f
    lw      t1, 4(a4)
    li      a3, 32
    sub     a3, a3, a5
    sll     t1, t1, a3
    or      t0, t0, t1
2:  andi    t0, t0, 31
    srli    a4, t0, 4
    neg     s0, a4
    li      a5, 31
    sub     a5, a5, t0
    xor     a5, a5, t0
    and     a5, a5, s0
    xor     t0, t0, a5
    addi    t0, t0, 1
    srli    s1, t0, 1           /* mag in 0..8 */
    mv      x17, a4
    mv      x17, s1
    seqz    a3, s1
    neg     a3, a3
    sw      a3, 208(sp)

    /* CT table scan tbl_x[1..8] -> qx (128(sp)) using cmov8! */
    addi    a0, sp, 128
    jal     ra, zero8
    addi    s0, sp, 224
    li      gp, 1
.Lc0_ctscan:
    sub     t0, gp, s1
    seqz    t0, t0
    neg     t0, t0
    addi    a0, sp, 128
    mv      a1, s0
    jal     ra, cmov8
    addi    s0, s0, 32
    addi    gp, gp, 1
    li      a3, 9
    bne     gp, a3, .Lc0_ctscan

    /* 3-Core 2Y-Jac MADD (8M+3S) on C0 */
    jal     ra, pop32_f0        /* Zsq */
    mv      a3, x16             /* zeroP_mask */
    sw      a3, 204(sp)
    mv      x17, a3             /* zeroP_mask -> C1 */

    addi    a0, sp, 64
    addi    a1, sp, 128
    addi    a2, sp, 32
    jal     ra, fe_mul          /* U2 */
    addi    a0, sp, 64
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub          /* H */
    jal     ra, push64_f1       /* H -> C1 */
    addi    a0, sp, 64
    mv      a1, a0
    jal     ra, fe_dbl          /* H2 = 2*H */
    jal     ra, push64_f1       /* H2 -> C1 -> C2 */

    addi    a0, sp, 32
    addi    a1, sp, 64
    jal     ra, fe_sqr          /* I = H2^2 */
    jal     ra, push32_f1       /* I -> C1 */

    addi    a0, sp, 32
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul          /* V = X1*I */

    addi    a0, sp, 64
    jal     ra, pop_f3          /* J = H*I <- C1 */

    jal     ra, fwd_f0_f1       /* forward r <- F0 -> F1 */

    addi    a0, sp, 96
    jal     ra, pop_f0          /* r2 <- F0 */
    addi    a0, sp, 96
    mv      a1, a0
    addi    a2, sp, 64
    jal     ra, fe_sub          /* r2 - J */
    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_dbl          /* 2*V */
    addi    a0, sp, 96
    mv      a1, a0
    addi    a2, sp, 64
    jal     ra, fe_sub          /* X_out = r2 - J - 2*V */

    addi    a0, sp, 64
    addi    a1, sp, 32
    addi    a2, sp, 96
    jal     ra, fe_sub          /* dV = V - X_out */
    jal     ra, push64_f1       /* dV -> C1 */

    /* Merge zeroQ / zeroP into X_out (96(sp)) */
    addi    a0, sp, 96
    mv      a1, sp
    lw      t0, 208(sp)
    jal     ra, cmov8

    lw      t0, 204(sp)
    lw      a3, 208(sp)
    not     a3, a3
    and     t0, t0, a3
    addi    a0, sp, 96
    addi    a1, sp, 128
    jal     ra, cmov8

    lw      a3, 196(sp)
    beqz    a3, .Lc0_last_eq

    addi    a0, sp, 96
    mv      a1, sp
    jal     ra, copy8
    lw      a3, 196(sp)
    addi    a3, a3, -1
    sw      a3, 196(sp)
    j       .Lwin_c0

.Lc0_last_eq:
    mv      a3, x16
    sw      a3, 212(sp)
    mv      x17, a3
    addi    a0, sp, 96
    addi    a1, sp, 160
    jal     ra, copy8
    li      a0, 1
    jal     ra, do_dbl_n_c0
    jal     ra, pop32_f0        /* drain Zsq_1 from do_dbl_n_c2 */

    lw      t0, 212(sp)
    not     t0, t0
    mv      a0, sp
    addi    a1, sp, 160
    jal     ra, cmov8

    /* --- Phase 3: Final 3-Core SafeGCD (e0 = 2^-216) + canonical fe_freeze -> host! --- */
    mv      a0, sp
    addi    a1, sp, 160
    jal     ra, copy8

    jal     ra, safegcd_c0

    jal     ra, pop32_f0
    mv      a0, sp
    addi    a1, sp, 160
    addi    a2, sp, 32
    jal     ra, fe_mul
    mv      a0, sp
    mv      a1, sp
    jal     ra, fe_freeze

    mv      a0, sp
    li      a3, 8
1:  lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b

    mv      a3, x31
    lw      a4, 192(sp)
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2
    mv      x19, a3
    .hword  0x0000

    .section .rodata
    .balign 4
const_r_mod_p:
    .word 0x00000001, 0x00000000, 0x00000000, 0xffffffff
    .word 0xffffffff, 0xffffffff, 0xfffffffe, 0x00000000
const_r2_mod_p:
    .word 0x00000003, 0x00000000, 0xffffffff, 0xfffffffb
    .word 0xfffffffe, 0xffffffff, 0xfffffffd, 0x00000004
