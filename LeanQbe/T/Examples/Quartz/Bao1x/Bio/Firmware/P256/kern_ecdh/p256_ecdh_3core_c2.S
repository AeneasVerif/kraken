/*
 * Core 2 (3-Core 2Y-Scaled Jacobian + 2Y-CoZ w=4 NIST P-256 ECDH, Lazy-Mont + FE_SQR_COMPACT 2,525 cyc!):
 *   Z/Zsq owner + h[3..8] owner + SafeGCD (d, e) owner + OVERLAPPED Zsq_out = Z_out^2 (ZERO Zsq_0 pre-step!)
 *
 * Permanent Unidirectional SPSC FIFOs (after Event bit 0):
 *   F0 (x16): C2 -> C0 (write ONLY)
 *   F2 (x18): C1 -> C2 (read ONLY)
 *
 * Stack Map (448 B frame + 80 B fe_mul = 528 B peak stack):
 *   0..31:    Z (precomp: Z_cur; safegcd: d[0..7])
 *   32..63:   Zsq (ALWAYS holds Z^2 on entry to do_dbl_n_c2!; safegcd: e[0..7])
 *   64..95:   T1 (z1_3 / s2 / A; safegcd: d_new[0..7])
 *   96..127:  T2 (r2 / Y' / qy' / H2 / X_in / freeze_tmp)
 *   128..159: vars (128=win/ptr, 132=cnt, 136=zeroP, 140=zeroQ, 144=eq, 148=ra_save, 152=rem, 156=e0_ptr)
 *   160..351: Precomp: h[3..8] (192 B); Main: 160=Zsq_orig (32 B), 192=Zsq_out (32 B)!
 *   352..383: r_buf (32 B)
 *   384..415: Z_out_buf (32 B)
 *   416..447: Z_saved (32 B)
 */

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#define FE_MUL_COMPACT
#define FE_SQR_COMPACT
#define FE_NO_HALVE
#define FE_NO_ADD
#define FE_INCLUDE_FREEZE
#define FE_INCLUDE_CNEG
#include "exp_lazy_mont/p256_field_lazy.inc"

#define NEED_ZERO_W
#define NEED_IS_ZERO_MASK
#include "p256_ecdh_3core_helpers.inc"

    .option rvc
    .balign 4
copy8:
    li      a2, 8
    j       copy_w
cmov8:
    li      a2, 8
    j       cmov_w

/* Compact sg_update_de_p (~148 B) */
    .balign 4
sg_update_de_p:
    li      t0, 0
    li      t1, 8
    mv      t2, a0
.Ldem8_3c2:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    addi    a1, a1, 4
    sltu    a3, a5, a3
    add     a5, a5, t0
    addi    a2, a2, 4
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     gp, gp, tp
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    sw      a5, 0(t2)
    addi    t2, t2, 4
    addi    t1, t1, -1
    bnez    t1, .Ldem8_3c2
    li      x27, 2
.Ldep_fold_3c2:
    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    li      t1, 0
    li      t2, 0
    mv      a1, a0
.Ldep_lp_3c2:
    srai    a2, t1, 31
    lw      a3, 0(a1)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, a2, a4
    beqz    t2, .Ldep_addq_3c2
    li      a2, 7
    beq     t2, a2, .Ldep_addq_3c2
    li      a2, 3
    beq     t2, a2, .Ldep_subq_3c2
    li      a2, 6
    bne     t2, a2, .Ldep_st_3c2
.Ldep_subq_3c2:
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     t1, t1, tp
    add     t1, t1, a4
    j       .Ldep_st_3c2
.Ldep_addq_3c2:
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, t1, gp
    add     t1, t1, a4
.Ldep_st_3c2:
    sw      a3, 0(a1)
    addi    a1, a1, 4
    addi    t2, t2, 1
    li      a2, 8
    bne     t2, a2, .Ldep_lp_3c2
    mv      t0, t1
    addi    x27, x27, -1
    bnez    x27, .Ldep_fold_3c2
    ret

    .balign 4
push_f0:
    FIFO_PUSH8 x16, a0
    ret
    .balign 4
pop_f2:
    FIFO_POP8 x18, a0
    ret

/* Fast Zero-Stall 3-Core Pipelined 2Y-Jac Doubling on C2 (ONLY M1 + S1! Pushes Zsq_0..Zsq_N -> F0!) */
    .balign 4
do_dbl_n_c2:
    c.nop
    sw      ra, 148(sp)
    sw      a0, 132(sp)
.Ldbl_c2_lp:
    addi    a0, sp, 32
    jal     ra, push_f0         /* Zsq -> C0 immediately (already ready!) */
    addi    a0, sp, 96
    jal     ra, pop_f2          /* Y' <- C1 */
    mv      a0, sp
    addi    a1, sp, 96
    mv      a2, sp
    jal     ra, fe_mul          /* Z_next = Y' * Z */
    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, fe_sqr          /* Zsq_next = Z_next^2 */

    lw      a3, 132(sp)
    addi    a3, a3, -1
    sw      a3, 132(sp)
    bnez    a3, .Ldbl_c2_lp
    addi    a0, sp, 32
    jal     ra, push_f0         /* Zsq_N -> C0 for MADD! */
    lw      ra, 148(sp)
    ret

/* 3-Core Pipelined SafeGCD (d, e owner on C2) */
    .balign 4
safegcd_c2:
    c.nop
    c.nop
    c.nop
    sw      ra, 148(sp)
    sw      a0, 156(sp)
    mv      a0, sp
    mv      a1, sp
    jal     ra, fe_freeze
    mv      a0, sp
    jal     ra, push_f0

    mv      a0, sp
    li      a1, 8
    jal     ra, zero_w
    lw      a0, 156(sp)
    addi    a1, sp, 32
    jal     ra, copy8

    li      a3, 20
    sw      a3, 152(sp)
    .balign 4
.Lsg_c2_lp:
    mv      s0, x18
    mv      s1, x18
    addi    a0, sp, 64
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, sg_update_de_p

    lw      a3, 152(sp)
    addi    a3, a3, -1
    sw      a3, 152(sp)
    beqz    a3, .Lsg_c2_fin

    mv      s0, x18
    mv      s1, x18
    addi    a0, sp, 32
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, sg_update_de_p

    addi    a0, sp, 64
    mv      a1, sp
    jal     ra, copy8
    j       .Lsg_c2_lp

.Lsg_c2_fin:
    mv      a3, x18
    srli    a3, a3, 31
    sw      a3, 152(sp)

    addi    a0, sp, 64
    mv      a1, a0
    jal     ra, fe_freeze

    mv      a0, sp
    addi    a1, sp, 64
    lw      a2, 152(sp)
    jal     ra, fe_cneg_p

    lw      ra, 148(sp)
    ret

/* ============================================================================
 * Main Core 2 Entry
 * ============================================================================ */
    .balign 4
main:
    addi    sp, sp, -448

    li      a0, 1
    mv      x27, a0
    mv      a0, x30

    /* --- Phase 1a: 2Y-CoZ DBLU(P) on C2: pop Z_cur = 2*Py_m <- F2 -> 0(sp) --- */
    mv      a0, sp
    jal     ra, pop_f2

    /* --- Phase 1b: 6x 2Y-CoZ ZADDU (i = 3..8) --- */
    addi    a3, sp, 160
    sw      a3, 128(sp)
.Lzaddu_c2:
    lw      a0, 128(sp)
    jal     ra, pop_f2          /* h2 */
    mv      a0, sp
    mv      a1, sp
    lw      a2, 128(sp)
    jal     ra, fe_mul

    lw      a3, 128(sp)
    addi    a3, a3, 32
    sw      a3, 128(sp)
    addi    a4, sp, 352
    bne     a3, a4, .Lzaddu_c2

    /* --- Phase 1c: Precomp 3-Core SafeGCD (e0 = 2^-88) --- */
    la      a0, const_e0_mont
    jal     ra, safegcd_c2

    /* --- Phase 1d: Backward Affine Conv (i = 8 down to 2) --- */
    addi    a3, sp, 320
    sw      a3, 128(sp)
    li      a3, 7
    sw      a3, 132(sp)
.Lconv_c2:
    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, fe_sqr
    addi    a0, sp, 32
    jal     ra, push_f0         /* inv2 -> C0 */

    addi    a0, sp, 64
    addi    a1, sp, 32
    mv      a2, sp
    jal     ra, fe_mul
    addi    a0, sp, 64
    jal     ra, push_f0         /* inv3 -> C0 */

    lw      a3, 132(sp)
    addi    a3, a3, -1
    sw      a3, 132(sp)
    beqz    a3, .Lconv_c2_done

    mv      a0, sp
    mv      a1, sp
    lw      a2, 128(sp)
    jal     ra, fe_mul
    lw      a3, 128(sp)
    addi    a3, a3, -32
    sw      a3, 128(sp)
    j       .Lconv_c2
.Lconv_c2_done:

    /* --- Phase 2: w=4 Signed Booth Main Loop (init BOTH Z AND Zsq = R_MOD_P & mask!) --- */
    mv      a3, x18
    sw      a3, 136(sp)
    mv      a0, sp
    li      a1, 16
    jal     ra, zero_w          /* Z=0, Zsq=0 */
    lw      t0, 136(sp)
    mv      a0, sp
    la      a1, const_r_mod_p
    jal     ra, cmov8
    lw      t0, 136(sp)
    addi    a0, sp, 32
    la      a1, const_r_mod_p
    jal     ra, cmov8

    li      a3, 63
    sw      a3, 128(sp)
.Lwin_c2:
    c.nop
    li      a0, 4
    jal     ra, do_dbl_n_c2

    /* Save Zsq_orig -> 160(sp) (dead h[3]!) */
    addi    a0, sp, 32
    addi    a1, sp, 160
    jal     ra, copy8

    /* Pop mag <- F2 -> zeroQ; freeze Z -> is_zero_mask -> push zeroP -> F0! */
    mv      a3, x18
    seqz    a3, a3
    neg     a3, a3
    sw      a3, 140(sp)

    addi    a0, sp, 96
    mv      a1, sp
    jal     ra, fe_freeze
    addi    a0, sp, 96
    jal     ra, is_zero_mask
    sw      a0, 136(sp)
    mv      x16, a0

    /* 3-Core 2Y-Jac MADD (8M+3S) on C2 + OVERLAPPED Zsq_out = Z_out^2! */
    addi    a0, sp, 64
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul          /* Z1^3 */

    addi    a0, sp, 96
    jal     ra, pop_f2          /* qy' <- C1 */
    addi    a0, sp, 64
    addi    a1, sp, 96
    addi    a2, sp, 64
    jal     ra, fe_mul          /* S2' */

    addi    a0, sp, 96
    jal     ra, pop_f2          /* Y1' <- C1 */
    addi    a0, sp, 352
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, fe_sub          /* r = S2' - Y1' */
    addi    a0, sp, 352
    jal     ra, push_f0         /* r -> C0 */

    addi    a0, sp, 96
    addi    a1, sp, 352
    jal     ra, fe_sqr          /* r2 */
    addi    a0, sp, 96
    jal     ra, push_f0         /* r2 -> C0 */

    addi    a0, sp, 96
    jal     ra, pop_f2          /* H2 <- C1 */
    addi    a0, sp, 384
    addi    a1, sp, 96
    mv      a2, sp
    jal     ra, fe_mul          /* Z_out = H2 * Z1 */

    /* OVERLAPPED Zsq_out = Z_out^2 -> 192(sp) (hides behind C0 X_out + C1 Y_out'!) */
    addi    a0, sp, 192
    addi    a1, sp, 384
    jal     ra, fe_sqr

    /* On last window (128(sp) == 0), freeze Z_out & r BEFORE is_zero_mask! */
    lw      a3, 128(sp)
    bnez    a3, .Lc2_merge
    addi    a0, sp, 96
    addi    a1, sp, 384
    jal     ra, fe_freeze
    addi    a0, sp, 96
    jal     ra, is_zero_mask
    sw      a0, 144(sp)
    addi    a0, sp, 96
    addi    a1, sp, 352
    jal     ra, fe_freeze
    addi    a0, sp, 96
    jal     ra, is_zero_mask
    lw      s0, 144(sp)
    and     s0, s0, a0
    lw      a3, 136(sp)
    lw      a4, 140(sp)
    or      a3, a3, a4
    not     a3, a3
    and     s0, s0, a3
    sw      s0, 144(sp)
    mv      x16, s0

.Lc2_merge:
    /* CT zeroQ / zeroP merge on BOTH Z_out (384) AND Zsq_out (192)! */
    lw      t0, 140(sp)
    addi    a0, sp, 384
    mv      a1, sp
    jal     ra, cmov8
    lw      t0, 140(sp)
    addi    a0, sp, 192
    addi    a1, sp, 160         /* Zsq_orig */
    jal     ra, cmov8

    lw      t0, 136(sp)
    lw      a3, 140(sp)
    not     a3, a3
    and     t0, t0, a3
    sw      t0, 152(sp)         /* temp save sel_Q */
    addi    a0, sp, 384
    la      a1, const_r_mod_p
    jal     ra, cmov8
    lw      t0, 152(sp)
    addi    a0, sp, 192
    la      a1, const_r_mod_p
    jal     ra, cmov8

    lw      a3, 128(sp)
    beqz    a3, .Lc2_last_eq

    addi    a0, sp, 384
    mv      a1, sp
    jal     ra, copy8
    addi    a0, sp, 192
    addi    a1, sp, 32          /* Zsq = Zsq_out (READY for next do_dbl_n_c2!) */
    jal     ra, copy8
    lw      a3, 128(sp)
    addi    a3, a3, -1
    sw      a3, 128(sp)
    j       .Lwin_c2

.Lc2_last_eq:
    addi    a0, sp, 384
    addi    a1, sp, 416
    jal     ra, copy8
    /* Restore Zsq = Zsq_orig (160 -> 32) BEFORE do_dbl_n_c2(1) on R_orig (0(sp) is already Z_orig!) */
    addi    a0, sp, 160
    addi    a1, sp, 32
    jal     ra, copy8
    li      a0, 1
    jal     ra, do_dbl_n_c2
    lw      t0, 144(sp)
    not     t0, t0
    mv      a0, sp
    addi    a1, sp, 416
    jal     ra, cmov8

    /* --- Phase 3: Final 3-Core SafeGCD (e0 = 2^-216) -> d_fin in 0(sp) --- */
    la      a0, const_e0_fin
    jal     ra, safegcd_c2

    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, fe_sqr
    addi    a0, sp, 32
    jal     ra, push_f0         /* z_inv2 -> C0 */

.Lc2_done:
    j       .Lc2_done
    c.nop
    c.nop

    .section .rodata
    .balign 4
const_r_mod_p:
    .word 0x00000001, 0x00000000, 0x00000000, 0xffffffff
    .word 0xffffffff, 0xffffffff, 0xfffffffe, 0x00000000
const_e0_mont:
    .word 0x00000100, 0x00000000, 0x00000000, 0x00000100
    .word 0xffffff00, 0x000000ff, 0x00000000, 0x00000000
const_e0_fin:
    .word 0xffffff00, 0x000000ff, 0x00000300, 0xffffff00
    .word 0x000000ff, 0x00000200, 0xfffffe00, 0x000001ff
