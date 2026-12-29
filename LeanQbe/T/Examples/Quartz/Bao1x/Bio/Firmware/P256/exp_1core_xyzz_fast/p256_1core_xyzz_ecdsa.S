/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) Spin-off E14 — Ultimate 1-Core Full ECDSA P-256 Sign
 *
 * Protocol (100% compatible with audit_suite & test_1core_ecdsa):
 *   Inputs:  k (8w LE), z (8w LE) <- FIFO0 (x16, chunked)
 *            d (8w LE)            <- FIFO1 (x17)
 *   Outputs: r (8w LE), s (8w LE) -> FIFO2 (x18)
 *            x31 cycles (1w)      -> FIFO3 (x19)
 *            trap (.hword 0x0000)
 *
 * Architecture:
 *   - 3-FIFO Zero-Stack Stash during Phase 1 & Phase 2:
 *       x17 = d[0..7] (race-free drain-then-push before x31!), x18 = z[0..7], x19 = k_orig[0..7]
 *       1-FIFO (x16) fe_mul uses 12 B stack and touches ZERO other FIFOs!
 *   - Odd-adjusted signed all-odd 2x4 comb (1,024 B table, hi-first then lo-second,
 *       mathematically proven 0 point-addition exceptions for ALL k in [1, N-1]!)
 *   - XYZZ 7M+2S Doubling (0 fe_halve!), 8M+2S Mixed Add (7M final step!)
 *   - Unified csub_M (fe_freeze + csub_n) & cneg_M (fe_cneg_p + cneg_n) using const_P + const_N!
 *   - All control slots <= 244(sp) (2B c.lwsp/c.swsp, 0 BUG2!); SafeGCD loop state in x16!
 *   - Phase 2A: 600-step SWAR CT SafeGCD mod P256_P + inline sparse e0 = 2^-344 mod P (0 B .rodata)
 *       -> 1-mul finalize x_affine = fe_freeze(X_mont * ZZ^-1) -> r = csub_n(x_affine)
 *   - Phase 2B: Shared 600-step SWAR CT SafeGCD mod P256_N -> k^-1 * R_n^2 mod N
 *   - Phase 3: 2x CIOS fe_mac_mod_n -> U = (z + r*d)*R_n^-1 mod N, s = k^-1*(z + r*d) mod N
 *
 * Peak stack = 288 B (276 B frame + 12 B fe_mul; Phase 3 shrinks to 168 B + 64 B = 232 B << 288 B!):
 *   Phase 1 (276 B frame):
 *       0..223(sp): X, Y, ZZ, ZZZ, T0, T1, T2 (7 slots)
 *     224(sp): j   228(sp): flags   232(sp): y2_ptr   236(sp): pt_ra   240(sp): start_cycle
 *     244..275(sp): B[0..7] (&B[6] = 268(sp), 268%32=12 -> 0 BUG2!)
 *   Phase 2 (same 276 B frame; SafeGCD uses 0..207(sp) + 244(sp)=mod_sel + x16 loop state!):
 *       0..207(sp): g[9], f[9], f_new[9], d_sg[8], e_sg[8], d_new[8], m
 *     208..239(sp): X_mont / r   240(sp): start_cycle   244(sp): mod_sel
 *   Phase 3 (sp += 108 -> 168 B frame + 64 B fe_mac_mod_n = 232 B!):
 *       0..31(sp): d   32..63(sp): z -> U   64..95(sp): k_inv_R2 (ZERO COPY!)
 *     100..131(sp): r (ZERO COPY!)   132..163(sp): s (CONTIGUOUS!)   start_cycle in x19!
 */

#if !defined(E14_MUL_SH_1X_J0) && !defined(E14_MUL_SH_2X_J0) && !defined(E14_MUL_SH_4X_NP) && !defined(E14_MUL_SH_4X) && !defined(E14_MUL_SEP_1X)
#define E14_MUL_SH_1X_J0
#define E14_INCLUDE_SUB2U
#endif

#define E14_NEED_MOD_N
#define E14_UNIFIED_MOD
#define NEED_CONST_P
#define NEED_CONST_N
#define NEED_CONST_KN_LO4
#define NEED_CONST_E0_N_R2
#define NEED_TABLE_2X4

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* ============================================================================
 * Signed 2x4 Comb Lookup: get_col(a0 = 1 for hi, 0 for lo)
 *   Reads B[0..7] at 244..275(sp), j at 224(sp) -> a4=x2_ptr, a5=neg, a3=skip_yz
 * ============================================================================ */
    .balign 4
get_col:
    .option rvc
    lw      a1, 224(sp)
    li      a3, 0
    slli    a4, a0, 2
    addi    a2, sp, 268         /* &B[6] = 244+24 (268%32=12 -> 0 BUG2!) */
    add     a2, a2, a4
    li      s0, 4
.Lgc_lp:
    lw      a5, 0(a2)
    srl     a5, a5, a1
    andi    a5, a5, 1
    slli    a3, a3, 1
    or      a3, a3, a5
    addi    a2, a2, -8
    addi    s0, s0, -1
    bnez    s0, .Lgc_lp
    srli    a5, a3, 3
    xori    a5, a5, 1
    neg     s0, a5
    xor     a3, a3, s0
    andi    a3, a3, 7
    slli    a3, a3, 6
    slli    a4, a0, 9
    .option norvc
    lui     a2, %hi(tbl_2x4_lo)
    addi    a2, a2, %lo(tbl_2x4_lo)
    .option rvc
    add     a4, a2, a4
    add     a4, a4, a3
    or      a3, a0, a1
    seqz    a3, a3
    ret

/* ============================================================================
 * XYZZ 7M+2S Doubling & 8M+2S Mixed Add (all spills <= 240(sp) -> 2B c.lwsp/c.swsp!)
 * ============================================================================ */
    .balign 4
xyzz_dbl:
    .option rvc
    sw      ra, 236(sp)
    addi    a0, sp, 128
    addi    a1, sp, 32
    mv      a2, a1
    jal     ra, fe_add
    addi    a0, sp, 160
    addi    a1, sp, 128
    jal     ra, fe_sqr
    addi    a0, sp, 128
    addi    a2, sp, 160
    jal     ra, fe_mul_ip
    addi    a0, sp, 96
    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    addi    a0, sp, 32
    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    addi    a0, sp, 128
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, fe_add
    addi    a0, sp, 192
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, fe_sub
    addi    a0, sp, 64
    addi    a2, sp, 160
    jal     ra, fe_mul_ip
    addi    a0, sp, 160
    mv      a2, sp
    jal     ra, fe_mul_ip
    mv      a0, sp
    addi    a1, sp, 192
    mv      a2, a1
    jal     ra, fe_add
    addi    a0, sp, 192
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_add
    addi    a0, sp, 128
    addi    a2, sp, 192
    jal     ra, fe_mul_ip
    mv      a0, sp
    addi    a1, sp, 128
    jal     ra, fe_sqr
    mv      a1, sp
    addi    a2, sp, 160
    jal     ra, fe_sub
    mv      a1, sp
    addi    a2, sp, 160
    jal     ra, fe_sub
    addi    a0, sp, 160
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub
    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    addi    a0, sp, 32
    addi    a1, sp, 160
    mv      a2, a0
    jal     ra, fe_sub
    lw      ra, 236(sp)
    ret

xyzz_madd:
    .option rvc
    sw      ra, 236(sp)
    jal     ra, get_col
    addi    a2, a4, 32
    sw      a2, 232(sp)
    slli    a3, a3, 1
    or      a3, a3, a5
    sw      a3, 228(sp)

    addi    a0, sp, 128
    addi    a1, sp, 64
    mv      a2, a4
    jal     ra, fe_mul
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub
    addi    a0, sp, 160
    lw      a1, 232(sp)
    lw      a2, 228(sp)
    andi    a2, a2, 1
    jal     ra, fe_cneg_p
    addi    a0, sp, 160
    addi    a2, sp, 96
    jal     ra, fe_mul_ip
    mv      a1, a0
    addi    a2, sp, 32
    jal     ra, fe_sub
    addi    a0, sp, 192
    addi    a1, sp, 128
    jal     ra, fe_sqr
    addi    a0, sp, 128
    addi    a2, sp, 192
    jal     ra, fe_mul_ip
    addi    a0, sp, 64
    addi    a2, sp, 192
    jal     ra, fe_mul_ip
    addi    a0, sp, 192
    mv      a2, sp
    jal     ra, fe_mul_ip
    mv      a0, sp
    addi    a1, sp, 160
    jal     ra, fe_sqr
#ifdef E14_INCLUDE_SUB2U
    mv      a1, a0
    addi    a2, sp, 128
    addi    a3, sp, 192
    jal     ra, fe_sub_2u
#else
    mv      a1, a0
    addi    a2, sp, 128
    jal     ra, fe_sub
    mv      a1, a0
    addi    a2, sp, 192
    jal     ra, fe_sub
    mv      a1, a0
    addi    a2, sp, 192
    jal     ra, fe_sub
#endif

    lw      a3, 228(sp)
    srli    a3, a3, 1
    bnez    a3, .Lmadd_ret
    addi    a0, sp, 96
    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    addi    a0, sp, 192
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub
    addi    a0, sp, 160
    addi    a2, sp, 192
    jal     ra, fe_mul_ip
    addi    a0, sp, 32
    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    addi    a1, sp, 160
    mv      a2, a0
    jal     ra, fe_sub
.Lmadd_ret:
    lw      ra, 236(sp)
    ret

copy_w8:
    .option rvc
    li      a2, 8
copy_w:
    lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, copy_w
    ret

zero_w8:
    .option rvc
    li      a2, 8
    li      a3, 0
1:  sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    ret

/* === Hot Field Ops + Unified csub_M/cneg_M right beside point ops & main === */
#define E14_FIELD_ONLY
#include "p256_e14_core.inc"
#undef E14_FIELD_ONLY

/* ============================================================================
 * Shared 600-Step SafeGCD Driver (a0 = mod_sel: 0=P, 1=N; returns a5 = f_sign!)
 *   Stashes [ra, iter, q, r_sg, n_fg, f_sign] (<= 6 words) in x16 (100% FREE during SafeGCD!)
 *   Leaves x16 100% EMPTY on return! Uses ONLY 244(sp) for mod_sel (2B c.lwsp/c.swsp!)
 * ============================================================================ */
    .balign 4
sg_update_de_sel:
    .option rvc
    lw      a3, 244(sp)
    bnez    a3, sg_update_de_n
    j       sg_update_de_p

run_safegcd:
    .option rvc
    sw      a0, 244(sp)         /* 2B: mod_sel */
    mv      x16, ra             /* [ra] */
    sw      zero, 32(sp)
    sw      zero, 68(sp)
    addi    a0, sp, 108
    jal     ra, zero_w8
    li      a3, -1
    sw      a3, 204(sp)
    li      a3, 20
    mv      x16, a3             /* [ra, iter=20] */

.Lsg_lp:
    lw      a0, 204(sp)
    lw      a1, 36(sp)
    lw      a2, 0(sp)
    jal     ra, divsteps_n
    sw      a0, 204(sp)
    mv      x16, t0             /* [ra, iter, q, r_sg] */
    mv      x16, t1
    mv      a4, x16             /* ra */
    mv      a3, x16             /* iter */
    addi    a3, a3, -1
    srli    t1, a3, 1
    addi    t1, t1, 3
    li      t0, 8
    blt     t1, t0, 1f
    li      t1, 8
1:  mv      x16, a4             /* [q, r_sg, ra, iter, n_fg] */
    mv      x16, a3
    mv      x16, t1

    addi    a0, sp, 72
    jal     ra, sg_update_fg
    mv      x16, a5             /* [q, r_sg, ra, iter, n_fg, f_sign] (6w <= 8!) */

    addi    a0, sp, 172
    jal     ra, sg_update_de_sel

    mv      s0, x16             /* q */
    mv      s1, x16             /* r_sg */
    mv      a4, x16             /* ra */
    mv      a3, x16             /* iter */
    mv      t1, x16             /* n_fg */
    mv      a5, x16             /* f_sign (x16 NOW EMPTY!) */
    beqz    a3, .Lsg_done

    mv      x16, t1             /* push n_fg FIRST so pop gets n_fg directly! */
    mv      x16, a4             /* [n_fg, ra, iter] */
    mv      x16, a3
    mv      a0, sp
    jal     ra, sg_update_fg

    addi    a0, sp, 140
    jal     ra, sg_update_de_sel

    mv      a2, x16             /* pop n_fg directly! ([ra, iter] remains in x16!) */
    addi    a2, a2, 1
    addi    a0, sp, 36
    addi    a1, sp, 72
    jal     ra, copy_w

    addi    a0, sp, 108
    addi    a1, sp, 172
    jal     ra, copy_w8
    j       .Lsg_lp

.Lsg_done:
    mv      ra, a4
    ret

/* ============================================================================
 * Main (276 B frame + 12 B fe_mul = 288 B peak stack!)
 * ============================================================================ */
    .balign 4
#ifdef E14_PAD_MAIN
    .rept E14_PAD_MAIN
    c.nop
    .endr
#endif
main:
    .option rvc
    addi    sp, sp, -276        /* -276 = 0xEEC (bits[4:0]=12 != 20 -> 0 BUG2!) */

    /* 1. Pop k (8w) <- x16 -> 0..31(sp) AND stash k_orig -> x19 (0 B stack!) */
    mv      a0, sp
    li      a1, 8
1:  mv      a3, x16
    sw      a3, 0(a0)
    mv      x19, a3
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    /* 2. Stream z (8w) <- x16 -> x18 AND drain d (8w) <- x17 -> 32..63(sp) (race-free!) */
    addi    a0, sp, 32
    li      a1, 8
1:  mv      a3, x16
    mv      x18, a3
    mv      a4, x17
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    /* Stash d (8w) 32..63(sp) -> x17 AFTER all 8 host writes drained, then sample x31! */
    addi    a0, sp, 32
    li      a1, 8
1:  lw      a4, 0(a0)
    mv      x17, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    mv      a3, x31
    sw      a3, 240(sp)         /* 2B c.swsp: start_cycle */

    /* 3. Odd-adjust k' = (k odd)?k:(N-k) -> 244..275(sp) using cneg_n! */
    lw      a3, 0(sp)
    andi    a3, a3, 1
    addi    s1, a3, -1
    addi    a0, sp, 244
    mv      a1, sp
    jal     ra, cneg_n

    /* B = (k' >> 1) | 2^255 -> 244..275(sp) (244+28 = 272 -> 0 BUG2!) */
    addi    a0, sp, 272
    li      a4, 1
    li      a1, 8
.Lshr_b:
    lw      a3, 0(a0)
    slli    a4, a4, 31
    srli    a5, a3, 1
    or      a5, a5, a4
    sw      a5, 0(a0)
    mv      a4, a3
    addi    a0, a0, -4
    addi    a1, a1, -1
    bnez    a1, .Lshr_b

    /* 4. Phase 1: 2x4 Comb Init at j = 31 */
    li      a3, 31
    sw      a3, 224(sp)
    li      a0, 1
    jal     ra, get_col
    mv      a0, sp
    mv      a1, a4
    li      a2, 16
    jal     ra, copy_w
    addi    a0, sp, 64
    li      a5, 0
    li      a3, 1
    sw      a3,  0(a0)
    sw      a5,  4(a0)
    sw      a5,  8(a0)
    li      a3, -1
    sw      a3, 12(a0)
    sw      a3, 16(a0)
    sw      a3, 20(a0)
    li      a3, -2
    sw      a3, 24(a0)
    sw      a5, 28(a0)
    addi    a1, sp, 64
    addi    a0, sp, 96
    jal     ra, copy_w8
    li      a0, 0
    jal     ra, xyzz_madd

.Lcomb_lp:
    lw      a3, 224(sp)
    beqz    a3, .Lcomb_done
    addi    a3, a3, -1
    sw      a3, 224(sp)
    jal     ra, xyzz_dbl
    li      a0, 1
    jal     ra, xyzz_madd
    li      a0, 0
    jal     ra, xyzz_madd
    j       .Lcomb_lp

.Lcomb_done:
    /* === Phase 2A: 600-step SafeGCD mod P256_P === */
    addi    a0, sp, 208
    mv      a1, sp
    jal     ra, copy_w8         /* save X_mont -> 208(sp) */

    mv      a0, sp
    addi    a1, sp, 64
    jal     ra, fe_freeze       /* g = freeze(ZZ_mont) */

    addi    a0, sp, 36
    .option norvc
    lui     a1, %hi(const_P)
    addi    a1, a1, %lo(const_P)
    .option rvc
    jal     ra, copy_w8

    /* Inline sparse e0 = 2^-344 mod P -> 140(sp) */
    addi    a1, sp, 140
    li      a3, 256
    slli    a4, a3, 2
    sw      a4, 12(a1)
    sw      a3, 16(a1)
    neg     a5, a4
    sw      a5, 20(a1)
    add     a5, a3, a4
    sw      a5,  4(a1)
    sw      a5, 24(a1)
    neg     a5, a5
    sw      a5,  8(a1)
    slli    a3, a3, 1
    addi    a4, a3, -1
    sw      a4,  0(a1)
    neg     a4, a3
    addi    a4, a4, -1
    sw      a4, 28(a1)

    li      a0, 0
    jal     ra, run_safegcd
    sw      a5, 244(sp)

    addi    a0, sp, 172
    mv      a1, a0
    jal     ra, fe_freeze
    lw      a2, 244(sp)
    srli    a2, a2, 31
    mv      a1, a0
    jal     ra, fe_cneg_p       /* 172(sp) = ZZ^-1 mod P */

    addi    a0, sp, 208
    addi    a2, sp, 172
    jal     ra, fe_mul_ip
    mv      a1, a0
    jal     ra, fe_freeze
    mv      a1, a0
    li      a4, 0
    jal     ra, csub_n          /* 208..239(sp) = canonical r! */

    /* === Phase 2B: 600-step SafeGCD mod P256_N === */
    mv      a0, sp
    li      a1, 8
1:  mv      a3, x19             /* pop k_orig -> x19 EMPTY! */
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    addi    a0, sp, 36
    .option norvc
    lui     a1, %hi(const_N)
    addi    a1, a1, %lo(const_N)
    .option rvc
    jal     ra, copy_w8

    addi    a0, sp, 140
    .option norvc
    lui     a1, %hi(const_e0_n_r2)
    addi    a1, a1, %lo(const_e0_n_r2)
    .option rvc
    jal     ra, copy_w8

    li      a0, 1
    jal     ra, run_safegcd
    sw      a5, 244(sp)

    addi    a0, sp, 172
    mv      a1, a0
    li      a4, 0
    jal     ra, csub_n
    lw      s1, 244(sp)
    srai    s1, s1, 31
    mv      a1, a0
    jal     ra, cneg_n          /* 172..203(sp) = k_inv_R2! */

    /* === Phase 3: Stash start_cycle in x19 (EMPTY!), shrink sp += 108 -> 168 B frame ===
     *   0..31(sp): d   32..63(sp): z -> U   64..95(sp): k_inv_R2 (ZERO COPY!)
     *   100..131(sp): r (ZERO COPY!)   132..163(sp): s (CONTIGUOUS!) */
    lw      a3, 240(sp)
    mv      x19, a3
    addi    sp, sp, 108
    mv      a0, sp
    li      a1, 8
1:  mv      a3, x17             /* pop d (x17 EMPTY!) */
    sw      a3, 0(a0)
    mv      a3, x18             /* pop z (x18 EMPTY!) */
    sw      a3, 32(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    addi    a0, sp, 32          /* U -> 32(sp) */
    addi    a1, sp, 100         /* r */
    mv      a2, sp              /* d */
    addi    a3, sp, 32          /* z */
    jal     ra, fe_mac_mod_n

    addi    a0, sp, 132         /* s -> 132(sp) (CONTIGUOUS AFTER r AT 100(sp)!) */
    addi    a1, sp, 64          /* k_inv_R2 */
    addi    a2, sp, 32          /* U */
    li      a3, 0
    jal     ra, fe_mac_mod_n

    mv      a3, x31
    mv      a4, x19
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    /* Single contiguous 16-word push (r, s) -> x18, then x31 -> x19! */
    addi    a0, sp, 100
    li      a1, 16
1:  lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    mv      x19, a3

    addi    sp, sp, 168         /* 168%32=8 -> 0 BUG2! */
    .hword  0x0000

/* === Cold SafeGCD + Mod-N AFTER main === */
#define E14_SAFEGCD_ONLY
#include "p256_e14_core.inc"
#undef E14_SAFEGCD_ONLY

#include "p256_e14_tables.inc"
