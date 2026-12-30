/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) Spin-off E14 — Ultimate 1-Core P-256 k*G -> x_affine
 *
 * Protocol:
 *   Input:   k (8w LE, 1 <= k < N) <- FIFO0 (x16)
 *   Outputs: x_affine (8w LE, canonical [0, P)) -> FIFO2 (x18)
 *            x31 cycles (1w)                    -> FIFO3 (x19)
 *            trap (.hword 0x0000)
 *
 * Geometries (hi-first then lo-second, proven 0 point-addition exceptions for ALL k in [1, N-1]!):
 *   - USE_TABLE_54  : 1,536 B signed (5+4) comb (d=29, 28 DBL + 57 MADD = 815/819 muls!)
 *   - USE_TABLE_2X4 : 1,024 B signed (2x4) comb (d=32, 31 DBL + 63 MADD = 902/906 muls!)
 *
 * Stack layout (264 B peak stack; fe_mul uses 0 B stack via x16+x18; x19=start_cycle; x17=pt/sg scratch):
 *   Phase 1 (264 B):
 *       0..223(sp): X, Y, ZZ, ZZZ, T0, T1, T2 (7 slots)
 *     224(sp): j (2B c.lwsp/c.swsp!)   228..263(sp): B[0..8] (&B[6]=252(sp) -> 2B c.addi4spn!)
 *   Phase 2 (208 B = sp+56; X_mont stashed in x18, loop state in x17):
 *       0..35(sp): g[0..8]   36..71(sp): f[0..8]   72..107(sp): f_new[0..8]
 *     108..139(sp): d[0..7] 140..171(sp): e[0..7] 172..203(sp): d_new[0..7]  204(sp): m
 */

#if !defined(USE_TABLE_54) && !defined(USE_TABLE_2X4)
#define USE_TABLE_2X4
#endif

#if !defined(E14_MUL_SH_4X) && !defined(E14_MUL_SH_4X_NP) && !defined(E14_MUL_SH_2X_J0) && !defined(E14_MUL_SH_1X_J0) && !defined(E14_MUL_SEP_1X) && !defined(E14_MUL_SEP_4X_NP) && !defined(E14_MUL_SEP_4X)
#define E14_MUL_SH_4X
#endif
#if defined(USE_TABLE_2X4) && !defined(E14_FAST_SUB) && !defined(E14_SUB_2X) && !defined(E14_COMPACT_SUB)
#define E14_FAST_SUB
#endif
#ifndef E14_PAD_MAIN
#define E14_PAD_MAIN 2
#endif

#define E14_MUL_USE_X18
#define NEED_CONST_N
#ifdef E14_UNIFIED_MOD
#define NEED_CONST_P
#endif

#if defined(USE_TABLE_54)
#define NEED_TABLE_54
#define COMB_D_MAX 28
#elif defined(USE_TABLE_2X4)
#define NEED_TABLE_2X4
#define COMB_D_MAX 31
#endif

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* ============================================================================
 * Ultra-Compact Signed Comb Column Lookup: get_col(a0 = 1 for hi, 0 for lo)
 *   Reads j at 224(sp), B at 228(sp) -> a4 = x2_ptr, a5 = neg in {0,1}, a3 = skip_yz
 * ============================================================================ */
    .balign 4
get_col:
    .option rvc
    lw      a1, 224(sp)         /* 2B c.lwsp: j */
    li      a3, 0
#if defined(USE_TABLE_54)
    .option norvc
    lui     t1, %hi(offs_54)
    addi    t1, t1, %lo(offs_54)
    .option rvc
    addi    s0, a0, 4           /* w = 4 (lo) or 5 (hi) */
    beqz    a0, 1f
    addi    t1, t1, 4
1:  addi    a5, sp, 228         /* 2B c.addi4spn: &B[0] (228%32=4 -> 0 BUG2!) */
.Lgc_lp:
    lbu     a2, 0(t1)
    addi    t1, t1, 1
    add     a2, a2, a1
    srli    a4, a2, 5
    slli    a4, a4, 2
    add     a4, a5, a4
    lw      a4, 0(a4)
    srl     a4, a4, a2
    andi    a4, a4, 1
    slli    a3, a3, 1
    or      a3, a3, a4
    addi    s0, s0, -1
    bnez    s0, .Lgc_lp
    addi    s1, a0, 3           /* w - 1 = 3 or 4 */
    srl     a5, a3, s1
    xori    a5, a5, 1
    neg     s0, a5
    xor     a3, a3, s0
    slli    s0, a0, 3
    ori     s0, s0, 7           /* 7 (lo) or 15 (hi)! */
    and     a3, a3, s0
    slli    a3, a3, 6
    slli    a4, a0, 9
    .option norvc
    lui     a2, %hi(tbl_54_lo)
    addi    a2, a2, %lo(tbl_54_lo)
    .option rvc
#elif defined(USE_TABLE_2X4)
    slli    a4, a0, 2
    addi    a2, sp, 252         /* 2B c.addi4spn: &B[6] = 228+24 (0 BUG2!) */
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
#endif
    add     a4, a2, a4
    add     a4, a4, a3
    or      a3, a0, a1
    seqz    a3, a3
    ret

/* ============================================================================
 * Zero-Overhead XYZZ 7M+2S Doubling & 8M+2S Mixed Addition (0 stack via x17!)
 * ============================================================================ */
    .balign 4
xyzz_dbl:
    .option rvc
    mv      x17, ra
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
    mv      ra, x17
    ret

xyzz_madd:
    .option rvc
    mv      t0, ra
    jal     ra, get_col
    addi    a2, a4, 32
    mv      x17, a2
    mv      x17, a5
    mv      x17, a3
    mv      x17, t0

    addi    a0, sp, 128
    addi    a1, sp, 64
    mv      a2, a4
    jal     ra, fe_mul
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub
    addi    a0, sp, 160
    mv      a1, x17
    mv      a2, x17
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

    mv      a3, x17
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
    mv      ra, x17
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

push8_x18:
    .option rvc
    li      s1, 8
1:  lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, 1b
    ret

/* === Hot Field Ops right beside point ops & main === */
#define E14_FIELD_ONLY
#include "p256_e14_core.inc"
#undef E14_FIELD_ONLY

/* ============================================================================
 * Main (264 B peak stack -> shrinks to 208 B during SafeGCD)
 * ============================================================================ */
    .balign 4
#ifdef E14_PAD_MAIN
    .rept E14_PAD_MAIN
    c.nop
    .endr
#endif
main:
    .option rvc
#if defined(USE_TABLE_2X4)
    addi    sp, sp, -260        /* -260 = 0xEFC (bits[4:0]=28 -> 0 BUG2!) */
#else
    addi    sp, sp, -264
#endif

    /* Pop k[0], sample start x31 -> x19, odd-adjust k' -> 228..259(sp) */
    mv      a3, x16
    mv      x19, x31
    andi    a4, a3, 1
    addi    s1, a4, -1
    .option norvc
    lui     a2, %hi(const_N)
    addi    a2, a2, %lo(const_N)
    .option rvc
    addi    a0, sp, 228
    li      t0, 0
    li      a1, 8
    j       .Lodd_first
.Lodd_l:
    mv      a3, x16
.Lodd_first:
    lw      a5, 0(a2)
    addi    a2, a2, 4
    sltu    s0, a5, t0
    sub     a5, a5, t0
    sltu    t0, a5, a3
    sub     a5, a5, a3
    add     t0, t0, s0
    xor     a5, a5, a3
    and     a5, a5, s1
    xor     a5, a3, a5
    sw      a5, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lodd_l

    /* B = k' >> 1 -> 228..259(sp), plus top sentinel bit! (a0 is already sp+260 -> a0-4 = 256!) */
    addi    a0, a0, -4
#if defined(USE_TABLE_2X4)
    li      a4, 1
#else
    li      a4, 0
#endif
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
#if defined(USE_TABLE_54)
    li      a3, 16
    sw      a3, 260(sp)
#endif

    /* Phase 1: j = COMB_D_MAX Step-0 */
    li      a3, COMB_D_MAX
    sw      a3, 224(sp)
#ifdef NO_XYZZ_MMADD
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
#else
    li      a0, 1
    jal     ra, get_col
    mv      x17, a4
    li      a0, 0
    jal     ra, get_col
    mv      a2, x17
    mv      a1, a4
    addi    a3, a4, 32
    mv      x17, a3
    mv      x17, a5
    addi    a3, a2, 32
    mv      x17, a3
    mv      x17, a2
    mv      x17, a3

    addi    a0, sp, 128
    jal     ra, fe_sub
    addi    a0, sp, 160
    mv      a1, x17
    mv      a2, x17
    jal     ra, fe_cneg_p
    addi    a0, sp, 160
    mv      a1, a0
    mv      a2, x17
    jal     ra, fe_sub
    addi    a0, sp, 64
    addi    a1, sp, 128
    jal     ra, fe_sqr
    addi    a0, sp, 96
    addi    a1, sp, 128
    addi    a2, sp, 64
    jal     ra, fe_mul
    addi    a0, sp, 192
    addi    a1, sp, 64
    mv      a2, x17
    jal     ra, fe_mul
    mv      a0, sp
    addi    a1, sp, 160
    jal     ra, fe_sqr
#ifdef E14_INCLUDE_SUB2U
    mv      a1, a0
    addi    a2, sp, 96
    addi    a3, sp, 192
    jal     ra, fe_sub_2u
#else
    mv      a1, a0
    addi    a2, sp, 96
    jal     ra, fe_sub
    mv      a1, a0
    addi    a2, sp, 192
    jal     ra, fe_sub
    mv      a1, a0
    addi    a2, sp, 192
    jal     ra, fe_sub
#endif
    addi    a0, sp, 192
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub
    addi    a0, sp, 160
    addi    a2, sp, 192
    jal     ra, fe_mul_ip
    addi    a0, sp, 32
    addi    a1, sp, 96
    mv      a2, x17
    jal     ra, fe_mul
    addi    a1, sp, 160
    mv      a2, a0
    jal     ra, fe_sub
#endif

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
    /* === Phase 2: 600-step SafeGCD mod P256_P (shrink sp -> 208 B frame!) === */
    mv      a0, sp
    jal     ra, push8_x18       /* stash X_mont in x18 */

#if defined(USE_TABLE_2X4)
    addi    a0, sp, 28
    addi    a0, a0, 24          /* sp+52 without 52%32=20 BUG2! */
    addi    a1, sp, 64
    jal     ra, fe_freeze
    addi    sp, sp, 28
    addi    sp, sp, 24          /* 260 -> 208 B frame! */
#else
    addi    a0, sp, 56
    addi    a1, sp, 64
    jal     ra, fe_freeze
    addi    sp, sp, 56
#endif
    sw      zero, 32(sp)

    /* f = P256_P at 36..71(sp) */
#ifdef E14_UNIFIED_MOD
    addi    a0, sp, 36
    .option norvc
    lui     a1, %hi(const_P)
    addi    a1, a1, %lo(const_P)
    .option rvc
    jal     ra, copy_w8
    sw      zero, 68(sp)
#else
    addi    a0, sp, 36
    li      a5, 0
    li      a3, -1
    sw      a3,  0(a0)
    sw      a3,  4(a0)
    sw      a3,  8(a0)
    sw      a5, 12(a0)
    sw      a5, 16(a0)
    sw      a5, 20(a0)
    li      a4, 1
    sw      a4, 24(a0)
    sw      a3, 28(a0)
    sw      a5, 32(a0)
#endif

    /* d = 0 at 108..139(sp) */
    addi    a0, sp, 108
    li      a5, 0
    li      a2, 8
1:  sw      a5, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b

    /* Inline sparse e0 = 2^-344 mod P = [511, 1280, -1280, 1024, 256, -1024, 1280, -513] */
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

    li      a3, -1
    sw      a3, 204(sp)
    li      a3, 20
    mv      x17, a3

    .balign 4
.Lsg_loop:
    lw      a0, 204(sp)
    lw      a1, 36(sp)
    lw      a2, 0(sp)
    jal     ra, divsteps_n
    sw      a0, 204(sp)
    mv      x17, t0
    mv      x17, t1
    mv      a3, x17
    addi    a3, a3, -1
    mv      x17, a3
    srli    a5, a3, 1
    addi    a5, a5, 3
    li      a4, 8
    blt     a5, a4, 1f
    li      a5, 8
1:  mv      t1, a5
    mv      x17, t1

    addi    a0, sp, 72
    jal     ra, sg_update_fg
    mv      x17, a5

    addi    a0, sp, 172
    jal     ra, sg_update_de_p

    mv      s0, x17
    mv      s1, x17
    mv      a3, x17
    mv      t1, x17
    mv      a5, x17
    beqz    a3, .Lsg_done

    mv      x17, t1             /* push n_fg FIRST so pop directly gets n_fg! */
    mv      x17, a3             /* push iter SECOND */
    mv      a0, sp
    jal     ra, sg_update_fg

    addi    a0, sp, 140
    jal     ra, sg_update_de_p

    addi    a0, sp, 36
    addi    a1, sp, 72
    mv      a2, x17             /* pop n_fg directly! (iter remains in x17!) */
    addi    a2, a2, 1
    jal     ra, copy_w

    addi    a0, sp, 108
    addi    a1, sp, 172
    jal     ra, copy_w8
    j       .Lsg_loop

.Lsg_done:
    mv      x17, a5
    addi    a0, sp, 172
    mv      a1, a0
    jal     ra, fe_freeze
    mv      a2, x17
    srli    a2, a2, 31
    mv      a1, a0
    jal     ra, fe_cneg_p

    mv      a0, sp
    li      a1, 8
1:  mv      a3, x18
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    mv      a0, sp
    addi    a2, sp, 172
    jal     ra, fe_mul_ip
    mv      a1, a0
    jal     ra, fe_freeze

    mv      a3, x31
    mv      a4, x19
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    mv      a0, sp
    jal     ra, push8_x18
    mv      x19, a3

    addi    sp, sp, 208
    .hword  0x0000

/* === Cold SafeGCD AFTER main === */
#define E14_SAFEGCD_ONLY
#include "p256_e14_core.inc"
#undef E14_SAFEGCD_ONLY

#ifdef USE_TABLE_54
    .section .rodata
    .balign 4
offs_54:
    .byte   203, 116, 58, 0,  232, 174, 145, 87, 29
#endif

#include "p256_e14_tables.inc"
