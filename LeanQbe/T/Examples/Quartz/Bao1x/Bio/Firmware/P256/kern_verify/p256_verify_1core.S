/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) 1-Core P-256 ECDSA Verification (B4-Opt)
 *   - Inputs on FIFO0 (x16): s (8w), r (8w), z (8w), Qx (8w), Qy (8w) = 40 words
 *   - Outputs: FIFO2 (x18) = 1 (VALID) or 0 (INVALID); FIFO3 (x19) = x31 compute cycles
 *   - B4-Opt Architecture (~1.7x speedup over v1!):
 *     1. A1 Lazy [0, 2^256) field library (exp_lazy_mont/p256_field_lazy.inc):
 *        0-mis32 FE_MUL_COMPACT (3,520 cyc!), FAST register fe_add (430 cyc!),
 *        compact lazy fe_sub (~420 cyc avg via const_one_p == Delta!), fe_halve, fe_freeze!
 *     2. Variable-time BEEU s^-1 mod N + fast CIOS fe_mul_mod_n (11k cyc/mul -> u1, u2)!
 *     3. Zero-stack x21/x22/x23 micro-op VM + Joye-Yen bitwise NAF + Shamir's trick (all mixed-affine!).
 *     4. BoringSSL cmp_x_coordinate (ZERO Z^-1 inversion, canonical fe_freeze before compare!).
 */

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1               /* sp = 4096 */
    j       main

#define FE_MUL_COMPACT
#define FE_NO_SQR
#define FE_NO_ADDSUB_BASE
#define FE_NO_HALVE
#include "exp_lazy_mont/p256_field_lazy.inc"
    .option rvc

/* ============================================================================
 * Compact Shared Helpers + Lazy fe_sub + fe_halve + fe_freeze
 * ============================================================================ */
copy_w:
    lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, copy_w
    ret

zero_w:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, zero_w
    ret

is_zero8:
    li      a3, 0
    li      a2, 8
1:  lw      a4, 0(a0)
    or      a3, a3, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a3
    ret

is_one8:
    lw      a3, 0(a0)
    addi    a3, a3, -1
    addi    a0, a0, 4
    li      a2, 7
1:  lw      a4, 0(a0)
    or      a3, a3, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a3
    ret

eq8:
    li      a3, 0
    li      a2, 8
1:  lw      a4, 0(a0)
    lw      a5, 0(a1)
    xor     a4, a4, a5
    or      a3, a3, a4
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a3
    ret

lt8:
    li      t0, 0
    li      a2, 8
1:  lw      a3, 0(a0)
    lw      a4, 0(a1)
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    add     t0, t0, a5
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    mv      a0, t0
    ret

add8:
    li      t0, 0
    li      a5, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    add     a4, a4, t0
    sltu    s0, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a0, t0
    ret

sub8:
    li      t0, 0
    li      a5, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    s0, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a0, t0
    ret

shr1_8:
    li      s1, 28
1:  add     a5, a0, s1
    lw      a3, 0(a5)
    andi    a4, a3, 1
    srli    a3, a3, 1
    slli    a1, a1, 31
    or      a3, a3, a1
    sw      a3, 0(a5)
    mv      a1, a4
    addi    s1, s1, -4
    bgez    s1, 1b
    ret

fe_add:
    mv      x26, ra
    mv      t2, a0
    jal     ra, add8
1:  beqz    a0, 2f
    mv      a0, t2
    mv      a1, t2
    la      a2, const_one_p
    jal     ra, add8
    j       1b
2:  mv      a0, t2
    jr      x26

fe_sub:
    mv      x26, ra
    mv      t2, a0
    jal     ra, sub8
1:  beqz    a0, 2f
    mv      a0, t2
    mv      a1, t2
    la      a2, const_one_p
    jal     ra, sub8
    j       1b
2:  mv      a0, t2
    jr      x26

fe_halve:
    c.nop
    mv      x26, ra
    mv      t2, a0
    li      a2, 8
    jal     ra, copy_w
    lw      a3, 0(t2)
    andi    a3, a3, 1
    li      a1, 0
    beqz    a3, 1f
    mv      a0, t2
    mv      a1, t2
    la      a2, const_P
    jal     ra, add8
    mv      a1, a0
1:  mv      a0, t2
    jal     ra, shr1_8
    mv      a0, t2
    jr      x26

fe_freeze:
    mv      x26, ra
    mv      t2, a0
    la      a1, const_P
    jal     ra, lt8
    bnez    a0, 1f
    mv      a0, t2
    mv      a1, t2
    la      a2, const_P
    jal     ra, sub8
1:  mv      a0, t2
    jr      x26

/* ============================================================================
 * Compact Variable-Time BEEU mod N + Fast CIOS fe_mul_mod_n
 * ============================================================================ */
    .balign 4
halve_pair:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
.Lhp_lp:
    lw      a0, 4(sp)
    lw      a3, 0(a0)
    andi    a3, a3, 1
    bnez    a3, .Lhp_ret
    li      a1, 0
    jal     ra, shr1_8
    lw      a0, 8(sp)
    lw      a3, 0(a0)
    andi    a3, a3, 1
    li      a1, 0
    beqz    a3, 1f
    mv      a1, a0
    la      a2, const_N
    jal     ra, add8
    mv      a1, a0
    lw      a0, 8(sp)
1:  jal     ra, shr1_8
    j       .Lhp_lp
.Lhp_ret:
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

    .balign 4
beeu_inv_n:
    c.nop
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    li      a2, 8
    jal     ra, copy_w          /* u = s */
    lw      a0, 4(sp)
    addi    a0, a0, 32
    la      a1, const_N
    li      a2, 8
    jal     ra, copy_w          /* v = N */
    lw      a0, 4(sp)
    addi    a0, a0, 64
    li      a1, 16
    jal     ra, zero_w
    lw      a0, 4(sp)
    li      a3, 1
    sw      a3, 64(a0)          /* x1 = 1, x2 = 0 */
.Lbe_lp:
    lw      a0, 4(sp)
    jal     ra, is_one8
    bnez    a0, .Lbe_ret
    lw      a0, 4(sp)
    addi    a0, a0, 32
    jal     ra, is_one8
    bnez    a0, .Lbe_copy_x2
    lw      a0, 4(sp)
    addi    a1, a0, 64
    jal     ra, halve_pair
    lw      a0, 4(sp)
    addi    a1, a0, 96
    addi    a0, a0, 32
    jal     ra, halve_pair
    lw      a0, 4(sp)
    addi    a1, a0, 32
    jal     ra, lt8
    lw      a3, 4(sp)
    beqz    a0, 1f
    addi    a0, a3, 32
    mv      a2, a3
    j       2f
1:  mv      a0, a3
    addi    a2, a3, 32
2:  sw      a0, 8(sp)
    sw      a2, 12(sp)
    mv      a1, a0
    jal     ra, sub8
    lw      a0, 8(sp)
    addi    a0, a0, 64
    mv      a1, a0
    lw      a2, 12(sp)
    addi    a2, a2, 64
    jal     ra, sub8
    beqz    a0, .Lbe_lp
    lw      a0, 8(sp)
    addi    a0, a0, 64
    mv      a1, a0
    la      a2, const_N
    jal     ra, add8
    j       .Lbe_lp
.Lbe_copy_x2:
    lw      a3, 4(sp)
    addi    a0, a3, 64
    addi    a1, a3, 96
    li      a2, 8
    jal     ra, copy_w
.Lbe_ret:
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

    .balign 4
fe_mul_mod_n:
    addi    sp, sp, -64
    sw      ra, 56(sp)
    sw      a0, 40(sp)
    sw      a2, 44(sp)
    la      a3, const_N
    sw      a3, 48(sp)
    .option norvc
    lui     a3, 0xee00c
    addi    a3, a3, -0x3b1
    .option rvc
    sw      a3, 36(sp)
    mv      a0, sp
    li      a3, 9
1:  sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a3, a3, -1
    bnez    a3, 1b
    li      x26, 8
.Lmn_out:
    lw      s0, 0(a1)
    lw      a2, 44(sp)
    mv      a0, sp
    li      t0, 0
    li      x27, 8
.Lmn_mb:
    lw      a3, 0(a2)
    mul     a4, s0, a3
    mulhu   a5, s0, a3
    lw      gp, 0(a0)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 0(a0)
    add     t0, a5, tp
    add     t0, t0, a3
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    x27, x27, -1
    bnez    x27, .Lmn_mb
    lw      gp, 32(sp)
    add     gp, gp, t0
    sltu    t2, gp, t0
    sw      gp, 32(sp)
    lw      a3, 0(sp)
    lw      a4, 36(sp)
    mul     s0, a3, a4
    lw      a2, 48(sp)
    lw      a3, 0(a2)
    mul     a4, s0, a3
    mulhu   t0, s0, a3
    lw      gp, 0(sp)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     t0, t0, tp
    mv      a0, sp
    addi    a2, a2, 4
    li      x27, 7
.Lmn_rn:
    lw      a3, 0(a2)
    mul     a4, s0, a3
    mulhu   a5, s0, a3
    lw      gp, 4(a0)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 0(a0)
    add     t0, a5, tp
    add     t0, t0, a3
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    x27, x27, -1
    bnez    x27, .Lmn_rn
    lw      gp, 32(sp)
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 28(sp)
    add     t2, t2, a3
    sw      t2, 32(sp)
    addi    a1, a1, 4
    addi    x26, x26, -1
    bnez    x26, .Lmn_out
    lw      a0, 40(sp)
    mv      a1, sp
    lw      a2, 48(sp)
    jal     ra, sub8
    lw      a4, 32(sp)
    bgeu    a4, a0, 2f
    lw      a0, 40(sp)
    mv      a1, sp
    li      a2, 8
    jal     ra, copy_w
2:  lw      a0, 40(sp)
    lw      ra, 56(sp)
    addi    sp, sp, 64
    ret

/* ============================================================================
 * Joye-Yen Bitwise NAF + Zero-Stack x21/x22/x23 Micro-Op VM + Complete Mixed Add
 * ============================================================================ */
    .balign 4
make_x3:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
    li      a2, 8
    jal     ra, copy_w
    lw      a0, 4(sp)
    li      a1, 0
    jal     ra, shr1_8
    lw      a0, 4(sp)
    lw      a1, 8(sp)
    mv      a2, a0
    jal     ra, add8
    lw      a1, 4(sp)
    sw      a0, 32(a1)
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

get_naf_bit:
    srli    a3, a2, 5
    slli    a3, a3, 2
    andi    a4, a2, 31
    add     a5, a0, a3
    lw      a5, 0(a5)
    srl     a5, a5, a4
    andi    a5, a5, 1
    addi    a2, a2, 1
    li      t0, 0
    li      t1, 256
    bge     a2, t1, 1f
    srli    a3, a2, 5
    slli    a3, a3, 2
    andi    a4, a2, 31
    add     t0, a1, a3
    lw      t0, 0(t0)
    srl     t0, t0, a4
    andi    t0, t0, 1
1:  sub     a0, a5, t0
    ret

chk_1_lt_n:
    mv      x26, ra
    mv      t2, a0
    jal     ra, is_zero8
    bnez    a0, 1f
    mv      a0, t2
    la      a1, const_N
    jal     ra, lt8
    jr      x26
1:  li      a0, 0
    jr      x26

    .balign 4
exec_ops:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
.Leop_lp:
    lw      a4, 4(sp)
    lhu     a5, 0(a4)
    li      a3, 0xFFFF
    beq     a5, a3, .Leop_done
    addi    a4, a4, 2
    sw      a4, 4(sp)
    lw      a3, 8(sp)
    srli    a0, a5, 8
    andi    a0, a0, 15
    slli    a0, a0, 5
    add     a0, a3, a0
    srli    a1, a5, 4
    andi    a1, a1, 15
    slli    a1, a1, 5
    add     a1, a3, a1
    andi    a2, a5, 15
    slli    a2, a2, 5
    add     a2, a3, a2
    srli    a5, a5, 12
    beqz    a5, .Leop_mul
    li      a4, 1
    beq     a5, a4, .Leop_add
    li      a4, 2
    beq     a5, a4, .Leop_sub
    li      a4, 3
    beq     a5, a4, .Leop_hlv
    jal     ra, fe_freeze
    j       .Leop_lp
.Leop_mul:
    jal     ra, fe_mul
    j       .Leop_lp
.Leop_add:
    jal     ra, fe_add
    j       .Leop_lp
.Leop_sub:
    jal     ra, fe_sub
    j       .Leop_lp
.Leop_hlv:
    jal     ra, fe_halve
    j       .Leop_lp
.Leop_done:
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

    .balign 4
point_add_aff_ws:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    sw      a1, 8(sp)
    sw      a2, 12(sp)
    addi    a0, a0, 96
    li      a2, 16
    jal     ra, copy_w
    lw      a3, 12(sp)
    beqz    a3, .Lpaa_chkr
    lw      a0, 4(sp)
    addi    a0, a0, 160
    li      a1, 8
    jal     ra, zero_w
    lw      a3, 4(sp)
    addi    a0, a3, 128
    addi    a1, a3, 160
    mv      a2, a0
    jal     ra, fe_sub
.Lpaa_chkr:
    lw      a0, 4(sp)
    addi    a0, a0, 64
    jal     ra, is_zero8
    beqz    a0, .Lpaa_nz
    lw      a0, 4(sp)
    addi    a1, a0, 96
    li      a2, 16
    jal     ra, copy_w
    lw      a0, 4(sp)
    addi    a0, a0, 64
    la      a1, const_one_p
    li      a2, 8
    jal     ra, copy_w
    j       .Lpaa_ret
.Lpaa_nz:
    la      a0, prog_add_p1
    lw      a1, 4(sp)
    jal     ra, exec_ops
    lw      a0, 4(sp)
    addi    a0, a0, 192
    jal     ra, is_zero8
    beqz    a0, .Lpaa_p2
    lw      a0, 4(sp)
    addi    a0, a0, 224
    jal     ra, is_zero8
    beqz    a0, .Lpaa_inf
    la      a0, prog_dbl
    lw      a1, 4(sp)
    jal     ra, exec_ops
    j       .Lpaa_ret
.Lpaa_inf:
    lw      a0, 4(sp)
    addi    a0, a0, 64
    li      a1, 8
    jal     ra, zero_w
    j       .Lpaa_ret
.Lpaa_p2:
    la      a0, prog_add_p2
    lw      a1, 4(sp)
    jal     ra, exec_ops
.Lpaa_ret:
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

/* ============================================================================
 * Main 1-Core ECDSA Verification (B4-Opt) — Stack frame: 528 B!
 *   Peak stack = 528 + 16 (point_add) + 0 (exec_ops!) + 80 (fe_mul) = 624 B!
 * ============================================================================ */
    .balign 4
main:
    addi    sp, sp, -528

    addi    a0, sp, 192
    li      a2, 40
1:  mv      a3, x16
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b

    mv      a3, x31
    sw      a3, 520(sp)

    addi    a0, sp, 352
    addi    a1, sp, 224
    li      a2, 8
    jal     ra, copy_w

    addi    a0, sp, 352
    jal     ra, chk_1_lt_n
    beqz    a0, .Lret_invalid
    addi    a0, sp, 192
    jal     ra, chk_1_lt_n
    beqz    a0, .Lret_invalid
    addi    a0, sp, 288
    la      a1, const_P
    jal     ra, lt8
    beqz    a0, .Lret_invalid
    addi    a0, sp, 320
    la      a1, const_P
    jal     ra, lt8
    beqz    a0, .Lret_invalid

    addi    a0, sp, 288
    mv      a1, a0
    la      a2, const_R2_p
    jal     ra, fe_mul
    addi    a0, sp, 320
    mv      a1, a0
    la      a2, const_R2_p
    jal     ra, fe_mul
    addi    a0, sp, 128
    la      a1, const_B_mont
    li      a2, 8
    jal     ra, copy_w
    la      a0, prog_qcheck
    mv      a1, sp
    jal     ra, exec_ops
    mv      a0, sp
    addi    a1, sp, 32
    jal     ra, eq8
    beqz    a0, .Lret_invalid

    addi    a0, sp, 256
    la      a1, const_N
    jal     ra, lt8
    bnez    a0, .Lz_ok
    addi    a0, sp, 256
    mv      a1, a0
    la      a2, const_N
    jal     ra, sub8
.Lz_ok:

    /* 3. Phase 0: BEEU s^-1 mod N -> 64(sp), convert to MontN (* R2_n), fast fe_mul_mod_n -> u1, u2! */
    mv      a0, sp
    addi    a1, sp, 192
    jal     ra, beeu_inv_n      /* s_inv (normal) in 64(sp) */
    addi    a0, sp, 64
    mv      a1, a0
    la      a2, const_R2_n
    jal     ra, fe_mul_mod_n    /* s_inv_mont = s^-1 * R mod N! */
    addi    a0, sp, 384         /* u1 = z * s_inv_mont * R^-1 = z*s^-1 mod N */
    addi    a1, sp, 256
    addi    a2, sp, 64
    jal     ra, fe_mul_mod_n
    addi    a0, sp, 452         /* u2 = r * s_inv_mont * R^-1 = r*s^-1 mod N */
    addi    a1, sp, 352
    addi    a2, sp, 64
    jal     ra, fe_mul_mod_n

    /* 4. Joye-Yen x3 = u + (u >> 1) */
    addi    a0, sp, 416
    addi    a1, sp, 384
    jal     ra, make_x3
    addi    a0, sp, 484
    addi    a1, sp, 452
    jal     ra, make_x3

    /* 5. Shamir's Trick Main Loop */
    mv      a0, sp
    li      a1, 24
    jal     ra, zero_w
    li      a3, 256
    sw      a3, 524(sp)
.Lsh_loop:
    addi    a0, sp, 64
    jal     ra, is_zero8
    bnez    a0, .Lsh_nodbl
    la      a0, prog_dbl
    mv      a1, sp
    jal     ra, exec_ops
.Lsh_nodbl:
    addi    a0, sp, 416
    addi    a1, sp, 384
    lw      a2, 524(sp)
    jal     ra, get_naf_bit
    beqz    a0, .Lsh_u2
    sltz    a2, a0
    la      a1, tbl_1c_G
    mv      a0, sp
    jal     ra, point_add_aff_ws
.Lsh_u2:
    addi    a0, sp, 484
    addi    a1, sp, 452
    lw      a2, 524(sp)
    jal     ra, get_naf_bit
    beqz    a0, .Lsh_next
    sltz    a2, a0
    addi    a1, sp, 288
    mv      a0, sp
    jal     ra, point_add_aff_ws
.Lsh_next:
    lw      a3, 524(sp)
    addi    a3, a3, -1
    sw      a3, 524(sp)
    bgez    a3, .Lsh_loop

    /* 6. BoringSSL cmp_x_coordinate */
    addi    a0, sp, 64
    mv      a1, a0
    jal     ra, fe_freeze
    addi    a0, sp, 64
    jal     ra, is_zero8
    bnez    a0, .Lret_invalid
    mv      a0, sp
    mv      a1, sp
    jal     ra, fe_freeze

    addi    a0, sp, 128
    la      a1, const_R2_p
    li      a2, 8
    jal     ra, copy_w
    li      a3, 1
    sw      a3, 524(sp)
.Lcmpx_try:
    la      a0, prog_cmpx
    mv      a1, sp
    jal     ra, exec_ops
    addi    a0, sp, 224
    mv      a1, sp
    jal     ra, eq8
    bnez    a0, .Lret_valid
    lw      a3, 524(sp)
    beqz    a3, .Lret_invalid
    sw      zero, 524(sp)
    addi    a0, sp, 352
    mv      a1, a0
    la      a2, const_N
    jal     ra, add8
    bnez    a0, .Lret_invalid
    addi    a0, sp, 352
    la      a1, const_P
    jal     ra, lt8
    bnez    a0, .Lcmpx_try

.Lret_invalid:
    li      a0, 0
    j       .Lret_out
.Lret_valid:
    li      a0, 1
.Lret_out:
    mv      a1, x31
    lw      a2, 520(sp)
    sub     a1, a1, a2
    mv      x18, a0
    mv      x19, a1
    .hword  0x0000

    .section .rodata
    .space  0
.macro MOP1 op, d, s1, s2
    .hword ((\op) << 12) | ((\d) << 8) | ((\s1) << 4) | (\s2)
.endm

    .balign 2
prog_qcheck:
    MOP1 0, 0, 10, 10
    MOP1 4, 0,  0, 0
    MOP1 0, 1,  9, 9
    MOP1 0, 1,  1, 9
    MOP1 1, 2,  9, 9
    MOP1 1, 2,  2, 9
    MOP1 2, 1,  1, 2
    MOP1 1, 1,  1, 4
    MOP1 4, 1,  1, 0
    .hword 0xFFFF

prog_dbl:
    MOP1 1, 5, 1, 1
    MOP1 0, 6, 2, 2
    MOP1 0, 5, 5, 5
    MOP1 0, 2, 2, 1
    MOP1 1, 2, 2, 2
    MOP1 1, 7, 0, 6
    MOP1 2, 6, 0, 6
    MOP1 1, 8, 6, 6
    MOP1 1, 6, 8, 6
    MOP1 0, 8, 5, 5
    MOP1 0, 7, 7, 6
    MOP1 0, 5, 5, 0
    MOP1 0, 0, 7, 7
    MOP1 1, 6, 5, 5
    MOP1 2, 0, 0, 6
    MOP1 2, 5, 5, 0
    MOP1 0, 5, 5, 7
    MOP1 3, 8, 8, 0
    MOP1 2, 1, 5, 8
    .hword 0xFFFF

prog_add_p1:
    MOP1 0, 5, 2, 2
    MOP1 0, 6, 3, 5
    MOP1 2, 6, 6, 0
    MOP1 4, 6, 6, 0
    MOP1 0, 7, 2, 5
    MOP1 0, 7, 7, 4
    MOP1 2, 7, 7, 1
    MOP1 4, 7, 7, 0
    .hword 0xFFFF

prog_add_p2:
    MOP1 0, 2, 6, 2
    MOP1 0, 5, 6, 6
    MOP1 0, 8, 5, 6
    MOP1 0, 3, 0, 5
    MOP1 0, 0, 7, 7
    MOP1 2, 0, 0, 8
    MOP1 2, 0, 0, 3
    MOP1 2, 0, 0, 3
    MOP1 2, 6, 3, 0
    MOP1 0, 6, 6, 7
    MOP1 0, 8, 8, 1
    MOP1 2, 1, 6, 8
    .hword 0xFFFF

prog_cmpx:
    MOP1 0, 5,  2, 2
    MOP1 0, 6, 11, 4
    MOP1 0, 7,  6, 5
    MOP1 4, 7,  7, 0
    .hword 0xFFFF

    .space  20
#define V_NEED_CONST_P
#define V_NEED_CONST_N
#define V_NEED_CONST_R2_P
#define V_NEED_CONST_ONE_P
#define V_NEED_CONST_B_MONT
#include "p256_verify_tables.inc"

    .section .rodata
    .balign 4
const_R2_n:
    .word 0xbe79eea2, 0x83244c95, 0x49bd6fa6, 0x4699799c, 0x2b6bec59, 0x2845b239, 0xf3d95620, 0x66e12d94
tbl_1c_G:
    .word 0x18a9143c, 0x79e730d4, 0x5fedb601, 0x75ba95fc, 0x77622510, 0x79fb732b, 0xa53755c6, 0x18905f76
    .word 0xce95560a, 0xddf25357, 0xba19e45c, 0x8b4ab8e4, 0xdd21f325, 0xd2e88688, 0x25885d85, 0x8571ff18
