/*
 * Core 2: Baochip-1x BIO 3-Core P-256 Full ECDSA Signing (r, s) — B2-Opt Round 4
 *   - C1C_2X_NOJ0 + FAST_SUB + 2x-unrolled fe_mul_mod_n + E2 3x divsteps_n? (check room!)
 *   - No bc_dbl_xzz! Pushes Q2 (32w) at iter==8 and Q2 (24w) at iter==3 (C0 runs bc_dbl_xzz hidden: -22k!!)
 */
#define FE_LAZY_1FIFO x18
#define FE_MUL_C1C_2X_NOJ0
#define FE_LAZY_FAST_SUB
#define USE_XYZZ_7M2S
#define FAST_CNEG_P
#define O1_LUT8
#define NEED_SL_MADD
#define NEED_DIVSTEPS_1X
#define NEED_MOD_N_C2
#define NEED_FAST_MUL_MOD_N
#define NEED_COMB_3C

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "p256_lazy_red.inc"
#include "p256_multi_common.inc"

DEF_FIFO_PUSH c2_push16, x16
DEF_FIFO_PUSH c2_push17, x17
DEF_FIFO_POP  c2_pop18,  x18

/* Shared 20-iter divsteps_n master: a0 = mode (0=mod N, 1=mod P), a1 = f0, a2 = g0
 *   In mod N mode: pushes Q2 (32w) on ev1 at iter==8, and Q2 (24w) on ev1 at iter==3 for C0's hidden dbl! */
    .balign 4
c2_ds_master:
    sw      ra, 148(sp)
    sw      a0, 144(sp)
    sw      a1, 132(sp)
    sw      a2, 136(sp)
    li      a3, -1
    sw      a3, 128(sp)
    li      a3, 20
    sw      a3, 140(sp)

    .balign 4
.Lcds_lp:
    lw      a4, 144(sp)
    bnez    a4, 1f
    lw      a3, 140(sp)
    li      a4, 12              /* iter==12 (8 iters = ~48k cyc -> C0 Q01 ready -> 0 C2 stall!) */
    li      a2, 32
    beq     a3, a4, .Lcds_push_q2
    li      a4, 4               /* iter==4 (16 iters -> C0 R_add ready & C0 finishes bc_dbl_xzz right on time!) */
    li      a2, 24
    bne     a3, a4, 1f
.Lcds_push_q2:
    li      a0, 2
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    mv      a0, sp
    jal     ra, c2_push16_n
1:
    lw      a0, 128(sp)
    lw      a1, 132(sp)
    lw      a2, 136(sp)
    jal     ra, divsteps_n
    sw      a0, 128(sp)
    mv      x17, s0
    mv      x17, s1
    mv      x17, t0
    mv      x17, t1
    lw      a4, 144(sp)
    beqz    a4, 2f
    mv      x16, s0
    mv      x16, s1
    mv      x16, t0
    mv      x16, t1
2:
    lw      a3, 140(sp)
    addi    a3, a3, -1
    sw      a3, 140(sp)
    beqz    a3, 3f
    sw      x18, 132(sp)
    sw      x18, 136(sp)
    j       .Lcds_lp
3:
    lw      ra, 148(sp)
    ret

    .balign 4
main:
    /* Stack 352 B: 0..255=S0..S7 (192..223=k_inv_m after mod N!), 256..287=d, 288..319=z, 320..336=slice2,j,k0 */
    addi    sp, sp, -352

    LA_RO   a0, const_N
    li      a2, 8
1:
    lw      x19, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    addi    a0, sp, 256
    li      a2, 8
2:
    sw      x17, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 2b
    addi    a0, sp, 288
    jal     ra, c2_pop18_8
    li      a3, 1
    mv      x28, a3

    sw      x18, 320(sp)
    sw      x18, 324(sp)
    sw      x18, 328(sp)
    sw      x18, 336(sp)        /* raw k[0] */

    /* === Phase 1: Signed 2x4 Comb (d=10, bits 176..255; private x18!) -> XYZZ Q2 at 0..127(sp) === */
    COMB_RUN_3C 10, 320, 332

    /* Precompute d_m & z mod N during head start! */
    addi    a0, sp, 256
    mv      a1, a0
    LA_RO   a2, const_R2_n
    jal     ra, fe_mul_mod_n
    addi    a0, sp, 288
    jal     ra, csub_n0

    li      a0, 16
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0

    /* === Phase 2: Push const_N + const_e0_sg_n -> x17 (C1), then SafeGCD mod N === */
    LA_RO   a0, const_N
    jal     ra, c2_push17_8
    LA_RO   a0, const_e0_sg_n
    jal     ra, c2_push17_8

    li      a0, 0
    lui     a1, 0xfc632
    addi    a1, a1, 0x551
    lw      a2, 336(sp)
    jal     ra, c2_ds_master

    /* Pop d_raw_n + f_sign_n <- x18 into 192..223(sp) (0..255 now DEAD! NO bc_dbl_xzz!) -> finalize k_inv_m! */
    addi    a0, sp, 192
    jal     ra, c2_pop18_8
    sw      x18, 128(sp)
    addi    a0, sp, 192
    jal     ra, csub_n0
    addi    a0, sp, 192
    lw      a1, 128(sp)
    jal     ra, cneg_n          /* 192(sp) = k_inv_m */

    /* === Phase 3: Pop ZZ[0] <- x18, push e0_zz -> x16 + ev4, SafeGCD mod P! === */
    sw      x18, 128(sp)
    LA_RO   a0, const_e0_sg_p_zz
    jal     ra, c2_push16_8
    li      a3, 16
    mv      x28, a3
    li      a0, 1
    li      a1, -1
    lw      a2, 128(sp)
    jal     ra, c2_ds_master
    mv      a3, x18
    mv      x16, a3

    /* Wait ev2 (C0 pushed x -> x19 & C1 halted!), compute r, rd = r*d_m, s = (z + rd)*k_inv_m -> Host! */
    li      a0, 4
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0

    addi    a0, sp, 96
    li      a2, 8
4:
    sw      x19, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 4b
    addi    a0, sp, 96
    jal     ra, csub_n0
    addi    a0, sp, 128
    addi    a1, sp, 96
    addi    a2, sp, 256
    jal     ra, fe_mul_mod_n
    addi    a0, sp, 128
    addi    a1, sp, 288
    mv      a2, a0
    jal     ra, add_mod_n
    addi    a0, sp, 128
    mv      a1, a0
    addi    a2, sp, 192         /* k_inv_m */
    jal     ra, fe_mul_mod_n

    addi    a0, sp, 96
    jal     ra, c2_push16_8
    addi    a0, sp, 128
    li      a2, 8
5:
    lw      x18, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 5b
    li      a3, 16
    mv      x28, a3

.Lc2_done:
    j       .Lc2_done

#define NEED_E0_SAFEGCD_N
#define NEED_E0_SAFEGCD_P_ZZ
#define NEED_CONST_R2_N
#define NEED_CONST_N
#define NEED_TBL_3C_C2
#include "p256_multi_tables.inc"
