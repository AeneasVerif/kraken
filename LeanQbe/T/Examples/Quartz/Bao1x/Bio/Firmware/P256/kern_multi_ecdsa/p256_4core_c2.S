/*
 * Core 2: Baochip-1x BIO 4-Core P-256 Full ECDSA Signing (r, s) — B2-Opt Round 3
 *   - Phase 1: E10_cmp (3,309 cyc) + 0 B 2*Q->-Q-Q + O(1) LUT + XYZZ 7M+2S + Step-0 mmadd
 *   - Phase 2: Q23 = Q2 + Q3, E8 Parallel Root Merge B (4M+1S with C0!), bc_dbl_xzz(Q23) (3M+2S!)
 *   - Phase 3: Compute k_inv_m, d_m, dk_m, zk (100% hidden!) -> pop x<-x19 -> r, s -> Host (x16, x18) + ev4!
 */
#define FE_LAZY_1FIFO x18
#define FE_MUL_E10_COMPACT
#define FE_LAZY_ADD_2X
#define FE_LAZY_FAST_SUB
#define USE_XYZZ_7M2S
#define FAST_CNEG_P
#define O1_LUT8
#define NEED_SL_MADD
#define NEED_E8_C2
#define NEED_DBL_XZZ
#define NEED_PT_ADD
#define NEED_MOD_N_C2
#define NEED_FAST_MUL_MOD_N
#define NEED_COMB_4C

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "p256_lazy_red.inc"
#include "p256_multi_common.inc"

DEF_FIFO_PUSH c2_push16, x16
DEF_FIFO_POP  c2_pop18,  x18
DEF_FIFO_POP  c2_pop19,  x19

    .balign 4
c2_wait_ev1:
    li      a3, 2
    mv      x27, a3
    mv      a4, x30
    mv      x29, a3
    ret

    .balign 4
main:
    c.nop
    c.nop
    c.nop
    c.nop
    c.nop
    c.nop
    /* Stack 304 B (8-slot bc_xyzz_add -> -76 B peak stack!; -304 avoids BUG2 on -300): 0..255=S0..S7, 256..287=z, 288=w0, 292=w1, 296=j */
    addi    sp, sp, -304

    /* Boot: pop z<-x18 -> 256(sp), wait ev0 (C1 drained d<-x17!), set ev4 -> C0! */
    addi    a0, sp, 256
    jal     ra, c2_pop18_8
    li      a0, 1
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    li      a3, 16
    mv      x28, a3             /* ev4 -> C0 (x17 & x18 drained!) */

    sw      x18, 288(sp)
    sw      x18, 292(sp)

    /* === Phase 1: Signed 2x4 Comb (d=8, bits 128..191; private x18!) -> XYZZ Q2 at 0..127(sp) === */
    COMB_RUN_4C 288, 296

    li      a0, 32
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    li      a0, 4
    mv      x28, a0             /* ev2 -> C3 */

    /* === Phase 2 Level 1: Q23 = Q2 + Q3 -> 0..127(sp) === */
    addi    a0, sp, 128
    li      a2, 32
    jal     ra, c2_pop18_n
    CALL_BC bc_xyzz_add

    /* === Phase 2 Level 2: E8 Y_final-Skip Parallel XYZZ Root Merge B (4M+1S, preserves Q23 at 0..127!) === */
    jal     ra, c2_wait_ev1
    addi    a0, sp, 128
    li      a2, 16
    jal     ra, c2_pop19_n
    addi    a0, sp, 64
    li      a2, 16
    jal     ra, c2_push16_n

    addi    a0, sp, 192
    mv      a1, sp
    addi    a2, sp, 128
    jal     ra, fe_mul
    jal     ra, c2_wait_ev1
    addi    a0, sp, 192
    jal     ra, c2_push16_8

    addi    a0, sp, 192
    addi    a1, sp, 32
    addi    a2, sp, 160
    jal     ra, fe_mul
    addi    a0, sp, 224
    jal     ra, c2_pop19_8

    CALL_BC bc_e8_c2_r
    addi    a0, sp, 224
    jal     ra, c2_pop19_8

    addi    a0, sp, 224
    addi    a1, sp, 128
    mv      a2, a0
    jal     ra, fe_mul
    jal     ra, c2_wait_ev1
    addi    a0, sp, 192
    li      a2, 16
    jal     ra, c2_push16_n

    /* X,ZZ-only doubling guard on intact Q23 (3M+2S!) */
    CALL_BC bc_dbl_xzz
    li      a3, 32
    mv      x28, a3             /* ev5 -> C1 */
    mv      a0, sp
    li      a2, 16
    jal     ra, c2_push16_n

    /* === Phase 3: Shrink sp +32 -> z now at 224..255(sp) (268+48=316 B <= 320 B peak!!); drain 25w <- C1! === */
    addi    sp, sp, 32
    mv      a0, sp
    jal     ra, c2_pop18_8
    sw      x18, 192(sp)
    addi    a0, sp, 64
    jal     ra, c2_pop18_8      /* 64(sp) = const_R2_n */
    addi    a0, sp, 160
    jal     ra, c2_pop18_8      /* 160(sp) = d (from C1!) */

    addi    a0, sp, 224
    jal     ra, csub_n0         /* z mod N */

    mv      a0, sp
    jal     ra, csub_n0
    mv      a0, sp
    lw      a1, 192(sp)
    jal     ra, cneg_n

    addi    a0, sp, 160
    mv      a1, a0
    addi    a2, sp, 64
    jal     ra, fe_mul_mod_n    /* 160(sp) = d_m */

    addi    a0, sp, 32
    addi    a1, sp, 160
    mv      a2, sp
    jal     ra, fe_mul_mod_n    /* 32(sp) = dk_m */
    addi    a0, sp, 64
    addi    a1, sp, 224         /* z mod N */
    mv      a2, sp
    jal     ra, fe_mul_mod_n    /* 64(sp) = zk */

    li      a0, 4
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0

    addi    a0, sp, 96
    jal     ra, c2_pop19_8
    addi    a0, sp, 96
    jal     ra, csub_n0
    addi    a0, sp, 128
    addi    a1, sp, 96
    addi    a2, sp, 32
    jal     ra, fe_mul_mod_n
    addi    a0, sp, 128
    addi    a1, sp, 64
    mv      a2, a0
    jal     ra, add_mod_n

    addi    a0, sp, 96
    jal     ra, c2_push16_8
    addi    a0, sp, 128
    li      a2, 8
2:
    lw      x18, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 2b
    li      a3, 16
    mv      x28, a3             /* ev4 -> C0 */

.Lc2_done:
    j       .Lc2_done

#define NEED_CONST_N
#define NEED_TBL_4C_C2
#include "p256_multi_tables.inc"
