/*
 * Core 0: Baochip-1x BIO 3-Core P-256 Full ECDSA Signing (r, s) — B2-Opt Round 4
 *   - E10_cmp (3,309 cyc) + 0 B 2*Q->-Q-Q + RVC FAST_SUB + O(1) LUT + XYZZ 7M+2S + Step-0 mmadd
 *   - Runs bc_dbl_xzz(Q2) HIMSELF during C0's 54k P2 idle wait (-22,000 cycles on P2!!)
 *   - Compact-fast FAST_SG_DE_P + Direct C2 -> Host output!
 */
#define FE_LAZY_1FIFO x16
#define FE_MUL_E10_COMPACT
#define FE_LAZY_FAST_SUB
#define USE_XYZZ_7M2S
#define FAST_CNEG_P
#define O1_LUT8
#define NEED_SL_MADD
#define NEED_FE_FREEZE
#define NEED_SG_DE_P_SLIM
#define FAST_SG_DE_P
#define NEED_DBL_XZZ
#define NEED_PT_ADD
#define NEED_COMB_3C

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "p256_lazy_red.inc"
#include "p256_multi_common.inc"

DEF_FIFO_POP  c0_pop16,  x16
DEF_FIFO_PUSH c0_push19, x19

    .balign 2
c0_wait_ev:
    .option rvc
    mv      x27, a3
    mv      a4, x30
    mv      x29, a3
    ret

    .balign 2
c0_sg_step:
    addi    a0, sp, 32
    add     a1, a0, a5
    addi    a2, a1, 32
    add     a0, a0, a4
    slli    a3, a3, 5
    add     a0, a0, a3
    j       sg_update_de_p

    .balign 2
c0_cmov8:
    .option rvc
    li      a2, 8
1:
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    xor     a4, a4, a3
    and     a4, a4, s0
    xor     a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    ret

    .balign 2
main:
    /* Stack 280 B (8-slot bc_xyzz_add + 6-slot bc_dbl_xzz -> -56 B!):
     * 0..255=S0..S7 (X_add->S3=96, ZZ_add->S7=224 during dbl!), 256=t_start, 260=j/t_p1, 264..272=slice0 (264=t_p2/iter, 268=t_r) */
    addi    sp, sp, -280

    mv      a0, sp
    jal     ra, c0_pop16_8
    mv      a3, x31
    sw      a3, 256(sp)
    addi    a0, sp, 64
    li      a2, 8
1:
    sw      x19, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b

    lw      s1, 0(sp)
    andi    s1, s1, 1
    addi    s1, s1, -1
    addi    a1, sp, 64
    mv      a0, sp
    li      t0, 0
    li      t1, 0
    li      a2, 8
.Lc0_odd:
    lw      a3, 0(a1)
    lw      a4, 0(a0)
    sw      a4, 32(a0)
    sltu    s0, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    add     t0, t0, s0
    xor     a3, a3, a4
    and     a3, a3, s1
    xor     a4, a4, a3
    slli    a3, a4, 31
    or      t1, t1, a3
    beq     a0, sp, 1f
    sw      t1, -4(a0)
1:
    srli    t1, a4, 1
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lc0_odd
    lui     a4, 0x80000
    or      t1, t1, a4
    sw      t1, 28(sp)

    lw      a3, 0(sp)
    sw      a3, 264(sp)
    lw      a3, 4(sp)
    sw      a3, 268(sp)
    lw      a3, 8(sp)
    sw      a3, 272(sp)

    li      a3, 1
    jal     ra, c0_wait_ev

    addi    a0, sp, 8
    li      a2, 3
1:
    lw      a3, 0(a0)
    lw      a4, 4(a0)
    srli    a3, a3, 24
    slli    a4, a4, 8
    or      a3, a3, a4
    mv      x17, a3
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    li      a3, 16
    mv      x28, a3             /* ev4 -> C1 */

    addi    a0, sp, 20
    li      a2, 2
2:
    lw      a3, 0(a0)
    lw      a4, 4(a0)
    srli    a3, a3, 16
    slli    a4, a4, 16
    or      a3, a3, a4
    mv      x18, a3
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 2b
    lw      a5, 28(sp)
    srli    a5, a5, 16
    mv      x18, a5
    lw      x18, 32(sp)

    addi    a0, sp, 32
    jal     ra, c0_push19_8

    /* === Phase 1: Signed 2x4 Comb (d=11, bits 0..87; private x16!) -> XYZZ Q0 at 0..127(sp) === */
    COMB_RUN_3C 11, 264, 260
    mv      a3, x31
    sw      a3, 260(sp)         /* t_p1 */

    li      a3, 2
    mv      x28, a3             /* ev1 -> C1 (x16 free for Q1!) */

    /* === Phase 2: Q01 = Q0 + Q1 (ev1->C2 for Q2!), then R_add = Q01 + Q2 (ev1->C2 for Q2 24w!) === */
    li      a3, 2
    sw      a3, 264(sp)
.Lc0_p2_add:
    addi    a0, sp, 128
    li      a2, 32
    jal     ra, c0_pop16_n
    CALL_BC bc_xyzz_add
    li      a3, 2
    mv      x28, a3
    lw      a3, 264(sp)
    addi    a3, a3, -1
    sw      a3, 264(sp)
    bnez    a3, .Lc0_p2_add

    /* Save (X_add, ZZ_add) into S3 (96..127) & S7 (224..255) (both untouched by 6-slot bc_dbl_xzz!) */
    mv      a0, sp
    li      a2, 8
3:
    lw      a3, 0(a0)
    sw      a3, 96(a0)          /* X_add -> S3 */
    lw      a4, 64(a0)
    sw      a4, 224(a0)         /* ZZ_add -> S7 */
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 3b

    mv      a0, sp
    li      a2, 24
    jal     ra, c0_pop16_n      /* Q2 (X2,Y2,ZZ2) <- C2 */
    CALL_BC bc_dbl_xzz          /* (X_dbl, ZZ_dbl) -> 0..63(sp) (private x16!) */

    /* Freeze ZZ_add (224), OR limbs -> s0 = -1 iff ZZ_add != 0 (pick X_add/ZZ_add directly into 0(sp) & 32(sp)!) */
    addi    a0, sp, 224
    jal     ra, fe_freeze
    li      s0, 0
    li      a2, 8
4:
    lw      a3, 0(a0)
    or      s0, s0, a3
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 4b
    snez    s0, s0
    neg     s0, s0              /* -1 iff ZZ_add != 0 (keep add), 0 iff ZZ_add == 0 (keep dbl!) */
    mv      a0, sp
    addi    a1, sp, 96
    jal     ra, c0_cmov8        /* 0(sp) = X_final! */
    addi    a0, sp, 32
    addi    a1, sp, 224
    jal     ra, c0_cmov8        /* 32(sp) = ZZ_final! */

    addi    a0, sp, 32
    jal     ra, fe_freeze       /* canonical ZZ in [1, P-1] at 32(sp)! (preserves a0==sp+32!) */
    mv      a3, x31
    sw      a3, 264(sp)         /* t_p2 */

    /* === Phase 3: 3-Core Pipelined SafeGCD mod P === */
    li      a2, 8
6:
    lw      x16, 0(a0)          /* push ZZ (32..63(sp)) -> C1! */
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 6b
    li      a3, 8
    mv      x28, a3             /* ev3 -> C1 */

    addi    a0, sp, 32
    li      a5, 8
7:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, 7b
    li      a3, 16
    jal     ra, c0_wait_ev
    jal     ra, c0_pop16_8      /* e0_zz <- C2 into 64(sp) (a0 already sp+64!) */

    sw      zero, 192(sp)
    li      a3, 20
    sw      a3, 204(sp)

    .balign 2
.Lc0_sg_loop:
    mv      s0, x16
    mv      s1, x16
    sw      x16, 196(sp)
    sw      x16, 200(sp)

    lw      a5, 192(sp)
    xori    a4, a5, 64
    li      a3, 0
    jal     ra, c0_sg_step

    lw      a3, 204(sp)
    addi    a3, a3, -1
    sw      a3, 204(sp)
    beqz    a3, .Lc0_sg_done

    lw      s0, 196(sp)
    lw      s1, 200(sp)
    lw      a5, 192(sp)
    xori    a4, a5, 64
    sw      a4, 192(sp)
    li      a3, 1
    jal     ra, c0_sg_step
    j       .Lc0_sg_loop

.Lc0_sg_done:
    sw      x16, 196(sp)

    addi    a0, sp, 32
    jal     ra, fe_freeze
    mv      a1, a0
    lw      a2, 196(sp)
    andi    a2, a2, 1
    jal     ra, fe_cneg_p

    mv      a2, a0
    addi    a0, sp, 64
    mv      a1, sp
    jal     ra, fe_mul
    jal     ra, fe_freeze
    mv      a3, x31
    sw      a3, 268(sp)         /* t_r */

    jal     ra, c0_push19_8
    li      a3, 4
    mv      x28, a3
    li      a3, 16
    jal     ra, c0_wait_ev
    mv      t0, x31

    addi    a0, sp, 256
    lw      a3,  0(a0)
    lw      a4,  4(a0)
    lw      a5,  8(a0)
    lw      s1, 12(a0)
    sub     s0, t0, a3
    mv      x19, s0
    sub     s0, a4, a3
    mv      x19, s0
    sub     a5, a5, a4
    mv      x19, a5
    sub     a4, s1, a3
    mv      x19, a4
    sub     t0, t0, s1
    mv      x19, t0

    .word   0x00000000

#define NEED_TBL_3C_C0
#include "p256_multi_tables.inc"
