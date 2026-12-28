/*
 * Core 1: Baochip-1x BIO 4-Core P-256 Full ECDSA Signing (r, s) — B2-Opt Round 3
 *   - Phase 1: E10_cmp (3,309 cyc) + 0 B 2*Q->-Q-Q + O(1) LUT + XYZZ 7M+2S + Step-0 mmadd
 *   - Phase 2: Balanced 2-core SafeGCD mod N (ONLY sg_de_n, 82k cyc, 100% hidden behind C3!)
 *   - Phase 3: 3-Core SafeGCD mod P (E2 3x-unrolled divsteps_n master -> -3.6k in P3a!)
 */
#define FE_LAZY_1FIFO x17
#define FE_MUL_E10_COMPACT
#define FE_LAZY_ADD_2X
#define FE_LAZY_FAST_SUB
#define USE_XYZZ_7M2S
#define FAST_CNEG_P
#define O1_LUT8
#define NEED_SL_MADD
#define NEED_SG_DE_N_SLIM
#define NEED_DIVSTEPS_2X
#define NEED_COMB_4C

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "p256_lazy_red.inc"
#include "p256_multi_common.inc"

DEF_FIFO_PUSH c1_push16, x16
DEF_FIFO_PUSH c1_push18, x18

    .balign 2
c1_wait_ev:
    .option rvc
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret

    .balign 4
c1_sgn_step:
    add     a1, sp, a5
    addi    a2, a1, 32
    add     a0, sp, a4
    add     a0, a0, a3
    j       sg_update_de_n

    .balign 4
main:
    c.nop
    c.nop
    /* Stack 304 B: 0..255=XYZZ slots 0..7, 256=w0, 260=w1, 264=j, 272..303=d (moved from C2 -> -48 B on C2!) */
    addi    sp, sp, -304

    /* Boot: pop d (8w) <- Host x17 -> 272(sp), set ev0 -> C2, wait ev1 (C0 pushed b[2..3]->x17!), set ev5 -> C3! */
    addi    a0, sp, 272
    li      a2, 8
1:
    sw      x17, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    li      a0, 1
    mv      x28, a0             /* ev0 -> C2 (d drained from x17!) */

    li      a0, 2
    jal     ra, c1_wait_ev      /* wait ev1 (C0 pushed b[2..3] -> x17!) */

    sw      x17, 256(sp)
    sw      x17, 260(sp)
    li      a0, 32
    mv      x28, a0             /* ev5 -> C3 */

    /* === Phase 1: Signed 2x4 Comb (d=8, bits 64..127; private x17!) -> XYZZ Q1 at 0..127(sp) === */
    COMB_RUN_4C 256, 264

    /* Wait ev1 (C0 finished Phase 1 & x16 free!), signal ev5 -> C2 IMMEDIATELY (causal daisy chain!), then push Q1 -> x16! */
    li      a0, 2
    jal     ra, c1_wait_ev
    li      a0, 32
    mv      x28, a0             /* ev5 -> C2 (overlaps Q1 push with C2->C3 ev2 + Q3 push!) */
    mv      a0, sp
    li      a2, 32
    jal     ra, c1_push16_n

    /* === Phase 2: Balanced 2-Core SafeGCD mod N (sg_de_n worker ONLY! (u,v,q,r) <- x17 from C3!) === */
    mv      a0, sp
    LA_RO   a2, const_e0_sg_n
    li      a5, 8
1:
    sw      zero, 0(a0)
    lw      a3, 0(a2)
    sw      a3, 32(a0)
    addi    a0, a0, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b

    sw      zero, 140(sp)
    li      a3, 20
    sw      a3, 152(sp)

    .balign 4
.Lc1_sgn_loop:
    mv      s0, x17
    mv      s1, x17
    sw      x17, 144(sp)
    sw      x17, 148(sp)

    lw      a5, 140(sp)
    xori    a4, a5, 64
    li      a3, 0
    jal     ra, c1_sgn_step

    lw      a3, 152(sp)
    addi    a3, a3, -1
    sw      a3, 152(sp)
    beqz    a3, .Lc1_sgn_done

    lw      s0, 144(sp)
    lw      s1, 148(sp)
    lw      a5, 140(sp)
    xori    a4, a5, 64
    sw      a4, 140(sp)
    li      a3, 32
    jal     ra, c1_sgn_step
    j       .Lc1_sgn_loop

.Lc1_sgn_done:
    sw      x17, 144(sp)
    li      a0, 32
    jal     ra, c1_wait_ev
    mv      a0, sp
    jal     ra, c1_push18_8
    lw      x18, 144(sp)
    LA_RO   a0, const_R2_n
    jal     ra, c1_push18_8
    addi    a0, sp, 272
    jal     ra, c1_push18_8     /* forward d -> C2! */

    /* === Phase 3: 3-Core Pipelined SafeGCD mod P (E2 2x-unrolled divsteps_n master!) === */
    sw      x17, 136(sp)
    LA_RO   a0, const_e0_sg_p_zz
    jal     ra, c1_push16_8
    li      a3, 16
    mv      x28, a3             /* ev4 -> C0 */
    li      a3, -1
    sw      a3, 128(sp)
    sw      a3, 132(sp)
    li      a3, 20
    sw      a3, 152(sp)

    .balign 4
.Lc1_sgp_loop:
    lw      a0, 128(sp)
    lw      a1, 132(sp)
    lw      a2, 136(sp)
    jal     ra, divsteps_n
    sw      a0, 128(sp)
    mv      x19, s0
    mv      x19, s1
    mv      x19, t0
    mv      x19, t1
    mv      x16, s0
    mv      x16, s1
    mv      x16, t0
    mv      x16, t1

    lw      a3, 152(sp)
    addi    a3, a3, -1
    sw      a3, 152(sp)
    beqz    a3, .Lc1_sgp_done
    sw      x17, 132(sp)
    sw      x17, 136(sp)
    j       .Lc1_sgp_loop

.Lc1_sgp_done:
    mv      a3, x17
    mv      x16, a3

.Lc1_done:
    j       .Lc1_done

#define NEED_CONST_R2_N
#define NEED_CONST_KN4
#define NEED_E0_SAFEGCD_P_ZZ
#define NEED_E0_SAFEGCD_N
#define NEED_TBL_4C_C1
#include "p256_multi_tables.inc"
