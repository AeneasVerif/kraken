/*
 * Core 0: Baochip-1x BIO 4-Core P-256 Full ECDSA Signing (r, s) — B2-Opt Round 3
 *   - E10_cmp (3,309 cyc) + 0 B 2*Q->-Q-Q + O(1) LUT + XYZZ 7M+2S + Step-0 mmadd + Direct ZZ^-1
 *   - E8 Y_final-Skip Parallel XYZZ Root Merge (4M+1S with C2)
 *   - Compact-fast FAST_SG_DE_P (-20k cyc in P3a!) + Direct C2 -> Host output!
 */
#define FE_LAZY_1FIFO x16
#define FE_MUL_E10_COMPACT
#define FE_LAZY_ADD_2X
#define FE_LAZY_FAST_SUB
#define USE_XYZZ_7M2S
#define FAST_CNEG_P
#define O1_LUT8
#define NEED_SL_MADD
#define NEED_FE_FREEZE
#define NEED_SG_DE_P_SLIM
#define FAST_SG_DE_P
#define NEED_E8_C0
#define NEED_PT_ADD
#define NEED_COMB_4C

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
c0_ev1:
    .option rvc
    li      a3, 2
    mv      x28, a3
    ret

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

    .balign 4
main:
    /* Stack 280 B (8-slot bc_xyzz_add -> -56 B!): 0..255=S0..S7, 256=t_start, 260=t_p1, 264=w0/t_p2, 268=w1/t_r, 272=j */
    addi    sp, sp, -280

    /* Pop k (8w) <- x16 -> 0..31(sp), start timer at 256(sp), pop const_N (8w) <- x19 (C3) -> 64..95(sp) */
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

    /* Fused single-pass: save raw k -> 32..63(sp), CT odd-adjust k' -> b = (k'>>1)|2^255 -> 0..31(sp) */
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

    /* Wait ev4 (C1 drained d<-x17 & C2 drained z<-x18 -> x17/x18 free!) */
    li      a3, 16
    jal     ra, c0_wait_ev

    /* Distribute slices + raw k */
    lw      x17,  8(sp)         /* b[2] -> C1 */
    lw      x17, 12(sp)         /* b[3] -> C1 */
    jal     ra, c0_ev1          /* ev1 -> C1 */
    lw      x18, 16(sp)         /* b[4] -> C2 */
    lw      x18, 20(sp)         /* b[5] -> C2 */
    lw      x19, 24(sp)         /* b[6] -> C3 */
    lw      x19, 28(sp)         /* b[7] -> C3 */
    addi    a0, sp, 32
    jal     ra, c0_push19_8     /* raw k -> C3 */

    /* === Phase 1: Signed 2x4 Comb (d=8, bits 0..63; private x16!) -> XYZZ Q0 at 0..127(sp) === */
    COMB_RUN_4C 264, 272
    mv      a3, x31
    sw      a3, 260(sp)         /* t_p1 */

    /* Signal C1 (ev1) that C0 finished Phase 1 (x16 free for Q1!) */
    jal     ra, c0_ev1

    /* === Phase 2 Level 1: Q01 = Q0 + Q1 -> 0..127(sp) === */
    addi    a0, sp, 128
    li      a2, 32
    jal     ra, c0_pop16_n
    CALL_BC bc_xyzz_add

    /* === Phase 2 Level 2: E8 Y_final-Skip Parallel XYZZ Root Merge (4M+1S with C2!) === */
    jal     ra, c0_ev1          /* ev1 -> C2 */
    addi    a0, sp, 64          /* (ZZ1, ZZZ1) -> x19 (C2) */
    li      a2, 16
    jal     ra, c0_push19_n
    addi    a0, sp, 128         /* (ZZ2, ZZZ2) <- x16 (C2) */
    li      a2, 16
    jal     ra, c0_pop16_n

    /* M1: S6 (U1) = X1 * ZZ2; ev1 -> C2; pop S7 (U2) <- x16 */
    addi    a0, sp, 192
    mv      a1, sp
    addi    a2, sp, 128
    jal     ra, fe_mul
    jal     ra, c0_ev1
    addi    a0, sp, 224
    jal     ra, c0_pop16_8

    /* M2: S0 (S1) = Y1 * ZZZ2 -> push S1 -> x19 */
    mv      a0, sp
    addi    a1, sp, 32
    addi    a2, sp, 160
    jal     ra, fe_mul
    mv      a0, sp
    jal     ra, c0_push19_8

    /* P, PP -> push PP -> x19; Q, PPP -> ev1 -> C2 */
    CALL_BC bc_e8_c0_p
    addi    a0, sp, 32
    jal     ra, c0_push19_8
    CALL_BC bc_e8_c0_q
    jal     ra, c0_ev1

    /* Pop RR -> S0, ZZ_add -> S2 <- x16, X_add */
    mv      a0, sp
    jal     ra, c0_pop16_8
    addi    a0, sp, 64
    jal     ra, c0_pop16_8
    CALL_BC bc_e8_c0_x

    /* Pop (X_dbl, ZZ_dbl) (16w) <- x16 (C2) -> S4, S5; CT select X & ZZ; freeze final ZZ! */
    addi    a0, sp, 128
    li      a2, 16
    jal     ra, c0_pop16_n
    addi    a0, sp, 64
    jal     ra, fe_freeze
    li      s0, 0
    li      a2, 8
1:
    lw      a3, 0(a0)
    or      s0, s0, a3
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    s0, s0
    neg     s0, s0
    mv      a0, sp
    addi    a1, sp, 128
    jal     ra, c0_cmov8
    addi    a0, sp, 64
    addi    a1, sp, 160
    jal     ra, c0_cmov8
    addi    a0, sp, 64
    jal     ra, fe_freeze
    mv      a3, x31
    sw      a3, 264(sp)         /* t_p2 */

    /* === Phase 3: 3-Core Pipelined SafeGCD mod P (ZZ^-1 direct via e0_zz + FAST_SG_DE_P!) === */
    li      a2, 8
2:
    lw      x16, 0(a0)          /* ZZ -> C3 (a0 still sp+64!) */
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 2b
    li      a3, 8
    mv      x28, a3             /* ev3 -> C3 */

    /* Wait ev4 -> pop e0_zz <- C1 into 64(sp) */
    addi    a0, sp, 32
    li      a5, 8
1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    li      a3, 16
    jal     ra, c0_wait_ev
    jal     ra, c0_pop16_8

    sw      zero, 192(sp)       /* pp = 0 */
    li      a3, 20
    sw      a3, 204(sp)         /* iter = 20 */

    .balign 4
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
    sw      x16, 196(sp)        /* f_sign_p <- C1 */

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

    /* Push x -> x19 (C2) + ev2, wait ev4 (C2 pushed r->x16, s->x18 to Host!), push 5 cycle words -> x19 */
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

#define NEED_TBL_4C_C0
#include "p256_multi_tables.inc"
