/*
 * Core 1: Baochip-1x BIO 3-Core P-256 Full ECDSA Signing (r, s) — B2-Opt Round 4
 *   - E10_cmp (3,309 cyc) + 0 B 2*Q->-Q-Q + RVC FAST_SUB + O(1) LUT + E2 0-mis32 sg_update_fg & 90c sg_limb0!
 */
#define FE_LAZY_1FIFO x17
#define FE_MUL_E10_COMPACT
#define FE_LAZY_FAST_SUB
#define USE_XYZZ_7M2S
#define FAST_CNEG_P
#define O1_LUT8
#define NEED_SL_MADD
#define NEED_BLEP001_SG_FG
#define NEED_SG_DE_N_SLIM
#define FAST_SG_DE_N
#define NEED_INIT_P_9
#define NEED_COMB_3C

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "p256_lazy_red.inc"
#include "p256_multi_common.inc"

    .balign 2
c1_wait_ev:
    .option rvc
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret

    .balign 2
c1_de_step:
    .option rvc
    lw      a5, 16(sp)
    xori    a4, a5, 64
    addi    a0, sp, 144
    add     a1, a0, a5
    addi    a2, a1, 32
    add     a0, a0, a4
    lw      s0, 0(sp)
    lw      s1, 4(sp)
    beqz    a3, 1f
    lw      s0, 8(sp)
    lw      s1, 12(sp)
    sw      a4, 16(sp)
    addi    a0, a0, 32
1:
    j       sg_update_de_n

/* Zero-copy ping-pong fg_de_worker (all locals at 0..32(sp) -> 2B c.lwsp/c.swsp!):
 *   0..15=u,v,q,r, 16=pp, 20=iter, 24=mode, 28=ra, 32=f_off (36 <-> 108 via xori 72!),
 *   36..71=f0, 72..107=g, 108..143=f1, 144..271=d0,e0,d1,e1 */
    .balign 2
fg_de_worker:
    .option rvc
    sw      ra, 28(sp)
    sw      a0, 24(sp)
    li      a3, 36
    sw      a3, 32(sp)          /* f_off = 36 (alternates 36 <-> 108 via xori 72!) */
    sw      zero, 16(sp)        /* pp = 0 */
    li      a3, 20
    sw      a3, 20(sp)          /* iter = 20 */

    .balign 2
.Lfgd_loop:
    mv      s0, x17
    mv      s1, x17
    sw      s0, 0(sp)
    sw      s1, 4(sp)
    sw      x17, 8(sp)
    sw      x17, 12(sp)

    lw      a5, 20(sp)
    addi    a5, a5, -1
    sw      a5, 20(sp)
    beqz    a5, .Lfgd_last

    lw      a1, 32(sp)
    add     a1, a1, sp
    addi    a2, sp, 72
    jal     ra, sg_limb0
    mv      x18, a3
    lw      s0, 8(sp)
    lw      s1, 12(sp)
    jal     ra, sg_limb0
    mv      x18, a3

    lw      a3, 20(sp)
    li      t1, 8
    li      a4, 11
    bge     a3, a4, 2f
    addi    a3, a3, 1
    srli    a3, a3, 1
    addi    a3, a3, 2
    mv      t1, a3
2:
    mv      x26, t1
    lw      a1, 32(sp)
    xori    a0, a1, 72
    add     a0, a0, sp
    add     a1, a1, sp
    addi    a2, sp, 72
    lw      s0, 0(sp)
    lw      s1, 4(sp)
    jal     ra, sg_update_fg

    lw      a1, 32(sp)
    xori    a4, a1, 72
    sw      a4, 32(sp)
    add     a1, a1, sp
    addi    a0, sp, 72
    mv      a2, a0
    lw      s0, 8(sp)
    lw      s1, 12(sp)
    mv      t1, x26
    jal     ra, sg_update_fg

    lw      a3, 24(sp)
    beqz    a3, .Lfgd_loop

    li      a3, 0
    jal     ra, c1_de_step
    li      a3, 1
    jal     ra, c1_de_step
    j       .Lfgd_loop

.Lfgd_last:
    lw      a1, 32(sp)
    xori    a0, a1, 72
    add     a0, a0, sp
    add     a1, a1, sp
    addi    a2, sp, 72
    li      t1, 2
    jal     ra, sg_update_fg
    sw      a5, 8(sp)

    lw      a3, 24(sp)
    beqz    a3, .Lfgd_ret_p
    li      a3, 0
    jal     ra, c1_de_step
    addi    a0, sp, 144
    li      a2, 8
1:
    lw      x18, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
.Lfgd_ret_p:
    lw      x18, 8(sp)
    lw      ra, 28(sp)
    ret

    .balign 2
main:
    /* Stack 304 B: 0..255=XYZZ slots 0..7, 256..287=raw k, 288..299=slice1, 300=j */
    addi    sp, sp, -304

    li      a0, 16
    jal     ra, c1_wait_ev

    sw      x17, 288(sp)
    sw      x17, 292(sp)
    sw      x17, 296(sp)
    addi    a0, sp, 256
    li      a2, 8
1:
    sw      x19, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b

    /* === Phase 1: Signed 2x4 Comb (d=11, bits 88..175; private x17!) -> XYZZ Q1 at 0..127(sp) === */
    COMB_RUN_3C 11, 288, 300

    /* Wait ev1 (C0 finished Phase 1; x16 free!), push Q1 (32w) -> x16, signal ev4 -> C2 */
    li      a0, 2
    jal     ra, c1_wait_ev
    mv      a0, sp
    li      a2, 32
2:
    lw      x16, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 2b
    li      a0, 16
    mv      x28, a0

    /* === Phase 2: 2-Core SafeGCD mod N (f=N at 36(sp), g=k at 72(sp), d0=144(sp), e0=176(sp)) === */
    addi    a0, sp, 36
    li      a2, 8
3:
    sw      x17, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 3b
    sw      zero, 68(sp)

    addi    a0, sp, 256
    addi    a1, sp, 72
    addi    a2, sp, 144
    li      a5, 8
4:
    lw      a3, 0(a0)
    sw      a3, 0(a1)
    sw      zero, 0(a2)
    sw      x17, 32(a2)         /* e0_n <- C2 directly into 176..207(sp)! */
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 4b
    sw      zero, 104(sp)

    li      a0, 1
    jal     ra, fg_de_worker

    /* === Phase 3: 3-Core SafeGCD mod P (f=P at 36(sp), g=ZZ at 72(sp)) === */
    addi    a0, sp, 36
    jal     ra, init_p_9
    li      a0, 8
    jal     ra, c1_wait_ev
    addi    a0, sp, 72
    li      a2, 8
5:
    sw      x16, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 5b
    sw      zero, 104(sp)
    lw      x18, 72(sp)
    li      a0, 0
    jal     ra, fg_de_worker

.Lc1_done:
    j       .Lc1_done

#define NEED_CONST_KN4
#define NEED_TBL_3C_C1
#include "p256_multi_tables.inc"
