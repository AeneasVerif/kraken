/*
 * Core 3: Baochip-1x BIO 4-Core P-256 Full ECDSA Signing (r, s) — B2-Opt Round 3
 *   - Phase 1: E10_cmp (3,309 cyc) + 0 B 2*Q->-Q-Q + O(1) LUT + XYZZ 7M+2S + Step-0 mmadd
 *   - Phase 2: Balanced 2-Core SafeGCD mod N MASTER (E2 3x-unrolled divsteps_n + shrinking sg_fg -> -4k!)
 *   - Phase 3: 3-Core SafeGCD mod P WORKER (sg_limb0 + shrinking sg_fg)
 */
#define FE_LAZY_1FIFO x19
#define FE_MUL_E10_COMPACT
#define FE_LAZY_ADD_2X
#define FE_LAZY_FAST_SUB
#define USE_XYZZ_7M2S
#define FAST_CNEG_P
#define O1_LUT8
#define NEED_SL_MADD
#define NEED_BLEP001_SG_FG
#define NEED_DIVSTEPS_2X
#define NEED_INIT_P_9
#define NEED_INIT_N_9
#define NEED_COMB_4C

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "p256_lazy_red.inc"
#include "p256_multi_common.inc"

    .balign 2
c3_wait_ev:
    .option rvc
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret

/* Zero-copy ping-pong fg_worker: f alternates 0(sp) <-> 72(sp) via 140(sp) (saves ~2.5k cyc & -12 B!) */
    .balign 2
fg_worker:
    sw      ra, 128(sp)
    sw      a0, 132(sp)
    sw      zero, 140(sp)       /* f_off = 0 (alternates 0 <-> 72!) */
    li      a3, -1
    sw      a3, 136(sp)
    li      a3, 20
    sw      a3, 124(sp)
    .balign 4
.Lfgw_loop:
    lw      a3, 132(sp)
    beqz    a3, .Lfgw_pop_uvqr
    lw      a0, 136(sp)
    lw      a4, 140(sp)
    add     a4, sp, a4
    lw      a1, 0(a4)           /* f_cur[0] */
    lw      a2, 36(sp)          /* g[0] */
    jal     ra, divsteps_n
    sw      a0, 136(sp)
    sw      s0, 108(sp)
    sw      s1, 112(sp)
    sw      t0, 116(sp)
    sw      t1, 120(sp)
    mv      x17, s0
    mv      x17, s1
    mv      x17, t0
    mv      x17, t1
    j       .Lfgw_after_ds

.Lfgw_pop_uvqr:
    mv      s0, x19
    mv      s1, x19
    sw      s0, 108(sp)
    sw      s1, 112(sp)
    sw      x19, 116(sp)
    sw      x19, 120(sp)

.Lfgw_after_ds:
    lw      a5, 124(sp)
    addi    a5, a5, -1
    sw      a5, 124(sp)
    beqz    a5, .Lfgw_last

    lw      a3, 132(sp)
    bnez    a3, .Lfgw_shrink
    lw      a1, 140(sp)
    add     a1, sp, a1
    addi    a2, sp, 36
    jal     ra, sg_limb0
    mv      x17, a3
    lw      s0, 116(sp)
    lw      s1, 120(sp)
    jal     ra, sg_limb0
    mv      x17, a3

.Lfgw_shrink:
    lw      a3, 124(sp)
    li      t1, 8
    li      a4, 11
    bge     a3, a4, 2f
    addi    a3, a3, 1
    srli    a3, a3, 1
    addi    a3, a3, 2
    mv      t1, a3
2:
    mv      x26, t1
    lw      a1, 140(sp)
    xori    a0, a1, 72          /* f_next_off */
    add     a0, a0, sp
    add     a1, a1, sp          /* f_cur (2B c.add!) */
    addi    a2, sp, 36
    lw      s0, 108(sp)
    lw      s1, 112(sp)
    jal     ra, sg_update_fg

    lw      a1, 140(sp)
    xori    a4, a1, 72
    sw      a4, 140(sp)         /* flip f_off! */
    add     a1, a1, sp          /* f_cur still intact! */
    addi    a0, sp, 36
    mv      a2, a0
    lw      s0, 116(sp)
    lw      s1, 120(sp)
    mv      t1, x26
    jal     ra, sg_update_fg
    j       .Lfgw_loop

.Lfgw_last:
    lw      a1, 140(sp)
    xori    a0, a1, 72
    add     a0, a0, sp
    add     a1, a1, sp
    addi    a2, sp, 36
    lw      s0, 108(sp)
    lw      s1, 112(sp)
    li      t1, 2
    jal     ra, sg_update_fg
    mv      x17, a5
    lw      ra, 128(sp)
    ret

    .balign 4
main:
    /* Stack 304 B (-304 avoids BUG2 on -300): 0..255=XYZZ slots 0..7, 256..287=raw k, 288=w0, 292=w1, 296=j */
    addi    sp, sp, -304

    LA_RO   a0, const_N
    li      a2, 8
1:
    lw      x19, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    li      a0, 32
    jal     ra, c3_wait_ev

    sw      x19, 288(sp)
    sw      x19, 292(sp)
    addi    a0, sp, 256
    li      a2, 8
2:
    sw      x19, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 2b

    /* === Phase 1: Signed 2x4 Comb (d=8, bits 192..255; private x19!) -> XYZZ Q3 at 0..127(sp) === */
    COMB_RUN_4C 288, 296

    li      a0, 4
    jal     ra, c3_wait_ev
    mv      a0, sp
    li      a2, 32
3:
    lw      x18, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 3b

    /* === Phase 2: Balanced SafeGCD mod N MASTER (E2 2x divsteps_n + shrinking sg_fg!) === */
    mv      a0, sp
    jal     ra, init_n_9
    addi    a0, sp, 256
    addi    a1, sp, 36
    li      a2, 8
4:
    lw      a3, 0(a0)
    sw      a3, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 4b
    sw      zero, 68(sp)
    li      a0, 1
    jal     ra, fg_worker

    /* === Phase 3: 3-Core SafeGCD mod P WORKER === */
    mv      a0, sp
    jal     ra, init_p_9
    li      a0, 8
    jal     ra, c3_wait_ev
    addi    a0, sp, 36
    li      a2, 8
5:
    sw      x16, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 5b
    sw      zero, 68(sp)
    lw      x17, 36(sp)
    li      a0, 0
    jal     ra, fg_worker

.Lc3_done:
    j       .Lc3_done

#define NEED_CONST_N
#define NEED_TBL_4C_C3
#include "p256_multi_tables.inc"
