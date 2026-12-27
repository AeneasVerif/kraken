/* Core 0 (Stage 3): Distributed cswap + (3,3,2) split z3' (rows 5..7) + Pure 5x SWAR m=-delta-1/2 divsteps_n Master!
 * Stack layout (148 B frame + 56 B MUL_FRAME_SZ = 204 B peak stack!! Reclaimed 48 B dead stack!):
 *   0(sp):   x2  (32 B)
 *   32(sp):  swap (4 B), 36(sp): bit (4 B), 40(sp): word (4 B), 44(sp): k_word (4 B)
 *            [safegcd: z2 -> d (32 B) at 32..63(sp)]
 *   48(sp):  A / AA (32 B)       [safegcd: p (32 B) at 64..95(sp), 96=rem, 100=divsteps_n ra, 104=f_sign]
 *   80(sp):  x1  (32 B)
 *   112(sp): k   (32 B)
 *   144(sp): start_cycle (4 B)
 */
#define NEED_FE_ADD_X16
#define FE_SQR_REG_INPUT
#define MUL_WIN4_SH_PP
#define MUL_WIN4_SH_PP_FAST_J0
#define MUL_A_FIFO x16
#define NEED_SPLIT_MUL_3ROWS_3X
#define SPLIT_MUL_3ROWS_FAST_K0
#define SPLIT_MUL_FIFO x19
#define MUL_B_FIFO x16
#define NEED_SAFEGCD_DIVSTEPS
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "x25519_4core_common.inc"
#include "x25519_4core_safegcd.inc"

    .balign 4
fe_freeze:
    .option norvc
    lw      a5, 28(a0)          /* 4B (0) */
    .option rvc
    srli    t0, a5, 31          /* 4B (0) */
    slli    a5, a5, 1           /* 2B (0->2) */
    srli    a5, a5, 1           /* 2B (2->0) */
    .option norvc
    li      a3, 19              /* 4B (0) FIX: 2^255 = 19 mod p (was 38!) */
    .option rvc
    mul     t0, t0, a3          /* 4B (0) */

    mv      s0, a0              /* 2B (0->2) */
    li      a2, 7               /* 2B (2->0) */
.Lfrz_p1:
    lw      a3, 0(s0)           /* 2B (0->2) */
    add     a3, a3, t0          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0) */
    sw      a3, 0(s0)           /* 2B (0->2) */
    addi    s0, s0, 4           /* 2B (2->0) */
    addi    a2, a2, -1          /* 2B (0->2) */
    bnez    a2, .Lfrz_p1        /* 2B (2->0) */
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 0(s0)           /* 2B (2->0) */

    addi    sp, sp, -32         /* 2B (0->2) */
    li      t0, 19              /* 2B (2->0) */
    mv      s0, a0              /* 2B (0->2) */
    mv      s1, sp              /* 2B (2->0) */
    .option norvc
    li      a2, 8               /* 4B (0) */
    .option rvc
.Lfrz_p2:
    .option norvc
    lw      a3, 0(s0)           /* 4B (0) */
    .option rvc
    add     a4, a3, t0          /* 4B (0) */
    sltu    t0, a4, t0          /* 4B (0) */
    sw      a4, 0(s1)           /* 2B (0->2) */
    addi    s0, s0, 4           /* 2B (2->0) */
    addi    s1, s1, 4           /* 2B (0->2) */
    addi    a2, a2, -1          /* 2B (2->0) */
    bnez    a2, .Lfrz_p2        /* 2B (0->2) */

    .balign 4
    srai    t0, a4, 31          /* 4B (0) */
    slli    a4, a4, 1           /* 2B (0->2) */
    srli    a4, a4, 1           /* 2B (2->0) */
    sw      a4, -4(s1)          /* 4B (0) */

    mv      s0, a0              /* 2B (0->2) */
    mv      s1, sp              /* 2B (2->0) */
    li      a2, 8               /* 2B (0->2) */
.Lfrz_sel:
    lw      a3, 0(s0)           /* 2B (2->0) */
    lw      a4, 0(s1)           /* 2B (0->2) */
    xor     a4, a4, a3          /* 2B (2->0) */
    and     a4, a4, t0          /* 2B (0->2) */
    xor     a3, a3, a4          /* 2B (2->0) */
    sw      a3, 0(s0)           /* 2B (0->2) */
    addi    s0, s0, 4           /* 2B (2->0) */
    addi    s1, s1, 4           /* 2B (0->2) */
    addi    a2, a2, -1          /* 2B (2->0) */
    bnez    a2, .Lfrz_sel       /* 2B (0->2) */

    addi    sp, sp, 32          /* 2B (2->0) */
    ret                         /* 2B (0->2) */

/* Helper: write p = 2^255 - 19 to 64..95(sp) */
    .balign 4
.Linit_p:
    li      a3, -19
    sw      a3, 64(sp)
    addi    a0, sp, 68
    li      a1, 6
    li      a3, -1
.Linit_p_lp:
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Linit_p_lp
    srli    a3, a3, 1
    sw      a3, 92(sp)
    ret

    .balign 4
    .option norvc
    nop
    nop
    .option rvc
main:
    addi    sp, sp, -148

    /* Pop k from FIFO0 -> 112(sp), u from FIFO1 -> x1 (80(sp)) */
    addi    a0, sp, 112
    addi    a1, sp, 80
    li      a2, 8
.Lpop_ku:
    mv      a4, x16
    sw      a4, 0(a0)
    mv      a4, x17
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lpop_ku

    /* Signal Core 1 (event bit 0) that FIFO1 is free */
    li      a0, 1
    mv      x28, a0

    /* Start cycle timer */
    mv      a0, x31
    sw      a0, 144(sp)

    /* Clamp k */
    lw      a0, 112(sp)
    andi    a0, a0, -8
    sw      a0, 112(sp)
    lw      a0, 140(sp)
    slli    a0, a0, 1
    srli    a0, a0, 1
    li      a1, 1
    slli    a1, a1, 30
    or      a0, a0, a1
    sw      a0, 140(sp)

    /* Clear bit 255 of u (x1 at 80(sp)) */
    lw      a0, 108(sp)
    slli    a0, a0, 1
    srli    a0, a0, 1
    sw      a0, 108(sp)

    /* Broadcast x1 -> Core 2 & Core 3 FIRST (causally before Core 1 receives k and pushes a2 -> x19!),
     * then broadcast k -> Core 1 (FIFO1) & Core 2 (FIFO2)! */
    addi    a0, sp, 80
    li      a2, 8
.Lbcast_x1:
    lw      a4, 0(a0)
    mv      x18, a4
    mv      x19, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lbcast_x1
    /* Broadcast k -> Core 1 (FIFO1) only (Core 2 receives forwarded swap mask a2 <- FIFO2!) */
    li      a2, 8
.Lbcast_k:
    lw      a4, 0(a0)
    mv      x17, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lbcast_k

    /* Init x2 = 1 at 0(sp) */
    .balign 4
    mv      a0, sp
    li      a2, 8
.Lz0:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lz0
    li      a0, 1
    sw      a0, 0(sp)

    /* Setup k_word at 44(sp), swap=0 at 32(sp), bit=30 at 36(sp), word=7 at 40(sp), precompute iter0 x26=a2 */
    lw      a0, 140(sp)
    .option norvc
    slli    a0, a0, 1
    .option rvc
    srai    x26, a0, 31
    slli    a0, a0, 1
    sw      a0, 44(sp)
    sw      x26, 32(sp)
    li      a0, 30
    sw      a0, 36(sp)
    li      a0, 7
    sw      a0, 40(sp)
    li      t1, 8               /* b_cur_x3 = 8 (bit 3) for even iter 0! */

    .balign 4
.Lc0_ladder:
    mv      a2, x26             /* 2B (0->2) */
    mv      x18, a2             /* 2B (2->0) forward swap mask -> Core 2! */

    /* Phase 0: Fused distributed cswap(x2, x3) with Core 2 (push x2 -> FIFO2, pop x3 <- FIFO0) */
    CSWAP_SP_FUSED_2X x18, x16  /* 66B (0->2) */
    addi    a0, sp, 48          /* 2B (2->0) c.addi4spn */
    slli    a3, t1, 4           /* 4B (0->0) b_cur_cswap = 128 (even) or 256 (odd) */
    mv      x28, a3             /* 2B (0->2) signal C1 & C3 that C0/C2 finished cswap! */
    .balign 4
    /* Phase 1+2+3: Register-fed A = x2 + pop(z2 <- FIFO0) & push x2 -> FIFO1, wait ev_x3_done (t1),
     * stream A -> FIFO2, and tail-chain directly into fe_sqr (AA = A^2 -> 48(sp))! Then push AA -> Core 1 (FIFO1)! */
    .option norvc
    jal     ra, fe_add_x16      /* 4B (0->0) streams A -> x18 & tail-chains -> fe_sqr -> 48(sp)! */
    .option rvc
    addi    a0, sp, 48          /* 2B (0->2) */
    FIFO_PUSH x17, a0           /* 32B (2->2) */

    /* Phase 4: x2' = pop(BB <- FIFO0) * AA -> 0(sp) (MUL_A_FIFO x16 eliminates FIFO_POP BB!) */
    mv      a0, sp              /* 2B (2->0) */
    .option norvc
    addi    a2, sp, 48          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_mul          /* 4B (0->0) */

    /* (3,3,2) Split z3' = x1 * t: pop t[5..7] directly from FIFO0, compute rows 5..7 -> stream 11w -> FIFO3! */
    .option norvc
    addi    a1, sp, 80          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_mul_3rows_push /* 4B (0->0) */

    /* Pre-compute next_a2 (x26) & loop exit flag (a0 < 0) BEFORE 2-bit alternating event barrier! (0 mis32!) */
    .option norvc
    lw      a0, 36(sp)          /* 4B (0->0) */
    .option rvc
    andi    a1, a0, 1           /* 4B (0->0) */
    .option norvc
    li      a2, 2               /* 4B (0->0) */
    .option rvc
    sll     a2, a2, a1          /* 4B (0->0) */
    mv      x27, a2             /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) c.addi! */
    xori    t1, a2, 6           /* 4B (0->0) next_b_cur_barrier */
    slli    t1, t1, 2           /* 2B (0->2) next_b_cur_x3 = 8 or 16! */
    sw      a0, 36(sp)          /* 2B (2->0) */
    bgez    a0, 1f              /* 4B (0->0) */
    lw      a0, 40(sp)          /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) */
    bltz    a0, 2f              /* 4B (0->0) */
    sw      a0, 40(sp)          /* 2B (0->2) */
    slli    a0, a0, 2           /* 2B (2->0) */
    addi    a1, sp, 112         /* 2B (0->2) */
    add     a1, a1, a0          /* 2B (2->0) */
    lw      a0, 0(a1)           /* 2B (0->2) */
    sw      a0, 44(sp)          /* 2B (2->0) */
    li      a0, 31              /* 2B (0->2) */
    sw      a0, 36(sp)          /* 2B (2->0) */
1:  .option norvc
    lw      a0, 44(sp)          /* 4B (0->0) */
    .option rvc
    srai    a3, a0, 31          /* 4B (0->0) */
    slli    a0, a0, 1           /* 2B (0->2) */
    sw      a0, 44(sp)          /* 2B (2->0) */
    .option norvc
    lw      a4, 32(sp)          /* 4B (0->0) */
    .option rvc
    xor     x26, a4, a3         /* 4B (0->0) */
    sw      a3, 32(sp)          /* 2B (0->2) */
    li      a0, 0               /* 2B (2->0) */
2:  .option norvc
    mv      a1, x30             /* 4B (0->0) */
    .option rvc
    bgez    a0, .Lc0_ladder     /* 4B (0->0) */
.Lc0_ladder_done:

    /* Final distributed cswap(x2, x3) with Core 2, then receive final z2 from Core 1 via FIFO0 */
    lw      a2, 32(sp)
    mv      a0, sp
    li      a1, 8
.Lc0_fsw:
    lw      a3, 0(a0)
    mv      x18, a3
    mv      a4, x16
    xor     a4, a4, a3
    and     a4, a4, a2
    xor     a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc0_fsw

    /* Clear leftover ladder bit 7 (128) & signal bit 10 (1024) so C1 pushes final z2 AFTER final cswap! */
    .balign 4
    li      a3, 128
    mv      x29, a3
    slli    a3, a3, 3
    mv      x28, a3

    /* Pop final z2 <- FIFO0 (from Core 1) -> 32(sp), freeze in-place, push -> FIFO1 (Core 1)! */
    addi    a0, sp, 32
    li      a1, 8
1:  mv      a4, x16
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    addi    a0, sp, 32
    jal     ra, fe_freeze

    addi    a0, sp, 32
    li      a2, 8
.Lc0_sg_z:
    lw      a4, 0(a0)
    mv      x17, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lc0_sg_z

    /* 4-Core Parallel Pipelined Bernstein-Yang safegcd Master (5x SWAR m = -delta - 1/2!):
     *   a0 = m (init -1), a1 = f0 (init -19), a2 = g0 (z2_frozen[0]), 96(sp) = rem (20..0) */
    li      a0, -1
    li      a1, -19
    lw      a2, 32(sp)
    li      a3, 20
    sw      a3, 96(sp)

    .balign 4
.Lc0_sg_loop:
    lw      a3, 96(sp)          /* 2B (0->2) */
    addi    a3, a3, -1          /* 2B (2->0) rem = 19..0 */
    sw      a3, 96(sp)          /* 2B (0->2) */
    li      t2, 3               /* 2B (2->0) 3*5 = 15 (+15 = 30 steps) */
    bnez    a3, 1f              /* 2B (0->2) */
    li      t2, 2               /* 2B (2->0) 2*5 = 10 (+10 = 20 steps) */
1:  .balign 4
    jal     ra, divsteps_n      /* a0=m', s0=u, s1=v, t0=q, t1=r (0 B stack!) */

    lw      a3, 96(sp)          /* 2B (0->2) */
    beqz    a3, .Lc0_sg_last    /* 2B (2->0) */

    /* Wake C1 (u,v -> x17) AND C2 (q,r -> x18) immediately for parallel 85-cyc sg_limb0! */
    mv      x17, s0             /* u -> C1 */
    mv      x17, s1             /* v -> C1 */
    mv      x18, t0             /* q -> C2 */
    mv      x18, t1             /* r -> C2 */
    mv      x17, t0             /* q -> C1 */
    mv      x17, t1             /* r -> C1 */
    mv      x18, s0             /* u -> C2 */
    mv      x18, s1             /* v -> C2 */

    /* Pop next f0 <- x16 (C1), causally wait bit 9 (512: C2 pushed g_new[0] -> x19!), pop g0 <- x19, set bit 7 (128)! */
    mv      a1, x16
    .balign 4
    li      a3, 512             /* bit 9: wait for C2 to finish popping f/g & pushing g_new[0] -> x19! */
    mv      x27, a3
    mv      a2, x30
    mv      x29, a3             /* clear bit 9! */
    mv      a2, x19             /* pop g_new[0] <- C2 (100% causally safe!) */
    .balign 4
    li      a3, 128             /* bit 7: causally proves C0 drained g_new[0] from x19! */
    mv      x28, a3
    j       .Lc0_sg_loop

    .balign 4
.Lc0_sg_last:
    mv      x17, s0             /* u -> C1 */
    mv      x17, s1             /* v -> C1 */
    mv      x18, s0             /* u -> C2 */
    mv      x18, s1             /* v -> C2 */

    mv      a5, x16             /* f_sign <- C1 (FIFO0) */
    sw      a5, 104(sp)

    /* Pop final d'[0..7] <- x19 (from C2, causally empty!) -> 32(sp), freeze in-place */
    addi    a0, sp, 32
    li      a1, 8
1:  mv      a4, x19
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    addi    a0, sp, 32
    jal     ra, fe_freeze

    jal     ra, .Linit_p

    .balign 4
    lw      s0, 104(sp)
    srai    s0, s0, 31
    li      t0, 0
    addi    a0, sp, 64
    addi    a1, sp, 32
    li      a2, 8
    .balign 4
.Lc0_cneg:
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    sltu    a5, a3, a4
    .option norvc
    sub     a3, a3, a4
    .option rvc
    sltu    s1, a3, t0
    sub     a3, a3, t0
    add     t0, a5, s1
    xor     a3, a3, a4
    and     a3, a3, s0
    xor     a4, a4, a3
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lc0_cneg

    /* Push d (z2^-1 at 32(sp)) -> FIFO0 (empty after safegcd!) for MUL_A_FIFO x16 fe_mul! */
    addi    a0, sp, 32
    li      a1, 8
1:  lw      a4, 0(a0)
    mv      x16, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    mv      a0, sp
    mv      a2, sp
    .balign 4
    jal     ra, fe_mul

    mv      a0, sp
    jal     ra, fe_freeze

    mv      a3, x31
    lw      a4, 144(sp)
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    mv      a0, sp
    li      a2, 8
.Lpush_res:
    lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lpush_res
    mv      x19, a3
    .word   0x00000000
