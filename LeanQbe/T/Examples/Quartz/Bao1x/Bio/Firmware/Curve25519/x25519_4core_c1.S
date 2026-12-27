/* Core 1 (Stage 3): Distributed cswap + B/BB/z2' + Causal ev_x3_done/ev_aa_done + Parallel 85-cyc sg_limb0(f) + Local f/g!
 * Stack layout (176 B frame + 60 B MUL_FRAME_SZ = 236 B peak stack):
 *   0(sp):   z2 (32 B)           [safegcd: f (36 B) at 0..35]
 *   32(sp):  x2 / BB / t (32 B)  [safegcd: g (36 B) at 36..71, in-place!]
 *   64(sp):  B / E (32 B)        [safegcd: f_new tmp (36 B) at 72..107]
 *   96(sp):  AA (32 B)           [safegcd: 108=u, 112=v, 116=q, 120=r, 124=n_u]
 *   128(sp): k (32 B)
 *   160(sp): bit_idx (4 B), 164(sp): swap (4 B), 168(sp): word_idx (4 B), 172(sp): k_word (4 B)
 */
#define NEED_FE_SUB_X17_A_PUSH_X19
#define FE_SQR_REG_INPUT
#define NEED_FE_SUB_PREFOLD
#define NEED_FE_MADD_A24
#define MUL_WIN4_B
#define NEED_SAFEGCD_FG
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "x25519_4core_common.inc"
#include "x25519_4core_safegcd.inc"

    .balign 4
    .option norvc
    nop                         /* 8B pad shifts main jal offsets past BUG2 phantom-rs2=20 */
    nop
    .option rvc
main:
    addi    sp, sp, -176
    /* Wait for Core 0 to finish popping u from FIFO1 (event bit 0) */
    li      a0, 1
    mv      x27, a0
    mv      a0, x30

    /* Pop k <- FIFO1 -> 128(sp) */
    addi    a0, sp, 128
    li      a2, 8
    jal     ra, .Lc1_popn_x17

    /* Init z2 = 0 at 0(sp) */
    mv      a0, sp
    li      a2, 8
    .balign 4
.Lz1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lz1

    /* Setup k_word at 172(sp), bit=30 at 160(sp), swap=0 at 164(sp), word=7 at 168(sp), precompute iter0 x26=a2 & t1=b_cur_x3(8) */
    lw      a0, 156(sp)
    .option norvc
    slli    a0, a0, 1
    .option rvc
    srai    x26, a0, 31
    slli    a0, a0, 1
    sw      a0, 172(sp)
    li      a0, 30
    sw      a0, 160(sp)
    sw      x26, 164(sp)
    li      a0, 7
    sw      a0, 168(sp)
    li      t1, 8               /* b_cur_x3 = 8 (bit 3) for even iter 0! */

    .balign 4
.Lc1_loop:
    mv      a2, x26             /* 2B (0->2) */

    /* Forward swap mask a2 -> FIFO3 (Core 3) to save 128 B SRAM + 25 cyc/iter on Core 3! */
    mv      x19, a2             /* 2B (2->0) */
    /* Phase 0: Fused distributed cswap(z2, z3) with Core 3 (push z2 -> FIFO3, pop z3 <- FIFO1) */
    CSWAP_SP_FUSED_2X x19, x17  /* 66B (0->2) */

    /* [CONCURRENCY] Wait on 2-bit alternating ev_cswap_done (bits 7 & 8) BEFORE pushing z2[7] -> x16! */
    addi    a0, sp, 32          /* 2B (2->0) */
    slli    a3, t1, 4           /* 4B (0->0) 128 (even) or 256 (odd) */
    mv      x27, a3             /* 2B (0->2) */
    mv      a3, x30             /* 2B (2->0) */

    /* Phase 1+2+3: Fused B = pop(x2 <- FIFO1) - z2 (pushes z2 -> FIFO0, causally waits ev_x3_done (t1=8/16),
     * streams B[0..7] -> x19, and tail-chains directly into fe_sqr (BB = B^2 -> 32(sp))! Exchange BB/AA with C0! */
    .option norvc
    mv      a2, sp              /* 4B (0->0) */
    .option rvc
    jal     ra, fe_sub_x17_a_push_x19 /* 4B (0->0) */
    .option norvc
    addi    a0, sp, 32          /* 4B (0->0) */
    .option rvc
    FIFO_PUSH x16, a0           /* 32B (2->2) */
    addi    a0, sp, 96          /* 2B (2->0) */
    li      a1, 8               /* 2B (0->2) */
.Lc1_pop_aa:
    mv      a4, x17             /* 2B */
    sw      a4, 0(a0)           /* 2B */
    addi    a0, a0, 4           /* 2B */
    addi    a1, a1, -1          /* 2B */
    bnez    a1, .Lc1_pop_aa     /* 2B (ends at 2) */

    /* [CONCURRENCY] Signal 2-bit alternating ev_aa_done (bits 5 & 6) AFTER popping AA[7] from x17! */
    lw      a3, 160(sp)         /* 2B (2->0) */
    .option norvc
    andi    a3, a3, 1           /* 4B (0->0) */
    .option rvc
    li      a4, 32              /* 4B (0->0) */
    sll     a4, a4, a3          /* 4B (0->0) 32 (even) or 64 (odd) */
    mv      x28, a4             /* 2B (0->2) signal C2 that AA[0..7] is drained from x17! */

    /* Phase 4: E = AA - BB -> 64(sp), t = AA + a24*E -> 32(sp), z2' = E * t -> 0(sp) */
    addi    a0, sp, 64          /* 2B (2->0) */
    addi    a1, sp, 96          /* 2B (0->2) */
    addi    a2, sp, 32          /* 2B (2->0) */
    jal     ra, fe_sub          /* 4B (0->0) */

    addi    a0, sp, 32          /* 2B (0->2) */
    addi    a1, sp, 64          /* 2B (2->0) */
    .option norvc
    addi    a2, sp, 96          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_madd_a24     /* 4B (0->0) */

    mv      a0, sp              /* 2B (0->2) */
    addi    a1, sp, 64          /* 2B (2->0) */
    .option norvc
    addi    a2, sp, 32          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_mul          /* 4B (0->0) */

    /* Pre-compute next_a2 (x26), next_b_cur_x3 (t1 = (a2^6)<<2), & loop exit flag (a0 < 0) BEFORE barrier! (0 mis32!) */
    .option norvc
    lw      a0, 160(sp)         /* 4B (0->0) */
    .option rvc
    andi    a1, a0, 1           /* 4B (0->0) */
    .option norvc
    li      a2, 2               /* 4B (0->0) */
    .option rvc
    sll     a2, a2, a1          /* 4B (0->0) */
    mv      x27, a2             /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) */
    xori    t1, a2, 6           /* 4B (0->0) next_b_cur_barrier */
    slli    t1, t1, 2           /* 2B (0->2) next_b_cur_x3 = 8 or 16! */
    sw      a0, 160(sp)         /* 2B (2->0) */
    bgez    a0, 1f              /* 4B (0->0) */
    lw      a0, 168(sp)         /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) */
    bltz    a0, 2f              /* 4B (0->0) */
    sw      a0, 168(sp)         /* 2B (0->2) */
    slli    a0, a0, 2           /* 2B (2->0) */
    addi    a1, sp, 128         /* 2B (0->2) */
    add     a1, a1, a0          /* 2B (2->0) */
    lw      a0, 0(a1)           /* 2B (0->2) */
    sw      a0, 172(sp)         /* 2B (2->0) */
    li      a0, 31              /* 2B (0->2) */
    sw      a0, 160(sp)         /* 2B (2->0) */
1:  .option norvc
    lw      a0, 172(sp)         /* 4B (0->0) */
    .option rvc
    srai    a3, a0, 31          /* 4B (0->0) */
    slli    a0, a0, 1           /* 2B (0->2) */
    sw      a0, 172(sp)         /* 2B (2->0) */
    .option norvc
    lw      a4, 164(sp)         /* 4B (0->0) */
    .option rvc
    xor     x26, a4, a3         /* 4B (0->0) */
    sw      a3, 164(sp)         /* 2B (0->2) */
    li      a0, 0               /* 2B (2->0) */
2:  .option norvc
    mv      a1, x30             /* 4B (0->0) */
    .option rvc
    bgez    a0, .Lc1_loop       /* 4B (0->0) */
.Lc1_loop_done:

    /* Final distributed cswap(z2, z3) with Core 3, then push final z2 -> FIFO0 (Core 0) AFTER .Lc1_fsw! */
    lw      a2, 164(sp)
    mv      a0, sp
    li      a1, 8
.Lc1_fsw:
    lw      a3, 0(a0)
    mv      x19, a3
    mv      a4, x17
    xor     a4, a4, a3
    and     a4, a4, a2
    xor     a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc1_fsw

    /* [CONCURRENCY] Wait on bit 10 (1024) proving C0 finished final cswap & cleared bit 7! */
    .balign 4
    li      a3, 1024
    mv      x27, a3
    mv      a3, x30

    mv      a0, sp
    li      a1, 8
.Lc1_push_fz2:
    lw      a3, 0(a0)
    mv      x16, a3
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc1_push_fz2

    /* Post-ladder 4-core Pipelined SafeGCD Worker (f at 0..35, g at 36..71, f_new at 72..107): */
    addi    a0, sp, 36
    li      a2, 8
    jal     ra, .Lc1_popn_x17
    sw      zero, 68(sp)

    /* Init f = p = 2^255 - 19 at 0..35(sp) */
    li      a3, -19
    sw      a3, 0(sp)
    addi    a0, sp, 4
    li      a2, 6
    li      a3, -1
.Lc1_sg_p:
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lc1_sg_p
    .balign 4
    lui     a3, 0x80000
    addi    a3, a3, -1
    sw      a3, 28(sp)
    sw      zero, 32(sp)

    /* Seed Core 2 with initial f[0], f[1], g[0], g[1] -> x19 (and keep in a1,a2,t0,t1 for 65-cyc inline sg_limb0!) */
    li      a1, -19
    mv      x19, a1
    li      a2, -1
    mv      x19, a2
    lw      t0, 36(sp)
    mv      x19, t0
    lw      t1, 40(sp)
    mv      x19, t1
    .balign 4
    li      a3, 256
    mv      x28, a3

    li      x26, 20             /* rem = 20..1 -> decremented to 19..0! */
    .balign 4
.Lc1_sg_loop:
    mv      s0, x17             /* 2B (0->2) u <- C0 */
    mv      s1, x17             /* 2B (2->0) v <- C0 */
    .option norvc
    addi    x26, x26, -1        /* 4B (0->0) rem = 19..0 */
    .option rvc
    beqz    x26, .Lc1_sg_last   /* 4B (0->0) */

    /* Inline register-resident ~65-cyc sg_limb0(f): compute f_new[0] -> x16 (parallel with C2's g_new[0]!) */
    mul     a5, s0, a1          /* 4B (0) u * f0 */
    mulhsu  gp, s0, a1          /* 4B (0) */
    mul     a3, s1, t0          /* 4B (0) v * g0 */
    mulhsu  tp, s1, t0          /* 4B (0) */
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    sltu    a3, a5, a3          /* 4B (0) */
    srli    a5, a5, 30          /* 2B (0->2) */
    add     gp, gp, a3          /* 2B (2->0) */
    mul     a3, s0, a2          /* 4B (0) u * f1 */
    mul     a4, s1, t1          /* 4B (0) v * g1 */
    add     a3, a3, a4          /* 2B (0->2) */
    add     a3, a3, gp          /* 2B (2->0) */
    slli    a3, a3, 2           /* 2B (0->2) */
    or      a3, a3, a5          /* 2B (2->0) */
    mv      x16, a3             /* 2B (0->2) f_new[0] -> C0! */

    /* Pop q, r <- x17, save (q,r) & compute full f_new, g_new (100% hidden behind C0's divsteps_n!) */
    mv      a3, x17             /* 2B (2->0) q */
    mv      a4, x17             /* 2B (0->2) r */
    sw      a3, 116(sp)         /* 2B (2->0) */
    sw      a4, 120(sp)         /* 2B (0->2) */
    .balign 4
    srli    t1, x26, 1          /* 4B (0) n_unsigned = min(8, (rem >> 1) + 2) */
    addi    t1, t1, 2           /* 2B (0->2) */
    li      a4, 8               /* 2B (2->0) */
    blt     t1, a4, 1f          /* 4B (0) */
    li      t1, 8               /* 2B */
1:  .balign 4
    sw      t1, 124(sp)         /* 2B (0->2) */
    addi    a0, sp, 72          /* 2B (2->0) f_new -> 72(sp) (s0=u, s1=v still live!) */
    mv      a1, sp              /* 2B (0->2) */
    addi    a2, sp, 36          /* 2B (2->0) */
    jal     ra, sg_update_fg    /* 4B (0) */

    lw      s0, 116(sp)         /* 2B (0->2) q */
    lw      s1, 120(sp)         /* 2B (2->0) r */
    lw      t1, 124(sp)         /* 2B (0->2) n_u */
    addi    a0, sp, 36          /* 2B (2->0) g_new -> 36(sp) IN-PLACE! */
    mv      a1, sp              /* 2B (0->2) */
    mv      a2, a0              /* 2B (2->0) */
    jal     ra, sg_update_fg    /* 4B (0) */

    /* Copy f_new[0..n_u] (72(sp)) -> f[0..n_u] (0(sp)) */
    lw      t1, 124(sp)
    addi    t1, t1, 1
    mv      a0, sp
    .balign 4
1:  lw      a4, 72(a0)
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, 1b

    /* [CONCURRENCY] Wait on bit 7 (128: C0 drained g_new[0] from x19) & clear bit 7! */
    .balign 4
    li      a3, 128
    mv      x27, a3
    mv      a4, x30
    mv      x29, a3

    /* Skip pushing f[0..1], g[0..1] after iter 1 (iter 20 doesn't need sg_limb0!) */
    .balign 4
    addi    a4, x26, -1
    beqz    a4, .Lc1_sg_loop

    lw      a1, 0(sp)
    mv      x19, a1
    lw      a2, 4(sp)
    mv      x19, a2
    lw      t0, 36(sp)
    mv      x19, t0
    lw      t1, 40(sp)
    mv      x19, t1
    .balign 4
    li      a3, 256             /* bit 8: signal C2 that f[0..1], g[0..1] are ready in x19! */
    mv      x28, a3
    j       .Lc1_sg_loop

    .balign 4
.Lc1_sg_last:
    /* Iter 20 (final): compute f_sign = ((u*f + v*g) >> 30)[2] -> x16 (Core 0)! */
    addi    a0, sp, 72
    mv      a1, sp
    addi    a2, sp, 36
    li      t1, 2
    jal     ra, sg_update_fg
    mv      x16, a5

.Lc1_done:
    j       .Lc1_done

    .balign 4
.Lc1_popn_x17:
1:  mv      a4, x17
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    ret
