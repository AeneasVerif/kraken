/* Core 2 (Stage 3): Distributed cswap + D/DA/x3' + Causal ev_aa_done + (3,3,2) split z3' + Parallel 65-cyc sg_limb0(g) + b30 sg_update_de!
 * Stack layout (144 B frame + 56 B MUL_FRAME_SZ = 200 B peak stack):
 *   0(sp):   x3 (32 B)           [safegcd: d (32 B), in-place!]
 *   32(sp):  D / DA / s (32 B)   [safegcd: e (32 B)]
 *   64(sp):  x1 (32 B)           [safegcd: 64=rem, 84=q, 88=r]
 *   96(sp):  k (32 B)            [safegcd: d' tmp (32 B)]
 *   128(sp): bit_idx (4 B), 132(sp): swap (4 B), 136(sp): word_idx (4 B), 140(sp): k_word (4 B)
 */
#define NEED_FE_ADD_X18
#define NEED_FE_SUB_X18_B
#define MUL_WIN4_B
#define MUL_WIN4_B_FAST_J0
#define MUL_WIN4_B_FAST_J0_P2
#define MUL_A_FIFO x18
#define FE_SQR_REG_INPUT
#define NEED_SPLIT_MUL_3ROWS_3X
#define SPLIT_MUL_3ROWS_FAST_K0
#define SPLIT_MUL_FIFO x17
#define MUL_B_FIFO x18
#define NEED_SAFEGCD_DE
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
    nop
    .option rvc
main:
    addi    sp, sp, -144
    /* Pop x1 (64..95) in ONE 8-word loop & mirror x1 -> x3 (0..31)! */
    mv      a0, sp
    li      t1, 8
.Lc2_init_x:
    mv      a4, x18
    sw      a4, 64(a0)
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Lc2_init_x

    /* Init 128(sp) = (254 << 9) | 0xAA = 130218 = (32 << 12) - 854 (even iter: bits 1, 3, 5, 7) */
    .balign 4
    .option norvc
    lui     a0, 32
    .option rvc
    addi    a0, a0, -854
    sw      a0, 128(sp)

    .balign 4
.Lc2_loop:
    /* Pop forwarded swap mask a2 <- FIFO2 (from Core 0!) */
    mv      a2, x18             /* 2B (0->2) */

    /* Phase 0: Fused distributed cswap(x3, x2) with Core 0 (8x lockstep with all 4 cores!) */
    CSWAP_SP_FUSED x16, x18     /* 112B (2->2) */

    /* Phase 1+2: Fused D = x3 - pop(z3 <- FIFO2) & push x3 -> FIFO3 (Core 3) -> 32(sp) */
    addi    a0, sp, 32          /* 2B (2->0) */
    .option norvc
    mv      a1, sp              /* 4B (0->0) */
    .option rvc
    jal     ra, fe_sub_x18_b    /* 4B (0->0) */

    /* Phase 3+4: DA = pop(A <- FIFO2) * D -> 32(sp), wait ev_aa_done (bits 5 & 6 = mask 96) BEFORE pushing DA -> x19
     * (causally proves C1 pushed B[0..7] -> x19 & drained AA[0..7] <- x17!), then fe_add_x18 -> fe_sqr -> x3'! */
    addi    a0, sp, 32          /* 2B (0->2) */
    addi    a2, sp, 32          /* 2B (2->0) */
    jal     ra, fe_mul          /* 4B (0->0) returns a0 = sp+32 (&DA[0]), a2 = DA[7]! */
    .option norvc
    lw      a3, 128(sp)         /* 4B (0->0) preserve a0=sp+32, a2=DA[7]! */
    .option rvc
    andi    a4, a3, 96          /* 4B (0->0) 32 (even) or 64 (odd) */
    mv      x27, a4             /* 2B (0->2) */
    mv      a3, x30             /* 2B (2->0) wait for C1 to push B[0..7] & drain AA[0..7]! */
    jal     ra, fe_add_x18      /* 4B (0->0) tail-chains straight into fe_sqr -> 0(sp)! */

    /* (3,3,2) Split z3' = x1 * t: pop t[2..4] directly from FIFO2, compute rows 2..4 -> stream 11w -> FIFO1! */
    .option norvc
    addi    a1, sp, 64          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_mul_3rows_push /* 4B (0->0) */

    /* Packed 2-bit alternating barrier wait (matches Core 3!) */
    .option norvc
    lw      a0, 128(sp)         /* 4B (0->0) */
    .option rvc
    andi    a2, a0, 6           /* 4B (0->0) b_cur_barrier (2 or 4) */
    xori    a3, a0, 0x1FE       /* 4B (0->0) flip bits 1..8 */
    .option norvc
    mv      x27, a2             /* 4B (0->0) */
    .option rvc
    addi    a0, a3, -512        /* 4B (0->0) ((iter - 1) << 9) | next_b_cur_all */
    sw      a0, 128(sp)         /* 2B (0->2) */
    mv      a1, x30             /* 2B (2->0) wait for C3 barrier! */
    bgez    a0, .Lc2_loop       /* 4B (0->0) */
.Lc2_loop_done:

    /* Final distributed cswap(x3, x2) with Core 0 (push x3 -> FIFO0, pop x2 <- FIFO2) & zero d = 0(sp) */
    mv      a0, sp
    li      a1, 8
.Lc2_fp:
    lw      a4, 0(a0)
    mv      x16, a4
    mv      a4, x18
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc2_fp

    /* Post-ladder safegcd: load e0 locally from .Lc2_e0 -> 32(sp) (ZERO FIFO broadcast!) */
    .balign 4
    la      a0, .Lc2_e0
    addi    a1, sp, 32
    li      a2, 8
1:  lw      a4, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b

    li      a3, 19
    sw      a3, 64(sp)

    /* Wait bit 8 (256: C1 pushed initial f[0..1], g[0..1] -> x19), clear bit 8, pop into regs! */
.Lc2_sg_pop_fg01:
    .balign 4
    li      a3, 256
    mv      x27, a3
    mv      a4, x30
    mv      x29, a3
    mv      a1, x19             /* f0 */
    mv      a2, x19             /* f1 */
    mv      t0, x19             /* g0 */
    mv      t1, x19             /* g1 */

    .balign 4
.Lc2_sg_loop:
    /* Pop q, r <- x18 (C0 wakes C2 right after divsteps_n!), compute g_new[0] in ~65 cyc -> x19 (C0)! */
    mv      s0, x18             /* 2B (0->2) q */
    mv      s1, x18             /* 2B (2->0) r */
    mul     a5, s0, a1          /* 4B (0) q * f0 */
    mulhsu  gp, s0, a1          /* 4B (0) */
    mul     a3, s1, t0          /* 4B (0) r * g0 */
    mulhsu  tp, s1, t0          /* 4B (0) */
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    sltu    a3, a5, a3          /* 4B (0) */
    srli    a5, a5, 30          /* 2B (0->2) c.srli! */
    add     gp, gp, a3          /* 2B (2->0) */
    mul     a3, s0, a2          /* 4B (0) q * f1 */
    mul     a4, s1, t1          /* 4B (0) r * g1 */
    add     a3, a3, a4          /* 2B (0->2) */
    add     a3, a3, gp          /* 2B (2->0) */
    slli    a3, a3, 2           /* 2B (0->2) */
    or      a3, a3, a5          /* 2B (2->0) */
    mv      x19, a3             /* 2B (0->2) g_new[0] -> C0! */
    sw      s0, 84(sp)          /* 2B (2->0) save q */
    li      a3, 512             /* 4B (0->0) bit 9: signal C0 that g_new[0] is in x19! */
    mv      x28, a3             /* 2B (0->2) */

    /* Save r; pop u, v <- x18; run b30-centered sg_update_de(d') (shared with iter 20!) */
    sw      s1, 88(sp)          /* 2B (2->0) */
.Lc2_sg_de_d:
    mv      s0, x18             /* 2B (2->0) u */
    mv      s1, x18             /* 2B (0->2) v */
    addi    a0, sp, 96          /* 2B (2->0) */
    mv      a1, sp              /* 2B (0->2) */
    addi    a2, sp, 32          /* 2B (2->0) */
    jal     ra, sg_update_de    /* d' = (u*d + v*e) mod p -> 96(sp)! */

    lw      a3, 64(sp)
    beqz    a3, .Lc2_sg_out     /* iter 20 finished d' -> push to C0! */
    addi    a3, a3, -1
    sw      a3, 64(sp)

    lw      s0, 84(sp)          /* q */
    lw      s1, 88(sp)          /* r */
    addi    a0, sp, 32
    mv      a1, sp
    mv      a2, a0
    jal     ra, sg_update_de    /* e' = (q*d + r*e) mod p -> 32(sp)! */

    mv      a0, sp
    li      t1, 8
1:  lw      a4, 96(a0)
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, 1b

    lw      a3, 64(sp)
    bnez    a3, .Lc2_sg_pop_fg01
    j       .Lc2_sg_de_d        /* iter 20 (rem == 0): skip sg_limb0, go straight to d'! */

.Lc2_sg_out:
    addi    a0, sp, 96
    li      t1, 8
1:  lw      a4, 0(a0)
    mv      x19, a4
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, 1b

.Lc2_done:
    .option norvc
    j       .Lc2_done           /* shifts .Lc2_e0 offset from 0xb4 (BUG2 rs2=20) to 0xb8! */
    .option rvc

    .balign 4
.Lc2_e0:
    .word   0x75022099, 0xa0f99e23, 0x1d132595, 0xa8c68f3f
    .word   0x05ac5242, 0x6c6c8938, 0x41770615, 0x276508b2
