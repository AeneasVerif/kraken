/* Core 1 (Round 9b): Ed25519 3-Core Signed 2x6-Comb (w=6, t=2, d=22), 7-Wave Zero-Bubble Schedule
 *   - 2,048 B tbl_ypx + 32 B const_L + 32 B const_inv2_590 (2,112 B .rodata)
 *   - 4x-unrolled FIFO helpers + 0-mis32 64B-stack fe_mul_win4_sh (+ MUL_A_FIFO on x19)
 *   - Stack layout (144 B frame, +64 B fe_mul = 208 B peak!)
 */
#define FE_ADDSUB_FIFO
#define FIFO_POP_REG  x17
#define FIFO_PUSH_REG x16
#define MUL_A_FIFO    x19
#define RED_UNROLL7
#define NEED_SAFEGCD_FG
#define NEED_TABLE_YPX
#define NEED_CONST_L
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "ed25519_3core_common.inc"

    .align 1
c1_pop_x17:
    FIFO_POP_C x17, a0
    ret
    .align 1
c1_push_x19_7f:
    lw      a4, 28(a0)
    mv      x19, a4
    lw      a4, 0(a0)
    mv      x19, a4
    addi    a2, a0, 4
    li      a1, 3
    j       93f
    .align 1
c1_push_x19:
    mv      a2, a0
    li      a1, 4
93:
    lw      a4, 0(a2)
    mv      x19, a4
    lw      a4, 4(a2)
    mv      x19, a4
    addi    a2, a2, 8
    addi    a1, a1, -1
    bnez    a1, 93b
    ret
    .align 1
c1_pop_x19:
    FIFO_POP_C x19, a0
    ret

/* c1_madd_core: a4 = cmd -> computes U1, M1 = U1*tbl_ypx[cmd], H -> 32(sp) (64(sp) & 136(sp) dead!) */
    .align 1
c1_madd_core:
    sw      ra, 136(sp)
    sw      a4, 64(sp)
    addi    a0, sp, 32
    mv      a1, sp
    bltz    a4, 2f
    jal     ra, fe_add_fifo
    j       3f
2:
    jal     ra, fe_sub_ba_fifo
3:
    lw      a4, 64(sp)
    andi    a3, a4, 0x7ff
    lui     a2, %hi(tbl_ypx)
    addi    a2, a2, %lo(tbl_ypx)
    add     a2, a2, a3
    mv      a1, a0
    jal     ra, fe_mul
    lw      a4, 64(sp)
    .option norvc
    mv      a1, a0          /* 4B @ pc%4==0 */
    .option rvc
    lw      ra, 136(sp)
    bltz    a4, 4f          /* 4B @ pc%4==2 (common to both paths) */
    .option norvc
    j       fe_add_fifo     /* 4B @ pc%4==2 (+1 cyc mis32 ONLY for a4 >= 0!) */
    .option rvc
4:
    j       fe_sub_ba_fifo  /* 2B @ pc%4==2 (0 extra cyc) */

/* c1_get_cmd: a0 = j (0..21), a1 = is_hi (0 or 1) -> a0 = (neg_bit<<31)|(is_hi<<10)|(idx<<5) */
    .align 1
c1_get_cmd:
    mv      a2, a0
    beqz    a1, 1f
    addi    a2, a2, 132
1:
    addi    a2, a2, 110
    addi    tp, sp, 96
    li      a0, 0
    li      a5, 6
    .balign 4
.Lcmd_bit:
    srli    a3, a2, 5
    slli    a3, a3, 2
    add     a3, a3, tp
    lw      a4, 0(a3)
    slli    a0, a0, 1
    srl     a4, a4, a2
    andi    a4, a4, 1
    or      a0, a0, a4
    addi    a2, a2, -22
    addi    a5, a5, -1
    bnez    a5, .Lcmd_bit

    srli    a3, a0, 5
    addi    a3, a3, -1
    xor     a0, a0, a3
    andi    a0, a0, 31
    slli    a0, a0, 5
    slli    a1, a1, 10
    or      a0, a0, a1
    slli    a3, a3, 31
    or      a0, a0, a3
    ret

    .align 2
main:
    addi    sp, sp, -144

    /* Pop scalar r (32 B) <- x17 (Core 0) -> b[0..7] at 96(sp) */
    addi    a0, sp, 96
    jal     ra, c1_pop_x17

    /* Constant-time odd-adjust: if (r & 1) == 0, k = r + L */
    lw      s0, 96(sp)
    andi    s0, s0, 1
    addi    s0, s0, -1

    lui     a1, %hi(const_L)
    addi    a1, a1, %lo(const_L)
    li      t0, 0
    li      a2, 8
.Lc1_odd:
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    and     a4, a4, s0
    add     a3, a3, a4
    sltu    s1, a3, a4
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     t0, t0, s1
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lc1_odd

    /* b[8] = 128 (bit 0 == 0!), then b[0..7] = k >> 1 in one 8-word loop! */
    li      a3, 128
    sw      a3, 128(sp)
    addi    a0, sp, 96
    li      a2, 8
.Lc1_shr:
    lw      a3, 0(a0)
    lw      a4, 4(a0)
    srli    a3, a3, 1
    slli    a4, a4, 31
    or      a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lc1_shr

    /* === j = 21 Direct 1-Mul Init (hi(21) has neg == 0 ALWAYS) === */
    li      a0, 21
    li      a1, 1
    jal     ra, c1_get_cmd
    sw      a0, 136(sp)
    mv      x16, a0
    li      a0, 21
    li      a1, 0
    jal     ra, c1_get_cmd
    sw      a0, 140(sp)
    mv      x16, a0
    mv      x19, a0

    lw      a3, 136(sp)
    lui     a1, %hi(tbl_ypx)
    addi    a1, a1, %lo(tbl_ypx)
    add     a1, a1, a3
    addi    a0, sp, 32          /* fused ypx->x16, ymx<-x17, 32(sp) = H_init = ypx + ymx */
    jal     ra, fe_add_fifo
    jal     ra, c1_push_x19     /* H_init -> C2 */
    li      a0, 2               /* wait ev1 (C2 pushed Y2 = 2*H_init -> x19) */
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    mv      a0, sp
    jal     ra, c1_pop_x19      /* Y2 -> 0(sp) */

    li      a0, 21
    sw      a0, 132(sp)
    j       .Lc1_madd_lo

    .balign 4
.Lc1_loop:
    /* === W0: push Y0 (limb-7-first!) -> x19 (C2), B = Y0^2 -> 0(sp) === */
    mv      a0, sp
    jal     ra, c1_push_x19_7f
    mv      a1, sp
    jal     ra, fe_sqr

    /* === W0->W1: fused B<->A -> G'=A-B (64(sp)) -> x19 (limb-7-first!); pop H'<-x17 (C0) -> 32(sp) === */
    addi    a0, sp, 64
    mv      a1, sp
    jal     ra, fe_sub_ba_fifo
    jal     ra, c1_push_x19_7f
    addi    a0, sp, 32
    jal     ra, c1_pop_x17

    /* === W1: Y1 = G' * H' -> 0(sp) === */
    mv      a0, sp
    addi    a1, sp, 64
    addi    a2, sp, 32
    jal     ra, fe_mul

    /* === W1->W2 (100% HIDDEN while waiting for F' from C2!): compute cmd_hi(j), cmd_lo(j) -> x17 (C2) === */
    lw      a0, 132(sp)
    li      a1, 1
    jal     ra, c1_get_cmd
    sw      a0, 136(sp)
    mv      x17, a0
    lw      a0, 132(sp)
    li      a1, 0
    jal     ra, c1_get_cmd
    sw      a0, 140(sp)
    mv      x17, a0

    /* Wait ev2 (C2 popped G'<-x19 and pushed F'->x19), then W2: Z1 = F'(<-x19) * G'(64(sp)) -> 32(sp) */
    li      a0, 4
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    addi    a0, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_mul_a_fifo
    jal     ra, c1_push_x19_7f  /* Z1 (limb-7-first!) -> C2 */

    /* === W2->W4 (madd_hi): push cmd_hi, cmd_lo -> x16 (C0); c1_madd_core -> H_h(32(sp)) === */
    lw      a4, 136(sp)
    lw      a3, 140(sp)
    mv      x16, a4
    mv      x16, a3
    jal     ra, c1_madd_core
    addi    a0, sp, 64
    jal     ra, c1_pop_x19
    addi    a0, sp, 32
    jal     ra, c1_push_x19
    li      a0, 2
    mv      x28, a0

    /* === W4: Y2 = G_h * H_h -> 0(sp) === */
    mv      a0, sp
    addi    a1, sp, 64
    addi    a2, sp, 32
    jal     ra, fe_mul

.Lc1_madd_lo:
    /* === W5 + W6 (madd_lo): c1_madd_core -> H_l(32(sp)), Y3 = G_l(<-x19) * H_l -> 0(sp) === */
    lw      a4, 140(sp)
    jal     ra, c1_madd_core
    mv      a0, sp
    addi    a2, sp, 32
    jal     ra, fe_mul_a_fifo

    /* Loop control: j-- */
    lw      t0, 132(sp)
    addi    t0, t0, -1
    sw      t0, 132(sp)
    bgez    t0, .Lc1_loop

    /* === Phase 4: Pipelined 3-Core SafeGCD (owns BOTH f & g locally! 192 B frame <= 208 B peak!) ===
     *   0..35(sp)=f_new, 36=q, 40=r, 44=iter, 48..79=Y(preserved!), 80..115=f, 116..151=g, 152=u, 156=v, 160=n */
    addi    sp, sp, -48
    addi    a0, sp, 116
    jal     ra, c1_pop_x17      /* pop Z_folded <- C2 -> g[0..7] */
    sw      zero, 148(sp)       /* g[8] = 0 */

    /* f = p at 80..115(sp) via 2B c.swsp */
    li      a3, -19
    sw      a3,  80(sp)
    li      a3, -1
    sw      a3,  84(sp)
    sw      a3,  88(sp)
    sw      a3,  92(sp)
    sw      a3,  96(sp)
    sw      a3, 100(sp)
    sw      a3, 104(sp)
    srli    a3, a3, 1
    sw      a3, 108(sp)
    sw      zero, 112(sp)

    li      x26, 20             /* iter = 20 (x26 is a safe GPR across sg_limb0/sg_update_fg!) */

.Lc1_sg_loop:
    mv      s0, x17             /* u <- C2 */
    mv      s1, x17             /* v <- C2 */
    mv      x27, x17            /* q <- C2 */
    mv      a4, x17             /* r <- C2 */
    sw      s0, 152(sp)
    sw      s1, 156(sp)
    sw      a4, 40(sp)

    addi    x26, x26, -1        /* rem = 19..0 */
    mv      a3, x26
    beqz    a3, .Lc1_sg_last

    /* Fast-path 170-cyc sg_limb0: compute f_new[0] & g_new[0] -> x18 (wakes C2 IMMEDIATELY!) */
    addi    a1, sp, 80
    addi    a2, sp, 116
    jal     ra, sg_limb0
    mv      x18, a3             /* f_new[0] -> C2 */
    mv      s0, x27
    lw      s1, 40(sp)
    jal     ra, sg_limb0
    mv      x18, a3             /* g_new[0] -> C2 (C2 starts next divsteps_n NOW!) */

    /* Full f_new & g_new (hidden behind C2's divsteps_n + C0's Phase 4 slack!) */
    li      t1, 8
    lw      s0, 152(sp)
    lw      s1, 156(sp)
    mv      a0, sp              /* f_new -> 0(sp) */
    addi    a2, sp, 116
    jal     ra, sg_update_fg

    li      t1, 8
    mv      s0, x27
    lw      s1, 40(sp)
    addi    a0, sp, 116         /* g_new in-place -> 116(sp)! */
    mv      a2, a0
    jal     ra, sg_update_fg

    /* Copy f_new[0..8] -> f[0..8] */
    li      a3, 9
    mv      a0, sp
    addi    a1, sp, 80
.Lc1_sg_cpy:
    lw      a4, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a3, a3, -1
    bnez    a3, .Lc1_sg_cpy
    j       .Lc1_sg_loop

.Lc1_sg_last:
    /* rem == 0: compute f_new (n = 2) -> push f_new[2] sign (a5) -> x16 (Core 0)! */
    li      t1, 2
    mv      a0, sp
    addi    a2, sp, 116
    jal     ra, sg_update_fg
    mv      x16, a5             /* f_sign -> C0 */
    addi    sp, sp, 48          /* restore 144 B frame: Y back at 0(sp)! */

    /* === Phase 5: pop z_inv <- x17 (C0), y = Y * z_inv -> x16 (C0 freezes y!) === */
    addi    a0, sp, 32
    jal     ra, c1_pop_x17
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul
    FIFO_PUSH_C x16, a0

.Lc1_done:
    j       .Lc1_done

#include "ed25519_3core_tables.inc"
