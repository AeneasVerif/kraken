/* Core 2: Ed25519 4-Core Coordinate-Parallel 2x6-Comb (d=22) — Round 8
 * Owns: Z coordinate, scalar odd-adjust & comb cmd dispatch, 64 B consts,
 *       safegcd master (15x-unrolled 0-mis32 SWAR divstep2 + streaming f worker),
 *       ALL fe_freeze + Phase 5 z_inv = +-d + pack encode(R)!
 */
#define FE_ADDSUB_UNROLL8
#define MUL_FAST_J0
#define RED_UNROLL7
#define NEED_FE_FREEZE
#define NEED_SAFEGCD_DIVSTEPS
#define NEED_CONST_L
#define NEED_CONST_INV2
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "ed25519_4core_common.inc"

    .align 1
c2_pop_x18:
    FIFO_POP_4X x18, a0
    ret
    .align 1
c2_pop_x19:
    FIFO_POP_C x19, a0
    ret
    .align 1
    c.nop
    c.nop
c2_wait_ev:
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret

/* 0-mis32 Single-Pass Pre-Fold Duff's-2x Fused: F'(a0, ->x16) = C(a0) - pop(G_neg<-x18 -> a2), limb-7-first! */
.macro C2_SUB_STEP off
    lw      a3, \off(a0)        /* 2B (0->2) C[i] */
    mv      a4, x18             /* 2B (2->0) G_neg[i] */
    sltu    s1, a3, s0          /* 4B (0) */
    sub     a3, a3, s0          /* 2B (0->2) */
    sw      a4, \off(a2)        /* 2B (2->0) store G_neg[i] */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) F'[i] */
    sw      a3, \off(a0)        /* 2B (2->0) store F'[i] */
    mv      x16, a3             /* 2B (0->2) push F'[i] -> C0 */
    add     s0, s0, s1          /* 2B (2->0) */
.endm

    .balign 4
c2_sub_pop_x18_push_x16:
    lw      a3, 28(a0)          /* 2B (0->2) C[7] */
    mv      a4, x18             /* 2B (2->0) G_neg[7] */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a4, 28(a2)          /* 2B (2->0) store G_neg[7] */
    srli    s1, a3, 31          /* 4B (0) */
    slli    s0, s0, 1           /* 2B (0->2) */
    sub     s0, s0, s1          /* 2B (2->0) */
    li      s1, 19              /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    mul     s0, s0, s1          /* 4B (0) */
    lui     t0, 0x80000         /* 4B (0) */
    or      t0, t0, a3          /* 4B (0) */
    addi    a0, a0, -4          /* 2B (0->2) */
    addi    a2, a2, -4          /* 2B (2->0) */
    li      a5, 4               /* 2B (0->2) */
    j       .Lc2sub_s1          /* 2B (2->0) */
.Lc2sub_2x:
    C2_SUB_STEP 0               /* 24B (0->0) */
.Lc2sub_s1:
    C2_SUB_STEP 4               /* 24B (0->0) */
    addi    a0, a0, 8           /* 2B (0->2) */
    addi    a2, a2, 8           /* 2B (2->0) */
    addi    a5, a5, -1          /* 2B (0->2) */
    bnez    a5, .Lc2sub_2x      /* 2B (2->0) */
    sub     a5, t0, s0          /* 4B (0) F'[7] */
    sw      a5, 0(a0)           /* 2B (0->2) */
    mv      x16, a5             /* 2B (2->0) */
    addi    a0, a0, -28         /* 2B (0->2) */
    ret                         /* 2B (2->0) */
    .align 1
c2_push_x16:
    FIFO_PUSH_C x16, a0
    ret
    .align 1
c2_push_x17:
    FIFO_PUSH_C x17, a0
    ret
    .align 1
c2_push_x18:
    FIFO_PUSH_C x18, a0
    ret
    .align 1
c2_push_x19:
    FIFO_PUSH_C x19, a0
    ret

/* c2_get_cmd: a0 = j (0..21), a1 = is_hi (0 or 1) -> a0 = (neg_bit<<31)|(is_hi<<10)|(idx<<5) */
    .balign 4
c2_get_cmd:
    mv      a2, a0
    beqz    a1, 1f
    addi    a2, a2, 132
1:
    addi    a2, a2, 110         /* start at tooth 5: base + 110 */
    addi    tp, sp, 144         /* &b[0] */
    li      s0, 0
    li      t1, 6
    .balign 4
.Lcmd_bit:
    srli    a3, a2, 5
    slli    a3, a3, 2
    add     a3, a3, tp
    .option norvc
    lw      a4, 0(a3)
    .option rvc
    srl     a4, a4, a2
    andi    a4, a4, 1
    slli    s0, s0, 1
    or      s0, s0, a4
    addi    a2, a2, -22
    addi    t1, t1, -1
    bnez    t1, .Lcmd_bit

    srli    a3, s0, 5           /* b5 */
    addi    a3, a3, -1          /* neg_mask: -1 if b5==0, 0 if b5==1 */
    xor     s0, s0, a3
    andi    s0, s0, 31
    slli    s0, s0, 5
    slli    a1, a1, 10
    or      s0, s0, a1
    slli    a3, a3, 31
    or      a0, s0, a3
    ret

/* c2_madd: a0 = cmd (already pushed to C0/C1/C3); precomputes NEXT cmd during C3 idle wait!
 *   a1 = next_j (0..20, or <0 to skip), a2 = next_is_hi (0 or 1); stores next_cmd -> 188(sp)! */
    .balign 4
c2_madd:
    sw      ra, 196(sp)
    sw      a0, 192(sp)
    sw      a1, 184(sp)         /* next_j */
    sw      a2, 188(sp)         /* next_is_hi */

    addi    a0, sp, 32          /* buf0 = D = 2 * Z */
    mv      a1, sp
    jal     ra, fe_dbl

    /* Precompute next_cmd WHILE IDLE waiting ~2,700 cyc for C <- x18 (C3)! */
    .option norvc
    lw      a0, 184(sp)
    bltz    a0, 1f
    lw      a1, 188(sp)
    .option rvc
    jal     ra, c2_get_cmd
    sw      a0, 188(sp)
1:
    addi    a0, sp, 68          /* pop C <- x18 (C3) -> buf1 */
    jal     ra, c2_pop_x18

    /* Compute F_eff FIRST (exact-CT balanced fe_sub == fe_add == 360 cyc!) & push -> C0 IMMEDIATELY! */
    lw      a4, 192(sp)
    addi    a0, sp, 104         /* buf2 = F_eff */
    addi    a1, sp, 32          /* D */
    addi    a2, sp, 68          /* C */
    .balign 4
    bltz    a4, 2f
    jal     ra, fe_sub
    c.nop                       /* +3 cyc exact CT balance with taken bltz (0 mis32 on jal!) */
    j       3f
2:
    jal     ra, fe_add
    j       3f
3:
    jal     ra, c2_push_x18     /* a0 still sp+104 = F_eff -> C0 */
    li      a0, 4               /* signal ev2 (F_eff ready on x18) */
    mv      x28, a0

    /* Compute G_eff SECOND (overwrites C at 68(sp)) & push -> C1! */
    lw      a4, 192(sp)
    addi    a0, sp, 68          /* buf1 = G_eff */
    addi    a1, sp, 32          /* D */
    addi    a2, sp, 68          /* C */
    .balign 4
    bltz    a4, 4f
    jal     ra, fe_add
    c.nop                       /* +3 cyc exact CT balance with taken bltz (0 mis32 on jal!) */
    j       5f
4:
    jal     ra, fe_sub
    j       5f
5:
    jal     ra, c2_push_x19     /* a0 still sp+68 = G_eff -> C1 */
    li      a0, 256             /* signal ev8 (G_eff ready on x19 for C1) */
    mv      x28, a0

    .option norvc
    mv      a0, sp              /* Z' = F_eff * G_eff */
    addi    a1, sp, 104
    addi    a2, sp, 68
    .option rvc
    jal     ra, fe_mul

    /* Concurrency barrier: ensure C0(x18), C1(x19), and C3(x16/x17 on is_hi) finished .Lmul_pop2! */
    li      a0, 16
    jal     ra, c2_wait_ev
    li      a0, 32
    jal     ra, c2_wait_ev
    lw      a4, 192(sp)
    andi    a4, a4, 0x400
    beqz    a4, 6f
    li      a0, 8
    jal     ra, c2_wait_ev
6:
    lw      ra, 196(sp)
    ret

    .balign 4
main:
    addi    sp, sp, -200
    mv      a3, x31
    sw      a3, 196(sp)

    /* Pop scalar r (32 B) <- x18 (Core 0) -> b[0..7] at 144(sp) */
    addi    a0, sp, 144
    jal     ra, c2_pop_x18

    /* Constant-time odd-adjust: if (r & 1) == 0, k = r + L */
    lw      a3, 144(sp)
    andi    a3, a3, 1
    addi    s0, a3, -1

    lui     a1, %hi(const_L)
    addi    a1, a1, %lo(const_L)
    addi    a0, sp, 144
    li      t0, 0
    li      a2, 8
.Lc2_odd:
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    and     a4, a4, s0
    add     a5, a3, a4
    sltu    s1, a5, a4
    add     a5, a5, t0
    sltu    t2, a5, t0
    add     t0, s1, t2
    sw      a5, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lc2_odd

    /* b[0..7] = k >> 1, b[8] = 128 (bit 263 = 1) */
    addi    a0, sp, 144
    li      a2, 7
.Lc2_shr:
    lw      a3, 0(a0)
    lw      a4, 4(a0)
    srli    a3, a3, 1
    slli    a4, a4, 31
    or      a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lc2_shr
    lw      a3, 172(sp)
    srli    a3, a3, 1
    slli    t0, t0, 31          /* preserve carry bit 256 of r + L into bit 255 of k>>1 */
    or      a3, a3, t0
    sw      a3, 172(sp)
    li      a3, 128             /* bit 263 = 1 (1 << 7 in b[8]) */
    sw      a3, 176(sp)

    /* === j = 21 Init: send cmd_hi_21 -> C0 (x16), C1 (x17), set Z = 4 === */
    li      a0, 21
    li      a1, 1
    jal     ra, c2_get_cmd
    mv      x16, a0
    mv      x17, a0
    li      a3, 192             /* signal ev6 | ev7 (cmd_hi_21 ready on x16 & x17) */
    mv      x28, a3

    /* Set Z = 4 at 0..31(sp) */
    mv      a0, sp
    li      a1, 8
.Lc2_z4:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc2_z4
    li      a3, 4
    sw      a3, 0(sp)

    /* Compute cmd_lo_21, wait ev2 (C3 popped E & H), broadcast -> C0, C1, C3 */
    li      a0, 21
    li      a1, 0
    jal     ra, c2_get_cmd
    mv      s1, a0
    li      a0, 4
    jal     ra, c2_wait_ev
    mv      a0, s1
    jal     ra, c2_bcast_cmd

    /* j = 21 madd_lo (precomputes cmd_hi(20) -> 188(sp) during C3 idle wait!) */
    li      a1, 20
    li      a2, 1
    jal     ra, c2_madd

    /* === Main 2x6-Comb Loop: j = 20 down to 0 === */
    li      a0, 20
    sw      a0, 180(sp)
.Lc2_loop:
    /* pt_dbl (projective negation: G_neg = B-A, F' = C - G_neg, Z_new = F'*G_neg = -Z'!) */
    addi    a0, sp, 32          /* buf0 = Z^2 */
    mv      a1, sp
    jal     ra, fe_sqr
    addi    a0, sp, 32          /* buf0 = C = 2*Z^2 */
    addi    a1, sp, 32
    jal     ra, fe_dbl
    li      a0, 8               /* wait ev3 (C3 popped X[7..0] <- x18) before popping G_neg <- x18! */
    jal     ra, c2_wait_ev
    addi    a0, sp, 32          /* fused F'(sp+32, ->x16) = C - pop(G_neg<-x18 -> sp+68)! */
    addi    a2, sp, 68
    jal     ra, c2_sub_pop_x18_push_x16
    mv      a0, sp              /* Z_new = F' * G_neg = -Z' */
    addi    a1, sp, 32
    addi    a2, sp, 68
    jal     ra, fe_mul
    li      a0, 16              /* wait ev4 (C0 drained pt_dbl E_neg <- x17; FIFOs clear) */
    jal     ra, c2_wait_ev

    /* madd_hi: broadcast precomputed cmd_hi(j) in 9 cyc, precompute cmd_lo(j) while idle! */
    lw      a0, 188(sp)
    jal     ra, c2_bcast_cmd
    lw      a1, 180(sp)         /* next_j = j */
    li      a2, 0               /* next_is_hi = 0 (cmd_lo) */
    jal     ra, c2_madd

    /* madd_lo: broadcast precomputed cmd_lo(j) in 9 cyc, precompute cmd_hi(j-1) while idle! */
    lw      a0, 188(sp)
    jal     ra, c2_bcast_cmd
    lw      a1, 180(sp)
    addi    a1, a1, -1          /* next_j = j - 1 (<0 on j==0 skips!) */
    li      a2, 1               /* next_is_hi = 1 (cmd_hi) */
    jal     ra, c2_madd

    lw      t0, 180(sp)
    addi    t0, t0, -1
    sw      t0, 180(sp)
    bgez    t0, .Lc2_loop

    /* === Phase 4: Pure 15x-Unrolled SWAR divstep2 Master (NO sg_update_fg! Receives f0, g0 <- x18 in 170 cyc!) === */
    lw      a5, 28(sp)
    srai    t0, a5, 31
    andi    t0, t0, 19
    slli    a5, a5, 1
    srli    a5, a5, 1
    sw      a5, 28(sp)
    mv      a0, sp
    li      a5, 8
.Lc2_sg_z:
    lw      a4, 0(a0)
    add     a4, a4, t0
    sltu    t0, a4, t0
    sw      a4, 0(a0)
    mv      x19, a4             /* stream Z_folded -> x19 (C3) */
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, .Lc2_sg_z
    li      a0, 8               /* signal ev3 to C3 */
    mv      x28, a0
    lui     a0, %hi(const_inv2_590)
    addi    a0, a0, %lo(const_inv2_590)
    jal     ra, c2_push_x17     /* push e0 -> x17 (C1) */

    /* Init divsteps loop: a0 = m (-1), a1 = f0 (-19), a2 = g0 (Z_folded[0]) */
    li      a0, -1
    li      a1, -19
    lw      a2, 0(sp)
    li      a4, 20
    sw      a4, 180(sp)         /* iter = 20 */

.Lc2_sg_loop:
    lw      a4, 180(sp)
    addi    a4, a4, -1
    sw      a4, 180(sp)
    mv      t2, a4              /* t2!=0 -> 15+15 steps; t2==0 -> 10+10 steps! */
    /* Inlined divsteps_n (saves 20x sw/lw ra + jal/ret!) */
    jal     ra, divsteps_swar_half
    .option norvc
    mv      x26, a3
    .option rvc
    mv      x27, s0
    mv      t0, a5
    mv      t1, s1
    jal     ra, divsteps_swar_half
    mul     a4, a3, x26
    mul     gp, s0, t0
    .option norvc
    add     a4, a4, gp
    .option rvc
    mul     gp, a3, x27
    mul     a1, s0, t1
    .option norvc
    add     gp, gp, a1
    .option rvc
    mul     a1, a5, x27
    mul     t1, s1, t1
    .option norvc
    add     t1, t1, a1
    .option rvc
    mul     a1, a5, x26
    mul     t0, s1, t0
    add     t0, t0, a1
    mv      x19, a4             /* u, v -> C3 FIRST (wakes sg_limb0 immediately!) */
    mv      x19, gp
    li      a3, 16              /* wait ev4 (C0 drained e0/e_prev <- x16; x16/x17 clear) */
    mv      x27, a3
    mv      a1, x30
    mv      x29, a3
    beqz    t2, .Lc2_sg_done    /* t2 still holds rem (0 on iter 20) — zero 180(sp) reload! */
    mv      x19, t0             /* q, r -> C3 */
    mv      x19, t1
    mv      x17, t0             /* q, r -> C1 FIRST (race-free: C1 blocks on d<-x17!) */
    mv      x17, t1
    mv      x16, a4             /* u, v -> C0 SECOND (wakes C0 -> d -> x17 after q,r!) */
    mv      x16, gp
    mv      a1, x18             /* f0 <- C3 (170 cyc fast-path!) */
    mv      a2, x18             /* g0 <- C3 */
    j       .Lc2_sg_loop

.Lc2_sg_done:
    c.nop
    mv      x16, a4             /* final u, v -> C0 */
    mv      x16, gp
    li      a0, 8               /* wait ev3 (C3 popped u20,v20 & pushed f_sign -> x19) */
    jal     ra, c2_wait_ev
    mv      a4, x19             /* pop final f'[2] sign <- C3 via x19! */
    sw      a4, 192(sp)

    /* === Phase 5: Freeze d, compute z_inv = +-d -> C0/C1, freeze x & y, pack encode(R) -> host FIFO2 (x18)! === */
    mv      a0, sp
    jal     ra, c2_pop_x18      /* pop final d <- C0 */
    jal     ra, fe_freeze       /* 0(sp) = frozen d */

    /* Build p at 32..63(sp) */
    li      a3, -19
    sw      a3, 32(sp)
    li      a3, -1
    sw      a3, 36(sp)
    sw      a3, 40(sp)
    sw      a3, 44(sp)
    sw      a3, 48(sp)
    sw      a3, 52(sp)
    sw      a3, 56(sp)
    srli    a3, a3, 1
    sw      a3, 60(sp)

    addi    a0, sp, 32          /* 32(sp) = p - d */
    mv      a1, a0
    mv      a2, sp
    jal     ra, fe_sub
    lw      s0, 192(sp)
    srai    s0, s0, 31
    mv      a0, sp
    addi    a1, sp, 32
    jal     ra, cswap32         /* 0(sp) = z_inv */

    .option norvc
    mv      a0, sp
    .option rvc
    jal     ra, c2_push_x16     /* z_inv -> C0 */
    .option norvc
    mv      a0, sp
    .option rvc
    jal     ra, c2_push_x17     /* z_inv -> C1 */

    mv      a0, sp
    jal     ra, c2_pop_x18      /* x <- C0 */
    jal     ra, fe_freeze
    addi    a0, sp, 32
    jal     ra, c2_pop_x19      /* y <- C1 */
    jal     ra, fe_freeze

    lw      a3, 0(sp)
    slli    a3, a3, 31
    lw      a4, 60(sp)
    or      a4, a4, a3
    sw      a4, 60(sp)

    addi    a0, sp, 32
    jal     ra, c2_push_x18     /* encode(R) -> host FIFO2 (x18) directly! */
    mv      a3, x31
    lw      a4, 196(sp)
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2
    mv      x19, a3
    li      a0, 4               /* signal ev2 to C0 (trap) */
    mv      x28, a0

.Lc2_done:
    j       .Lc2_done

    .align 1
c2_bcast_cmd:
    mv      x16, a0
    mv      x17, a0
    mv      x19, a0
    li      a3, 704             /* signal ev6 | ev7 | ev9 (cmd ready on x16, x17 & x19) */
    mv      x28, a3
    ret

#include "ed25519_4core_tables.inc"
