/* Core 2 (Round 9c): Ed25519 3-Core Signed 2x6-Comb (w=6, t=2, d=22), 7-Wave Zero-Bubble Schedule
 *   - 2,048 B tbl_2dxy ONLY (0 extra .rodata!)
 *   - 3-Buffer 108 B Stack Frame (+64 B fe_mul = 172 B peak stack!)
 *   - 5x-unrolled 0-mis32 SWAR divstep2 + fused W0/W1->W2/W2->W3/c2_madd_fg streaming!
 *   - Stack layout (108 B frame):
 *     Phase 1 (108 B):
 *       0(sp):   Z (32 B) [also D_h/D_l, init X2/Y2 tmp]
 *       32(sp):  T (32 B) [also X0->S0->S in W0, Z2->C->F' in W1, F0=D-C in madd]
 *       64(sp):  buf (32 B) [also Y0, G', C_h/C_l, H_h, G0=D+C]
 *       96(sp):  j (4 B), 100(sp): cmd_hi / leaf-safe ra (4 B), 104(sp): cmd_lo (4 B)
 *     Phase 4 (reuses 108 B frame, 0 B leaf!):
 *       8(sp):   divsteps_n ra (4 B), 96(sp): iter (4 B)
 */
#define NO_FE_ADDSUB
#define RED_UNROLL7
#define DIVSTEPS_2X
#define MUL_A_FIFO x18
#define NEED_SAFEGCD_DIVSTEPS
#define NEED_TABLE_2DXY
#define NEED_CONST_INV2
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "ed25519_3core_common.inc"

    .align 1
c2_push_x18:
    FIFO_PUSH_2X x18, a0
    ret
    .align 1
c2_pop_x19:
    FIFO_POP_2X x19, a0
    ret

    .balign 4
c2_tbl_a2:
    andi    a3, a4, 0x7ff
    lui     a2, %hi(tbl_2dxy)
    addi    a2, a2, %lo(tbl_2dxy)
    add     a2, a2, a3
    ret

/* c2_add_prefold7: a3=opA[7], a4=opB[7] -> t0=19*c7, a5=t1=lim7_base, s1=19, a0=sp+32, s0=7; preserves a4! */
    .balign 4
c2_add_prefold7:
    add     a5, a3, a4
    sltu    t0, a5, a4
    srli    a3, a5, 31
    slli    t0, t0, 1
    slli    a5, a5, 1
    or      t0, t0, a3
    li      s1, 19
    srli    a5, a5, 1
    mul     t0, t0, s1
    addi    a0, sp, 32
    li      s0, 7
    mv      t1, a5
    ret

/* c2_madd_fg: a4 = cmd, 0(sp) = D, 64(sp) = C
 *   Fused single-pass F0=D-C (32), G0=D+C (64), CT-streams F->x18, G->x19, Z'=F0*G0 -> 0(sp)! (0-mis32!) */
    .balign 4
c2_madd_fg:
    srai    x26, a4, 31         /* 4B (0->0) */
    sw      ra, 100(sp)         /* 2B (0->2) */
    lw      a3, 28(sp)          /* 2B (2->0) */
    lw      a4, 92(sp)          /* 2B (0->2) */
    jal     ra, c2_add_prefold7 /* 2B (2->0) */
    lw      a3, 28(sp)          /* 2B (0->2) */
    mv      a0, sp              /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    a4, a3, 31          /* 4B (0->0) */
    sub     s0, s0, a4          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    mul     s0, s0, s1          /* 4B (0->0) */
    lui     t2, 0x80000         /* 4B (0->0) */
    or      t2, t2, a3          /* 4B (0->0) */
    li      x27, 7              /* 2B (0->2) */
    c.nop                       /* 2B (2->0) -> .Lfg_loop at pc%4==0 (0 mis32!) */
.Lfg_loop:
    lw      a3, 0(a0)           /* 2B (0->2) */
    lw      a4, 64(a0)          /* 2B (2->0) */
    add     a5, a4, t0          /* 4B (0->0) */
    sltu    tp, a5, t0          /* 4B (0->0) */
    add     s1, a3, a5          /* 4B (0->0) */
    sltu    a5, s1, a5          /* 4B (0->0) */
    add     t0, tp, a5          /* 4B (0->0) */
    sltu    gp, a3, s0          /* 4B (0->0) */
    sw      s1, 64(a0)          /* 2B (0->2) */
    sub     a3, a3, s0          /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, 32(a0)          /* 2B (2->0) */
    .option norvc
    add     s0, s0, gp          /* 4B (0->0) -> .Lfg_push at pc%4==0 (0 mis32!) */
    .option rvc
.Lfg_push:
    xor     a4, a3, s1          /* 4B (0->0) */
    and     a4, a4, x26         /* 4B (0->0) */
    xor     a3, a3, a4          /* 2B (0->2) */
    xor     s1, s1, a4          /* 2B (2->0) */
    mv      x18, a3             /* 2B (0->2) */
    mv      x19, s1             /* 2B (2->0) */
    addi    a0, a0, 4           /* 2B (0->2) */
    addi    x27, x27, -1        /* 2B (2->0) */
    bgtz    x27, .Lfg_loop      /* 4B (0->0) */
    bltz    x27, .Lfg_mul       /* 4B (0->0) */
    add     s1, t1, t0          /* 4B (0->0) */
    sub     a3, t2, s0          /* 4B (0->0) */
    sw      a3, 32(a0)          /* 2B (0->2) */
    sw      s1, 64(a0)          /* 2B (2->0) */
    j       .Lfg_push           /* 2B (0->2) */
.Lfg_mul:
    mv      a0, sp              /* 2B (0->2) */
    addi    a1, sp, 32          /* 2B (2->0) */
    addi    a2, sp, 64          /* 2B (0->2) */
    jal     ra, fe_mul          /* 2B (2->0) */
    lw      ra, 100(sp)         /* 2B (0->2) */
    ret                         /* 2B (2->0) */

    .align 1
main:
    addi    sp, sp, -112

    /* === j = 21 Direct 1-Mul Init (3 buffers: 0=tmp->D_l(8), 32=E_init->T2, 64=H_init) === */
    mv      a4, x19             /* cmd_lo(21) <- C1 */
    sw      a4, 104(sp)
    addi    a2, sp, 32
    li      a1, 8
1:
    mv      a4, x18             /* E_init <- C0 -> 32(sp) */
    sw      a4, 0(a2)
    addi    a2, a2, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    addi    a0, sp, 64
    jal     ra, c2_pop_x19      /* H_init <- C1 -> 64(sp) */

    /* Compute X2 = 2*E_init -> 0(sp) -> x18 + ev0 and Y2 = 2*H_init -> 0(sp) -> x19 + ev1 */
    mv      a0, sp
    addi    a1, sp, 32
    jal     ra, fe_dbl
    jal     ra, c2_push_x18
    li      a3, 1
    mv      x28, a3
    addi    a1, sp, 64
    jal     ra, fe_dbl
    FIFO_PUSH_C x19, a0
    li      a3, 2
    mv      x28, a3

    /* T2 = E_init(32) * H_init(64) -> 32(sp) (in-place safe!) */
    addi    a0, sp, 32
    mv      a1, a0
    addi    a2, sp, 64
    jal     ra, fe_mul

    /* D_l(21) = 2 * Z2h = 8 directly at 0..31(sp) */
    li      a3, 8
    sw      a3, 0(sp)
    addi    a0, sp, 4
    li      a1, 7
1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    li      a0, 21
    sw      a0, 96(sp)
    j       .Lc2_madd_lo

    .align 1
.Lc2_loop:
    /* === W0: S0 = pop(X0 <- x18) + pop(Y0 <- x19) -> 32(sp), S = S0^2 -> 32(sp), push S -> x18 (C0)! === */
    mv      a3, x18
    mv      a4, x19
    jal     ra, c2_add_prefold7
1:
    mv      a3, x18
    mv      a4, x19
    add     a4, a4, t0
    sltu    s1, a4, t0
    add     a3, a3, a4
    sw      a3, 0(a0)
    sltu    t0, a3, a4
    add     t0, t0, s1
    addi    a0, a0, 4
    addi    s0, s0, -1
    bnez    s0, 1b
    add     a5, a5, t0
    sw      a5, 0(a0)
    addi    a0, a0, -28
    mv      a1, a0
    jal     ra, fe_sqr
    jal     ra, c2_push_x18

    /* === W1: Z2 = Z0^2 -> 32(sp), C = 2*Z2 -> 32(sp) === */
    mv      a1, sp
    jal     ra, fe_sqr
    mv      a1, a0
    jal     ra, fe_dbl

    /* === W1->W2: F' = pop(G'<-x19) + C(32(sp)) -> x16, x19; pop cmd_hi, cmd_lo <- x17 BEFORE ev2! === */
    lw      a3, 60(sp)
    mv      a4, x19
    jal     ra, c2_add_prefold7
1:
    lw      a3, 0(a0)
    mv      a4, x19
    add     a4, a4, t0
    sltu    s1, a4, t0
    add     a3, a3, a4
    mv      x16, a3
    mv      x19, a3
    sltu    t0, a3, a4
    add     t0, t0, s1
    addi    a0, a0, 4
    addi    s0, s0, -1
    bnez    s0, 1b
    add     a5, a5, t0
    mv      x16, a5
    mv      x19, a5
    mv      a4, x17
    mv      a3, x17
    sw      a4, 100(sp)
    sw      a3, 104(sp)
    li      a0, 4
    mv      x28, a0

    /* === W2: C_h = T1(<-x18) * tbl_2dxy[cmd_hi] -> 64(sp) === */
    jal     ra, c2_tbl_a2
    addi    a0, sp, 64
    jal     ra, fe_mul_a_fifo

    /* === W2->W3 + W3: 0-mis32 single-pass D_h = 2*pop(Z1<-x19) -> 0(sp), c2_madd_fg(cmd_hi) -> Z2h(0(sp)) === */
    mv      a5, x19
    li      s1, 19
    srli    t0, a5, 30
    mul     t0, t0, s1
    slli    a5, a5, 2
    srli    a5, a5, 1
    mv      a0, sp
    li      s0, 7
    .balign 4
1:
    mv      a3, x19             /* 2B (0->2) */
    mv      a4, a3              /* 2B (2->0) */
    srli    a4, a4, 31          /* 2B (0->2) */
    slli    a3, a3, 1           /* 2B (2->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 0(a0)           /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    add     t0, t0, a4          /* 2B (0->2) */
    addi    a0, a0, 4           /* 2B (2->0) */
    addi    s0, s0, -1          /* 2B (0->2) */
    bnez    s0, 1b              /* 2B (2->0) */
    add     a5, a5, t0
    sw      a5, 28(sp)
    lw      a4, 100(sp)
    jal     ra, c2_madd_fg

    /* === W4: wait ev1 (mask=2), pop H_h<-x19 -> 64(sp), T2 = E_h(<-x18) * H_h(64) -> 32(sp) === */
    li      a0, 2
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    addi    a0, sp, 64
    jal     ra, c2_pop_x19
    mv      a2, a0
    addi    a0, sp, 32
    jal     ra, fe_mul_a_fifo

    /* Hoist D_l = 2*Z2h -> 0(sp) BEFORE W5 (hidden in parallel with C0/C1's X2<->Y2!) */
    mv      a0, sp
    mv      a1, sp
    jal     ra, fe_dbl

.Lc2_madd_lo:
    /* === W5: C_l = T2(32) * tbl_2dxy[cmd_lo] -> 64(sp) === */
    lw      a4, 104(sp)
    jal     ra, c2_tbl_a2
    addi    a0, sp, 64
    addi    a1, sp, 32
    jal     ra, fe_mul

    /* === W5->W6 + W6: c2_madd_fg(cmd_lo) -> Z3 at 0(sp)! (D_l ALREADY at 0(sp)!) === */
    lw      a4, 104(sp)
    jal     ra, c2_madd_fg

    /* Loop control: j-- */
    lw      t0, 96(sp)
    addi    t0, t0, -1
    sw      t0, 96(sp)
    bgez    t0, .Lc2_loop

    /* === Phase 4: Pure 5x-Unrolled SWAR divstep2 Master (NO sg_update_fg! Receives f0, g0 <- x18 in 170 cyc!) === */
    lw      a5, 28(sp)
    slli    a4, a5, 1
    srli    a4, a4, 1
    sw      a4, 28(sp)
    srai    a5, a5, 31
    andi    a5, a5, 19
    mv      t0, a5
    mv      a0, sp
    li      a5, 8
.Lc2_sg_z:
    lw      a4, 0(a0)
    add     a4, a4, t0
    sltu    t0, a4, t0
    sw      a4, 0(a0)
    mv      x17, a4             /* stream Z_folded -> C1 */
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, .Lc2_sg_z

    /* Push e0 = const_inv2_590 -> x16 (Core 0) */
    lui     a2, %hi(const_inv2_590)
    addi    a2, a2, %lo(const_inv2_590)
    li      a1, 8
1:
    lw      a4, 0(a2)
    mv      x16, a4
    addi    a2, a2, 4
    addi    a1, a1, -1
    bnez    a1, 1b

    /* Init divsteps loop: a0 = m (-1), a1 = f0 (-19), a2 = g0 (Z_folded[0]), t2 = 20 */
    li      a0, -1
    li      a1, -19
    lw      a2, 0(sp)
    li      t2, 20

.Lc2_sg_loop:
    addi    t2, t2, -1          /* rem = 19..0 (t2 != 0 -> 15+15, t2 == 0 -> 10+10!) */
    jal     ra, divsteps_n      /* a0=m', s0=u, s1=v, t0=q, t1=r (preserves t2!) */

    mv      x16, s0             /* u,v,q,r -> C0 */
    mv      x16, s1
    mv      x16, t0
    mv      x16, t1
    mv      x17, s0             /* u,v,q,r -> C1 */
    mv      x17, s1
    mv      x17, t0
    mv      x17, t1

    beqz    t2, .Lc2_done

    mv      a1, x18             /* f0 <- C1 (170 cyc fast-path!) */
    mv      a2, x18             /* g0 <- C1 */
    j       .Lc2_sg_loop

.Lc2_done:
    j       .Lc2_done

#include "ed25519_3core_tables.inc"
