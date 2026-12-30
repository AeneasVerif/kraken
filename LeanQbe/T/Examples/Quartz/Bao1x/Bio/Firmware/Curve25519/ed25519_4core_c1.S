/* Core 1: Ed25519 4-Core Coordinate-Parallel 2x6-Comb (d=22) — Round 8 Wave 2
 * Owns: Y coordinate, T_ypx (2,048 B), FIFO-fused Y<->X / M1<->M0 / B<->A,
 *       safegcd e worker (in-place), y = Y*z_inv -> C2
 * Stack: 80 B Phase 1 (+72 B fe_mul = 152 B peak!), 112 B Phase 4 (0 B leaf)
 */
#define FE_ADDSUB_FIFO
#define FIFO_POP_REG  x17
#define FIFO_PUSH_REG x16
#define MUL_FAST_J0
#define NEED_SAFEGCD_DE_COMPACT
#define NEED_TABLE_YPX
#define MUL_A_FIFO x19
#define MUL_A_FIFO_EV 32
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* Placed at 0x0006 (pc%4==2) -> 14 B ends at 0x0014 (pc%4==0), eliminating 2B pad! */
c1_pop_x17:
    li      a1, 8
1:  mv      a4, x17
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret

#include "ed25519_4core_common.inc"

    .align 1
c1_push_x19:
    li      a1, 4
1:  lw      a4, 0(a0)
    mv      x19, a4
c1_push_x19_s1:
    lw      a4, 4(a0)
    mv      x19, a4
    addi    a0, a0, 8
    addi    a1, a1, -1
    bnez    a1, 1b
    ret
    .align 1
c1_zero8:
    li      a1, 8
1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret
    .align 1
c1_wait_ev:
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret
    .balign 4
c1_addsub_ct:
    bltz    a4, 2f
    c.nop                       /* exact CT balance with taken bltz (26 == 26 cyc!) */
    j       fe_add_fifo
2:  j       fe_sub_ba_fifo

/* c1_madd: cmd bit 10 == is_hi == need_T, bit 31 == neg */
    .align 1
c1_madd:
    sw      ra, 72(sp)
    li      a0, 128             /* wait ev7 (C2 pushed cmd -> x16 & x17) */
    jal     ra, c1_wait_ev
    mv      a4, x17             /* cmd <- C2 */
    sw      a4, 68(sp)

    /* Fused Y->x16, X<-x17, buf0 = U1 = (neg ? X-Y : Y+X) */
    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, c1_addsub_ct

    lw      a4, 68(sp)
    andi    a3, a4, 0x7ff       /* tbl_off (0..2016) */
    addi    a2, a3, %lo(tbl_ypx)/* tbl_ypx < 2048 -> single 4B addi! */
    mv      a1, a0              /* a0 = a1 = sp+32 = U1 */
    jal     ra, fe_mul          /* buf0 = M1 */

    /* Fused M1->x16, M0<-x17, buf0 = H = (neg ? M0-M1 : M1+M0) (in-place safe!) */
    lw      a4, 68(sp)
    mv      a1, a0              /* a0 = a1 = sp+32 = M1 */
    jal     ra, c1_addsub_ct

    lw      a4, 68(sp)
    andi    a4, a4, 0x400       /* is_hi == need_T */
    beqz    a4, 1f
    li      a1, 2               /* 4x-unrolled push H (a0=sp+32) -> x17 (C3), clobbers a0! */
6:  lw      a4,  0(a0)
    mv      x17, a4
    lw      a4,  4(a0)
    mv      x17, a4
    lw      a4,  8(a0)
    mv      x17, a4
    lw      a4, 12(a0)
    mv      x17, a4
    addi    a0, a0, 16
    addi    a1, a1, -1
    bnez    a1, 6b
    li      a0, 2               /* signal ev1 to C3 */
    mv      x28, a0
1:
    li      a0, 256             /* wait ev8 (G_eff ready on x19; C3 popped cmd) */
    jal     ra, c1_wait_ev
    mv      a0, sp              /* Y' = G (popped directly <- x19!) * H (sp+32) */
    addi    a2, sp, 32
    lw      ra, 72(sp)
    j       fe_mul_a_fifo

    .align 1
main:
    addi    sp, sp, -80

    /* === j = 21 Init from T_hi[idx_21] === */
    li      a0, 128             /* wait ev7 (C2 pushed cmd_hi_21 -> x16 & x17) */
    jal     ra, c1_wait_ev
    mv      a4, x17             /* cmd_hi_21 <- C2 */
    andi    a3, a4, 0x7ff
    addi    a1, a3, %lo(tbl_ypx)/* a1 = &tbl_ypx[idx] */
    addi    a0, sp, 32          /* fused ypx->x16, ymx<-x17, buf0 = H = ypx + ymx! */
    jal     ra, fe_add_fifo
    jal     ra, c1_push_x19     /* a0 still sp+32 = H -> C3 */
    mv      a0, sp              /* Y = 2 * H via fe_mul (hidden in C3 init!) */
    jal     ra, c1_zero8
    li      a3, 2
    sw      a3, 0(sp)
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul

    /* j = 21 madd_lo (is_hi = 0) */
    jal     ra, c1_madd

    /* === Main 2x6-Comb Loop: j = 20 down to 0 (21 iters) === */
    li      a0, 21
    sw      a0, 64(sp)
.Lc1_loop:
    /* pt_dbl (Duff's-2x limb-7-first Y->x19, drain G_neg<-x17 BEFORE pushing H'[7],H'[0..6]->x19!) */
    lw      a4, 28(sp)          /* push Y[7] FIRST -> x19 (C3) */
    mv      x19, a4
    addi    a0, sp, -4          /* Duff's-2x push Y[0..6] -> x19 (C3) */
    li      a1, 4
    jal     ra, c1_push_x19_s1
    li      a0, 2
    mv      x28, a0
    addi    a0, sp, 32          /* buf0 = B = Y^2 */
    mv      a1, sp
    jal     ra, fe_sqr
    mv      a0, sp              /* fused B->x16, A<-x17, 0(sp) = H' = B + A */
    addi    a1, sp, 32
    jal     ra, fe_add_fifo
    addi    a0, sp, 32          /* pop G_neg[0..7] <- x17 (C0) FIRST (drains x17 before C3 E_neg!) */
    jal     ra, c1_pop_x17
    li      a0, 4               /* signal ev2 to C0 (G_neg drained from x17!) */
    mv      x28, a0
    lw      a4, 28(sp)          /* push H'[7] FIRST -> x19 (C3) */
    mv      x19, a4
    addi    a0, sp, -4          /* Duff's-2x push H'[0..6] -> x19 (C3) */
    li      a1, 4
    jal     ra, c1_push_x19_s1
    mv      a0, sp              /* Y_new = G_neg * H' = -Y' */
    addi    a1, sp, 32
    mv      a2, sp
    jal     ra, fe_mul

    /* madd_hi (is_hi = 1) */
    jal     ra, c1_madd

    /* madd_lo (is_hi = 0) */
    jal     ra, c1_madd

    lw      a0, 64(sp)
    addi    a0, a0, -1
    sw      a0, 64(sp)
    bnez    a0, .Lc1_loop

    /* === Phase 4: 4-Core Bernstein-Yang safegcd (in-place e worker; frame 112 B, 0 B leaf!) === */
    addi    sp, sp, -32         /* 0(sp)=e, 32(sp)=Y, 64(sp)=d, 96(sp)=iter */
    addi    a0, sp, 64          /* d = 0 at 64(sp) */
    jal     ra, c1_zero8

    /* Pop e0 = 2^-590 mod p <- x17 (Core 2) -> 0(sp) & forward -> x16 (Core 0) */
    mv      a0, sp
    li      a1, 8
.Lc1_e0:
    mv      a4, x17
    sw      a4, 0(a0)
    mv      x16, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc1_e0

    li      a3, 19
    sw      a3, 96(sp)
.Lc1_sg_loop:
    mv      s0, x17
    mv      s1, x17
    mv      a0, sp              /* in-place e' -> 0(sp)! */
    addi    a1, sp, 64
    mv      a2, sp
    jal     ra, sg_update_de

    addi    a0, sp, 64          /* pop d <- C0 */
    jal     ra, c1_pop_x17
    mv      a0, sp              /* push e -> C0 (clobbers a0) */
    li      a1, 8
7:  lw      a4, 0(a0)
    mv      x16, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 7b

    lw      a0, 96(sp)
    addi    a0, a0, -1
    sw      a0, 96(sp)
    bnez    a0, .Lc1_sg_loop

    addi    sp, sp, 32          /* restore 80 B frame: Y at 0(sp)! */

    /* === Phase 5: pop z_inv <- C2, y = Y * z_inv -> C2 (x19) === */
    addi    a0, sp, 32
    jal     ra, c1_pop_x17      /* z_inv <- C2 */
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul          /* y = Y * z_inv */
    jal     ra, c1_push_x19     /* a0 still sp = y -> C2! */

.Lc1_done:
    j       .Lc1_done

#include "ed25519_4core_tables.inc"
