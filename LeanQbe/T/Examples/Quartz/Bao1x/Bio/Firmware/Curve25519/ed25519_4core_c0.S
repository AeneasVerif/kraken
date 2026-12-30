/* Core 0: Ed25519 4-Core Coordinate-Parallel 2x6-Comb (d=22) — Round 8 Wave 2
 * Owns: X coordinate, T_ymx (2,048 B), FIFO-fused X<->Y / M0<->M1 / A<->B,
 *       safegcd d worker (in-place), x = X*z_inv, host I/O + timer
 * Stack: 80 B Phase 1 (+72 B fe_mul = 152 B peak!), 112 B Phase 4 (0 B leaf)
 */
#define FE_ADDSUB_FIFO
#define FIFO_POP_REG  x16
#define FIFO_PUSH_REG x17
#define MUL_FAST_J0
#define NEED_SAFEGCD_DE_COMPACT
#define NEED_TABLE_YMX
#define MUL_A_FIFO x18
#define MUL_A_FIFO_EV 16
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* Placed at 0x0006 (pc%4==2) -> 14 B ends at 0x0014 (pc%4==0), eliminating 2B pad! */
c0_zero8:
    li      a1, 8
1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret

#include "ed25519_4core_common.inc"

    .align 1
c0_pop_x16:
    FIFO_POP_C x16, a0
    ret
    .align 1
c0_push_x18:
    li      a1, 8
c0_push_x18_n:
    lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, c0_push_x18_n
    ret
c0_mul_0_32:
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    j       fe_mul
    .balign 4
c0_tbl_a2:
    andi    a3, a4, 0x7ff       /* tbl_off (0..2016) */
    addi    a2, a3, %lo(tbl_ymx)/* tbl_ymx < 2048 -> single 4B addi! */
    ret
c0_wait_ev2:
    li      a0, 4
c0_wait_ev:
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    ret
    .balign 4
c0_addsub_ct:
    bltz    a4, 2f
    c.nop                       /* exact CT balance with taken bltz (26 == 26 cyc!) */
    j       fe_sub_ba_fifo
2:  j       fe_add_fifo

/* c0_madd: cmd bit 10 == is_hi == need_T, bit 31 == neg */
    .align 1
c0_madd:
    sw      ra, 72(sp)
    li      a0, 64              /* wait ev6 (C2 pushed cmd -> x16 & x17) */
    jal     ra, c0_wait_ev
    mv      a4, x16             /* cmd <- C2 */
    sw      a4, 68(sp)

    /* Fused X->x17, Y<-x16, buf0 = U0 = (neg ? Y+X : Y-X) */
    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, c0_addsub_ct

    lw      a4, 68(sp)
    jal     ra, c0_tbl_a2
    mv      a1, a0              /* a0 = a1 = sp+32 = U0 */
    jal     ra, fe_mul          /* buf0 = M0 */

    /* Fused M0->x17, M1<-x16, buf0 = E = (neg ? M0+M1 : M1-M0) (in-place safe!) */
    lw      a4, 68(sp)
    mv      a1, a0              /* a0 = a1 = sp+32 = M0 */
    jal     ra, c0_addsub_ct

    lw      a4, 68(sp)
    andi    a4, a4, 0x400       /* is_hi == need_T */
    beqz    a4, 1f
    li      a1, 8               /* push E (a0=sp+32) -> x16 (C3) */
6:  lw      a4, 0(a0)
    mv      x16, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 6b
    li      a0, 1               /* signal ev0 to C3 */
    mv      x28, a0
1:
    jal     ra, c0_wait_ev2
    mv      a0, sp              /* X' = F (popped directly <- x18!) * E (sp+32) */
    addi    a2, sp, 32
    lw      ra, 72(sp)
    j       fe_mul_a_fifo

    .align 1
main:
    addi    sp, sp, -80

    /* Pop scalar r (32 B) <- FIFO0 (x16) -> 0(sp) */
    mv      a0, sp
    jal     ra, c0_pop_x16

    /* Forward scalar r -> x18 (Core 2); a0 still sp */
    jal     ra, c0_push_x18

    /* === j = 21 Init from T_hi[idx_21] (bit 263 == 1 => neg == 0 ALWAYS!) === */
    li      a0, 64              /* wait ev6 (C2 pushed cmd_hi_21 -> x16 & x17) */
    jal     ra, c0_wait_ev
    mv      a4, x16             /* cmd_hi_21 <- C2 */
    jal     ra, c0_tbl_a2
    mv      a1, a2              /* a1 = &tbl_ymx[idx] */
    addi    a0, sp, 32          /* fused ymx->x17, ypx<-x16, buf0 = E = ypx - ymx! */
    jal     ra, fe_sub_ba_fifo
    jal     ra, c0_push_x18     /* a0 still sp+32 = E -> C3 */
    li      a0, 1
    mv      x28, a0
    /* X = 2 * E via fe_mul (0 critical-path cyc: 100% hidden in C3 T=E*H + C=T*tbl!) */
    mv      a0, sp
    jal     ra, c0_zero8
    li      a3, 2
    sw      a3, 0(sp)
    jal     ra, c0_mul_0_32     /* X = 2 * E */

    /* j = 21 madd_lo (is_hi = 0) */
    jal     ra, c0_madd

    /* === Main 2x6-Comb Loop: j = 20 down to 0 (21 iters) === */
    li      a0, 21
    sw      a0, 64(sp)
.Lc0_loop:
    /* pt_dbl (projective negation: Duff's-2x limb-7-first X->x18 & G_neg->x17/x18!) */
    lw      a4, 28(sp)          /* push X[7] FIRST -> x18 (C3) */
    mv      x18, a4
    mv      a0, sp
    li      a1, 7
    jal     ra, c0_push_x18_n
    li      a0, 1
    mv      x28, a0
    addi    a0, sp, 32          /* buf0 = A = X^2 */
    mv      a1, sp
    jal     ra, fe_sqr
    mv      a0, sp              /* fused A->x17, B<-x16, 0(sp) = G_neg = B - A! */
    addi    a1, sp, 32
    jal     ra, fe_sub_ba_fifo
    lw      a4, 28(sp)
    mv      x18, a4
    li      a1, 7
0:  lw      a4, 0(a0)
    mv      x17, a4
    mv      x18, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 0b
    lw      a4, 0(a0)
    mv      x17, a4
    addi    a0, sp, 32          /* pop F' <- x16 (C2) FIRST (overlaps C2 fused sub!) */
    jal     ra, c0_pop_x16
    jal     ra, c0_wait_ev2     /* wait ev2 (C1 drained G_neg <- x17 before E_neg pop!) */
    mv      a0, sp              /* pop E_neg <- x17 (C3) -> 0(sp) */
    li      a1, 8
2:  mv      a4, x17
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 2b
    li      a0, 16              /* signal ev4 (pt_dbl FIFOs x16..x19 drained) */
    mv      x28, a0
    jal     ra, c0_mul_0_32

    /* madd_hi (is_hi = 1) */
    jal     ra, c0_madd

    /* madd_lo (is_hi = 0) */
    jal     ra, c0_madd

    lw      a0, 64(sp)
    addi    a0, a0, -1
    sw      a0, 64(sp)
    bnez    a0, .Lc0_loop

    /* === Phase 4: 4-Core Bernstein-Yang safegcd (in-place d worker; frame 112 B, 0 B leaf!) === */
    addi    sp, sp, -32         /* 0(sp)=d, 32(sp)=X, 64(sp)=e, 96(sp)=iter, 108(sp)=start_cyc */
    mv      a0, sp
    jal     ra, c0_zero8
    addi    a0, sp, 64          /* e0 <- C1 */
    jal     ra, c0_pop_x16
    li      a3, 20
    sw      a3, 96(sp)

.Lc0_sg_loop:
    li      a0, 16              /* signal ev4 (e0/e_prev drained; x16/x17 clear) */
    mv      x28, a0
    mv      s0, x16
    mv      s1, x16
    mv      a0, sp              /* in-place d' -> 0(sp)! */
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, sg_update_de

    lw      a3, 96(sp)
    addi    a3, a3, -1
    sw      a3, 96(sp)
    beqz    a3, .Lc0_sg_done

    li      a1, 8               /* push d (a0=sp) -> x17 (C1) */
7:  lw      a4, 0(a0)
    mv      x17, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 7b
    addi    a0, sp, 64          /* pop e <- C1 */
    jal     ra, c0_pop_x16
    j       .Lc0_sg_loop

.Lc0_sg_done:
    jal     ra, c0_push_x18     /* a0 still sp = final d -> C2! */
    addi    sp, sp, 32          /* restore 80 B frame: X at 0(sp), start_cyc at 76(sp) */

    /* === Phase 5: x = X * z_inv -> C2, wait ev2 (C2 pushed encode(R) -> host FIFO2!), output cyc === */
    addi    a0, sp, 32
    jal     ra, c0_pop_x16      /* z_inv <- C2 */
    jal     ra, c0_mul_0_32     /* x = X * z_inv */
    jal     ra, c0_push_x18     /* a0 still sp = x -> C2 */

    jal     ra, c0_wait_ev2
    .hword  0x0000

#include "ed25519_4core_tables.inc"
