/* Core 0 (Round 9b): Ed25519 3-Core Signed 2x6-Comb (w=6, t=2, d=22), 7-Wave Zero-Bubble Schedule
 *   - 2,048 B tbl_ymx ONLY (const_inv2_590 moved to Core 1!)
 *   - Computes E' = H' - S locally in parallel with Core 2's Z2 = Z0^2!
 *   - 4x-unrolled FIFO helpers + 0-mis32 64B-stack fe_mul_win4_sh (+ MUL_A_FIFO on x18)
 *   - Dynamic stack: 112 B Phase 1 (+64 B fe_mul = 176 B peak!), 176 B Phase 4 (0 B leaf)
 */
#define FE_ADDSUB_FIFO
#define FIFO_POP_REG  x16
#define FIFO_PUSH_REG x17
#define NEED_FE_SUB_MEM
#define MUL_A_FIFO    x18
#define RED_UNROLL7
#define NEED_FE_FREEZE
#define NEED_SAFEGCD_DE
#define NEED_TABLE_YMX
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "ed25519_3core_common.inc"

    .align 1
c0_pop_x16:
    FIFO_POP_2X x16, a0
    ret
    .align 1
c0_push_x17:
    FIFO_PUSH_C x17, a0
    ret
    .align 1
c0_push_x18_7f:
    lw      a4, 28(a0)
    mv      x18, a4
    lw      a4, 0(a0)
    mv      x18, a4
    addi    a2, a0, 4
    li      a1, 3
    j       93f
    .align 1
c0_push_x18:
    FIFO_PUSH_2X x18, a0
    ret
    .align 1
c0_pop_x18:
    FIFO_POP_2X x18, a0
    ret

/* c0_madd_core: a4 = cmd -> computes U0, M0 = U0*tbl_ymx[cmd], E -> 32(sp) (64(sp) dead!) */
    .align 1
c0_madd_core:
    sw      ra, 104(sp)
    sw      a4, 64(sp)
    addi    a0, sp, 32
    mv      a1, sp
    bltz    a4, 2f
    jal     ra, fe_sub_ba_fifo
    j       3f
2:
    jal     ra, fe_add_fifo
3:
    lw      a4, 64(sp)
    andi    a3, a4, 0x7ff
    lui     a2, %hi(tbl_ymx)
    addi    a2, a2, %lo(tbl_ymx)
    add     a2, a2, a3
    mv      a1, a0
    jal     ra, fe_mul
    lw      a4, 64(sp)
    mv      a1, a0
    lw      ra, 104(sp)
    bltz    a4, 4f
    j       fe_sub_ba_fifo
4:
    j       fe_add_fifo

    .align 2
main:
    addi    sp, sp, -112

    /* Pop scalar r (32 B) <- FIFO0 (x16) -> 0(sp) */
    mv      a0, sp
    jal     ra, c0_pop_x16

    /* Start cycle timer */
    mv      a3, x31
    sw      a3, 108(sp)

    /* Forward scalar r -> x17 (Core 1) */
    jal     ra, c0_push_x17

    /* === j = 21 Direct 1-Mul Init (hi(21) has neg == 0 ALWAYS) === */
    mv      a4, x16             /* cmd_hi(21) <- C1 */
    mv      a3, x16             /* cmd_lo(21) <- C1 */
    sw      a3, 100(sp)
    andi    a3, a4, 0x7ff
    lui     a1, %hi(tbl_ymx)
    addi    a1, a1, %lo(tbl_ymx)
    add     a1, a1, a3
    addi    a0, sp, 32          /* fused ymx->x17, ypx<-x16, 32(sp) = E_init = ypx - ymx */
    jal     ra, fe_sub_ba_fifo
    jal     ra, c0_push_x18     /* E_init -> C2 */
    li      a0, 1               /* wait ev0 (C2 pushed X2 = 2*E_init -> x18) */
    mv      x27, a0
    mv      a1, x30
    mv      x29, a0
    mv      a0, sp
    jal     ra, c0_pop_x18      /* X2 -> 0(sp) */

    li      a0, 21
    sw      a0, 96(sp)
    j       .Lc0_madd_lo

    .balign 4
.Lc0_loop:
    /* === W0: push X0 (limb-7-first!) -> x18 (C2), A = X0^2 -> 0(sp) === */
    mv      a0, sp
    jal     ra, c0_push_x18_7f
    mv      a1, sp
    jal     ra, fe_sqr

    /* === W0->W1: fused A<->B -> H'=A+B (32(sp)) -> x17(C1); pop S<-x18(C2) -> 64(sp); E'=H'-S -> 64(sp) === */
    addi    a0, sp, 32
    mv      a1, sp
    jal     ra, fe_add_fifo
    jal     ra, c0_push_x17     /* H' -> C1 */
    addi    a0, sp, 64
    jal     ra, c0_pop_x18      /* S <- C2 -> 64(sp) */
    mv      a2, a0
    addi    a1, sp, 32
    jal     ra, fe_sub_mem      /* E' = H'(32) - S(64) -> 64(sp) (in parallel with C2's Z2!) */

    /* === W1: T1 = E' * H' -> 32(sp), push T1 -> x18 (C2) === */
    addi    a0, sp, 32
    addi    a1, sp, 64
    mv      a2, a0
    jal     ra, fe_mul
    jal     ra, c0_push_x18

    /* === W2: pop F' <- x16 (C2) -> 32(sp), X1 = E' * F' -> 0(sp) === */
    jal     ra, c0_pop_x16
    mv      a2, a0
    mv      a0, sp
    addi    a1, sp, 64
    jal     ra, fe_mul

    /* === W2->W4 (madd_hi): pop cmd_hi, cmd_lo <- x16 (C1); c0_madd_core -> E_h(32(sp)) === */
    mv      a4, x16
    mv      a3, x16
    sw      a3, 100(sp)
    jal     ra, c0_madd_core
    addi    a0, sp, 64
    jal     ra, c0_pop_x18      /* F_h <- C2 -> 64(sp) */
    addi    a0, sp, 32
    jal     ra, c0_push_x18     /* E_h -> C2 */

    /* === W4: X2 = E_h * F_h -> 0(sp) === */
    mv      a0, sp
    addi    a1, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_mul

.Lc0_madd_lo:
    /* === W5 + W6 (madd_lo): c0_madd_core -> E_l(32(sp)), X3 = F_l(<-x18) * E_l -> 0(sp) === */
    lw      a4, 100(sp)
    jal     ra, c0_madd_core
    mv      a0, sp
    addi    a2, sp, 32
    jal     ra, fe_mul_a_fifo

    /* Loop control: j-- */
    lw      t0, 96(sp)
    addi    t0, t0, -1
    sw      t0, 96(sp)
    bgez    t0, .Lc0_loop

    /* === Phase 4: 3-Core Bernstein-Yang SafeGCD (d + e worker; 176 B frame, 0 B leaf!) === */
    addi    sp, sp, -64         /* 0=d1, 32=e1, 64=X, 96=d0, 128=e0, 160=q, 164=r, 168=iter, 172=start_cyc */
    addi    a0, sp, 96
    li      a5, 8
1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    addi    a0, sp, 128         /* pop e0 = 2^-590 mod p <- x16 (Core 1)! */
    jal     ra, c0_pop_x16
    li      a3, 20
    sw      a3, 168(sp)
    li      x26, 96

    .balign 4
.Lc0_sg_loop:
    mv      s0, x16
    mv      s1, x16
    mv      x27, x16
    mv      a4, x16
    sw      a4, 164(sp)

    mv      a3, x26
    xori    a4, a3, 96
    add     a0, sp, a4
    jal     ra, sg_update_de

    lw      a5, 168(sp)
    addi    a5, a5, -1
    sw      a5, 168(sp)
    beqz    a5, .Lc0_sg_done

    mv      s0, x27
    lw      s1, 164(sp)
    mv      a3, x26
    xori    a4, a3, 96
    mv      x26, a4
    addi    a0, sp, 32
    add     a0, a0, a4
    jal     ra, sg_update_de
    j       .Lc0_sg_loop

.Lc0_sg_done:
    addi    sp, sp, 64

    /* === Phase 5: Freeze d, conditional negate -> z_inv, x = X*z_inv, freeze x & y, output === */
    addi    a0, sp, 32
    jal     ra, fe_freeze

    mv      s0, x16
    srai    s0, s0, 31
    li      t0, 18
    li      a5, 8
.Lc0_cneg:
    lw      a4, 0(a0)
    not     a3, a4
    sltu    t2, a3, t0
    sub     a3, a3, t0
    mv      t0, t2
    xor     a3, a3, a4
    and     a3, a3, s0
    xor     a4, a4, a3
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, .Lc0_cneg
    slli    a4, a4, 1
    srli    a4, a4, 1
    sw      a4, 60(sp)

    addi    a0, sp, 32
    jal     ra, c0_push_x17

    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul
    jal     ra, fe_freeze

    addi    a0, sp, 32
    jal     ra, c0_pop_x16
    jal     ra, fe_freeze

    lw      a3, 0(sp)
    slli    a3, a3, 31
    lw      a4, 60(sp)
    or      a4, a4, a3
    sw      a4, 60(sp)

    mv      a3, x31
    lw      a4, 108(sp)
    sub     a3, a3, a4

    jal     ra, c0_push_x18
    mv      x19, a3
    .word   0x00000000

#include "ed25519_3core_tables.inc"
