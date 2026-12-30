/*
 * Spin-off E18: 4-Core Mega-Fused P-256 ECDSA Verify — Core 2 (Pair B Master + {y_G, y_Q} Owner)
 *   - Host input: qx (8w), qy (8w) <- FIFO1 (x17)
 *   - Phase 0: Validates 0 <= qx,qy < P, bridges C0 <-> C3, receives normalized {y_Q[0..3]}
 *   - Phase 1: Pair B Master (F1 = x17 to C3) for 2x2-core dbl4c & madd4c; stores tbl_y_G (256B) + tbl_y_Q (128B)
 *
 * Stack frame: 352 B (+ 64 B fe_mul_2c = 416 B peak):
 *   0=X1, 32=Y1, 64=Z1, 96=T0, 128=T1, 160=T2/y2, 192=T3/Y0, 224..351=tbl_y_Q[0..3]
 */
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#define NO_FE_HALVE
#define NEED_FE_DOUBLE
#include "exp_dist_mul/p256_dist_addsub.inc"

#define DIST_FIFO x17
#define MEGA_MASTER_SIMPLE
#define MEGA_MASTER_ACK_BIT  0x100
#define MEGA_MASTER_WAIT_BIT 0x200
#include "exp_dist_mul/p256_dist_mul.inc"
#include "p256_mega_mul_c0.inc"

    .balign 4
c2_copy8:                       /* a0=dst, a1=src */
    li      a2, 8
1:  lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    ret

    .balign 4
c2_lt8:                         /* a0=x, a1=y -> a0 = (x < y) */
    li      t0, 0
    li      a2, 8
1:  lw      a3, 0(a0)
    lw      a4, 0(a1)
    sltu    a5, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    add     t0, t0, a5
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    mv      a0, t0
    ret

    .balign 4
c2_wait_c3:
    li      x27, 0x200
    mv      a3, x30
    mv      x29, x27
    ret

    .balign 4
c2_ack_c3:
    li      a3, 0x100
    mv      x28, a3
    ret

    .balign 4
c2_pop8_x17:
    li      a1, 8
1:  mv      a3, x17
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret

    .balign 4
c2_push8_x17:
    li      a1, 8
1:  lw      a3, 0(a0)
    mv      x17, a3
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret

    .balign 4
c2_pop8_x18:
    DIST_POP8 x18, a0
    ret

    .balign 4
c2_push8_x19:
    DIST_PUSH8 x19, a0
    ret

/* c2_load_y(a0=dst, a1=cmd): loads tbl_y[tbl_idx] (0..15=G, 16..19=Q), negates if bit 7 == 1! */
    .balign 4
c2_load_y:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    srli    a3, a1, 2
    andi    a3, a3, 31          /* tbl_idx 0..19 */
    srli    a4, a1, 7
    andi    a4, a4, 1           /* is_neg */
    li      a5, 16
    blt     a3, a5, 1f
    addi    a3, a3, -16
    slli    a3, a3, 5
    addi    a1, sp, 240         /* 224 + 16 = tbl_y_Q[0..3]! */
    add     a1, a1, a3
    j       2f
1:  slli    a3, a3, 5
    la      a1, tbl_y_G
    add     a1, a1, a3
2:  beqz    a4, 3f
    lw      a0, 4(sp)
    mv      a2, a1
    la      a1, const_P
    jal     ra, fe_sub
    j       4f
3:  lw      a0, 4(sp)
    jal     ra, c2_copy8
4:  lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

    .balign 4
main:
    addi    sp, sp, -352

    /* 1. Pop host qx -> 0(sp), qy -> 32(sp) from F1 (x17), wake C3 on Event bit 2! */
    mv      a0, sp
    jal     ra, c2_pop8_x17
    addi    a0, sp, 32
    jal     ra, c2_pop8_x17
    li      a3, 4
    mv      x28, a3             /* Event bit 2: F1 clear for C2 <-> C3! */

    /* 2. Validate 0 <= qx, qy < P */
    mv      a0, sp
    la      a1, const_P
    jal     ra, c2_lt8
    mv      s1, a0
    addi    a0, sp, 32
    la      a1, const_P
    jal     ra, c2_lt8
    and     s1, s1, a0          /* ok_q */

    mv      a3, x18             /* ok_rs from C0 (F2) */
    and     s1, s1, a3          /* ok_basic */
    mv      x19, s1             /* ok_basic -> C0 (F3) */
    mv      x17, s1             /* ok_basic -> C3 (F1) */
    beqz    s1, .Lc2_done

    /* 3. Phase 0A Handoff: forward s -> C3, buffer r,z, push qx,qy -> C0, push r,z -> C3! */
    addi    a0, sp, 96
    jal     ra, c2_pop8_x18     /* s */
    addi    a0, sp, 96
    jal     ra, c2_push8_x17    /* s -> C3 (C3 starts inv mod N immediately!) */
    addi    a0, sp, 96
    jal     ra, c2_pop8_x18     /* r -> 96(sp) */
    addi    a0, sp, 128
    jal     ra, c2_pop8_x18     /* z -> 128(sp) */

    mv      a0, sp
    jal     ra, c2_push8_x19    /* qx -> C0 (F3) */
    addi    a0, sp, 32
    jal     ra, c2_push8_x19    /* qy -> C0 (F3) */

    addi    a0, sp, 96
    jal     ra, c2_push8_x17    /* r -> C3 (blocks until C3 finishes inv mod N!) */
    addi    a0, sp, 128
    jal     ra, c2_push8_x17    /* z -> C3 */
    jal     ra, c2_wait_c3      /* wait C3 drained z from F1 before C2 pops u1! */

    /* Pop u1 -> 96(sp), u2 -> 128(sp) from C3 (F1), ack C3! */
    addi    a0, sp, 96
    jal     ra, c2_pop8_x17
    addi    a0, sp, 128
    jal     ra, c2_pop8_x17
    jal     ra, c2_ack_c3

    /* Phase 0B: pop ok_curve from C0 (F2), forward to C3 (F1); pop 1Q.y -> 224(sp) before Z_final! */
    mv      a3, x18
    mv      x17, a3
    beqz    a3, .Lc2_done
    addi    a0, sp, 224
    jal     ra, c2_pop8_x18     /* 1Q.y from C0 */

    /* Pop Z_final from C0 (F2) -> push to C3 (F1), wait C3 drained Z_final! */
    addi    a0, sp, 160
    jal     ra, c2_pop8_x18
    addi    a0, sp, 160
    jal     ra, c2_push8_x17    /* C3 starts inv mod P! */
    jal     ra, c2_wait_c3

    /* Pop d_p from C3 (F1), ack C3 -> forward to C0 (F3)! */
    addi    a0, sp, 160
    jal     ra, c2_pop8_x17
    jal     ra, c2_ack_c3
    addi    a0, sp, 160
    jal     ra, c2_push8_x19

    /* Phase 0C: pop normalized y of 7Q(320), 5Q(288), 3Q(256) from C0 (F2), THEN push u1, u2 -> C0 (F3)! */
    addi    a0, sp, 320
    jal     ra, c2_pop8_x18     /* 7Q.y */
    addi    a0, sp, 288
    jal     ra, c2_pop8_x18     /* 5Q.y */
    addi    a0, sp, 256
    jal     ra, c2_pop8_x18     /* 3Q.y */

    addi    a0, sp, 96
    jal     ra, c2_push8_x19    /* u1 -> C0 (F3) */
    addi    a0, sp, 128
    jal     ra, c2_push8_x19    /* u2 -> C0 (F3) */

    /* === PHASE 1: Pair B Master Command Loop === */
    .balign 4
    .option norvc
    nop
    nop
    .option rvc
.Lc2_p1_lp:
    mv      a1, x18             /* cmd from C0 (F2) */
    beqz    a1, .Lc2_p1_exit
    andi    a3, a1, 3
    li      a4, 1
    beq     a3, a4, .Lc2_cmd_dbl
    li      a4, 3
    beq     a3, a4, .Lc2_cmd_load

    /* CMD_MADD (a3 == 2): notify C3 (2), load y2 -> 160(sp) during Pair A Wave 1! */
    li      a4, 2
    mv      x17, a4
    addi    a0, sp, 160
    jal     ra, c2_load_y

    /* Pop Z1Z1 from C0 (F2) -> 96(sp) */
    addi    a0, sp, 96
    jal     ra, c2_pop8_x18
    /* Wave 2: Z1_3 = Z1 * Z1Z1 -> 128(sp) */
    addi    a0, sp, 128
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, fe_mul_2c_master
    /* Wave 3: S2 = Z1_3 * y2 -> 128(sp); r = S2 - Y1 -> 128(sp) -> push F3! */
    addi    a0, sp, 128
    addi    a1, sp, 128
    addi    a2, sp, 160
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 128
    addi    a1, sp, 128
    addi    a2, sp, 32
    jal     ra, fe_sub
    addi    a0, sp, 128
    jal     ra, c2_push8_x19    /* r -> C0 (F3) */

    /* Pop status from C0 (F2) -> forward to C3 (F1) */
    mv      a3, x18
    mv      x17, a3
    li      a4, 1
    beq     a3, a4, .Lc2_dbl_body
    bnez    a3, .Lc2_p1_lp

    /* Pop H -> 96(sp), HH -> 128(sp) from C0 (F2) */
    addi    a0, sp, 96
    jal     ra, c2_pop8_x18
    addi    a0, sp, 128
    jal     ra, c2_pop8_x18
    /* Wave 4: HHH = H * HH -> 160(sp) -> push F3 */
    addi    a0, sp, 160
    addi    a1, sp, 96
    addi    a2, sp, 128
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 160
    jal     ra, c2_push8_x19
    /* Wave 5: T2 = Y1 * HHH -> 192(sp) -> push F3 */
    addi    a0, sp, 192
    addi    a1, sp, 32
    addi    a2, sp, 160
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 192
    jal     ra, c2_push8_x19
    /* Wave 6: Z3 = H * Z1 -> 64(sp) */
    addi    a0, sp, 64
    addi    a1, sp, 96
    addi    a2, sp, 64
    jal     ra, fe_mul_2c_master
.Lc2_exch:
    mv      a0, sp
    jal     ra, c2_pop8_x18     /* X3 */
    addi    a0, sp, 64
    jal     ra, c2_push8_x19    /* Z3 */
    addi    a0, sp, 32
    jal     ra, c2_pop8_x18     /* Y3 */
    j       .Lc2_p1_lp

.Lc2_cmd_load:
    addi    a0, sp, 32
    jal     ra, c2_load_y       /* Y1 = +/- tbl_y[idx] */
    addi    a0, sp, 64
    la      a1, const_R_P
    jal     ra, c2_copy8        /* Z1 = R_MOD_P */
    mv      a0, sp
    jal     ra, c2_pop8_x18     /* X1 from C0 (F2) */
    addi    a0, sp, 32
    jal     ra, c2_push8_x19    /* Y1 -> C0 (F3) */
    addi    a0, sp, 64
    jal     ra, c2_push8_x19    /* Z1 = R_MOD_P -> C0 (F3) */
    j       .Lc2_p1_lp

.Lc2_cmd_dbl:
    li      a4, 1
    mv      x17, a4
    .balign 4
.Lc2_dbl_body:
    /* Wave 1: D0 = 2*Y1 -> 96(sp), push D0 -> C3 (saves for W4!), D1 = D0*D0 (nodisp!) -> 128(sp) */
    addi    a0, sp, 96
    addi    a1, sp, 32
    jal     ra, fe_double
    addi    a0, sp, 96
    DIST_PUSH8 x17, a0          /* D0 -> C3 (C3 saves at 0(sp) for W1 & W4!) */
    addi    a0, sp, 128
    addi    a1, sp, 96
    addi    a2, sp, 96
    jal     ra, fe_mul_2c_nodisp_master
    /* Wave 2: D = D1 * X1 -> 160(sp), 2*D -> C0 (F3), 3*D -> C1 (F3) */
    addi    a0, sp, 160
    addi    a1, sp, 128
    mv      a2, sp
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 192
    addi    a1, sp, 160
    jal     ra, fe_double
    addi    a0, sp, 192
    jal     ra, c2_push8_x19    /* 2*D -> C0 */
    addi    a0, sp, 192
    addi    a1, sp, 192
    addi    a2, sp, 160
    jal     ra, fe_add
    addi    a0, sp, 192
    jal     ra, c2_push8_x19    /* 3*D -> C1 */
    /* Wave 3: Y0 = D1 * D1 -> 192(sp) -> C1 (F3) */
    addi    a0, sp, 192
    addi    a1, sp, 128
    addi    a2, sp, 128
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 192
    jal     ra, c2_push8_x19    /* Y0 -> C1 */
    /* Wave 4: Z3 = Z1 * D0 (nodisp; C3 saved D0 in Wave 1!) */
    addi    a0, sp, 64
    DIST_PUSH_HI5 x17, a0
    addi    a0, sp, 64
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, fe_mul_2c_nodisp_master
    j       .Lc2_exch

.Lc2_p1_exit:
    mv      x17, zero           /* CMD_DONE -> C3 */
.Lc2_done:
    li      a3, 16              /* Event bit 4: C2 done! */
    mv      x28, a3
    addi    sp, sp, 352
    .hword  0x0000

    .section .rodata
    .balign 4
    .word   0, 0
#define MEGA_NEED_CONST_P
#define MEGA_NEED_CONST_R_P
#define MEGA_NEED_TBL_Y_G
#include "p256_mega_tables.inc"
