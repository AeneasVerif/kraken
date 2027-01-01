/*
 * Spin-off E18 Option X: 4-Core Mega-Fused P-256 ECDSA Verify — Core 1
 *   - 100% UNROLLED E3 fe_mul_2c_slave (2,013 / 1,880 cyc!) + FAST fe_sub (433 cyc) + FAST fe_halve (395 cyc)
 *   - w=6 wNAF for u1*G (16 pts = 512 B tbl_x_G!) + w=4 wNAF for u2*Q (4 pts = 128 B tbl_x_Q!)
 *   - Hidden HHH & T2 forwarding in madd W5/W6 + hidden Y0h in dbl W4 -> feeds C0's FUSED subfifo!
 *
 * Stack frame: 576 B (+ 64 B fe_mul_2c_slave = 640 B peak):
 *   0..159:   X1(0), T0(32), T1(64), T2(96), A(128)   [wnaf_enc uses 64..99 for u_tmp[0..8]]
 *   160..287: tbl_x_Q[0..3] (128 B)
 *   288..543: 256 B Overlay — Phase 0: 3Q(288), 5Q(352), 7Q(416), h2(480), h3(512)
 *                             Phase 1: wnaf_u1(288..373, w=6 <=43 hw), wnaf_u2(376..505, w=4 <=65 hw)
 *   544..575: 544=x2_ptr, 548=ra_save, 552=p1, 556=p2, 560=cur_bit, 568=is_inf, 572=rec
 */
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#define NO_FE_ADD
#define NO_FE_HALVE
#define NO_CSUB_CMP
#include "exp_dist_mul/p256_dist_addsub.inc"

/* Single-pass on-the-fly fe_halve (~580 cyc vs 1,048 cyc! 100% hidden in dbl Wave 4! Only 88 B!) */
    .balign 4
fe_halve:
    lw      a5, 0(a1)
    andi    t0, a5, 1
    neg     t0, t0
    add     a5, a5, t0
    sltu    t1, a5, t0          /* carry from L0 */
    mv      t2, a0
    li      gp, 0x43            /* bits for L1..L7 where P[k]==-1: L1(0),L2(1),L7(6) => 0x43 */
    li      tp, 0x20            /* bit for L6(5) where P[6]==1 => 0x20 */
    li      s1, 7
1:  addi    a1, a1, 4
    andi    a3, gp, 1
    neg     a3, a3
    andi    a4, tp, 1
    or      a3, a3, a4
    and     a3, a3, t0
    lw      a4, 0(a1)
    add     a4, a4, t1
    sltu    s0, a4, t1
    add     a4, a4, a3
    sltu    t1, a4, a3
    add     t1, t1, s0
    srli    a5, a5, 1
    slli    a3, a4, 31
    or      a5, a5, a3
    sw      a5, 0(t2)
    mv      a5, a4
    srli    gp, gp, 1
    srli    tp, tp, 1
    addi    t2, t2, 4
    addi    s1, s1, -1
    bnez    s1, 1b
    srli    a5, a5, 1
    slli    t1, t1, 31
    or      a5, a5, t1
    sw      a5, 0(t2)
    ret

#define DIST_FIFO x16
#define MEGA_SLAVE_ACK_BIT 0x80
#include "exp_dist_mul/p256_dist_mul.inc"
#include "p256_mega_mul_slave.inc"

    .balign 4
c1_wait_c0:
    li      x27, 0x40
    mv      a3, x30
    mv      x29, x27
    ret

    .balign 4
c1_ack_c0:
    li      a3, 0x80
    mv      x28, a3
    ret

    .balign 4
c1_pop8_x19:
    DIST_POP8 x19, a0
    ret

    .balign 4
c1_pop8_x16:
    DIST_POP8 x16, a0
    ret

    .balign 4
c1_push8_x16:
    DIST_PUSH8 x16, a0
    ret

    .balign 4
c1_copy8:
    li      a2, 8
1:  lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    ret

/* c1_get_x_ptr(a1=cmd) -> a1 = &tbl_x[tbl_idx] (0..15=G, 16..19=Q) */
    .balign 4
c1_get_x_ptr:
    srli    a3, a1, 2
    andi    a3, a3, 31
    li      a4, 16
    blt     a3, a4, 1f
    addi    a3, a3, -16
    slli    a3, a3, 5
    addi    a1, sp, 160
    add     a1, a1, a3
    ret
1:  slli    a3, a3, 5
    c.nop
    la      a1, tbl_x_G
    add     a1, a1, a3
    ret

/* Phase 0 & Phase 2 generic Pair A slave loop:
 *   0=ret, 1=mul/sqr, 3=store tbl_x_Q[idx], 4=push const[cid], 5=store ovl[slot], 6=push ovl[slot] */
    .balign 4
c1_helper_lp:
    sw      ra, 548(sp)
.Lc1h_lp:
    mv      a3, x16
    beqz    a3, .Lc1h_ret
    addi    a3, a3, -1
    beqz    a3, .Lc1h_mul
    addi    a3, a3, -2
    beqz    a3, .Lc1h_st_xq     /* op 3 */
    addi    a3, a3, -1
    beqz    a3, .Lc1h_ld_const  /* op 4 */
    addi    a3, a3, -1
    beqz    a3, .Lc1h_st_ovl    /* op 5 */
    /* op 6: push overlay[slot] -> F0 */
    mv      a3, x16
    slli    a3, a3, 5
    addi    a0, sp, 288
    add     a0, a0, a3
.Lc1h_push_dr:
    jal     ra, c1_ack_c0
    jal     ra, c1_push8_x16
    jal     ra, c1_wait_c0
    j       .Lc1h_lp
.Lc1h_st_ovl:
    mv      a3, x16
    slli    a3, a3, 5
    addi    a0, sp, 288
    add     a0, a0, a3
.Lc1h_pop_lp:
    jal     ra, c1_pop8_x16
    j       .Lc1h_lp
.Lc1h_ld_const:
    mv      a3, x16
    slli    a3, a3, 5
    la      a0, c1_p0_consts
    add     a0, a0, a3
    j       .Lc1h_push_dr
.Lc1h_st_xq:
    mv      a3, x16
    slli    a3, a3, 5
    addi    a0, sp, 160
    add     a0, a0, a3
    j       .Lc1h_pop_lp
.Lc1h_mul:
    jal     ra, fe_mul_2c_slave
    jal     ra, c1_wait_c0
    j       .Lc1h_lp
.Lc1h_ret:
    lw      ra, 548(sp)
    ret

/* Sparse wNAF Encoder: rec = (bit<<7) | (is_neg<<5) | (base_idx + (abs_d>>1)) */
    .balign 4
c1_wnaf_enc:
    sw      ra, 548(sp)
    mv      s0, a0
    mv      s1, a2
    mv      gp, a3
    addi    a0, sp, 64
    jal     ra, c1_copy8
    sw      zero, 96(sp)
    li      tp, 0
    li      t2, 0
.Lwn1_lp:
    addi    a0, sp, 64
    li      a3, 0
    li      a4, 9
1:  lw      a5, 0(a0)
    or      a3, a3, a5
    addi    a0, a0, 4
    addi    a4, a4, -1
    bnez    a4, 1b
    beqz    a3, .Lwn1_done
    lw      a3, 64(sp)
    andi    a4, a3, 1
    bnez    a4, .Lwn1_odd
    li      a4, 1
    j       .Lwn1_shr
.Lwn1_odd:
    li      a4, 1
    sll     a5, a4, s1
    addi    a4, a5, -1
    and     a3, a3, a4
    srli    a4, a5, 1
    bltu    a3, a4, .Lwn1_pos
    sub     a3, a5, a3
    li      t0, 1
    addi    a0, sp, 64
    mv      t1, a3
    li      a4, 9
2:  lw      a5, 0(a0)
    add     a5, a5, t1
    sltu    t1, a5, t1
    sw      a5, 0(a0)
    addi    a0, a0, 4
    addi    a4, a4, -1
    bnez    a4, 2b
    j       .Lwn1_emit
.Lwn1_pos:
    lw      a5, 64(sp)
    sub     a5, a5, a3
    sw      a5, 64(sp)
    li      t0, 0
.Lwn1_emit:
    slli    a4, tp, 7
    slli    t0, t0, 5           /* is_neg in bit 5! */
    srli    a3, a3, 1
    add     a3, a3, gp          /* tbl_idx 0..19 in bits [4:0] */
    or      a4, a4, t0
    or      a4, a4, a3
    sh      a4, 0(s0)
    addi    s0, s0, 2
    addi    t2, t2, 1
    mv      a4, s1
.Lwn1_shr:
    add     tp, tp, a4
    li      a5, 32
    sub     a5, a5, a4
    addi    a0, sp, 64
    li      t0, 8
3:  lw      a1, 0(a0)
    lw      a2, 4(a0)
    srl     a1, a1, a4
    sll     a2, a2, a5
    or      a1, a1, a2
    sw      a1, 0(a0)
    addi    a0, a0, 4
    addi    t0, t0, -1
    bnez    t0, 3b
    lw      a1, 96(sp)
    srl     a1, a1, a4
    sw      a1, 96(sp)
    j       .Lwn1_lp
.Lwn1_done:
    mv      a0, t2
    lw      ra, 548(sp)
    ret

    .balign 4
main:
    addi    sp, sp, -576
    li      x27, 2
    mv      a3, x30
    mv      a3, x16             /* ok_basic */
    beqz    a3, .Lc1_done

    /* Phase 0 */
    jal     ra, c1_helper_lp
    mv      a3, x16             /* ok_curve */
    beqz    a3, .Lc1_done

    /* Pop u1 -> 0(sp), u2 -> 32(sp); ack C0 (F0 empty -> C1->C0!); encode w=6 for G, w=4 for Q! */
    mv      a0, sp
    jal     ra, c1_pop8_x16
    addi    a0, sp, 32
    jal     ra, c1_pop8_x16
    jal     ra, c1_ack_c0

    addi    a0, sp, 288
    mv      a1, sp
    li      a2, 6               /* w=6 for u1*G! */
    li      a3, 0
    jal     ra, c1_wnaf_enc
    addi    a0, a0, -1
    sw      a0, 552(sp)

    addi    a0, sp, 376
    addi    a1, sp, 32
    li      a2, 4               /* w=4 for u2*Q! */
    li      a3, 16
    jal     ra, c1_wnaf_enc
    addi    a0, a0, -1
    sw      a0, 556(sp)

    li      a3, 1
    sw      a3, 568(sp)
    sw      zero, 560(sp)

    /* === PHASE 1: Shamir Main Loop === */
.Lc1_sh_lp:
    lw      a3, 552(sp)
    lw      a4, 556(sp)
    bltz    a3, .Lc1_try_p2
    slli    a5, a3, 1
    addi    t0, sp, 288
    add     t0, t0, a5
    lhu     a1, 0(t0)
    bltz    a4, .Lc1_use_p1
    slli    a5, a4, 1
    addi    t0, sp, 376
    add     t0, t0, a5
    lhu     a2, 0(t0)
    srli    t0, a1, 7
    srli    t1, a2, 7
    bltu    t0, t1, .Lc1_use_p2
.Lc1_use_p1:
    mv      s1, a1
    addi    a3, a3, -1
    sw      a3, 552(sp)
    j       .Lc1_proc_rec
.Lc1_try_p2:
    bltz    a4, .Lc1_sh_tail
    slli    a5, a4, 1
    addi    t0, sp, 376
    add     t0, t0, a5
    lhu     a2, 0(t0)
.Lc1_use_p2:
    mv      s1, a2
    addi    a4, a4, -1
    sw      a4, 556(sp)

.Lc1_proc_rec:
    sw      s1, 572(sp)
    srli    a3, s1, 7
    lw      a4, 568(sp)
    bnez    a4, .Lc1_do_load
.Lc1_dbl_until:
    lw      a4, 560(sp)
    lw      a3, 572(sp)
    srli    a3, a3, 7
    ble     a4, a3, .Lc1_do_madd
    addi    a4, a4, -1
    sw      a4, 560(sp)
    li      a3, 1
    mv      x16, a3
    jal     ra, c1_wait_c0
    jal     ra, c1_dbl_body
    j       .Lc1_dbl_until

.Lc1_do_load:
    sw      a3, 560(sp)
    sw      zero, 568(sp)
    lw      a1, 572(sp)
    andi    a1, a1, 63          /* is_neg(b5) + tbl_idx(b4..0) */
    slli    a1, a1, 2
    ori     a1, a1, 3           /* CMD_LOAD */
    mv      x16, a1
    jal     ra, c1_get_x_ptr
    mv      a0, sp
    jal     ra, c1_copy8
    mv      a0, sp
    jal     ra, c1_push8_x16
    j       .Lc1_sh_lp

.Lc1_do_madd:
    lw      a1, 572(sp)
    andi    a1, a1, 63
    slli    a1, a1, 2
    ori     a1, a1, 2           /* CMD_MADD */
    mv      x16, a1
    jal     ra, c1_get_x_ptr
    sw      a1, 544(sp)
    jal     ra, c1_wait_c0

    /* Wave 1: Z1Z1 = Z1*Z1 -> pop Z1Z1 -> 32(sp), ack C0! */
    jal     ra, fe_mul_2c_slave
    jal     ra, c1_wait_c0
    addi    a0, sp, 32
    jal     ra, c1_pop8_x16
    jal     ra, c1_ack_c0

    /* Wave 2: U2 = x2 * Z1Z1 (nodisp!) */
    lw      a1, 544(sp)
    lw      x16, 0(a1)
    lw      x16, 4(a1)
    lw      x16, 8(a1)
    addi    a2, sp, 32
    jal     ra, fe_mul_2c_nodisp_slave
    jal     ra, c1_wait_c0

    /* Wave 3: HH = H*H */
    jal     ra, fe_mul_2c_slave
    jal     ra, c1_wait_c0

    /* Pop status from C0 (F0) */
    mv      a3, x16
    li      a4, 1
    beq     a3, a4, .Lc1_madd_dbl
    bnez    a3, .Lc1_madd_inf

    /* Wave 4: V = X1 * HH */
    jal     ra, fe_mul_2c_slave
    jal     ra, c1_wait_c0
    /* Wave 5: R2 = r*r -> forward HHH from C2(F3) -> C0(F0) for FUSED subfifo (R2 - HHH)! */
    jal     ra, fe_mul_2c_slave
    addi    a0, sp, 32
    jal     ra, c1_pop8_x19
    addi    a0, sp, 32
    jal     ra, c1_push8_x16
    jal     ra, c1_wait_c0
    /* Wave 6: T1 = r * dV -> forward T2 from C2(F3) -> C0(F0) for FUSED subfifo (T1 - T2)! */
    jal     ra, fe_mul_2c_slave
    addi    a0, sp, 32
    jal     ra, c1_pop8_x19
    addi    a0, sp, 32
    jal     ra, c1_push8_x16
    jal     ra, c1_wait_c0
    /* Pop X3 -> 0(sp), ack C0! */
    mv      a0, sp
    jal     ra, c1_pop8_x16
    jal     ra, c1_ack_c0
    j       .Lc1_sh_lp

.Lc1_madd_dbl:
    jal     ra, c1_dbl_body
    j       .Lc1_sh_lp
.Lc1_madd_inf:
    li      a3, 1
    sw      a3, 568(sp)
    jal     ra, c1_ack_c0
    j       .Lc1_sh_lp

.Lc1_sh_tail:
    lw      a4, 568(sp)
    bnez    a4, .Lc1_sh_end
.Lc1_tail_lp:
    lw      a4, 560(sp)
    beqz    a4, .Lc1_sh_end
    addi    a4, a4, -1
    sw      a4, 560(sp)
    li      a3, 1
    mv      x16, a3
    jal     ra, c1_wait_c0
    jal     ra, c1_dbl_body
    j       .Lc1_tail_lp

.Lc1_sh_end:
    mv      x16, zero
    jal     ra, c1_wait_c0
    jal     ra, c1_helper_lp

.Lc1_done:
    li      a3, 8
    mv      x28, a3
    addi    sp, sp, 576
    .hword  0x0000

/* ============================================================================
 * 100% E3-Style c1_dbl_body (UNROLLED fe_mul_2c + FAST fe_sub + FAST fe_halve + FUSED MUL3/subfifo on C0!)
 * ============================================================================ */
    .balign 4
c1_dbl_body:
    sw      ra, 548(sp)
    /* Wave 1: Zsq = Z1*Z1 -> pop Zsq -> 32(sp), ack C0! */
    jal     ra, fe_mul_2c_slave
    jal     ra, c1_wait_c0
    addi    a0, sp, 32
    jal     ra, c1_pop8_x16
    jal     ra, c1_ack_c0

    /* Prep 1: d = X1 - Zsq, pop A1 from C0 (F0) -> 96(sp), ack C0, push d[0..2] -> C0 (F0)! */
    addi    a0, sp, 64
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_sub

    addi    a0, sp, 96
    jal     ra, c1_pop8_x16
    jal     ra, c1_ack_c0
    lw      x16, 64(sp)
    lw      x16, 68(sp)
    lw      x16, 72(sp)

    /* Wave 2: A = 3 * d * A1 (nodisp! C0 fuses *3!) */
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, fe_mul_2c_nodisp_slave
    jal     ra, c1_wait_c0

    /* Wave 3: pop A -> 128(sp), ack C0, A2_sq = A * A (nodisp!) */
    addi    a0, sp, 128
    jal     ra, c1_pop8_x16
    jal     ra, c1_ack_c0
    addi    a1, sp, 128
    addi    a2, sp, 128
    jal     ra, fe_mul_2c_nodisp_slave

    /* Prep 3: pop 3*D from C2 (F3), wait C0, pop A2_sq -> 96(sp), ack C0, dX = 3*D - A2_sq! */
    addi    a0, sp, 32
    jal     ra, c1_pop8_x19
    jal     ra, c1_wait_c0
    addi    a0, sp, 96
    jal     ra, c1_pop8_x16
    jal     ra, c1_ack_c0
    addi    a0, sp, 64
    addi    a1, sp, 32
    addi    a2, sp, 96
    jal     ra, fe_sub

    /* Push dX[0..2] -> C0 (F0), Wave 4: tmp = dX * A (nodisp!) */
    lw      x16, 64(sp)
    lw      x16, 68(sp)
    lw      x16, 72(sp)
    addi    a1, sp, 64
    addi    a2, sp, 128
    jal     ra, fe_mul_2c_nodisp_slave

    /* Hidden Y0h: pop Y0 from C2 (F3), fe_halve, push Y0h -> C0 (F0), wait C0, pop X3, ack C0! */
    addi    a0, sp, 32
    jal     ra, c1_pop8_x19
    addi    a0, sp, 32
    addi    a1, sp, 32
    jal     ra, fe_halve
    addi    a0, sp, 32
    jal     ra, c1_push8_x16

    jal     ra, c1_wait_c0
    mv      a0, sp
    jal     ra, c1_pop8_x16     /* X3 -> 0(sp) */
    jal     ra, c1_ack_c0
    lw      ra, 548(sp)
    ret

    .section .rodata
    .balign 4
    .word   0, 0, 0
c1_p0_consts:
/* cid 0=const_P, 1=R_P, 2=R2_P, 3=B_MONT, 4=INV2_P_R3_20, then tbl_x_G (512 B)! */
#define MEGA_NEED_CONST_P
#define MEGA_NEED_CONST_R_P
#define MEGA_NEED_CONST_R2_P
#define MEGA_NEED_CONST_B_MONT
#define MEGA_NEED_INV2_P_R3
#define MEGA_NEED_TBL_X_G
#include "p256_mega_tables.inc"
