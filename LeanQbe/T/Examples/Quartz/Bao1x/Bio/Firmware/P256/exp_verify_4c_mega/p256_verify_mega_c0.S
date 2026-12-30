/*
 * Spin-off E18: 4-Core Mega-Fused P-256 ECDSA Verify — Core 0 (Turbo Pair A Master!)
 *   - 2x-unrolled fe_mul_2c_master + fused fe_mul_2c_nodisp_subfifo_master + FULL-SPEED fe_sqr_2c_master
 *   - UNROLLED DIST_PUSH8 / DIST_POP8 on ALL hot Phase 1 transfers!
 *   - Phase 1 driven by C1 Shamir wNAF coordinator (pops 1-word cmd from F0, forwards to C2 on F2!)
 *   - Phase 2: BoringSSL cmp_x_coordinate (ZERO Z^-1 mod P inversion, incl. r+N < P!)
 *
 * Stack frame: 320 B (+ 64 B fe_mul_2c = 384 B peak!):
 *   0..255:   S0..S7
 *   256..287: r_saved (permanent!)
 *   288..315: 288=ra_save, 292=bc_pc, 296=start_cyc, 300=cnt, 304=is_inf, 312=ra2 (skip 308%32==20!)
 */
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#define NO_FE_HALVE
#define NO_FE_ADD
#define FE_ADD_LAZY_256
#include "exp_dist_mul/p256_dist_addsub.inc"

#define DIST_FIFO x16
#define MEGA_MASTER_ACK_BIT  0x40
#define MEGA_MASTER_WAIT_BIT 0x80
#include "exp_dist_mul/p256_dist_mul.inc"
#include "p256_mega_mul_c0.inc"

    .balign 4
c0_mul_subfifo:                 /* a0=out, a1=a, a2=b -> (a*b - pop(F0)) mod P! */
    j       fe_mul_2c_disp_subfifo_master

/* ============================================================================
 * Compact Helpers + UNROLLED Hot FIFO Push/Pop!
 * ============================================================================ */
    .balign 4
c0_copy8:
    li      a2, 8
1:  lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    ret

    .balign 4
c0_is_zero8:
    li      a3, 0
    li      a2, 8
1:  lw      a4, 0(a0)
    or      a3, a3, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a3
    ret

    .balign 4
c0_eq8:
    li      a3, 0
    li      a2, 8
1:  lw      a4, 0(a0)
    lw      a5, 0(a1)
    xor     a4, a4, a5
    or      a3, a3, a4
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a3
    ret

    .balign 4
c0_lt8:                         /* a0=x, a1=y -> a0 = (x < y); uses S7 (224(sp)) as scratch! */
    mv      a2, a1
    mv      a1, a0
    addi    a0, sp, 224
    j       c0_sub8

    .balign 4
c0_add8:
    li      t0, 0
    li      a5, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    add     a4, a4, t0
    sltu    s0, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a0, t0
    ret

    .balign 4
c0_sub8:
    li      t0, 0
    li      a5, 8
1:  lw      a3, 0(a1)
    lw      a4, 0(a2)
    sltu    s0, a3, t0
    sub     a3, a3, t0
    sltu    t0, a3, a4
    sub     a3, a3, a4
    sw      a3, 0(a0)
    add     t0, t0, s0
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a0, t0
    ret

    .balign 4
c0_fe_add:
    mv      t2, a0
    mv      x26, ra
    jal     ra, c0_add8
    mv      a4, a0
    mv      ra, x26
    mv      a0, t2
    lw      s0,  0(a0)
    lw      s1,  4(a0)
    lw      gp,  8(a0)
    lw      tp, 12(a0)
    lw      x26, 16(a0)
    .option rvc
    lw      a3, 20(a0)          /* 2B c.lw avoids BUG2 */
    mv      x27, a3
    .option norvc
    lw      a1, 24(a0)
    lw      a2, 28(a0)
    .option rvc
    j       .Lcsub_p_reg

    .balign 4
c0_chk_1_lt_n:
    sw      ra, 288(sp)
    mv      t2, a0
    jal     ra, c0_is_zero8
    bnez    a0, 1f
    mv      a0, t2
    c.nop
    la      a1, const_N
    jal     ra, c0_lt8
    lw      ra, 288(sp)
    ret
1:  li      a0, 0
    lw      ra, 288(sp)
    ret

    .balign 4
c0_wait_c1:
    li      x27, 0x80
    mv      a3, x30
    mv      x29, x27
    ret

    .balign 4
c0_ack_c1:
    li      a3, 0x40
    mv      x28, a3
    ret

    .balign 4
c0_pop8_x16:
    DIST_POP8 x16, a0
    ret

    .balign 4
c0_push8_x16:
    DIST_PUSH8 x16, a0
    ret

    .balign 4
c0_push8_x18:
    DIST_PUSH8 x18, a0
    ret

    .balign 4
c0_pop8_x19:
    DIST_POP8 x19, a0
    ret

/* Phase 0 & Phase 2 Pair A wrappers (1=mul, 2=sqr, 4=fetch const, 5=store ovl, 6=load ovl) */
    .balign 4
c0_p0_sqr:
    mv      a2, a1
c0_p0_mul:
    .option rvc
    c.nop                       /* shift JAL offset by 2B -> 0 BLEP-001 phantom-x30! */
    li      a3, 1
    mv      x16, a3
    j       fe_mul_2c_master

    .balign 4
c0_fetch_const:
    sw      ra, 288(sp)
    li      a3, 4
    mv      x16, a3
    mv      x16, a1
    jal     ra, c0_wait_c1
    jal     ra, c0_pop8_x16
    jal     ra, c0_ack_c1
    lw      ra, 288(sp)
    ret

    .balign 4
c0_st_ovl:
    li      a3, 5
    mv      x16, a3
    mv      x16, a1
    j       c0_push8_x16

    .balign 4
c0_ld_ovl:
    sw      ra, 288(sp)
    li      a3, 6
    mv      x16, a3
    mv      x16, a1
    jal     ra, c0_wait_c1
    jal     ra, c0_pop8_x16
    jal     ra, c0_ack_c1
    lw      ra, 288(sp)
    ret

    .balign 4
c0_run_bc:
    sw      ra, 288(sp)
    sw      a0, 292(sp)
.Lc0bc_lp:
    lw      a3, 292(sp)
    lhu     a4, 0(a3)
    addi    a3, a3, 2
    sw      a3, 292(sp)
    srli    t0, a4, 12
    li      a5, 15
    beq     t0, a5, .Lc0bc_ret
    andi    a0, a4, 7
    slli    a0, a0, 5
    add     a0, sp, a0
    srli    a1, a4, 4
    andi    a1, a1, 7
    slli    a1, a1, 5
    add     a1, sp, a1
    srli    a2, a4, 8
    andi    a2, a2, 7
    slli    a2, a2, 5
    add     a2, sp, a2
    beqz    t0, 1f
    addi    t0, t0, -1
    beqz    t0, 2f
    addi    t0, t0, -1
    beqz    t0, 3f
    jal     ra, fe_sub
    j       .Lc0bc_lp
1:  jal     ra, c0_p0_mul
    j       .Lc0bc_lp
2:  jal     ra, c0_p0_sqr
    j       .Lc0bc_lp
3:  jal     ra, c0_fe_add
    j       .Lc0bc_lp
.Lc0bc_ret:
    lw      ra, 288(sp)
    ret

/* ============================================================================
 * Phase 1: Turbo 2x2-Core do_dbl4c_body (~9,100 cyc with fe_sqr_2c!)
 * ============================================================================ */
    .balign 4
do_dbl4c_body:
    sw      ra, 312(sp)
    /* Wave 1: Zsq = Z1*Z1 -> 96(sp), push Zsq -> C1 (F0) */
    addi    a0, sp, 96
    addi    a1, sp, 64
    mv      a2, a1
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 96
    jal     ra, c0_push8_x16

    /* Prep 1: A1 = X1 + Zsq -> 128(sp); wait C1 drained Zsq; push A1 -> C1 (F0); wait C1; pop d[0..2] */
    addi    a0, sp, 128
    mv      a1, sp
    addi    a2, sp, 96
    jal     ra, c0_fe_add
    jal     ra, c0_wait_c1
    addi    a0, sp, 128
    jal     ra, c0_push8_x16
    jal     ra, c0_wait_c1
    sw      x16, 192(sp)
    sw      x16, 196(sp)
    sw      x16, 200(sp)

    /* Wave 2: A = 3 * d * A1 (FUSED MUL3 nodisp -> [0, P)!) -> 160(sp); pop 2*D <- C2 BEFORE pushing A -> C1! */
    addi    a0, sp, 160
    addi    a1, sp, 192
    addi    a2, sp, 128
    jal     ra, fe_mul_2c_nodisp_mul3_master
    addi    a0, sp, 128
    jal     ra, c0_pop8_x19
    addi    a0, sp, 160
    jal     ra, c0_push8_x16
    jal     ra, c0_wait_c1

    /* Wave 3: A2_sq = A * A (nodisp!) -> 96(sp), push A2_sq -> C1 (F0) */
    addi    a0, sp, 96
    addi    a1, sp, 160
    mv      a2, a1
    jal     ra, fe_mul_2c_nodisp_master
    addi    a0, sp, 96
    jal     ra, c0_push8_x16

    /* Prep 3 (PARALLEL!): X3 = A2_sq - 2*D -> 0(sp), push X3 -> C2 (F2), wait C1, pop dX[0..2] */
    c.nop
    mv      a0, sp
    addi    a1, sp, 96
    addi    a2, sp, 128
    jal     ra, fe_sub
    mv      a0, sp
    jal     ra, c0_push8_x18
    jal     ra, c0_wait_c1
    sw      x16, 192(sp)
    sw      x16, 196(sp)
    sw      x16, 200(sp)

    /* Wave 4: FUSED Y3 = (dX * A) - pop(Y0h <- F0) -> 32(sp)! */
    addi    a0, sp, 32
    addi    a1, sp, 192
    addi    a2, sp, 160
    jal     ra, fe_mul_2c_nodisp_subfifo_master

    /* Exchange X3 -> C1 FIRST, pop Z3 <- C2, push Y3 -> C2, wait C1 drained X3! */
.Lc0_p1_exch:
    mv      a0, sp
    jal     ra, c0_push8_x16
    addi    a0, sp, 64
    jal     ra, c0_pop8_x19
    addi    a0, sp, 32
    jal     ra, c0_push8_x18
    jal     ra, c0_wait_c1
    lw      ra, 312(sp)
    ret

/* ============================================================================
 * Phase 1: Option X 2x2-Core do_madd4c_body (UNROLLED E3 fe_mul_2c + FUSED subfifo in W5 & W6!)
 * ============================================================================ */
    .balign 4
do_madd4c_body:
    sw      ra, 312(sp)
    /* Wave 1: Z1Z1 = Z1*Z1 -> 96(sp), push Z1Z1 -> C2 (F2) & C1 (F0) */
    addi    a0, sp, 96
    addi    a1, sp, 64
    mv      a2, a1
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 96
    jal     ra, c0_push8_x18
    addi    a0, sp, 96
    jal     ra, c0_push8_x16
    jal     ra, c0_wait_c1

    /* Wave 2: pop x2[0..2] from C1 (F0), U2 = x2 * Z1Z1 (nodisp!), H = U2 - X1 */
    sw      x16, 192(sp)
    sw      x16, 196(sp)
    sw      x16, 200(sp)
    addi    a0, sp, 128
    addi    a1, sp, 192
    addi    a2, sp, 96
    c.nop
    jal     ra, fe_mul_2c_nodisp_master
    addi    a0, sp, 128
    addi    a1, sp, 128
    mv      a2, sp
    jal     ra, fe_sub

    /* Wave 3: HH = H*H -> 96(sp); pop r from C2 (F3) -> 160(sp) */
    addi    a0, sp, 96
    addi    a1, sp, 128
    mv      a2, a1
    jal     ra, fe_mul_2c_master
    addi    a0, sp, 160
    jal     ra, c0_pop8_x19

    addi    a0, sp, 128
    jal     ra, c0_is_zero8
    beqz    a0, .Lm4_cont
    addi    a0, sp, 160
    jal     ra, c0_is_zero8
    beqz    a0, .Lm4_inf
    li      a3, 1
    mv      x16, a3
    mv      x18, a3
    lw      ra, 312(sp)
    j       do_dbl4c_body
.Lm4_inf:
    li      a3, 2
    mv      x16, a3
    mv      x18, a3
    li      a3, 1
    sw      a3, 304(sp)
    jal     ra, c0_wait_c1
    lw      ra, 312(sp)
    ret

.Lm4_cont:
    mv      x16, zero
    mv      x18, zero
    addi    a0, sp, 128
    jal     ra, c0_push8_x18
    addi    a0, sp, 96
    jal     ra, c0_push8_x18

    /* Wave 4: V = X1 * HH -> 128(sp) */
    addi    a0, sp, 128
    mv      a1, sp
    addi    a2, sp, 96
    jal     ra, fe_mul_2c_master

    /* Wave 5: FUSED X3 = (r*r - pop(HHH <- F0)) - V - V; push X3 -> C2; dV = V - X3! */
    mv      a0, sp
    addi    a1, sp, 160
    mv      a2, a1
    jal     ra, c0_mul_subfifo
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 128
    jal     ra, fe_sub
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 128
    jal     ra, fe_sub
    mv      a0, sp
    jal     ra, c0_push8_x18
    addi    a0, sp, 96
    addi    a1, sp, 128
    mv      a2, sp
    jal     ra, fe_sub

    /* Wave 6: FUSED Y3 = (r*dV - pop(T2 <- F0)) -> 32(sp)! */
    addi    a0, sp, 32
    addi    a1, sp, 160
    addi    a2, sp, 96
    jal     ra, c0_mul_subfifo
    j       .Lc0_p1_exch

/* ============================================================================
 * Main Coordinator (Tiny!)
 * ============================================================================ */
    .balign 4
main:
    addi    sp, sp, -320

    /* 1. Pop host s -> 0(sp), record start_cyc, pop r -> 256(sp), z -> 32(sp); wake C1 on Event bit 1! */
    mv      a0, sp
    jal     ra, c0_pop8_x16
    mv      t0, x31
    sw      t0, 296(sp)
    addi    a0, sp, 256
    jal     ra, c0_pop8_x16     /* r_saved */
    addi    a0, sp, 32
    jal     ra, c0_pop8_x16     /* z */
    li      a3, 2
    mv      x28, a3

    /* 2. Validate 1 <= s < N and 1 <= r < N; reduce z mod N once */
    mv      a0, sp
    jal     ra, c0_chk_1_lt_n
    mv      s1, a0
    addi    a0, sp, 256
    jal     ra, c0_chk_1_lt_n
    and     s1, s1, a0
    addi    a0, sp, 32
    la      a1, const_N
    jal     ra, c0_lt8
    bnez    a0, 1f
    addi    a0, sp, 32
    addi    a1, sp, 32
    c.nop
    la      a2, const_N
    jal     ra, c0_sub8
1:  mv      x18, s1
    mv      a3, x19
    mv      x16, a3
    beqz    a3, .Lc0_invalid

    /* 3. Phase 0A Handoff */
    mv      a0, sp
    jal     ra, c0_push8_x18
    addi    a0, sp, 256
    jal     ra, c0_push8_x18
    addi    a0, sp, 32
    jal     ra, c0_push8_x18
    mv      a0, sp
    jal     ra, c0_pop8_x19
    addi    a0, sp, 32
    jal     ra, c0_pop8_x19

    /* 4. Convert Q -> Mont & On-Curve Check (fetch R2_P=2 & B_MONT=3 from C1!) */
    addi    a0, sp, 64
    li      a1, 2               /* cid=2: R2_P */
    jal     ra, c0_fetch_const
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, c0_p0_mul
    addi    a0, sp, 32
    addi    a1, sp, 32
    addi    a2, sp, 64
    jal     ra, c0_p0_mul
    addi    a0, sp, 64
    li      a1, 3               /* cid=3: B_MONT */
    jal     ra, c0_fetch_const
    c.nop
    c.nop
    la      a0, bc_oncurve
    jal     ra, c0_run_bc
    addi    a0, sp, 96
    addi    a1, sp, 128
    jal     ra, c0_eq8
    mv      x18, a0
    bnez    a0, .Lc0_q_ok
    mv      x16, zero
    mv      x16, zero
    j       .Lc0_invalid

.Lc0_q_ok:
    /* Save 1Q: push qx_m -> C1 tbl_x_Q[0], push qy_m -> C2 (F2) right after ok_curve! (saves 32B stack!) */
    li      a3, 3
    mv      x16, a3
    mv      x16, zero
    mv      a0, sp
    jal     ra, c0_push8_x16
    addi    a0, sp, 32
    jal     ra, c0_push8_x18    /* 1Q.y -> C2 (F2) */

    /* Co-Z DBLU(1Q) (fetch R_P cid=1 from C1) */
    addi    a0, sp, 64
    li      a1, 1
    jal     ra, c0_fetch_const
    la      a0, bc_dblu
    jal     ra, c0_run_bc
    addi    a0, sp, 64
    addi    a1, sp, 192
    jal     ra, c0_copy8

    /* 3x Co-Z ZADDU -> store 3Q(0,1), 5Q(2,3), 7Q(4,5), h2(6), h3(7) in C1 overlay! */
    sw      zero, 300(sp)
.Lc0_zad_lp:
    la      a0, bc_zaddu
    jal     ra, c0_run_bc
    lw      a4, 300(sp)
    slli    a1, a4, 1
    addi    a0, sp, 64
    jal     ra, c0_st_ovl
    lw      a4, 300(sp)
    slli    a1, a4, 1
    addi    a1, a1, 1
    addi    a0, sp, 96
    jal     ra, c0_st_ovl
    lw      a4, 300(sp)
    beqz    a4, .Lc0_zad_nx
    addi    a1, a4, 5
    addi    a0, sp, 160
    jal     ra, c0_st_ovl
.Lc0_zad_nx:
    lw      a4, 300(sp)
    addi    a4, a4, 1
    sw      a4, 300(sp)
    li      a3, 3
    blt     a4, a3, .Lc0_zad_lp

    /* Push Z_final -> C2 -> C3; pop d_p <- C2 -> S4; scale invZ = d_p * INV2_P_R3_20! */
    addi    a0, sp, 128
    jal     ra, c0_push8_x18
    addi    a0, sp, 128
    jal     ra, c0_pop8_x19
    addi    a0, sp, 160
    li      a1, 4               /* cid=4: INV2_P_R3_20 */
    jal     ra, c0_fetch_const
    addi    a0, sp, 128
    addi    a1, sp, 128
    addi    a2, sp, 160
    jal     ra, c0_p0_mul

    /* Backward norm 7Q(k=3), 5Q(k=2), 3Q(k=1) fetching from C1 overlay! */
    li      a4, 3
    sw      a4, 300(sp)
.Lc0_bwd_lp:
    lw      a4, 300(sp)
    addi    a1, a4, -1
    slli    a1, a1, 1
    mv      a0, sp
    jal     ra, c0_ld_ovl
    lw      a4, 300(sp)
    addi    a1, a4, -1
    slli    a1, a1, 1
    addi    a1, a1, 1
    addi    a0, sp, 32
    jal     ra, c0_ld_ovl
    la      a0, bc_bwd_norm
    jal     ra, c0_run_bc
    lw      a4, 300(sp)
    li      a3, 3
    mv      x16, a3
    mv      x16, a4
    addi    a0, sp, 64
    jal     ra, c0_push8_x16
    addi    a0, sp, 96
    jal     ra, c0_push8_x18
    lw      a4, 300(sp)
    li      a3, 1
    beq     a4, a3, .Lc0_bwd_done
    addi    a1, a4, 4
    addi    a0, sp, 160
    jal     ra, c0_ld_ovl
    addi    a0, sp, 128
    addi    a1, sp, 128
    addi    a2, sp, 160
    jal     ra, c0_p0_mul
    lw      a4, 300(sp)
    addi    a4, a4, -1
    sw      a4, 300(sp)
    j       .Lc0_bwd_lp

.Lc0_bwd_done:
    mv      a0, sp
    jal     ra, c0_pop8_x19
    addi    a0, sp, 32
    jal     ra, c0_pop8_x19
    mv      x16, zero
    li      a3, 1
    mv      x16, a3
    mv      a0, sp
    jal     ra, c0_push8_x16
    addi    a0, sp, 32
    jal     ra, c0_push8_x16
    jal     ra, c0_wait_c1

    /* === PHASE 1: Ultra-Lean C1-Driven Command Loop! === */
    li      a3, 1
    sw      a3, 304(sp)         /* is_inf = 1 */
    .balign 4
.Lc0_p1_lp:
    mv      a0, x16
    mv      x18, a0
    beqz    a0, .Lc0_p2_ack
    andi    a3, a0, 3
    li      a4, 1
    beq     a3, a4, .Lc0_p1_dbl
    li      a4, 3
    beq     a3, a4, .Lc0_p1_load
    jal     ra, c0_ack_c1
    jal     ra, do_madd4c_body
    j       .Lc0_p1_lp
.Lc0_p1_dbl:
    jal     ra, c0_ack_c1
    jal     ra, do_dbl4c_body
    j       .Lc0_p1_lp
.Lc0_p1_load:
    sw      zero, 304(sp)       /* is_inf = 0 */
    mv      a0, sp
    jal     ra, c0_pop8_x16
    mv      a0, sp
    jal     ra, c0_push8_x18
    addi    a0, sp, 32
    jal     ra, c0_pop8_x19
    addi    a0, sp, 64
    jal     ra, c0_pop8_x19
    j       .Lc0_p1_lp

    /* === PHASE 2: BoringSSL cmp_x_coordinate === */
.Lc0_p2_ack:
    jal     ra, c0_ack_c1
.Lc0_p2:
    lw      a4, 304(sp)
    bnez    a4, .Lc0_p2_inv
    addi    a0, sp, 64
    jal     ra, c0_is_zero8
    bnez    a0, .Lc0_p2_inv

    addi    a0, sp, 96
    addi    a1, sp, 64
    jal     ra, c0_p0_sqr
    addi    a0, sp, 128
    li      a1, 2
    jal     ra, c0_fetch_const

    li      a3, 1
    sw      a3, 300(sp)         /* try_flag */
.Lc0_cmpx:
    addi    a0, sp, 160
    addi    a1, sp, 256
    addi    a2, sp, 128
    jal     ra, c0_p0_mul
    addi    a0, sp, 160
    addi    a1, sp, 160
    addi    a2, sp, 96
    jal     ra, c0_p0_mul
    addi    a0, sp, 160
    mv      a1, sp
    jal     ra, c0_eq8
    bnez    a0, .Lc0_p2_val
    lw      a3, 300(sp)
    beqz    a3, .Lc0_p2_inv
    sw      zero, 300(sp)
    addi    a0, sp, 256
    addi    a1, sp, 256
    la      a2, const_N
    jal     ra, c0_add8
    bnez    a0, .Lc0_p2_inv
    addi    a0, sp, 192
    li      a1, 0
    jal     ra, c0_fetch_const
    addi    a0, sp, 256
    addi    a1, sp, 192
    jal     ra, c0_lt8
    bnez    a0, .Lc0_cmpx

.Lc0_p2_inv:
    mv      x16, zero
.Lc0_invalid:
    li      s1, 0
    j       .Lc0_wait_all
.Lc0_p2_val:
    mv      x16, zero
    li      s1, 1

.Lc0_wait_all:
    li      x27, 8
    mv      a3, x30
    li      x27, 16
    mv      a3, x30
    li      x27, 32
    mv      a3, x30

    mv      a1, x31
    lw      a2, 296(sp)
    sub     a1, a1, a2
    mv      x18, s1
    mv      x19, a1
    addi    sp, sp, 320
    .hword  0x0000

/* ============================================================================
 * .rodata: Phase 0 Bytecode Programs + Minimal Constants (const_P, const_N, const_R_P)
 * ============================================================================ */
    .section .rodata
    .balign 2
.macro C0B op, d, s1, s2=0
    .hword ((\op) << 12) | ((\s2) << 8) | ((\s1) << 4) | (\d)
.endm

bc_oncurve:
    C0B 1, 3, 1
    C0B 1, 4, 0
    C0B 0, 4, 4, 0
    C0B 3, 4, 4, 0
    C0B 3, 4, 4, 0
    C0B 3, 4, 4, 0
    C0B 2, 4, 4, 2
    .hword 0xF000

bc_dblu:
    C0B 2, 4, 1, 1
    C0B 1, 5, 4
    C0B 0, 6, 0, 5
    C0B 0, 3, 4, 5
    C0B 0, 3, 3, 1
    C0B 1, 5, 0
    C0B 3, 5, 5, 2
    C0B 2, 0, 5, 5
    C0B 2, 5, 5, 0
    C0B 1, 0, 5
    C0B 3, 0, 0, 6
    C0B 3, 0, 0, 6
    C0B 3, 1, 6, 0
    C0B 0, 1, 5, 1
    C0B 3, 1, 1, 3
    .hword 0xF000

bc_zaddu:
    C0B 3, 5, 2, 0
    C0B 0, 4, 4, 5
    C0B 1, 6, 5
    C0B 0, 7, 2, 6
    C0B 0, 0, 0, 6
    C0B 3, 6, 3, 1
    C0B 3, 2, 7, 0
    C0B 0, 1, 1, 2
    C0B 1, 2, 6
    C0B 3, 2, 2, 0
    C0B 3, 2, 2, 7
    C0B 3, 3, 0, 2
    C0B 0, 3, 6, 3
    C0B 3, 3, 3, 1
    .hword 0xF000

bc_bwd_norm:
    C0B 1, 5, 4
    C0B 0, 6, 5, 4
    C0B 0, 2, 0, 5
    C0B 0, 3, 1, 6
    .hword 0xF000

#define MEGA_NEED_CONST_N
#include "p256_mega_tables.inc"
