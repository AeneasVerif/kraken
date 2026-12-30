/*
 * Spin-off E18: 4-Core Mega-Fused P-256 ECDSA Verify — Core 3 (Pair B Slave + Unified vt_dynde Inverter)
 *   - Phase 0A: Unified E8 vt_dynde s^(-1) * R mod N (~89k cyc) + u1, u2 (~15k cyc)
 *   - Phase 0B: Unified E8 vt_dynde Z_final^(-1) * 2^600 mod P (~77k cyc)
 *   - Phase 1:  Pair B Slave (F1 = x17) for 2x2-core dbl4c & madd4c
 *
 * Stack frame in main: 96 B (0=s/s_inv/D0, 32=r/u2/Z1_hi, 64=z/u1). Peak = 96+288+64 = 448 B.
 */
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#define DIST_FIFO x17
#define MEGA_SLAVE_ACK_BIT 0x200
#include "exp_dist_mul/p256_dist_mul.inc"
#include "p256_mega_mul_slave.inc"

/* Use exact 1-bit Bernstein-Yang divstep2Spec in p256_mega_inv_c3.inc (proved <= 20 batches!) */
#include "p256_mega_inv_c3.inc"

    .balign 4
c3_wait_c2:
    li      x27, 0x100
    mv      a3, x30
    mv      x29, x27
    ret

    .balign 4
c3_ack_c2:
    li      a3, 0x200
    mv      x28, a3
    ret

    .balign 4
c3_mul_drain:
    sw      ra, 88(sp)
    jal     ra, fe_mul_2c_slave
    jal     ra, c3_wait_c2
    lw      ra, 88(sp)
    ret

    .balign 4
c3_pop8_x17:
    li      a1, 8
1:  mv      a3, x17
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret

    .balign 4
c3_push8_x17:
    li      a1, 8
1:  lw      a3, 0(a0)
    mv      x17, a3
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    ret

    .balign 4
main:
    /* Only 32 B frame during inv_var_unified -> peak stack = 32 + 288 + 64 = 384 B! */
    addi    sp, sp, -32
    /* Wait Event bit 2 from C2 (host F1 drained!) */
    li      x27, 4
    mv      a3, x30
    mv      a3, x17             /* ok_basic */
    beqz    a3, .Lc3_done32

    /* Phase 0A: pop s -> 0(sp), compute s_inv_mont = s^(-1)*R mod N -> 0(sp)! */
    mv      a0, sp
    jal     ra, c3_pop8_x17
    mv      a0, sp
    mv      a1, sp
    li      a2, 0
    jal     ra, inv_var_unified

    /* Expand frame by 64 B (total 96 B: 0=u2/r, 32=u1/z, 64=s_inv_mont) for 2x fe_mul_mod_n! */
    addi    sp, sp, -64
    mv      a0, sp              /* pop r -> 0(sp) */
    jal     ra, c3_pop8_x17
    addi    a0, sp, 32          /* pop z -> 32(sp) */
    jal     ra, c3_pop8_x17
    jal     ra, c3_ack_c2       /* F1 drained -> C3->C2 ready! */

    /* u1 = z * s_inv_mont -> 32(sp); u2 = r * s_inv_mont -> 0(sp) */
    addi    a0, sp, 32
    addi    a1, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_mul_mod_n

    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 64
    jal     ra, fe_mul_mod_n

    /* Push u1 (32(sp)), u2 (0(sp)) -> C2 (F1), shrink back to 32 B, wait C2 drained! */
    addi    a0, sp, 32
    jal     ra, c3_push8_x17
    mv      a0, sp
    jal     ra, c3_push8_x17
    addi    sp, sp, 64
    jal     ra, c3_wait_c2

    /* Phase 0B: pop ok_curve from C2 (F1); if 0, abort! */
    mv      a3, x17
    beqz    a3, .Lc3_done32
    mv      a0, sp
    jal     ra, c3_pop8_x17     /* Z_final -> 0(sp) */
    jal     ra, c3_ack_c2

    mv      a0, sp
    mv      a1, sp
    li      a2, 1               /* mod P */
    jal     ra, inv_var_unified

    mv      a0, sp
    jal     ra, c3_push8_x17    /* d_p -> C2 (F1) */
    jal     ra, c3_wait_c2

    /* === PHASE 1: Expand to 96 B frame (0=D0, 32=Z1_hi, 88=ra_save) === */
    addi    sp, sp, -64
    .balign 4
.Lc3_p1_lp:
    mv      a3, x17
    beqz    a3, .Lc3_done
    li      a4, 1
    beq     a3, a4, .Lc3_dbl

    /* CMD_MADD: Wave 2 (Z1*Z1Z1), Wave 3 (Z1_3*y2), check status, Waves 4, 5, 6! */
    jal     ra, c3_mul_drain    /* W2: Z1 * Z1Z1 */
    jal     ra, c3_mul_drain    /* W3: Z1_3 * y2 */
    mv      a3, x17             /* status: 0=cont, 1=dbl(P==Q), 2=inf(P==-Q) */
    li      a4, 1
    beq     a3, a4, .Lc3_dbl
    bnez    a3, .Lc3_p1_lp
    jal     ra, c3_mul_drain    /* W4: H * HH */
    jal     ra, c3_mul_drain    /* W5: Y1 * HHH */
    jal     ra, c3_mul_drain    /* W6: H * Z1 */
    j       .Lc3_p1_lp

    /* CMD_DBL: 4-wave Pair B Slave (saves D0 in W1 for W4!) */
    .balign 4
.Lc3_dbl:
    mv      a0, sp
    jal     ra, c3_pop8_x17     /* D0 -> 0(sp) */
    jal     ra, c3_ack_c2
    mv      a1, sp
    mv      a2, sp
    jal     ra, fe_mul_2c_nodisp_slave
    jal     ra, c3_wait_c2

    jal     ra, c3_mul_drain    /* W2: D1 * X1 */
    jal     ra, c3_mul_drain    /* W3: D1 * D1 */

    /* W4: Z3 = Z1 * D0 (pop Z1[3..7] -> 44..60(sp), ack C2, D0 at 0(sp)!) */
    .option norvc
    sw      x17, 44(sp)
    sw      x17, 48(sp)
    sw      x17, 52(sp)
    sw      x17, 56(sp)
    sw      x17, 60(sp)
    .option rvc
    jal     ra, c3_ack_c2
    addi    a1, sp, 32
    mv      a2, sp
    jal     ra, fe_mul_2c_nodisp_slave
    jal     ra, c3_wait_c2
    j       .Lc3_p1_lp

.Lc3_done:
    addi    sp, sp, 64
.Lc3_done32:
    li      a3, 32              /* Event bit 5: C3 done! */
    mv      x28, a3
    addi    sp, sp, 32
    .hword  0x0000

    .section .rodata
    .balign 4
    .word   0
#define MEGA_NEED_CONST_P
#define MEGA_NEED_CONST_N
#define MEGA_NEED_CONST_KN
#define MEGA_NEED_INV2_N_R2
#include "p256_mega_tables.inc"
