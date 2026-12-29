/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) 1-Core NIST P-256 ECDH (Variable-Base k*P):
 *   w=3 Signed Booth Recoding (85 windows, 4-pt affine table = 256 B)
 *   + 2Y-Scaled Co-Z Precomp (DBLU + 2x ZADDU + 1x SafeGCD + 3x bwd_pt, ZERO fe_halve!)
 *   + 2Y-Scaled Jacobian Main Loop (255x dbl_2y + 85x madd_2y_8m3s, ZERO fe_halve!)
 *   + exp_lazy_mont/p256_field_lazy.inc (Lazy [0, 2^256), fe_add/fe_sub/fe_freeze + .Llazy_fold_add_reg!)
 *   + Final 600-step SafeGCD mod P256_P (e0 = 2^-216, zero from_mont!) + fe_freeze
 *
 * Host Protocol:
 *   Inputs:  k (8w LE) -> FIFO0 (x16, kept in FIFO0 during precomp!), P_x -> FIFO1 (x17), P_y -> FIFO2 (x18)
 *   Outputs: shared_x (8w LE, [0, p)) -> FIFO2 (x18), x31 cycles (1w) -> FIFO3 (x19), then .hword 0x0000
 *
 * Stack Map (704 B frame + 80 B fe_mul = 784 B peak stack):
 *   0..31:    locals (2B c.lwsp/c.swsp! 0=S_PC, 4=S_RA, 8=S_TSTART, 12=S_WIN, 16=S_ZEROQ, 20=S_ZEROP, 24=S_MAG)
 *   32..319:  9 x 32 B Workspace Slots S0..S8 (S0=32, S1=64, S2=96, S3=128, S4=160, S5=192, S6=224, S7=256, S8=288)
 *             SafeGCD overlaps S0..S6 (32..255 = 224 B, ALL <256 -> 2B c.lwsp/c.swsp!), writes inv -> S7=256!
 *   320..575: tbl[0..3] (4 x 64 B affine (x, 2*y) in Mont!)
 *   576..671: Precomp: h_tbl[0..1] (576..639); Main: R_orig (96 B: X=576, Y'=608, Z=640)
 *   672..703: k[0..7] (S_K = 672)
 */

.equ S_PC,     0
.equ S_RA,     4
.equ S_TSTART, 8
.equ S_WIN,    12
.equ S_ZEROQ,  16
.equ S_ZEROP,  20
.equ S_MAG,    24

.equ S0,       32
.equ S1,       64
.equ S2,       96
.equ S3,       128
.equ S4,       160
.equ S5,       192
.equ S6,       224
.equ S7,       256
.equ S8,       288
.equ S_TBL,    320
.equ S_HTBL,   576
.equ S_RORIG,  576
.equ S_K,      672

.equ BC_MUL, 0
.equ BC_SQR, 1
.equ BC_ADD, 2
.equ BC_SUB, 3

.macro B_OP op, dst, s1, s2=0
    .hword ((\op) << 12) | ((\s2) << 8) | ((\s1) << 4) | (\dst)
.endm
.macro B_RET
    .hword 0xF000
.endm

    .text
    .align 2
    .globl _start
_start:
    c.nop
    lui     sp, 1
    addi    sp, sp, -704
    mv      a0, x31
    sw      a0, S_TSTART(sp)

    /* 1. Pop k <- FIFO0 (-> S_K), Px <- FIFO1 (-> S2), Py <- FIFO2 (-> S3) BEFORE first FIFO fe_mul! */
    addi    a0, sp, S_K
    addi    a1, sp, S2
    li      a2, 8
1:  mv      a3, x16
    sw      a3, 0(a0)
    mv      a3, x17
    sw      a3, 0(a1)
    mv      a3, x18
    sw      a3, 32(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b

    /* Convert Px (S2), Py (S3) -> Mont via 6B helper to_mont! */
    addi    a0, sp, S2
    jal     ra, to_mont
    addi    a0, sp, S3
    jal     ra, to_mont
    addi    a0, sp, S2
    addi    a1, sp, S_TBL
    jal     ra, copy8
    addi    a0, sp, (S_TBL + 32)
    addi    a1, sp, S3
    mv      a2, a1
    jal     ra, fe_add

    /* 2. 2Y-CoZ DBLU: S0=R_MOD_P, S2=Px_m, S3=Py_m -> S5=X1p, S1=Y1p, S2=X2, S3=Y2p, S7=Z1 */
    addi    a0, sp, S0
    jal     ra, copy8_r
    la      a0, bc_dblu_2y
    jal     ra, run_bc
    addi    a0, sp, S5
    addi    a1, sp, S0
    jal     ra, copy8
    addi    a0, sp, S2
    addi    a1, sp, (S_TBL + 64)
    jal     ra, copy16

    /* 3. 2x 2Y-CoZ ZADDU */
    addi    a3, sp, (S_TBL + 128)
    sw      a3, S_WIN(sp)
    addi    a3, sp, S_HTBL
    sw      a3, S_MAG(sp)
.L1c_zaddu_lp:
    la      a0, bc_zaddu_2y
    jal     ra, run_bc
    addi    a0, sp, S2
    lw      a1, S_WIN(sp)
    jal     ra, copy16
    sw      a1, S_WIN(sp)
    addi    a0, sp, S8
    lw      a1, S_MAG(sp)
    jal     ra, copy8
    sw      a1, S_MAG(sp)
    addi    a4, sp, (S_HTBL + 64)
    bne     a1, a4, .L1c_zaddu_lp

    /* 4. Precomp SafeGCD #1 on Z_cur (S7=256(sp)) -> writes invZ directly to S7! */
    addi    a1, sp, S7
    la      a2, const_e0_mont
    jal     ra, safegcd_inv_p

    /* 5. 3x Backward Affine Normalization (tbl[3] down to tbl[1]) */
    addi    a3, sp, (S_TBL + 192)
    sw      a3, S_WIN(sp)
    addi    a3, sp, (S_HTBL + 32)
    sw      a3, S_MAG(sp)
.L1c_bwd_lp:
    lw      a0, S_WIN(sp)
    addi    a1, sp, S2
    jal     ra, copy16
    lw      a0, S_MAG(sp)
    addi    a4, sp, S_HTBL
    blt     a0, a4, 1f
    addi    a1, sp, S8
    jal     ra, copy8
1:  la      a0, bc_bwd_pt
    jal     ra, run_bc
    addi    a0, sp, S0
    lw      a1, S_WIN(sp)
    jal     ra, copy16
    lw      a3, S_MAG(sp)
    addi    a3, a3, -32
    sw      a3, S_MAG(sp)
    lw      a3, S_WIN(sp)
    addi    a3, a3, -64
    sw      a3, S_WIN(sp)
    addi    a4, sp, S_TBL
    bne     a3, a4, .L1c_bwd_lp

    /* 6. Window 85 Init via shared ct_scan_tbl (k already in S_K!) */
    lw      a3, (S_K + 28)(sp)
    srli    a3, a3, 16          /* split srli 30 -> 16+14 (0 C-BUG2!) */
    srli    a3, a3, 14
    addi    a3, a3, 1
    srli    a0, a3, 1
    sw      a0, S_MAG(sp)
    jal     ra, ct_scan_tbl
    addi    a0, sp, S3
    addi    a1, sp, S0
    jal     ra, copy16
    addi    a0, sp, S2
    jal     ra, zero8
    lw      a3, S_MAG(sp)
    snez    t0, a3
    neg     t0, t0
    addi    a0, sp, S2
    jal     ra, cmov8_r

    /* 7. Main Loop: win = 84 down to 0 (85 - 1 avoids BUG2!) */
    li      a3, 85
    addi    a3, a3, -1
    sw      a3, S_WIN(sp)
.L1c_win_lp:
    li      s0, 3
.L1c_dbl3:
    sw      s0, S_MAG(sp)
    jal     ra, run_dbl_2y
    lw      s0, S_MAG(sp)
    addi    s0, s0, -1
    bnez    s0, .L1c_dbl3

    /* Extract 4-bit Booth w=3 window at shift = win*3 - 1 */
    lw      a0, S_WIN(sp)
    slli    a3, a0, 1
    add     a0, a0, a3
    addi    a0, a0, -1
    bgez    a0, 1f
    lw      a3, S_K(sp)
    slli    a3, a3, 1
    j       2f
1:  srli    a4, a0, 5
    andi    a5, a0, 31
    slli    a4, a4, 2
    addi    a2, sp, S_K
    add     a4, a2, a4
    lw      a3, 0(a4)
    srl     a3, a3, a5
    li      t0, 28
    ble     a5, t0, 2f
    lw      t1, 4(a4)
    li      t0, 32
    sub     t0, t0, a5
    sll     t1, t1, t0
    or      a3, a3, t1
2:  andi    a3, a3, 15
    srli    a4, a3, 3
    neg     a5, a4
    li      t0, 15
    sub     t0, t0, a3
    xor     t0, t0, a3
    and     t0, t0, a5
    xor     a3, a3, t0
    addi    a3, a3, 1
    srli    a3, a3, 1
    sw      a4, S_ZEROP(sp)
    seqz    t0, a3
    neg     t0, t0
    sw      t0, S_ZEROQ(sp)

    mv      a0, a3
    jal     ra, ct_scan_tbl
    addi    a0, sp, S4
    lw      a2, S_ZEROP(sp)
    jal     ra, cneg_lazy

    addi    a0, sp, S0
    addi    a1, sp, S_RORIG
    li      a2, 24
    jal     ra, copy_w
    addi    a0, sp, (S_RORIG + 64)
    jal     ra, is_zero_frozen
    sw      a0, S_ZEROP(sp)

    la      a0, bc_madd_2y_8m3s
    jal     ra, run_bc

    lw      a3, S_WIN(sp)
    bnez    a3, .L1c_merge
    addi    a0, sp, S2
    jal     ra, is_zero_frozen
    sw      a0, S_MAG(sp)
    addi    a0, sp, S7
    jal     ra, is_zero_frozen
    lw      a3, S_MAG(sp)
    and     a0, a0, a3
    lw      a3, S_ZEROP(sp)
    lw      a4, S_ZEROQ(sp)
    or      a3, a3, a4
    not     a3, a3
    and     a0, a0, a3
    sw      a0, S_MAG(sp)

.L1c_merge:
    lw      a3, S_ZEROP(sp)
    lw      a4, S_ZEROQ(sp)
    not     a5, a4
    and     t0, a3, a5          /* cmov_w preserves t0! */
    addi    a0, sp, S0
    addi    a1, sp, S3
    jal     ra, cmov16
    addi    a0, sp, S2
    jal     ra, cmov8_r
    lw      t0, S_ZEROQ(sp)
    addi    a0, sp, S0
    addi    a1, sp, S_RORIG
    li      a2, 24
    jal     ra, cmov_w

    lw      a3, S_WIN(sp)
    beqz    a3, .L1c_win0_eq
    addi    a3, a3, -1
    sw      a3, S_WIN(sp)
    j       .L1c_win_lp

    /* 8. Window 0 R == Q */
.L1c_win0_eq:
    addi    a0, sp, S0
    addi    a1, sp, S3
    jal     ra, copy8
    addi    a0, sp, S2
    addi    a1, sp, S4
    jal     ra, copy8
    addi    a0, sp, S_RORIG
    addi    a1, sp, S0
    li      a2, 24
    jal     ra, copy_w
    jal     ra, run_dbl_2y
    lw      t0, S_MAG(sp)
    not     t0, t0
    addi    a0, sp, S0
    addi    a1, sp, S3
    jal     ra, cmov8
    addi    a0, sp, S2
    addi    a1, sp, S4
    jal     ra, cmov8           /* cmov_w preserves t0! */

    /* 9. Final SafeGCD #2 (e0_fin = 2^-216) -> S7 = d_fin; shared_x = freeze(X_final * d_fin^2)! */
    addi    a0, sp, S0
    addi    a1, sp, S_RORIG
    jal     ra, copy8
    addi    a1, sp, S2
    la      a2, const_e0_fin
    jal     ra, safegcd_inv_p
    addi    a0, sp, S0
    addi    a1, sp, S7
    mv      a2, a1
    jal     ra, fe_mul
    addi    a0, sp, S0
    addi    a1, sp, S_RORIG
    addi    a2, sp, S0
    jal     ra, fe_mul
    addi    a0, sp, S0
    mv      a1, a0
    jal     ra, fe_freeze

    addi    a0, sp, S0
    li      a2, 8
1:  lw      a3, 0(a0)
    mv      x18, a3
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    mv      a0, x31
    lw      a1, S_TSTART(sp)
    sub     a0, a0, a1
    slli    a0, a0, 2
    srli    a0, a0, 2
    mv      x19, a0
    .hword  0x0000

/* ============================================================================
 * Shared Helpers: ct_scan_tbl, cneg_lazy, run_bc
 * ============================================================================ */
    .balign 4
ct_scan_tbl:
    sw      ra, S_RA(sp)
    mv      gp, a0
    addi    a0, sp, S3
    li      a1, 16
    jal     ra, zero_w
    li      s0, 1
    addi    s1, sp, S_TBL
1:  xor     a3, s0, gp
    seqz    a3, a3
    neg     t0, a3
    addi    a0, sp, S3
    mv      a1, s1
    jal     ra, cmov16
    addi    s1, s1, 64
    addi    s0, s0, 1
    li      a3, 5
    blt     s0, a3, 1b
    lw      ra, S_RA(sp)
    ret

    .balign 4
cneg_lazy:
    sw      ra, S_RA(sp)
    sw      a0, S_PC(sp)
    sw      a2, S_MAG(sp)
    addi    a0, sp, S8
    jal     ra, zero8
    addi    a0, sp, S8
    mv      a1, a0
    lw      a2, S_PC(sp)
    jal     ra, fe_sub
    lw      t0, S_MAG(sp)
    neg     t0, t0
    lw      a0, S_PC(sp)
    addi    a1, sp, S8
    jal     ra, cmov8
    lw      ra, S_RA(sp)
    ret

    .balign 4
.Lbc_dec:
    andi    a5, a4, 15
    addi    a5, a5, 1
    slli    a5, a5, 5
    add     a5, sp, a5
    srli    a4, a4, 4
    jr      a3

    .balign 4
run_dbl_2y:
    la      a0, bc_dbl_2y
run_bc:
    sw      ra, S_RA(sp)
    sw      a0, S_PC(sp)
.Lbc_lp:
    lw      a3, S_PC(sp)
    lhu     a4, 0(a3)
    addi    a3, a3, 2
    sw      a3, S_PC(sp)
    srli    t0, a4, 12
    li      a5, 15
    beq     t0, a5, .Lbc_ret
    jal     a3, .Lbc_dec
    mv      a0, a5
    jal     a3, .Lbc_dec
    mv      a1, a5
    jal     a3, .Lbc_dec
    mv      a2, a5
    beqz    t0, .Lbc_mul
    addi    t0, t0, -1
    beqz    t0, .Lbc_sqr
    addi    t0, t0, -1
    beqz    t0, .Lbc_add
    jal     ra, fe_sub
    j       .Lbc_lp
.Lbc_sqr:
    mv      a2, a1
.Lbc_mul:
    jal     ra, fe_mul
    j       .Lbc_lp
.Lbc_add:
    jal     ra, fe_add
    j       .Lbc_lp
.Lbc_ret:
    lw      ra, S_RA(sp)
    ret

/* ============================================================================
 * safegcd_inv_p(a1 = in_g, a2 = e0_ptr): overlaps S0..S6 (32..255(sp) -> ALL 2B c.lwsp/c.swsp!)
 *   g=32..67, f=68..103, f_new=104..139, d=140..171, e=172..203, d_new=204..235
 *   m=236, q=240, r=244, rem=248; writes canonical inv -> S7 (256(sp))!
 * ============================================================================ */
    .balign 4
safegcd_inv_p:
    sw      ra, S_WIN(sp)
    sw      a2, S_PC(sp)

    addi    a0, sp, 32          /* g = fe_freeze(in_g) */
    jal     ra, fe_freeze
    sw      zero, 64(sp)

    addi    a0, sp, 68          /* f = P256_P */
    li      a1, 9
    jal     ra, zero_w
    addi    a0, sp, 68
    li      a3, -1
    .option rvc
    sw      a3,  0(a0)
    sw      a3,  4(a0)
    sw      a3,  8(a0)
    li      a4, 1
    sw      a4, 24(a0)
    sw      a3, 28(a0)

    addi    a0, sp, 140         /* d = 0 */
    jal     ra, zero8
    lw      a0, S_PC(sp)        /* e = *e0_ptr */
    addi    a1, sp, 172
    jal     ra, copy8

    li      a3, -1
    sw      a3, 236(sp)
    li      a3, 20
    sw      a3, 248(sp)

    .balign 4
.Lsg_lp:
    lw      a0, 236(sp)
    lw      a1, 68(sp)
    lw      a2, 32(sp)
    jal     ra, divsteps_n
    sw      a0, 236(sp)
    sw      t0, 240(sp)
    sw      t1, 244(sp)

    lw      t0, 248(sp)
    addi    t0, t0, -1
    sw      t0, 248(sp)
    addi    a0, sp, 104
    jal     ra, sg_fg_68_32
    addi    a0, sp, 204
    jal     ra, sg_de_140_172

    lw      t0, 248(sp)
    beqz    t0, .Lsg_fin

    lw      s0, 240(sp)
    lw      s1, 244(sp)
    addi    a0, sp, 32
    jal     ra, sg_fg_68_32
    addi    a0, sp, 172
    jal     ra, sg_de_140_172

    addi    a0, sp, 104
    addi    a1, sp, 68
    li      a2, 9
    jal     ra, copy_w
    addi    a0, sp, 204
    addi    a1, sp, 140
    jal     ra, copy8
    j       .Lsg_lp

.Lsg_fin:
    addi    a0, sp, 204
    addi    a1, sp, S7
    jal     ra, copy8
    lw      a2, 136(sp)         /* f_new[8] */
    srli    a2, a2, 31
    addi    a0, sp, S7
    jal     ra, cneg_lazy
    lw      ra, S_WIN(sp)
    ret

    .balign 4
sg_fg_68_32:
    li      t1, 8
    addi    a1, sp, 68
    addi    a2, sp, 32
    j       sg_update_fg
sg_de_140_172:
    addi    a1, sp, 140
    addi    a2, sp, 172
    j       sg_update_de_p

/* ============================================================================
 * Compact 0-mis32 16B-stack FIFO-scratchpad fe_mul + .L1_mont_red8_fifo_lazy (~3,690 cyc!)
 *   Single shared 4-limb MAC loop for Pass 1 (x16/x17) & Pass 2 (x17->x16/x17) -> saves -280B!
 *   x27 encoding: bit 4 = pass2 (0=P1, 16=P2), bits [3:0] = j_rem (8 down to 1: >4 -> x16, <=4 -> x17!)
 * ============================================================================ */
.macro L1_WMAC_A0 ai, w_dst, c_in, c_out
    .option norvc
    mul     a3, \ai, a0
    mulhu   \c_out, \ai, a0
    .option rvc
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    .option rvc
    add     \c_out, \c_out, a5
    add     \c_out, \c_out, a3
.endm

.macro L1_FSTEP b_off, w0, w1, w2, w3
    .option norvc
    lw      a0, \b_off(a2)
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    bgez    x27, 11f            /* Pass 1: x27 in {3,2,1,0} >= 0; Pass 2: x27 in {-5,-6,-7,-8} < 0! */
    add     a4, a3, x17
    sltu    a5, a4, a3
    .option rvc
    add     a3, a4, \w0
    add     ra, ra, a5
    j       12f
11: .option rvc
    add     a3, a3, \w0
12: .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    andi    a4, x27, 2
    beqz    a4, 13f
    .option rvc
    mv      x16, a3
    j       14f
13: mv      x17, a3
14: L1_WMAC_A0 s1, \w1, ra, a4
    L1_WMAC_A0 gp, \w2, a4, ra
    L1_WMAC_A0 tp, \w3, ra, \w0
.endm

    .balign 4
to_mont:
    mv      a1, a0
    la      a2, const_r2_mod_p
fe_mul:
    .option rvc
    addi    sp, sp, -16
    sw      ra,  0(sp)
    sw      a0,  4(sp)
    sw      a1,  8(sp)
    li      x27, 3              /* pass 1: 3,2(->x16), 1,0(->x17); ends x27=-1 */
    .balign 4
.L1f_pass:
    .option norvc
    lw      s0,  0(a1)
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    .option rvc
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    .balign 4
.L1f_step:
    L1_FSTEP 0, t0, t1, t2, x26
    L1_FSTEP 4, t1, t2, x26, t0
    .option rvc
    mv      a3, t0
    mv      t0, t2
    mv      t2, a3
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    addi    a2, a2, 8
    andi    a3, x27, 3
    addi    x27, x27, -1
    bnez    a3, .L1f_step

    .option rvc
    mv      x17, t0
    mv      x17, t1
    mv      x17, t2
    li      a3, -1
    bne     x27, a3, .L1f_done  /* pass 1 ends x27=-1; pass 2 ends x27=-9! */
    mv      x17, x26
    lw      a1,  8(sp)
    addi    a1, a1, 16
    .option norvc
    addi    a2, a2, -32
    .option rvc
    li      x27, -5             /* pass 2: -5,-6(->x16), -7,-8(->x17); ends x27=-9! */
    j       .L1f_pass
.L1f_done:
    .option rvc
    mv      t2, x26

    /* .Lmont_red8_fifo_lazy (0-mis32, pops T[0..7] from x16 & T[8..14] from x17!) */
    .balign 4
    .option rvc
    mv      s0, x16
    mv      s1, x16
    mv      gp, x16
    c.nop
    .option norvc
    add     tp, s0, x16
    sltu    t0, tp, s0
    add     x26, s1, x16
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    add     t0, t0, a4
    add     x27, gp, x16
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4
    add     a1, tp, x16
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5
    add     a1, a1, t0
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4
    .option rvc
    mv      a3, x16
    c.nop
    .option norvc
    sub     a2, a3, s0
    sltu    a5, a3, s0
    xori    a5, a5, 1
    add     a2, a2, x26
    sltu    a4, a2, x26
    .option rvc
    add     a5, a5, a4
    add     a2, a2, s1
    .option norvc
    sltu    a4, a2, s1
    .option rvc
    add     a5, a5, a4
    add     a2, a2, t0
    .option norvc
    sltu    t0, a2, t0
    add     t0, t0, a5
    /* L8..L14 from x17 */
    not     a5, s1
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     a3, a3, gp
    .option norvc
    sltu    a4, a3, gp
    .option rvc
    add     t0, t0, a4
    add     s0, s0, a3
    .option norvc
    sltu    a4, s0, a3
    add     t0, t0, a4
    not     a5, gp
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     a3, a3, tp
    .option norvc
    sltu    a4, a3, tp
    .option rvc
    add     t0, t0, a4
    add     s1, s1, a3
    .option norvc
    sltu    a4, s1, a3
    add     t0, t0, a4
    not     a5, tp
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x26
    .option norvc
    sltu    a4, a3, x26
    .option rvc
    add     t0, t0, a4
    add     gp, gp, a3
    .option norvc
    sltu    a4, gp, a3
    add     t0, t0, a4
    not     a5, x26
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, x27
    .option norvc
    sltu    a4, a3, x27
    .option rvc
    add     t0, t0, a4
    add     tp, tp, a3
    .option norvc
    sltu    a4, tp, a3
    add     t0, t0, a4
    not     a5, x27
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a1
    .option norvc
    sltu    a4, a3, a1
    .option rvc
    add     t0, t0, a4
    add     x26, x26, a3
    .option norvc
    sltu    a4, x26, a3
    add     t0, t0, a4
    not     a5, a1
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a3, a3, a2
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    add     t0, t0, a4
    add     x27, x27, a3
    .option norvc
    sltu    a4, x27, a3
    add     t0, t0, a4
    not     a5, a2
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, a3
    .option norvc
    sltu    a4, a1, a3
    add     t0, t0, a4
    add     a3, t2, t0
    sltu    t0, a3, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4
    addi    a2, a2, -1
    .option norvc
    sub     a5, t0, a5
    lw      ra,  0(sp)
    .option rvc
    lw      a0,  4(sp)
    addi    sp, sp, 16
    .option norvc
    j       .Llazy_fold_add_reg
    .option rvc

/* ============================================================================
 * Compact 1x SWAR divsteps_n + compact sg_update_de_p + helpers
 * ============================================================================ */
    .balign 4
divsteps_swar_15:
    li      s0, 1
    lui     s1, 16
    li      tp, 15
    .balign 4
.Lds1_lp:
    slli    a3, a2, 31
    srai    a4, a0, 31
    srai    a3, a3, 31
    and     a4, a4, a3
    xor     a0, a0, a4
    addi    a0, a0, -1
    and     a5, a1, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     gp, a1, a2
    and     gp, gp, a4
    xor     a1, a1, gp
    add     a2, a2, a5
    srai    a2, a2, 1
    and     a5, s0, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     a3, s0, s1
    and     a3, a3, a4
    xor     s0, s0, a3
    add     s1, s1, a5
    slli    s0, s0, 1
    addi    tp, tp, -1
    bnez    tp, .Lds1_lp
    lui     a5, 0x60000
    .option norvc
    lui     a4, 6
    .option rvc
    add     a3, s0, a4
    slli    a3, a3, 16
    srli    a3, a3, 16
    sub     a3, a3, a4
    sub     s0, s0, a3
    add     s0, s0, a5
    srli    s0, s0, 16
    sub     s0, s0, a4
    mv      a5, s1
    slli    a5, a5, 16
    srai    a5, a5, 16
    sub     s1, s1, a5
    srai    s1, s1, 16
    ret

    .balign 4
divsteps_n:
    addi    sp, sp, -16
    sw      ra, 0(sp)
    jal     ra, divsteps_swar_15
    mv      x26, a3
    mv      x27, s0
    mv      t0, a5
    mv      t1, s1
    jal     ra, divsteps_swar_15
    mul     a4, a3, x26
    mul     gp, s0, t0
    mul     tp, a3, x27
    mul     a1, s0, t1
    add     a4, a4, gp
    add     tp, tp, a1
    mul     gp, a5, x27
    mul     t1, s1, t1
    mul     a1, a5, x26
    mul     t0, s1, t0
    add     t1, t1, gp
    add     t0, t0, a1
    mv      s0, a4
    mv      s1, tp
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret

    .balign 4
sg_update_de_p:
    li      t0, 0
    li      t1, 8
    mv      t2, a0
.Ldem8:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    addi    a1, a1, 4
    sltu    a3, a5, a3
    add     a5, a5, t0
    addi    a2, a2, 4
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     gp, gp, tp
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    sw      a5, 0(t2)
    addi    t2, t2, 4
    addi    t1, t1, -1
    bnez    t1, .Ldem8
    li      x27, 2
.Ldep_fold:
    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    li      t1, 0
    li      t2, 0
    mv      a1, a0
.Ldep_lp:
    srai    a2, t1, 31
    lw      a3, 0(a1)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, a2, a4
    beqz    t2, .Ldep_addq
    li      a2, 7
    beq     t2, a2, .Ldep_addq
    li      a2, 3
    beq     t2, a2, .Ldep_subq
    li      a2, 6
    bne     t2, a2, .Ldep_st
.Ldep_subq:
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     t1, t1, tp
    add     t1, t1, a4
    j       .Ldep_st
.Ldep_addq:
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, t1, gp
    add     t1, t1, a4
.Ldep_st:
    sw      a3, 0(a1)
    addi    a1, a1, 4
    addi    t2, t2, 1
    li      a2, 8
    bne     t2, a2, .Ldep_lp
    mv      t0, t1
    addi    x27, x27, -1
    bnez    x27, .Ldep_fold
    ret

    .balign 4
is_zero_frozen:
    sw      ra, S_RA(sp)
    mv      a1, a0
    jal     ra, fe_freeze
    li      a1, 0
    li      a2, 8
1:  lw      a3, 0(a0)
    or      a1, a1, a3
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a1
    neg     a0, a0
    lw      ra, S_RA(sp)
    ret

    .balign 4
zero8:
    li      a1, 8
    j       zero_w
copy8_r:
    mv      a1, a0
    la      a0, const_r_mod_p
    j       copy8
cmov8_r:
    la      a1, const_r_mod_p
cmov8:
    li      a2, 8
    j       cmov_w
copy16:
    li      a2, 16
    j       copy_w
copy8:
    li      a2, 8
    j       copy_w
cmov16:
    li      a2, 16
    j       cmov_w

#define FE_NO_MUL
#define FE_NO_SQR
#define FE_NO_HALVE
#define FE_INCLUDE_FREEZE
#include "exp_lazy_mont/p256_field_lazy.inc"

#define NO_FIFO_MACROS
#define NEED_ZERO_W
#define NEED_SG_UPDATE_FG
#include "p256_ecdh_3core_helpers.inc"

    .section .rodata
    .balign 4
const_r_mod_p:
    .word 0x00000001, 0x00000000, 0x00000000, 0xffffffff
    .word 0xffffffff, 0xffffffff, 0xfffffffe, 0x00000000
const_r2_mod_p:
    .word 0x00000003, 0x00000000, 0xffffffff, 0xfffffffb
    .word 0xfffffffe, 0xffffffff, 0xfffffffd, 0x00000004
const_e0_mont:
    .word 0x00000100, 0x00000000, 0x00000000, 0x00000100
    .word 0xffffff00, 0x000000ff, 0x00000000, 0x00000000
const_e0_fin:
    .word 0xffffff00, 0x000000ff, 0x00000300, 0xffffff00
    .word 0x000000ff, 0x00000200, 0xfffffe00, 0x000001ff

    .balign 2
bc_dblu_2y:
    B_OP BC_ADD, 7, 3, 3
    B_OP BC_SQR, 4, 7
    B_OP BC_MUL, 5, 2, 4
    B_OP BC_SQR, 1, 4
    B_OP BC_SQR, 4, 2
    B_OP BC_SUB, 4, 4, 0
    B_OP BC_ADD, 6, 4, 4
    B_OP BC_ADD, 4, 4, 6
    B_OP BC_SQR, 2, 4
    B_OP BC_ADD, 6, 5, 5
    B_OP BC_SUB, 2, 2, 6
    B_OP BC_SUB, 6, 5, 2
    B_OP BC_MUL, 3, 4, 6
    B_OP BC_ADD, 3, 3, 3
    B_OP BC_SUB, 3, 3, 1
    B_RET

bc_zaddu_2y:
    B_OP BC_SUB, 8, 2, 0
    B_OP BC_ADD, 8, 8, 8
    B_OP BC_MUL, 7, 7, 8
    B_OP BC_SQR, 4, 8
    B_OP BC_MUL, 6, 2, 4
    B_OP BC_MUL, 0, 0, 4
    B_OP BC_SUB, 4, 3, 1
    B_OP BC_SUB, 5, 6, 0
    B_OP BC_MUL, 5, 1, 5
    B_OP BC_ADD, 1, 5, 5
    B_OP BC_SQR, 2, 4
    B_OP BC_SUB, 2, 2, 0
    B_OP BC_SUB, 2, 2, 6
    B_OP BC_SUB, 3, 0, 2
    B_OP BC_MUL, 3, 4, 3
    B_OP BC_SUB, 3, 3, 5
    B_OP BC_ADD, 3, 3, 3
    B_RET

bc_bwd_pt:
    B_OP BC_SQR, 4, 7
    B_OP BC_MUL, 5, 4, 7
    B_OP BC_MUL, 0, 2, 4
    B_OP BC_MUL, 1, 3, 5
    B_OP BC_MUL, 7, 7, 8
    B_RET

bc_dbl_2y:
    B_OP BC_SQR, 6, 2
    B_OP BC_SQR, 5, 1
    B_OP BC_MUL, 2, 1, 2
    B_OP BC_ADD, 7, 0, 6
    B_OP BC_SUB, 6, 0, 6
    B_OP BC_ADD, 8, 6, 6
    B_OP BC_ADD, 6, 8, 6
    B_OP BC_SQR, 1, 5
    B_OP BC_MUL, 7, 7, 6
    B_OP BC_MUL, 5, 5, 0
    B_OP BC_SQR, 0, 7
    B_OP BC_ADD, 6, 5, 5
    B_OP BC_SUB, 0, 0, 6
    B_OP BC_SUB, 5, 5, 0
    B_OP BC_MUL, 5, 5, 7
    B_OP BC_ADD, 5, 5, 5
    B_OP BC_SUB, 1, 5, 1
    B_RET

bc_madd_2y_8m3s:
    B_OP BC_SQR, 5, 2
    B_OP BC_MUL, 6, 3, 5
    B_OP BC_SUB, 6, 6, 0
    B_OP BC_MUL, 7, 2, 5
    B_OP BC_ADD, 8, 6, 6
    B_OP BC_MUL, 2, 8, 2
    B_OP BC_MUL, 7, 7, 4
    B_OP BC_SUB, 7, 7, 1
    B_OP BC_SQR, 5, 8
    B_OP BC_MUL, 8, 6, 5
    B_OP BC_MUL, 6, 0, 5
    B_OP BC_SQR, 0, 7
    B_OP BC_ADD, 5, 6, 6
    B_OP BC_SUB, 0, 0, 8
    B_OP BC_SUB, 0, 0, 5
    B_OP BC_SUB, 5, 6, 0
    B_OP BC_MUL, 5, 5, 7
    B_OP BC_MUL, 6, 8, 1
    B_OP BC_SUB, 5, 5, 6
    B_OP BC_ADD, 1, 5, 5
    B_RET
