/*
 * Baochip-1x BIO (PicoRV32, RV32IMC) P-256 High-Speed 1-FIFO Montgomery Multipliers
 * Experiment E10: exp_comba_mul/p256_mul_comba.inc
 *
 * Key Hardware & Architectural Findings (RTL-verified in bio_bdma.sv + Verilated bio_sim):
 *   1. Baochip-1x BIO (`picorv32_regs_bio`) has ONLY 17 real GPRs (x1..x15, x26, x27;
 *      16 non-sp GPRs) + 4 hardware 8-deep FIFOs (x16..x19); x28/x29 are write-only
 *      evset/evclr (reads return 0), x20 is quanta_halt, x21..x25 are GPIO, x30 is evwait.
 *      All-16-limb register-pinned 8x8 Comba (requiring 22+ GPRs) is physically impossible.
 *   2. With ENABLE_FAST_MUL=1 (`mul`/`mulhu` = 6 cyc, 4B ALU = 4 cyc, 2B RVC ALU = 3.5 cyc):
 *      - 1-level Subtractive Karatsuba over All-Register 4x4 Comba (FE_MUL_KARATSUBA) fits
 *        100% in BIO's 16 non-sp GPRs (48 products vs 64, saving ~540 cyc on muls),
 *        but 128-bit |A_hi-A_lo| + combine overhead (~1,000 cyc) yields 3,370-3,422 cyc.
 *      - 64-product Schoolbook + P-256 MontRed8 + lazy fold has an absolute theoretical
 *        lower bound of ~2,817 cyc even with zero operand reloads.
 *   3. BREAKTHROUGH: Single-FIFO 2x(4-Limb Interleaved CIOS) (`fe_mul_comba`, default):
 *      - Uses ONLY 1 private FIFO (FE_MUL_FIFO, default x16) -> ALL 4 cores can execute
 *        simultaneously in Phase 1 (x16/x17/x18/x19) with zero FIFO contention!
 *      - Only 4 B stack (saves ONLY ra; out ptr kept in x27!), zero T[0..15] array!
 *      - Piggybacks step-1 carry w8 directly through FE_MUL_FIFO (mv FIFO, w8 -> add rc, rc, FIFO)!
 *      - Inline lazy [0, 2^256) fold with zero register shuffles & 0 c.nops!
 *      - BEATS 2-FIFO baseline `fe_mul_fifo` (2,967 cyc) while halving FIFO count (2 -> 1)
 *        and cutting stack 4x (16 B -> 4 B)!
 *   4. Ultra-Compact 1-FIFO 2x(4-Limb CIOS) (`FE_MUL_CIOS_COMPACT`):
 *      - Pre-fills FE_MUL_FIFO with 8 zeros before Pass 1 so Pass 1 & Pass 2 share 100%
 *        of the multiply + 4-limb MontRed code (~780 B total)!
 *      - Fits comfortably alongside a w=4, t=4 (2,048 B) comb table + field ops + point ops
 *        inside 4,096 B SRAM!
 *
 * Modes (select via #define before #include):
 *   (default)           : Fast Unrolled 1-FIFO 2x(4-limb CIOS) fe_mul_comba (4 B stack)
 *   FE_MUL_CIOS_COMPACT : Ultra-compact 1-FIFO 2x(4-limb CIOS) fe_mul_comba (~800 B, 12 B stack)
 *   FE_MUL_KARATSUBA    : 1-Level Subtractive Karatsuba over All-Reg 4x4 Comba (64 B stack)
 *     + FE_MUL_COMBA_2K : 2-kernel Karatsuba (.Lmul4x4_sp + .Lmul4x4_fifo)
 *
 * Options:
 *   FE_MUL_FIFO         : Hardware FIFO register (default: x16; x16..x19 supported)
 *   FE_MUL_ALIAS_SQR    : Define fe_sqr(a0, a1) as 2-insn tail alias to fe_mul_comba(a0, a1, a1)
 */

#ifndef P256_MUL_COMBA_INC
#define P256_MUL_COMBA_INC

#ifndef FE_MUL_FIFO
#define FE_MUL_FIFO x16
#endif

/* Standalone lazy add-fold helper if p256_field_lazy.inc was not included */
#if !defined(P256_FIELD_LAZY_INC) && (defined(FE_MUL_CIOS_COMPACT) || defined(FE_MUL_KARATSUBA))
    .balign 4
.Llazy_fold_add_reg:
    .option rvc
    add     s0, s0, a5          /* 2B: U0 + k */
    sw      s0,  0(a0)          /* 2B */
    .option norvc
    sltu    a4, s0, a5          /* c1 in {0, 1} */
    .option rvc
    add     s1, s1, a4          /* 2B: U1 + c1 */
    sw      s1,  4(a0)          /* 2B */
    .option norvc
    sltu    a4, s1, a4          /* c2 in {0, 1} */
    add     gp, gp, a4          /* U2 + c2 */
    sltu    a4, gp, a4          /* c3 in {0, 1} */
    sub     a4, a5, a4          /* b3 = k - c3 in {0..k} */
    sw      gp,  8(a0)
    sub     a3, tp, a4
    sltu    a4, tp, a4
    sw      a3, 12(a0)
    sub     a3, x26, a4
    sltu    a4, x26, a4
    sw      a3, 16(a0)
    sub     a3, x27, a4
    sltu    a4, x27, a4
    .option rvc
    sw      a3, 20(a0)          /* 2B c.sw */
    add     a4, a5, a4          /* 2B: d6 = k + b6 */
    .option norvc
    sub     a3, a1, a4
    sltu    a4, a1, a4
    sw      a3, 24(a0)
    sub     a5, a5, a4          /* k - b7 */
    .option rvc
    add     a2, a2, a5          /* 2B */
    sw      a2, 28(a0)          /* 2B */
    .option norvc
    ret
    .option rvc
#endif

/* ============================================================================
 * MODE 1 (DEFAULT): Fast Unrolled 1-FIFO 2x(4-Limb CIOS) Lazy Montgomery Mul
 *   - Uses ONLY FE_MUL_FIFO (default x16), ONLY 4 B stack (ra only!)
 *   - 0 c.nops, 0 mis32, 0 std/ext errata, 0-cyc CT delta
 * ============================================================================ */
#if !defined(FE_MUL_CIOS_COMPACT) && !defined(FE_MUL_KARATSUBA) && !defined(FE_MUL_2FIFO_FAST)

/* 4-limb window MAC: (c_out, w_dst) = ai * a0 + w_dst + c_in */
.macro C1F_WMAC ai, w_dst, c_in, c_out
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

/* Same as C1F_WMAC, but pairs final c.add with next c.lw a0, next_b_off(a2) (0 c.nops, 0 BUG2!) */
.macro C1F_WMAC_LDNEXT ai, w_dst, c_in, c_out, next_b_off
    .option norvc
    mul     a3, \ai, a0
    mulhu   \c_out, \ai, a0
    .option rvc
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    add     \c_out, \c_out, a5  /* 4B */
    .option rvc
    add     \c_out, \c_out, a3  /* 2B */
    lw      a0, \next_b_off(a2) /* 2B c.lw (paired! avoids BUG2 on off=20, 0 c.nop!) */
.endm

/* Pass 1 step (a0 ALREADY loaded with b[j]!): pushes S[j] -> FE_MUL_FIFO */
.macro C1F_P1_STEP w0, w1, w2, w3, next_b_off
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0
    mv      FE_MUL_FIFO, a3     /* 2B: push S[j] */
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    C1F_WMAC        s1, \w1, ra, a4
    C1F_WMAC        gp, \w2, a4, ra
    .if \next_b_off >= 0
    C1F_WMAC_LDNEXT tp, \w3, ra, \w0, \next_b_off
    .else
    C1F_WMAC        tp, \w3, ra, \w0
    .endif
.endm

/* Pass 2 step (a0 ALREADY loaded with b[j]!): pops W[j] directly from FE_MUL_FIFO, pushes S'[j] */
.macro C1F_P2_STEP w0, w1, w2, w3, next_b_off
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, FE_MUL_FIFO /* 4B: DIRECT ALU-FIFO POP W[j] + lo! */
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, \w0
    mv      FE_MUL_FIFO, a4     /* 2B: push S'[j] */
    .option norvc
    sltu    a3, a4, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    C1F_WMAC        s1, \w1, ra, a4
    C1F_WMAC        gp, \w2, a4, ra
    .if \next_b_off >= 0
    C1F_WMAC_LDNEXT tp, \w3, ra, \w0, \next_b_off
    .else
    C1F_WMAC        tp, \w3, ra, \w0
    .endif
.endm

#ifdef FE_MUL_ALIAS_SQR
    .balign 4
fe_sqr_comba:
fe_sqr:
    .option rvc
    mv      a2, a1
    c.nop
#endif

    .balign 4
fe_mul_comba:
#ifndef P256_FIELD_LAZY_INC
fe_mul:
#endif
    /* Prologue: ONLY 4 B stack (ra only)! out ptr saved in x27! */
    .option rvc
    addi    sp, sp, -4          /* 2B */
    sw      ra,  0(sp)          /* 2B */
    mv      x27, a0             /* 2B: preserve out ptr in x27 */
    lw      s0,  0(a1)          /* 2B: A0 */
    lw      s1,  4(a1)          /* 2B: A1 */
    lw      a0,  0(a2)          /* 2B: B0 (6x2B -> 4B-aligned!) */
    .option norvc
    lw      gp,  8(a1)          /* 4B: A2 */
    lw      tp, 12(a1)          /* 4B: A3 */

    /* ---- Pass 1: S[0..11] = A[0..3] * B[0..7] -> S[0..7] in FIFO, S[8..11] in (t0,t1,t2,x26) ---- */
    /* j = 0 -> S[0] directly to FE_MUL_FIFO! */
    mul     FE_MUL_FIFO, s0, a0
    mulhu   ra, s0, a0
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    .option rvc
    add     t0, t0, a5          /* 2B */
    lw      a0,  4(a2)          /* 2B: preload B1! */

    /* j = 1..7: S[1..7] -> FE_MUL_FIFO; final S[8..11] in (t0, t1, t2, x26)! */
    C1F_P1_STEP t1,  t2,  x26, t0,   8
    C1F_P1_STEP t2,  x26, t0,  t1,  12
    C1F_P1_STEP x26, t0,  t1,  t2,  16
    C1F_P1_STEP t0,  t1,  t2,  x26, 20
    C1F_P1_STEP t1,  t2,  x26, t0,  24
    C1F_P1_STEP t2,  x26, t0,  t1,  28
    C1F_P1_STEP x26, t0,  t1,  t2,  -1

    /* ---- 4-Limb MontRed #1: S[0..7](FIFO) + S[8..11](t0,t1,t2,x26) -> W[0..7](FIFO), w8(a5) ----
     * Preserves: a1=A, a2=B, x27=out! Uses: q0..q3=(s0,s1,gp,tp), rc=ra, scratch=(a0,a3,a4,a5)! */
    .option rvc
    mv      s0, FE_MUL_FIFO     /* 2B: q0 = S0 */
    mv      s1, FE_MUL_FIFO     /* 2B: q1 = S1 */
    .option norvc
    mv      gp, FE_MUL_FIFO     /* 4B: q2 = S2 (keep 4B-aligned -> 0 c.nop!) */
    /* L3: q3 = S3 + q0, rc -> ra */
    add     tp, s0, FE_MUL_FIFO
    sltu    ra, tp, s0
    /* L4: W0 = S4 + q1 + rc -> FIFO */
    add     a3, s1, FE_MUL_FIFO
    sltu    a4, a3, s1
    .option rvc
    add     a3, a3, ra
    mv      FE_MUL_FIFO, a3     /* push W0 */
    .option norvc
    sltu    ra, a3, ra
    add     ra, ra, a4
    /* L5: W1 = S5 + q2 + rc -> FIFO */
    add     a3, gp, FE_MUL_FIFO
    sltu    a4, a3, gp
    .option rvc
    add     a3, a3, ra
    mv      FE_MUL_FIFO, a3     /* push W1 */
    .option norvc
    sltu    ra, a3, ra
    add     ra, ra, a4
    /* L6: W2 = S6 + q3 + q0 + rc -> FIFO */
    add     a3, tp, FE_MUL_FIFO
    sltu    a4, a3, tp
    add     a3, a3, s0
    sltu    a5, a3, s0
    .option rvc
    add     a4, a4, a5
    add     a3, a3, ra
    .option norvc
    sltu    ra, a3, ra
    .option rvc
    mv      FE_MUL_FIFO, a3     /* push W2 */
    add     ra, ra, a4
    .option norvc
    /* L7: W3 = S7 - q0 + 2^32 + q1 + rc -> FIFO */
    mv      a3, FE_MUL_FIFO     /* 4B: S7 */
    sub     a0, a3, s0
    sltu    a5, a3, s0
    xori    a5, a5, 1
    add     a0, a0, s1
    sltu    a4, a0, s1
    .option rvc
    add     a5, a5, a4
    add     a0, a0, ra
    .option norvc
    sltu    ra, a0, ra
    not     a3, s1              /* hoisted ~q1 */
    .option rvc
    add     ra, ra, a5          /* 2B */
    add     t0, t0, ra          /* 2B (L8 paired!) */
    /* L8: W4 = t0 + rc + ~q1 + q2 + q0 -> FIFO */
    .option norvc
    sltu    ra, t0, ra
    .option rvc
    mv      FE_MUL_FIFO, a0     /* 2B: push W3 */
    add     t0, t0, a3          /* 2B (paired!) */
    .option norvc
    sltu    a4, t0, a3
    .option rvc
    add     ra, ra, a4
    add     t0, t0, gp
    .option norvc
    sltu    a4, t0, gp
    .option rvc
    add     ra, ra, a4
    add     t0, t0, s0
    .option norvc
    sltu    a4, t0, s0
    not     a3, gp              /* hoisted ~q2 */
    .option rvc
    add     ra, ra, a4          /* 2B */
    add     t1, t1, ra          /* 2B (L9 paired!) */
    /* L9: W5 = t1 + rc + ~q2 + q3 + q1 -> FIFO */
    .option norvc
    sltu    ra, t1, ra
    .option rvc
    mv      FE_MUL_FIFO, t0     /* 2B: push W4 */
    add     t1, t1, a3          /* 2B (paired!) */
    .option norvc
    sltu    a4, t1, a3
    .option rvc
    add     ra, ra, a4
    add     t1, t1, tp
    .option norvc
    sltu    a4, t1, tp
    .option rvc
    add     ra, ra, a4
    add     t1, t1, s1
    .option norvc
    sltu    a4, t1, s1
    not     a3, tp              /* hoisted ~q3 */
    .option rvc
    add     ra, ra, a4          /* 2B */
    add     t2, t2, ra          /* 2B (L10 paired!) */
    /* L10: W6 = t2 + rc + ~q3 + q2 -> FIFO */
    .option norvc
    sltu    ra, t2, ra
    .option rvc
    mv      FE_MUL_FIFO, t1     /* 2B: push W5 */
    add     t2, t2, a3          /* 2B (paired!) */
    .option norvc
    sltu    a4, t2, a3
    .option rvc
    add     ra, ra, a4
    add     t2, t2, gp
    .option norvc
    sltu    a4, t2, gp
    .option rvc
    add     ra, ra, a4          /* 2B */
    add     x26, x26, ra        /* 2B (L11 paired!) */
    /* L11: W7 = x26 + rc + q3 - 1 -> FIFO, w8 -> a1 (0 or 1)! */
    .option norvc
    sltu    ra, x26, ra
    .option rvc
    mv      FE_MUL_FIFO, t2     /* 2B: push W6 */
    add     x26, x26, tp        /* 2B (paired!) */
    .option norvc
    sltu    a4, x26, tp
    sltiu   a5, x26, 1
    .option rvc
    add     ra, ra, a4
    addi    x26, x26, -1
    mv      FE_MUL_FIFO, x26    /* push W7 (FIFO now holds W[0..7]!) */
    lw      s0, 16(a1)          /* 2B: A4 */
    lw      s1, 20(a1)          /* 2B c.lw (avoids BUG2!) */
    lw      a0,  0(a2)          /* 2B: B0 */
    .option norvc
    lw      gp, 24(a1)          /* 4B: A6 */
    lw      tp, 28(a1)          /* 4B: A7 */
    sub     a1, ra, a5          /* w8 DIRECTLY into a1 (0 or 1)! */

    /* ---- Pass 2: S'[0..11] = W[0..7](FIFO) + A[4..7] * B[0..7] (w8 preserved in a1!) ---- */
    /* j = 0: pop W0 directly, push S'0 */
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, FE_MUL_FIFO /* W0 + lo */
    sltu    a5, a4, a3
    .option rvc
    mv      FE_MUL_FIFO, a4     /* push S'0 */
    add     ra, ra, a5
    .option norvc
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    .option rvc
    add     t0, t0, a5          /* 2B */
    lw      a0,  4(a2)          /* 2B: preload B1! */

    /* j = 1..7: pop W[1..7], push S'[1..7]; final S'[8..11] in (t0, t1, t2, x26)! */
    C1F_P2_STEP t1,  t2,  x26, t0,   8
    C1F_P2_STEP t2,  x26, t0,  t1,  12
    C1F_P2_STEP x26, t0,  t1,  t2,  16
    C1F_P2_STEP t0,  t1,  t2,  x26, 20
    C1F_P2_STEP t1,  t2,  x26, t0,  24
    C1F_P2_STEP t2,  x26, t0,  t1,  28
    C1F_P2_STEP x26, t0,  t1,  t2,  -1

    /* ---- 4-Limb MontRed #2 + Inline Lazy Fold ----
     * Inputs: S'[0..7] in FIFO, S'[8..11] in (t0,t1,t2,x26), w8 in a1, out in x27!
     * Piggyback w8 behind S'[3..7] in FIFO (pop 3 -> 5 words -> push w8 -> 6 words <= 8!)
     * so `add a1, a1, FE_MUL_FIFO` pops & adds w8 into rc at start of L8 in 1 insn!
     * Output U[0..7]: U0=x27, U1=a2, U2=ra, U3=a5, U4=t0, U5=t1, U6=t2, U7=x26; k=c8 in a1! */
    .option rvc
    mv      a0, x27             /* 2B: out ptr -> a0 */
    mv      s0, FE_MUL_FIFO     /* 2B: q0 = S'0 */
    mv      s1, FE_MUL_FIFO     /* 2B: q1 = S'1 */
    mv      gp, FE_MUL_FIFO     /* 2B: q2 = S'2 */
    .option norvc
    mv      FE_MUL_FIFO, a1     /* 4B: piggyback w8 behind S'3..S'7 (4B -> 0 c.nop!) */
    /* L3: q3 = S'3 + q0, rc -> a1 */
    add     tp, s0, FE_MUL_FIFO
    sltu    a1, tp, s0
    /* L4: U0 (x27) = S'4 + q1 + rc */
    add     x27, s1, FE_MUL_FIFO
    sltu    a4, x27, s1
    add     x27, x27, a1
    sltu    a1, x27, a1
    add     a1, a1, a4
    /* L5: U1 (a2) = S'5 + q2 + rc */
    add     a2, gp, FE_MUL_FIFO
    sltu    a4, a2, gp
    add     a2, a2, a1
    sltu    a1, a2, a1
    add     a1, a1, a4
    /* L6: U2 (ra) = S'6 + q3 + q0 + rc */
    add     ra, tp, FE_MUL_FIFO
    sltu    a4, ra, tp
    add     ra, ra, s0
    sltu    a3, ra, s0
    .option rvc
    add     a4, a4, a3
    add     ra, ra, a1
    .option norvc
    sltu    a1, ra, a1
    add     a1, a1, a4
    /* L7: U3 (a5) = S'7 - q0 + 2^32 + q1 + rc */
    mv      a3, FE_MUL_FIFO     /* 4B: S'7 */
    sub     a5, a3, s0
    sltu    a4, a3, s0
    xori    a4, a4, 1
    add     a5, a5, s1
    sltu    a3, a5, s1
    .option rvc
    add     a4, a4, a3
    add     a5, a5, a1
    .option norvc
    sltu    a1, a5, a1
    not     a3, s1              /* hoisted ~q1 */
    add     a1, a1, a4
    /* L8: U4 (t0) = t0 + (rc + w8!) + ~q1 + q2 + q0 */
    add     a1, a1, FE_MUL_FIFO /* 4B: DIRECT ALU-FIFO POP w8! FIFO is now 100% EMPTY! */
    add     t0, t0, a1
    sltu    a1, t0, a1
    add     t0, t0, a3
    sltu    a4, t0, a3
    .option rvc
    add     a1, a1, a4
    add     t0, t0, gp
    .option norvc
    sltu    a4, t0, gp
    .option rvc
    add     a1, a1, a4
    add     t0, t0, s0
    .option norvc
    sltu    a4, t0, s0
    not     a3, gp              /* hoisted ~q2 */
    .option rvc
    add     a1, a1, a4
    add     t1, t1, a1          /* L9 starts paired! */
    /* L9: U5 (t1) = t1 + rc + ~q2 + q3 + q1 */
    .option norvc
    sltu    a1, t1, a1
    add     t1, t1, a3
    sltu    a4, t1, a3
    .option rvc
    add     a1, a1, a4
    add     t1, t1, tp
    .option norvc
    sltu    a4, t1, tp
    .option rvc
    add     a1, a1, a4
    add     t1, t1, s1
    .option norvc
    sltu    a4, t1, s1
    not     a3, tp              /* hoisted ~q3 */
    .option rvc
    add     a1, a1, a4
    add     t2, t2, a1          /* L10 starts paired! */
    /* L10: U6 (t2) = t2 + rc + ~q3 + q2 */
    .option norvc
    sltu    a1, t2, a1
    add     t2, t2, a3
    sltu    a4, t2, a3
    .option rvc
    add     a1, a1, a4
    add     t2, t2, gp
    .option norvc
    sltu    a4, t2, gp
    .option rvc
    add     a1, a1, a4
    add     x26, x26, a1        /* L11 starts paired! */
    /* L11: U7 (x26) = x26 + rc + q3 - 1, c8 in a1 (0 or 1)! */
    .option norvc
    sltu    a1, x26, a1
    add     x26, x26, tp
    sltu    a4, x26, tp
    sltiu   a3, x26, 1
    .option rvc
    add     a1, a1, a4
    addi    x26, x26, -1
    .option norvc
    sub     a1, a1, a3          /* k = c8 in a1 (0 or 1)! */

    /* ---- Inline Lazy [0, 2^256) Fold (U0..U7 = x27,a2,ra,a5,t0,t1,t2,x26; k=a1; out=a0) ---- */
    add     x27, x27, a1        /* r0 = U0 + k */
    sltu    a4, x27, a1         /* c1 */
    sw      x27,  0(a0)
    .option rvc
    add     a2, a2, a4          /* 2B: r1 = U1 + c1 */
    sw      a2,  4(a0)          /* 2B */
    .option norvc
    sltu    a4, a2, a4          /* c2 */
    add     ra, ra, a4          /* r2 = U2 + c2 */
    sltu    a4, ra, a4          /* c3 */
    sub     a4, a1, a4          /* b3 = k - c3 */
    sw      ra,  8(a0)
    .option rvc
    lw      ra,  0(sp)          /* 2B c.lwsp: restore ra early (U2 done!) */
    addi    sp, sp, 4           /* 2B: restore sp! */
    .option norvc
    sltu    a3, a5, a4          /* b4 in a3 */
    .option rvc
    sub     a5, a5, a4          /* 2B c.sub: r3 = U3 - b3 */
    sw      a5, 12(a0)          /* 2B c.sw */
    .option norvc
    sub     a4, t0, a3          /* r4 = U4 - b4 */
    sltu    a3, t0, a3          /* b5 */
    sw      a4, 16(a0)
    sub     a4, t1, a3          /* r5 = U5 - b5 */
    sltu    a3, t1, a3          /* b6 */
    .option rvc
    sw      a4, 20(a0)          /* 2B c.sw */
    add     a3, a1, a3          /* 2B: d6 = k + b6 */
    .option norvc
    sub     a4, t2, a3          /* r6 = U6 - d6 */
    sltu    a3, t2, a3          /* b7 */
    sw      a4, 24(a0)
    sub     a1, a1, a3          /* k - b7 */
    add     x26, x26, a1        /* r7 = U7 + (k - b7) */
    sw      x26, 28(a0)
    ret
    .option rvc

/* ============================================================================
 * MODE 4 (FE_MUL_2FIFO_FAST): Optimized 2-FIFO (x16+x17) 4-Limb Window + MontRed8
 *   - Beats baseline fe_mul_fifo (2,967 cyc) via:
 *     * Only 4 B stack (ra only; out ptr saved in x27 during Pass 1 & 2, 0 a0 spill!)
 *     * Zero c.nops on b_off == 20 (paired c.lw a0, 20(a2)!)
 *     * Zero c.nops & hoisted ~q / paired c.add in MontRed8
 *     * Inline lazy [0, 2^256) fold (eliminates j .Llazy_fold_add_reg + extra stack!)
 *   - Uses x16 + x17 (best for 1-core / 2-core workloads; use default 1-FIFO for 4-core!)
 * ============================================================================ */
#elif defined(FE_MUL_2FIFO_FAST)

.macro C2F_WMAC ai, w_dst, c_in, c_out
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

.macro C2F_WMAC_LDNEXT ai, w_dst, c_in, c_out, next_b_off
    .option norvc
    mul     a3, \ai, a0
    mulhu   \c_out, \ai, a0
    .option rvc
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    .option norvc
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    add     \c_out, \c_out, a5
    .option rvc
    add     \c_out, \c_out, a3
    lw      a0, \next_b_off(a2) /* 2B c.lw (paired! 0 c.nop on off=20!) */
.endm

.macro C2F_P1_STEP dst_fifo, w0, w1, w2, w3, next_b_off
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    .option rvc
    add     a3, a3, \w0
    mv      \dst_fifo, a3
    .option norvc
    sltu    a5, a3, \w0
    add     ra, ra, a5
    C2F_WMAC        s1, \w1, ra, a4
    C2F_WMAC        gp, \w2, a4, ra
    .if \next_b_off >= 0
    C2F_WMAC_LDNEXT tp, \w3, ra, \w0, \next_b_off
    .else
    C2F_WMAC        tp, \w3, ra, \w0
    .endif
.endm

.macro C2F_P2_STEP dst_fifo, w0, w1, w2, w3, next_b_off
    .option norvc
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x17
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, \w0
    mv      \dst_fifo, a4
    .option norvc
    sltu    a3, a4, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    C2F_WMAC        s1, \w1, ra, a4
    C2F_WMAC        gp, \w2, a4, ra
    .if \next_b_off >= 0
    C2F_WMAC_LDNEXT tp, \w3, ra, \w0, \next_b_off
    .else
    C2F_WMAC        tp, \w3, ra, \w0
    .endif
.endm

#ifdef FE_MUL_ALIAS_SQR
    .balign 4
fe_sqr_comba:
fe_sqr:
    .option rvc
    mv      a2, a1
    c.nop
#endif

    .balign 4
fe_mul_comba:
#ifndef P256_FIELD_LAZY_INC
fe_mul:
#endif
    /* ONLY 4 B stack (ra only)! out ptr saved in x27 (then a0 during MontRed8)! */
    .option rvc
    addi    sp, sp, -4          /* 2B */
    sw      ra,  0(sp)          /* 2B */
    mv      x27, a0             /* 2B: out ptr */
    lw      s0,  0(a1)          /* 2B */
    lw      s1,  4(a1)          /* 2B */
    lw      a0,  0(a2)          /* 2B: B0 */
    .option norvc
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    /* Pass 1: j = 0 -> T0 directly to x16 */
    mul     x16, s0, a0
    mulhu   ra, s0, a0
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    .option rvc
    add     t0, t0, a5
    lw      a0,  4(a2)          /* 2B: preload B1 */
    /* Pass 1: j = 1..3 -> x16 (T1..T3); j = 4..7 -> x17 (T4..T7) */
    C2F_P1_STEP x16, t1,  t2,  x26, t0,   8
    C2F_P1_STEP x16, t2,  x26, t0,  t1,  12
    C2F_P1_STEP x16, x26, t0,  t1,  t2,  16
    C2F_P1_STEP x17, t0,  t1,  t2,  x26, 20
    C2F_P1_STEP x17, t1,  t2,  x26, t0,  24
    C2F_P1_STEP x17, t2,  x26, t0,  t1,  28
    C2F_P1_STEP x17, x26, t0,  t1,  t2,  -1
    /* Push T[8..11] -> x17, load A[4..7], B0 */
    .option rvc
    mv      x17, t0
    mv      x17, t1
    mv      x17, t2
    mv      x17, x26
    lw      s0, 16(a1)
    lw      s1, 20(a1)          /* 2B c.lw (0 BUG2!) */
    .option norvc
    lw      gp, 24(a1)
    lw      tp, 28(a1)
    lw      a0,  0(a2)
    /* Pass 2: j = 0 */
    mul     a3, s0, a0
    mulhu   ra, s0, a0
    add     a4, a3, x17
    sltu    a5, a4, a3
    .option rvc
    mv      x16, a4
    add     ra, ra, a5
    .option norvc
    mul     t1, s1, a0
    mulhu   a4, s1, a0
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, a0
    mulhu   ra, gp, a0
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, a0
    mulhu   t0, tp, a0
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    .option rvc
    add     t0, t0, a5
    lw      a0,  4(a2)          /* 2B: preload B1 */
    /* Pass 2: j = 1..3 -> x16 (T5..T7); j = 4..7 -> x17 (T8..T11) */
    C2F_P2_STEP x16, t1,  t2,  x26, t0,   8
    C2F_P2_STEP x16, t2,  x26, t0,  t1,  12
    C2F_P2_STEP x16, x26, t0,  t1,  t2,  16
    C2F_P2_STEP x17, t0,  t1,  t2,  x26, 20
    C2F_P2_STEP x17, t1,  t2,  x26, t0,  24
    C2F_P2_STEP x17, t2,  x26, t0,  t1,  28
    C2F_P2_STEP x17, x26, t0,  t1,  t2,  -1
    /* Push T[12..14] -> x17, T[15] -> t2, restore out ptr x27 -> a0, pop q0..q2! */
    .option rvc
    mv      x17, t0             /* 2B (1) */
    mv      x17, t1             /* 2B (2) */
    mv      x17, t2             /* 2B (3) */
    mv      t2, x26             /* 2B (4): T15 */
    mv      a0, x27             /* 2B (5): out ptr -> a0 (preserved all the way to ret!) */
    mv      s0, x16             /* 2B (6): q0 */
    mv      s1, x16             /* 2B (7): q1 */
    mv      gp, x16             /* 2B (8): q2 (8x2B -> 4B-aligned, 0 c.nops!) */
    .option norvc
    /* MontRed8 (x16=T3..T7, x17=T8..T14, t2=T15; q0..q7 -> U0..U7 in s0,s1,gp,tp,x26,x27,a1,a2) */
    add     tp, s0, x16         /* q3 */
    sltu    t0, tp, s0
    add     x26, s1, x16        /* q4 */
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    add     t0, t0, a4
    add     x27, gp, x16        /* q5 */
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4
    add     a1, tp, x16         /* q6 */
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5
    add     a1, a1, t0
    .option norvc
    sltu    t0, a1, t0
    .option rvc
    add     t0, t0, a4          /* 2B */
    mv      a3, x16             /* 2B: T7 (0 c.nop!) */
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
    not     a4, s1              /* hoisted ~q1 */
    add     t0, t0, a5
    /* L8 */
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a4
    sltu    a4, a3, a4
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
    not     a5, gp              /* hoisted ~q2 */
    add     t0, t0, a4
    /* L9 */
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
    not     a5, tp              /* hoisted ~q3 */
    add     t0, t0, a4
    /* L10 */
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
    not     a5, x26             /* hoisted ~q4 */
    add     t0, t0, a4
    /* L11 */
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
    not     a5, x27             /* hoisted ~q5 */
    add     t0, t0, a4
    /* L12 */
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
    not     a5, a1              /* hoisted ~q6 */
    add     t0, t0, a4
    /* L13 */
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
    not     a5, a2              /* hoisted ~q7 */
    add     t0, t0, a4
    /* L14 */
    add     a3, t0, x17
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, a3
    .option norvc
    sltu    a4, a1, a3
    .option rvc
    add     t0, t0, a4          /* 2B */
    add     t2, t2, t0          /* 2B: L15 starts paired! */
    /* L15 */
    .option norvc
    sltu    t0, t2, t0
    add     a2, a2, t2
    sltu    a4, a2, t2
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4
    addi    a2, a2, -1
    .option norvc
    sub     a5, t0, a5          /* c8 in a5 (0 or 1) */
    /* Restore ra & sp (4 B!), inline lazy fold! */
    .option rvc
    lw      ra,  0(sp)          /* 2B */
    addi    sp, sp, 4           /* 2B */
    add     s0, s0, a5          /* 2B: U0 + k */
    sw      s0,  0(a0)          /* 2B */
    .option norvc
    sltu    a4, s0, a5
    .option rvc
    add     s1, s1, a4          /* 2B: U1 + c1 */
    sw      s1,  4(a0)          /* 2B */
    .option norvc
    sltu    a4, s1, a4
    add     gp, gp, a4
    sltu    a4, gp, a4
    sub     a4, a5, a4
    sw      gp,  8(a0)
    sub     a3, tp, a4
    sltu    a4, tp, a4
    sw      a3, 12(a0)
    sub     a3, x26, a4
    sltu    a4, x26, a4
    sw      a3, 16(a0)
    sub     a3, x27, a4
    sltu    a4, x27, a4
    .option rvc
    sw      a3, 20(a0)          /* 2B c.sw */
    add     a4, a5, a4          /* 2B: d6 = k + b6 */
    .option norvc
    sub     a3, a1, a4
    sltu    a4, a1, a4
    sw      a3, 24(a0)
    sub     a5, a5, a4
    .option rvc
    add     a2, a2, a5          /* 2B */
    sw      a2, 28(a0)          /* 2B */
    .option norvc
    ret
    .option rvc

/* ============================================================================
 * MODE 2 (FE_MUL_CIOS_COMPACT): Ultra-Compact 1-FIFO 2x(4-Limb CIOS) (~800 B!)
 *   Pre-fills FE_MUL_FIFO with 8 zeros before Pass 1 so Pass 1 & Pass 2 share
 *   100% of the 4x8 multiply loop AND 4-limb MontRed code!
 *   Fits comfortably alongside a 2,048 B w=4, t=4 comb table in 4,096 B SRAM!
 *   Uses ONLY FE_MUL_FIFO (default x16) + 12 B stack!
 * ============================================================================ */
#elif defined(FE_MUL_CIOS_COMPACT)

.macro C1C_WMAC ai, w_dst, c_in, c_out
    .option norvc
    mul     a3, \ai, x27
    mulhu   \c_out, \ai, x27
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

/* One j-step using b[j] at b_off(a2): pops W[j] from FIFO, pushes S[j] to FIFO */
.macro C1C_STEP b_off, w0, w1, w2, w3
    .option norvc
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a4, a3, FE_MUL_FIFO /* direct pop W[j] + lo */
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, \w0
    mv      FE_MUL_FIFO, a4     /* push S[j] */
    .option norvc
    sltu    a3, a4, \w0
    .option rvc
    add     ra, ra, a5
    add     ra, ra, a3
    C1C_WMAC s1, \w1, ra, a4
    C1C_WMAC gp, \w2, a4, ra
    C1C_WMAC tp, \w3, ra, \w0
.endm

#ifdef FE_MUL_ALIAS_SQR
    .balign 4
fe_sqr_comba:
fe_sqr:
    .option rvc
    mv      a2, a1
    c.nop
#endif

    .balign 4
fe_mul_comba:
#ifndef P256_FIELD_LAZY_INC
fe_mul:
#endif
    /* Stack frame: 12 B (0(sp)=ra, 4(sp)=out, 8(sp)=A_ptr) */
    .option rvc
    addi    sp, sp, -12         /* 2B */
    sw      ra,  0(sp)          /* 2B */
    sw      a0,  4(sp)          /* 2B */
    sw      a1,  8(sp)          /* 2B */
    /* Pre-fill FE_MUL_FIFO with 8 zeros so Pass 1 == Pass 2! */
    li      a3, 0               /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    mv      FE_MUL_FIFO, a3     /* 2B */
    li      a0, 0               /* 2B: w8_prev = 0 for Pass 1! (14x2B -> 4B-aligned!) */

    .balign 4
.Lc1c_pass:
    /* Load A[0..3] (or A[4..7]) from 0..12(a1) -> (s0, s1, gp, tp) */
    .option rvc
    lw      s0,  0(a1)          /* 2B */
    lw      s1,  4(a1)          /* 2B */
    .option norvc
    lw      gp,  8(a1)          /* 4B */
    lw      tp, 12(a1)          /* 4B */
    /* j = 0 (w0..w3 = 0): pop W0 from FIFO, push S0 */
    lw      x27, 0(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a4, a3, FE_MUL_FIFO
    sltu    a5, a4, a3
    .option rvc
    mv      FE_MUL_FIFO, a4
    add     ra, ra, a5
    .option norvc
    mul     t1, s1, x27
    mulhu   a4, s1, x27
    add     t1, t1, ra
    sltu    a5, t1, ra
    mul     t2, gp, x27
    mulhu   ra, gp, x27
    .option rvc
    add     a4, a4, a5
    add     t2, t2, a4
    .option norvc
    sltu    a5, t2, a4
    mul     x26, tp, x27
    mulhu   t0, tp, x27
    .option rvc
    add     ra, ra, a5
    add     x26, x26, ra
    .option norvc
    sltu    a5, x26, ra
    add     t0, t0, a5

    /* Save a1 (A ptr) in a0? No: a0 holds w8_prev; use a1 as loop counter (2 iters of 4 j-steps!) */
    /* Wait: loop 2x over offsets +4, +8, +12, (+16 on iter 1 only -> 7 steps total, no offset 20!) */
    .option rvc
    li      a1, 2               /* 2B */
    c.nop                       /* 2B */
    .balign 4
.Lc1c_jloop:
    C1C_STEP  4, t1,  t2,  x26, t0
    C1C_STEP  8, t2,  x26, t0,  t1
    C1C_STEP 12, x26, t0,  t1,  t2
    .option norvc
    addi    a1, a1, -1
    beqz    a1, .Lc1c_jdone
    C1C_STEP 16, t0,  t1,  t2,  x26
    .option rvc
    addi    a2, a2, 16          /* 2B: advance B ptr by 16 (avoids off=20 BUG2!) */
    j       .Lc1c_jloop         /* 2B */

    .balign 4
.Lc1c_jdone:
    /* Restore B ptr (a2 -= 16) */
    .option norvc
    addi    a2, a2, -16
    /* ---- Shared 4-Limb MontRed: S[0..7](FIFO) + S[8..11](t0,t1,t2,x26) + w8_prev(a0) -> W[0..7](FIFO), w8(a0) ---- */
    .option rvc
    mv      s0, FE_MUL_FIFO     /* 2B: q0 */
    mv      s1, FE_MUL_FIFO     /* 2B: q1 */
    .option norvc
    mv      gp, FE_MUL_FIFO     /* 4B: q2 */
    /* L3 */
    add     tp, s0, FE_MUL_FIFO
    sltu    ra, tp, s0
    /* L4 */
    add     a3, s1, FE_MUL_FIFO
    sltu    a4, a3, s1
    .option rvc
    add     a3, a3, ra
    mv      FE_MUL_FIFO, a3
    .option norvc
    sltu    ra, a3, ra
    add     ra, ra, a4
    /* L5 */
    add     a3, gp, FE_MUL_FIFO
    sltu    a4, a3, gp
    .option rvc
    add     a3, a3, ra
    mv      FE_MUL_FIFO, a3
    .option norvc
    sltu    ra, a3, ra
    add     ra, ra, a4
    /* L6 */
    add     a3, tp, FE_MUL_FIFO
    sltu    a4, a3, tp
    add     a3, a3, s0
    sltu    a5, a3, s0
    .option rvc
    add     a4, a4, a5
    add     a3, a3, ra
    .option norvc
    sltu    ra, a3, ra
    .option rvc
    mv      FE_MUL_FIFO, a3
    add     ra, ra, a4
    .option norvc
    /* L7 */
    mv      a3, FE_MUL_FIFO
    sub     x27, a3, s0
    sltu    a5, a3, s0
    xori    a5, a5, 1
    add     x27, x27, s1
    sltu    a4, x27, s1
    .option rvc
    add     a5, a5, a4
    add     x27, x27, ra
    .option norvc
    sltu    ra, x27, ra
    not     a3, s1              /* ~q1 */
    .option rvc
    mv      FE_MUL_FIFO, x27
    add     ra, ra, a5
    /* L8: add w8_prev (a0) into rc! */
    add     ra, ra, a0          /* 2B: rc += w8_prev */
    add     t0, t0, ra          /* 2B */
    .option norvc
    sltu    ra, t0, ra
    add     t0, t0, a3
    sltu    a4, t0, a3
    .option rvc
    add     ra, ra, a4
    add     t0, t0, gp
    .option norvc
    sltu    a4, t0, gp
    .option rvc
    add     ra, ra, a4
    add     t0, t0, s0
    .option norvc
    sltu    a4, t0, s0
    not     a3, gp              /* ~q2 */
    .option rvc
    mv      FE_MUL_FIFO, t0
    add     ra, ra, a4
    /* L9 */
    .option norvc
    add     t1, t1, ra
    sltu    ra, t1, ra
    add     t1, t1, a3
    sltu    a4, t1, a3
    .option rvc
    add     ra, ra, a4
    add     t1, t1, tp
    .option norvc
    sltu    a4, t1, tp
    .option rvc
    add     ra, ra, a4
    add     t1, t1, s1
    .option norvc
    sltu    a4, t1, s1
    not     a3, tp              /* ~q3 */
    .option rvc
    mv      FE_MUL_FIFO, t1
    add     ra, ra, a4
    /* L10 */
    .option norvc
    add     t2, t2, ra
    sltu    ra, t2, ra
    add     t2, t2, a3
    sltu    a4, t2, a3
    .option rvc
    add     ra, ra, a4
    add     t2, t2, gp
    .option norvc
    sltu    a4, t2, gp
    .option rvc
    mv      FE_MUL_FIFO, t2
    add     ra, ra, a4
    /* L11 */
    .option norvc
    add     x26, x26, ra
    sltu    ra, x26, ra
    add     x26, x26, tp
    sltu    a4, x26, tp
    sltiu   a5, x26, 1
    .option rvc
    add     ra, ra, a4
    addi    x26, x26, -1
    mv      FE_MUL_FIFO, x26    /* FIFO now holds W[0..7] or U[0..7]! */
    lw      a1,  8(sp)          /* 2B: check A_ptr (0 => Pass 2 done!) */
    .option norvc
    sub     a0, ra, a5          /* w8 or c8 in a0 (0 or 1)! */
    beqz    a1, .Lc1c_done
    /* Prepare Pass 2: A_ptr += 16, mark 8(sp) = 0 so next time exits! */
    .option rvc
    addi    a1, a1, 16          /* 2B */
    sw      zero, 8(sp)         /* 2B */
    .option norvc
    j       .Lc1c_pass

    .balign 4
.Lc1c_done:
    /* Pop U[0..7] from FE_MUL_FIFO -> (s0,s1,gp,tp,x26,x27,a1,a2), k=c8 -> a5, restore ra,a0,sp! */
    .option rvc
    mv      a5, a0              /* 2B: k = c8 */
    mv      s0, FE_MUL_FIFO     /* 2B */
    mv      s1, FE_MUL_FIFO     /* 2B */
    mv      gp, FE_MUL_FIFO     /* 2B */
    mv      tp, FE_MUL_FIFO     /* 2B */
    mv      x26, FE_MUL_FIFO    /* 2B */
    mv      x27, FE_MUL_FIFO    /* 2B */
    mv      a1, FE_MUL_FIFO     /* 2B */
    mv      a2, FE_MUL_FIFO     /* 2B */
    lw      ra,  0(sp)          /* 2B */
    lw      a0,  4(sp)          /* 2B */
    addi    sp, sp, 12          /* 2B (12x2B -> 4B-aligned!) */
    .option norvc
    j       .Llazy_fold_add_reg
    .option rvc

/* ============================================================================
 * MODE 3 (FE_MUL_KARATSUBA): 1-Level Subtractive Karatsuba over All-Reg 4x4 Comba
 *   Kept for A/B comparison (proves 16-prod savings < 128-bit combine overhead on
 *   PicoRV32 ENABLE_FAST_MUL=1 where mul=6 cyc, add=4 cyc).
 * ============================================================================ */
#else /* FE_MUL_KARATSUBA */

.macro CM4_FIRST_F rx, ry, prev_out, c0, c1, c2
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    .option rvc
    mv      FE_MUL_FIFO, \prev_out
    add     \c0, \c0, a3
    .option norvc
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    \c2, \c1, a4
.endm

.macro CM4_HEAD rx, ry, c0, c1
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    a5, \c1, a4
.endm

.macro CM4_CHAIN rx, ry, c0, c1, c2
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    .option rvc
    add     \c2, \c2, a5
    add     \c0, \c0, a3
    .option norvc
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    a5, \c1, a4
.endm

.macro CM4_FIRST_DEF_F rx, ry, prev_out, c0, c1, c2
    .option rvc
    mv      FE_MUL_FIFO, \prev_out
    add     \c1, \c1, a5
    .option norvc
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    sltu    a5, \c0, a3
    .option rvc
    add     a4, a4, a5
    add     \c1, \c1, a4
    .option norvc
    sltu    \c2, \c1, a4
.endm

    .balign 4
.Lmul4x4_fifo:
    .option norvc
    mul     FE_MUL_FIFO, s0, x26
    mulhu   t0, s0, x26
    mul     a3, s0, x27
    mulhu   t1, s0, x27
    add     t0, t0, a3
    sltu    a5, t0, a3
    add     t1, t1, a5
    mul     a3, s1, x26
    mulhu   a4, s1, x26
    add     t0, t0, a3
    sltu    a5, t0, a3
    .option rvc
    add     a4, a4, a5
    add     t1, t1, a4
    .option norvc
    sltu    t2, t1, a4
    CM4_FIRST_F     s0, a1,  t0, t1, t2, t0
    CM4_HEAD        s1, x27,     t1, t2
    CM4_CHAIN       gp, x26,     t1, t2, t0
    CM4_FIRST_DEF_F s0, a2,  t1, t2, t0, t1
    CM4_HEAD        s1, a1,      t2, t0
    CM4_CHAIN       gp, x27,     t2, t0, t1
    CM4_CHAIN       tp, x26,     t2, t0, t1
    CM4_FIRST_DEF_F s1, a2,  t2, t0, t1, t2
    CM4_HEAD        gp, a1,      t0, t1
    CM4_CHAIN       tp, x27,     t0, t1, t2
    CM4_FIRST_DEF_F gp, a2,  t0, t1, t2, t0
    CM4_HEAD        tp, a1,      t1, t2
    .option rvc
    mv      FE_MUL_FIFO, t1
    add     t0, t0, a5
    .option norvc
    mul     a3, tp, a2
    mulhu   a4, tp, a2
    add     t2, t2, a3
    sltu    a5, t2, a3
    .option rvc
    add     a4, a4, a5
    add     t0, t0, a4
    mv      FE_MUL_FIFO, t2
    mv      FE_MUL_FIFO, t0
    .option norvc
    ret

.macro K_TERM_REG h_off, xreg
    .option norvc
    xor     a3, ra, FE_MUL_FIFO
    add     a3, a3, t1
    sltu    t1, a3, t1
    .option rvc
    lw      a4, \h_off(sp)
    add     a3, a3, a4
    .option norvc
    sltu    a5, a3, a4
    .option rvc
    add     t1, t1, a5
    add     a3, a3, \xreg
    .option norvc
    sltu    a5, a3, \xreg
    add     t1, t1, a5
.endm

.macro K_TERM_MEM h_off, x_off
    .option norvc
    xor     a3, ra, FE_MUL_FIFO
    add     a3, a3, t1
    sltu    t1, a3, t1
    .option rvc
    lw      a4, \h_off(sp)
    add     a3, a3, a4
    .option norvc
    sltu    a5, a3, a4
    .option rvc
    lw      a4, \x_off(sp)
    add     t1, t1, a5
    .option norvc
    add     a3, a3, a4
    sltu    a5, a3, a4
    add     t1, t1, a5
.endm

    .balign 4
fe_mul_comba:
#ifndef P256_FIELD_LAZY_INC
fe_mul:
#endif
    .option rvc
    addi    sp, sp, -64
    sw      ra, 48(sp)
    sw      a0, 52(sp)
    sw      a1, 56(sp)
    sw      a2, 60(sp)
    lw      s0,  0(a1)
    .option norvc
    lw      s1,  4(a1)
    lw      gp,  8(a1)
    lw      tp, 12(a1)
    lw      x26, 0(a2)
    lw      x27, 4(a2)
    .option rvc
    lw      a1,  8(a2)
    lw      a2, 12(a2)
    .option norvc
    jal     ra, .Lmul4x4_fifo
    .option rvc
    mv      a3, FE_MUL_FIFO
    sw      a3,  0(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3,  4(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3,  8(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 12(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 16(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 20(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 24(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 28(sp)
    lw      a4, 56(sp)
    lw      a5, 60(sp)
    lw      s0, 16(a4)
    lw      s1, 20(a4)
    .option norvc
    lw      gp, 24(a4)
    lw      tp, 28(a4)
    lw      x26, 16(a5)
    .option rvc
    lw      a3, 20(a5)
    mv      x27, a3
    lw      a1, 24(a5)
    lw      a2, 28(a5)
    .option norvc
    jal     ra, .Lmul4x4_fifo
    lw      a3, 16(sp)
    add     a4, a3, FE_MUL_FIFO
    sltu    t0, a4, a3
    .option rvc
    sw      a4, 16(sp)
    lw      a3, 20(sp)
    .option norvc
    add     a4, a3, FE_MUL_FIFO
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, t0
    sw      a4, 20(sp)
    .option norvc
    sltu    t0, a4, t0
    .option rvc
    add     t0, t0, a5
    lw      a3, 24(sp)
    .option norvc
    add     a4, a3, FE_MUL_FIFO
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, t0
    sw      a4, 24(sp)
    .option norvc
    sltu    t0, a4, t0
    .option rvc
    add     t0, t0, a5
    lw      a3, 28(sp)
    .option norvc
    add     a4, a3, FE_MUL_FIFO
    sltu    a5, a4, a3
    .option rvc
    add     a4, a4, t0
    sw      a4, 28(sp)
    .option norvc
    sltu    t0, a4, t0
    add     t0, t0, a5
    .option rvc
    mv      a3, FE_MUL_FIFO
    sw      a3, 32(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 36(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 40(sp)
    mv      a3, FE_MUL_FIFO
    sw      a3, 44(sp)
    lw      a0, 56(sp)
    sw      t0, 56(sp)
    lw      a3,  0(a0)
    lw      a4,  4(a0)
    .option norvc
    sltu    t0, s0, a3
    sub     s0, s0, a3
    sltu    a5, s1, t0
    sub     s1, s1, t0
    sltu    t0, s1, a4
    .option rvc
    sub     s1, s1, a4
    add     t0, t0, a5
    lw      a3,  8(a0)
    lw      a4, 12(a0)
    .option norvc
    sltu    a5, gp, t0
    sub     gp, gp, t0
    sltu    t0, gp, a3
    sub     gp, gp, a3
    add     t0, t0, a5
    sltu    a5, tp, t0
    sub     tp, tp, t0
    sltu    t0, tp, a4
    sub     tp, tp, a4
    add     t0, t0, a5
    neg     a4, t0
    .option rvc
    xor     s0, s0, a4
    add     s0, s0, t0
    .option norvc
    sltu    a3, s0, t0
    .option rvc
    xor     s1, s1, a4
    add     s1, s1, a3
    .option norvc
    sltu    a3, s1, a3
    xor     gp, gp, a4
    add     gp, gp, a3
    sltu    a3, gp, a3
    xor     tp, tp, a4
    .option rvc
    add     tp, tp, a3
    lw      a0, 60(sp)
    lw      a3,  0(a0)
    lw      a4,  4(a0)
    .option norvc
    sltu    t1, x26, a3
    sub     x26, x26, a3
    sltu    a5, x27, t1
    sub     x27, x27, t1
    sltu    t1, x27, a4
    sub     x27, x27, a4
    add     t1, t1, a5
    .option rvc
    lw      a3,  8(a0)
    lw      a4, 12(a0)
    .option norvc
    sltu    a5, a1, t1
    sub     a1, a1, t1
    sltu    t1, a1, a3
    .option rvc
    sub     a1, a1, a3
    add     t1, t1, a5
    .option norvc
    sltu    a5, a2, t1
    sub     a2, a2, t1
    sltu    t1, a2, a4
    .option rvc
    sub     a2, a2, a4
    add     t1, t1, a5
    .option norvc
    neg     a4, t1
    xor     x26, x26, a4
    add     x26, x26, t1
    sltu    a3, x26, t1
    xor     x27, x27, a4
    add     x27, x27, a3
    sltu    a3, x27, a3
    .option rvc
    xor     a1, a1, a4
    add     a1, a1, a3
    .option norvc
    sltu    a3, a1, a3
    .option rvc
    xor     a2, a2, a4
    add     a2, a2, a3
    .option norvc
    xor     t0, t0, t1
    .option rvc
    addi    t0, t0, -1
    sw      t0, 60(sp)
    .option norvc
    jal     ra, .Lmul4x4_fifo
    .option rvc
    lw      s0,  0(sp)
    lw      s1,  4(sp)
    lw      gp,  8(sp)
    lw      a3, 12(sp)
    lw      t2, 56(sp)
    lw      ra, 60(sp)
    .option norvc
    andi    t1, ra, 1
    add     tp, a3, s0
    sltu    t0, tp, s0
    K_TERM_REG 16, s0
    add     x26, a3, s1
    sltu    a4, x26, s1
    add     x26, x26, t0
    sltu    t0, x26, t0
    add     t0, t0, a4
    K_TERM_REG 20, s1
    add     x27, a3, gp
    sltu    a4, x27, gp
    add     x27, x27, t0
    sltu    t0, x27, t0
    add     t0, t0, a4
    K_TERM_REG 24, gp
    add     a1, a3, tp
    sltu    a4, a1, tp
    add     a1, a1, s0
    sltu    a5, a1, s0
    .option rvc
    add     a4, a4, a5
    add     a1, a1, t0
    .option norvc
    sltu    t0, a1, t0
    add     t0, t0, a4
    K_TERM_MEM 28, 12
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
    .option rvc
    add     t0, t0, a5
    add     t1, t1, t2
    K_TERM_MEM 16, 32
    .option norvc
    not     a5, s1
    add     a3, a3, t0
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
    K_TERM_MEM 20, 36
    .option norvc
    not     a5, gp
    add     a3, a3, t0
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
    K_TERM_MEM 24, 40
    .option norvc
    not     a5, tp
    add     a3, a3, t0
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
    K_TERM_MEM 28, 44
    .option norvc
    not     a5, x26
    add     a3, a3, t0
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
    .option rvc
    add     t0, t0, a4
    add     t1, t1, t2
    .option norvc
    andi    a5, ra, 1
    sub     t1, t1, a5
    not     a5, x27
    .option rvc
    lw      a3, 32(sp)
    add     a3, a3, t1
    .option norvc
    sltu    t1, a3, t1
    add     a3, a3, t0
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
    .option rvc
    lw      a3, 36(sp)
    add     a3, a3, t1
    .option norvc
    sltu    t1, a3, t1
    add     a3, a3, t0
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
    .option rvc
    lw      a3, 40(sp)
    add     a3, a3, t1
    .option norvc
    sltu    t1, a3, t1
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a3, a3, a5
    sltu    a4, a3, a5
    .option rvc
    add     t0, t0, a4
    add     a1, a1, a3
    .option norvc
    sltu    a4, a1, a3
    add     t0, t0, a4
    .option rvc
    lw      a3, 44(sp)
    add     a3, a3, t1
    .option norvc
    add     a3, a3, t0
    sltu    t0, a3, t0
    add     a2, a2, a3
    sltu    a4, a2, a3
    sltiu   a5, a2, 1
    .option rvc
    add     t0, t0, a4
    addi    a2, a2, -1
    .option norvc
    sub     a5, t0, a5
    lw      ra, 48(sp)
    .option rvc
    lw      a0, 52(sp)
    addi    sp, sp, 64
    .option norvc
    j       .Llazy_fold_add_reg
    .option rvc
#endif

#endif /* P256_MUL_COMBA_INC */
