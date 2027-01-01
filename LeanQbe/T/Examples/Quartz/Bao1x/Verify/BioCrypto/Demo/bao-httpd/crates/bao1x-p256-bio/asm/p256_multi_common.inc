/*
 * Baochip-1x BIO (RV32IMC) Shared Multi-Core P-256 Helpers for 3-Core & 4-Core ECDSA
 *
 * Included AFTER #include "p256_field_common.inc" and optional #include "p256_safegcd.inc".
 *
 * Optional defines before #include "p256_multi_common.inc":
 *   FE_MUL_SLIM      - (with NO_FE_MUL in p256_field_common.inc) ~216 B 1-step 4-limb window fe_mul
 *   NEED_PT_ADD      - includes 12-op prefix for Jacobian pt_add_nz_nz_neq (C0, C2)
 *   NEED_DIVSTEPS_1X - compact ~208 B 1x-looped SWAR divsteps_n (saves 216 B vs 5x-unrolled)
 *   NEED_SG_LIMB0    - includes 123-cyc sg_limb0 fast-path (C1 in 3-core, C3 in 4-core)
 *   NEED_MOD_N_C2    - compact fe_mul_mod_n + csub_n + cneg_n + add_mod_n sharing const_N (C2)
 *   NEED_INIT_P_9    - includes init_p_9 (C1 in 3-core, C3 in 4-core)
 *   NEED_INIT_N_9    - includes init_n_9 (C1 in 3-core, C3 in 4-core)
 *
 * All code: 0 std errata, 0 ext errata, 0 OOB, constant-time, 0 indirect jumps.
 */

#ifndef P256_MULTI_COMMON_INC
#define P256_MULTI_COMMON_INC

/* Compact .rodata address & bytecode call macros (valid for all .rodata in [0x0800, 0x0FFF]):
 *   LA_RO   reg, sym : c.lui reg, 1 (2B) + addi reg, reg, %lo(sym) (4B) = 6 B (saves 2 B/load!)
 *   CALL_BC sym      : addi a0, zero, %lo(sym) (4B) + c.jal run_bc (2B) = 6 B (saves 4 B/call!) */
.macro LA_RO reg, sym
    .option rvc
    lui     \reg, 1
    addi    \reg, \reg, %lo(\sym)
.endm

.macro CALL_BC sym
    .option rvc
    addi    a0, zero, %lo(\sym)
    jal     ra, run_bc
.endm

/* ============================================================================
 * Compact 40-byte fe_add(a0=out, a1=x, a2=y) -> jumps to .Lcsub_p_mem!
 *   Use with #define NO_FE_ADD and #define FE_COMPACT_ADDSUB in p256_field_common.inc
 *   Saves ~104 B with almost identical speed (~680 cyc vs 663 cyc)!
 * ============================================================================ */
#ifdef FE_ADD_SLIM
    .balign 4
fe_add:
    .option rvc
    mv      tp, a0
    li      a4, 0
    li      gp, 8
.Lfas_lp:
    lw      a3, 0(a1)
    lw      a5, 0(a2)
    add     a5, a5, a4
    sltu    s0, a5, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    sw      a3, 0(tp)
    add     a4, a4, s0
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    tp, tp, 4
    addi    gp, gp, -1
    bnez    gp, .Lfas_lp
    j       .Lcsub_p_mem
#endif

/* ============================================================================
 * Compact 0-stack sg_update_de_p (~168 B vs 300 B -> saves 132 B on C0!)
 *   0 cycles added to 3-core SafeGCD mod P (100% hidden behind divsteps_n!)
 * ============================================================================ */
#ifdef NEED_SG_DE_PN_SHARED
/* Unified 0-stack sg_update_de_p + sg_update_de_n sharing .Lsdp_mac (-64 B on 3-core C0!) */
    .balign 4
.Lsdp_mac_sub:
    .option rvc
    li      t0, 0
    li      t1, 8
    .option norvc
    mv      t2, a0
    .option rvc
    .balign 4
1:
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
    bnez    t1, 1b
    jr      x26

    .balign 4
sg_update_de_p:
    jal     x26, .Lsdp_mac_sub
    j       .Lsdp_after_mac

    .balign 4
sg_update_de_n:
    jal     x26, .Lsdp_mac_sub
    j       .Lsdn_after_mac
#endif

#ifdef NEED_SG_DE_P_SLIM
    .balign 4
#ifndef NEED_SG_DE_PN_SHARED
sg_update_de_p:
    .option rvc
    li      t0, 0
    li      t1, 8
    .option norvc
    mv      t2, a0
    .option rvc
    .balign 4
.Lsdp_mac:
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
    bnez    t1, .Lsdp_mac
#endif
.Lsdp_after_mac:

#ifdef FAST_SG_DE_P
    /* Compact-fast ~1,480-cyc 2-pass fold of Q * K_P (shares L3/L6/L7 + L1/L2/L4/L5 -> only +4 B vs compact!) */
    .option rvc
    li      x27, 2
.Lsdp_fold:
    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    lw      a3, 0(a0)
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t1, gp, a4
    sw      a3, 0(a0)
    addi    a1, a0, 4
    jal     x26, .Lsdp_prop2    /* L1, L2 */
    jal     x26, .Lsdp_addq     /* L3: + (a5=-Q, tp) */
    jal     x26, .Lsdp_prop2    /* L4, L5 */
    jal     x26, .Lsdp_addq     /* L6: + (a5=-Q, tp) */
    mv      a5, t0
    mv      tp, gp
    jal     x26, .Lsdp_addq     /* L7: + (a5=+Q, tp=gp) */
    mv      t0, t1
    addi    x27, x27, -1
    bnez    x27, .Lsdp_fold
    ret
    c.nop                       /* shift .Lsdp_addq offset +0x1e -> +0x20 (0 BLEP-001 phantom-x30!) */
.Lsdp_addq:
    srai    t2, t1, 31
    lw      a3, 0(a1)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, t2, a4
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     t1, t1, tp
    add     t1, t1, a4
    sw      a3, 0(a1)
    addi    a1, a1, 4
    jr      x26
.Lsdp_prop2:
    .irp off, 0, 4
    srai    t2, t1, 31
    lw      a3, \off(a1)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, \off(a1)
    .endr
    addi    a1, a1, 8
    jr      x26
#else
    /* Fast compact 2-pass fold of Q * K_P (K_P = +1@L0, -1@L3, -1@L6, +1@L7; ~1,550 cyc, ~152 B!) */
    li      x27, 2
.Lsdp_fold:
    srai    gp, t0, 31          /* s_Q */
    neg     a5, t0              /* -Q */
    srai    tp, a5, 31          /* s_negQ */
    mv      a2, a0
    li      t1, 0               /* signed carry */
    /* L0: + Q */
    mv      a3, t0
    mv      a4, gp
    jal     x26, .Lsdp_qstep
    /* L1..L2: + carry (reuses .Lsdp_qstep with a3=a4=0 -> saves 16 B!) */
    li      a3, 0
    li      a4, 0
    jal     x26, .Lsdp_qstep
    jal     x26, .Lsdp_qstep
    /* L3: - Q + carry */
    mv      a3, a5
    mv      a4, tp
    jal     x26, .Lsdp_qstep
    /* L4..L5: + carry */
    li      a3, 0
    li      a4, 0
    jal     x26, .Lsdp_qstep
    jal     x26, .Lsdp_qstep
    /* L6: - Q + carry */
    mv      a3, a5
    mv      a4, tp
    jal     x26, .Lsdp_qstep
    /* L7: + Q + carry -> t0 */
    mv      a3, t0
    mv      a4, gp
    jal     x26, .Lsdp_qstep
    mv      t0, t1
    addi    x27, x27, -1
    bnez    x27, .Lsdp_fold
    ret

/* .Lsdp_qstep: *a2 += t1 + (a3, sign a4); a2 += 4; updates t1 (preserves a3, a4!) */
.Lsdp_qstep:
    srai    t2, t1, 31
    lw      a1, 0(a2)
    add     a1, a1, t1
    sltu    t1, a1, t1
    add     t1, t2, t1
    add     a1, a1, a3
    sltu    t2, a1, a3
    add     t1, t1, a4
    add     t1, t1, t2
    sw      a1, 0(a2)
    addi    a2, a2, 4
    jr      x26
#endif
#endif

/* ============================================================================
 * Compact 0-stack sg_update_de_n (~216 B vs 400 B -> saves ~184 B!)
 *   Requires const_KN4 (16 B in .rodata: K_N[0..3]). Preserves a0, s0, s1, sp.
 * ============================================================================ */
#ifdef NEED_SG_DE_N_SLIM
    .balign 4
#ifndef NEED_SG_DE_PN_SHARED
sg_update_de_n:
    .option rvc
    li      t0, 0
    .option norvc
    mv      t2, a0
    .option rvc
#ifdef FAST_SG_DE_N
    /* 2x-unrolled MAC loop + 2x-unrolled Fold (saves ~16k cyc on 3-Core P2 for +72 B!) */
    li      t1, 4
    .balign 4
.Lsdn_mac:
    .irp off, 0, 4
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    sltu    a3, a5, a3
    add     a5, a5, t0
    sltu    a4, a5, t0
    srai    t0, t0, 31
    add     gp, gp, tp
    add     t0, t0, gp
    add     t0, t0, a3
    add     t0, t0, a4
    sw      a5, \off(t2)
    .endr
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    t2, t2, 8
    addi    t1, t1, -1
    bnez    t1, .Lsdn_mac
#else
    li      t1, 8
    .balign 4
.Lsdn_mac:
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
    bnez    t1, .Lsdn_mac
#endif
#endif
.Lsdn_after_mac:

#ifdef SG_DE_N_FAST_F2
    /* --- Fold 1: out += Q * K_N -> t0 = Q_1 in {-1, 0, +1} --- */
    LA_RO   a1, const_KN4
    mv      a2, a0
    li      t1, 0
    li      x26, 4
.Lsdn_l03:
    lw      a4, 0(a1)
    mul     a5, t0, a4
    mulhsu  gp, t0, a4
    srai    t2, t1, 31
    lw      a3, 0(a2)
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     a3, a3, t1
    sw      a3, 0(a2)
    sltu    a5, a3, t1
    add     t1, t2, gp
    add     t1, t1, a4
    add     t1, t1, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    x26, x26, -1
    bnez    x26, .Lsdn_l03

    li      x26, 2
.Lsdn_l45:
    srai    t2, t1, 31
    lw      a3, 0(a2)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, 0(a2)
    addi    a2, a2, 4
    addi    x26, x26, -1
    bnez    x26, .Lsdn_l45

    mv      x27, a1
    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    mv      a3, a5
    mv      a4, tp
    jal     x26, .Lsdn_qstep
    mv      a3, t0
    mv      a4, gp
    jal     x26, .Lsdn_qstep
    mv      t0, t1

    /* --- Fold 2 (0-MUL!): out += Q_1 * K_N -> strictly [0, 2^256) --- */
    srai    gp, t0, 31
    neg     a4, t0
    or      a4, a4, t0
    andi    t1, gp, 1
    srai    tp, a4, 31
    addi    a1, x27, -16
    mv      a2, a0
    li      x26, 0
.Lsdn_f2_lp:
    li      a4, 0
    li      a5, 4
    blt     x26, a5, .Lsdn_f2_kn
    li      a5, 6
    bne     x26, a5, .Lsdn_f2_add
    mv      a4, tp
    j       .Lsdn_f2_add
.Lsdn_f2_kn:
    lw      a4, 0(a1)
    addi    a1, a1, 4
    and     a4, a4, tp
.Lsdn_f2_add:
    xor     a4, a4, gp
    lw      a3, 0(a2)
    add     a3, a3, a4
    sltu    t2, a3, a4
    add     a3, a3, t1
    sw      a3, 0(a2)
    sltu    t1, a3, t1
    add     t1, t1, t2
    addi    a2, a2, 4
    addi    x26, x26, 1
    li      a5, 8
    blt     x26, a5, .Lsdn_f2_lp
    ret
#else
    /* Two compact folds of Q * K_N */
    li      x27, 2
.Lsdn_fold:
    LA_RO   a1, const_KN4
    mv      a2, a0
    li      t1, 0
    li      x26, 4
.Lsdn_l03:
    lw      a4, 0(a1)
    mul     a5, t0, a4
    mulhsu  gp, t0, a4
    srai    t2, t1, 31
    lw      a3, 0(a2)
    add     a3, a3, a5
    sltu    a4, a3, a5
    add     a3, a3, t1
    sw      a3, 0(a2)
    sltu    a5, a3, t1
    add     t1, t2, gp
    add     t1, t1, a4
    add     t1, t1, a5
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    x26, x26, -1
    bnez    x26, .Lsdn_l03

    li      x26, 2
.Lsdn_l45:
    srai    t2, t1, 31
    lw      a3, 0(a2)
    add     a3, a3, t1
    sltu    a4, a3, t1
    add     t1, t2, a4
    sw      a3, 0(a2)
    addi    a2, a2, 4
    addi    x26, x26, -1
    bnez    x26, .Lsdn_l45

    srai    gp, t0, 31
    neg     a5, t0
    srai    tp, a5, 31
    mv      a3, a5
    mv      a4, tp
    jal     x26, .Lsdn_qstep
    mv      a3, t0
    mv      a4, gp
    jal     x26, .Lsdn_qstep
    mv      t0, t1
    addi    x27, x27, -1
    bnez    x27, .Lsdn_fold
    ret
#endif

.Lsdn_qstep:
    srai    t2, t1, 31
    lw      a1, 0(a2)
    add     a1, a1, t1
    sltu    t1, a1, t1
    add     t1, t2, t1
    add     a1, a1, a3
    sltu    t2, a1, a3
    add     t1, t1, a4
    add     t1, t1, t2
    sw      a1, 0(a2)
    addi    a2, a2, 4
    jr      x26
#endif

/* ============================================================================
 * Slim 1-Step 4-Limb Sliding-Window fe_mul(a0=out, a1=a, a2=b) -> .Lmont_red8
 *   ~216 B (saves 380 B vs 4x-unrolled FE_MUL_COMPACT!), 80 B stack, ~3,800 cyc.
 * ============================================================================ */
#ifdef FE_MUL_2X
/* 2x-Unrolled 4-Limb Sliding-Window fe_mul(a0=out, a1=a, a2=b) -> .Lmont_red8
 *   ~320 B (saves 276 B vs 4x FE_MUL_COMPACT!), 80 B stack, ~3,750 cyc! */
    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
    sw      a1, 72(sp)
    sw      zero,  0(sp)
    sw      zero,  4(sp)
    sw      zero,  8(sp)
    sw      zero, 12(sp)
    sw      zero, 16(sp)
    sw      zero, 20(sp)
    sw      zero, 24(sp)
    sw      zero, 28(sp)
    mv      a1, sp
.Lfm2_pass:
    lw      a3, 72(sp)
    lw      s0,  0(a3)
    lw      s1,  4(a3)
    .option norvc
    lw      gp,  8(a3)
    lw      tp, 12(a3)
    .option rvc
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      t0, 0
    li      a0, 4
    .balign 4
.Lfm2_j:
    P256_P2_STEP 0, 0, t1,  t2,  x26, t0
    P256_P2_STEP 4, 4, t2,  x26, t0,  t1
    mv      a3, t1
    mv      t1, x26
    mv      x26, a3
    mv      a3, t2
    mv      t2, t0
    mv      t0, a3
    addi    a2, a2, 8
    addi    a1, a1, 8
    addi    a0, a0, -1
    bnez    a0, .Lfm2_j

    sw      t1,  0(a1)
    sw      t2,  4(a1)
    sw      x26, 8(a1)
    sw      t0, 12(a1)
    sub     a3, a1, sp
    addi    a3, a3, -48
    beqz    a3, .Lfm2_done
    lw      a3, 72(sp)
    addi    a3, a3, 16
    sw      a3, 72(sp)
    addi    a2, a2, -32
    addi    a1, sp, 16
    j       .Lfm2_pass
.Lfm2_done:
    mv      t2, t0              /* T[15] in t2 */
    j       .Lmont_red8
#endif

#ifdef FE_MUL_SLIM
    .balign 4
fe_mul:
    .option rvc
    addi    sp, sp, -80
    sw      ra, 64(sp)
    sw      a0, 68(sp)
    sw      a1, 72(sp)
    sw      zero,  0(sp)
    sw      zero,  4(sp)
    sw      zero,  8(sp)
    sw      zero, 12(sp)
    sw      zero, 16(sp)
    sw      zero, 20(sp)
    sw      zero, 24(sp)
    sw      zero, 28(sp)
    mv      a1, sp
.Lfms_pass:
    lw      a3, 72(sp)
    lw      s0,  0(a3)
    lw      s1,  4(a3)
    .option norvc
    lw      gp,  8(a3)
    lw      tp, 12(a3)
    .option rvc
    li      t1, 0
    li      t2, 0
    li      x26, 0
    li      t0, 0
    li      a0, 8
    .balign 4
.Lfms_j:
    P256_P2_STEP 0, 0, t1, t2, x26, t0
    mv      a3, t1
    mv      t1, t2
    mv      t2, x26
    mv      x26, t0
    mv      t0, a3
    addi    a2, a2, 4
    addi    a1, a1, 4
    addi    a0, a0, -1
    bnez    a0, .Lfms_j

    sw      t1,  0(a1)
    sw      t2,  4(a1)
    sw      x26, 8(a1)
    sw      t0, 12(a1)
    sub     a3, a1, sp
    addi    a3, a3, -48
    beqz    a3, .Lfms_done
    lw      a3, 72(sp)
    addi    a3, a3, 16
    sw      a3, 72(sp)
    addi    a2, a2, -32
    addi    a1, sp, 16
    j       .Lfms_pass
.Lfms_done:
    mv      t2, t0              /* T[15] in t2 */
    j       .Lmont_red8
#endif

#if !defined(USE_XYZZ_7M2S) || !defined(FAST_CNEG_P)
/* Tiny 18-byte branchless P256_P[gp] generator (gp in 0..7 -> a5 = P256_P[gp], link in x26) */
    .balign 4
p256_p_limb:
    .option rvc
    li      s0, 0x87
    srl     a5, s0, gp
    andi    a5, a5, 1
    neg     a5, a5
    addi    s0, gp, -6
    seqz    s0, s0
    or      a5, a5, s0
    jr      x26
#endif

#ifndef USE_XYZZ_7M2S
/* ============================================================================
 * Compact RVC Branchless-P 0-errata fe_halve(a0=out, a1=x): ~64 B (compressed regs!)
 * ============================================================================ */
    .balign 4
fe_halve:
    .option rvc
    lw      a5, 0(a1)
    andi    s1, a5, 1
    neg     s1, s1              /* compressed s1 = mask (-1 if odd, 0 if even) */
    add     a5, a5, s1
    sltu    a2, a5, s1          /* compressed a2 = carry */
    li      gp, 1
    addi    a1, a1, 4
    mv      t0, a5              /* prev limb */
.Lhv_loop:
    jal     x26, p256_p_limb    /* a5 = P[gp] */
    lw      a3, 0(a1)
    and     a5, a5, s1          /* 2B c.and! */
    add     a3, a3, a2          /* 2B c.add! */
    sltu    s0, a3, a2
    add     a3, a3, a5          /* 2B c.add! */
    sltu    a2, a3, a5
    add     a2, a2, s0          /* 2B c.add! */
    srli    a5, t0, 1
    slli    a4, a3, 31
    or      a5, a5, a4          /* 2B c.or! */
    sw      a5, 0(a0)           /* 2B c.sw! */
    mv      t0, a3
    addi    a1, a1, 4
    addi    a0, a0, 4
    addi    gp, gp, 1
    li      s0, 8
    blt     gp, s0, .Lhv_loop

    srli    a5, t0, 1
    slli    a2, a2, 31
    or      a5, a5, a2          /* 2B c.or! */
    sw      a5, 0(a0)           /* 2B c.sw! */
    addi    a0, a0, -28         /* restore a0! */
    ret
#endif

/* ============================================================================
 * CT Conditional Negate mod P256_P:
 *   - FAST_CNEG_P: A1's 191-cyc, 84 B fe_cneg_p(a0=out, a1=in, a2=flag_0_or_1), preserves a0!
 *   - Default:     compact 48 B fe_cneg_p(a0=ptr, a1=mask_0_or_m1), preserves a0!
 * ============================================================================ */
#ifdef FAST_CNEG_P
    .balign 4
fe_cneg_p:
    .option norvc
    neg     s0, a2              /* -1 if negate, 0 if copy */
    .option rvc
    lw      a3,  0(a1)
    xor     a3, a3, s0
    sw      a3,  0(a0)
    lw      a3,  4(a1)
    xor     a3, a3, s0
    sw      a3,  4(a0)
    lw      a3,  8(a1)
    xor     a3, a3, s0
    sw      a3,  8(a0)
    lw      a3, 12(a1)
    xor     a3, a3, s0
    add     a3, a3, a2
    sw      a3, 12(a0)
    lw      a5, 16(a1)
    .option norvc
    sltu    a4, a3, a2
    .option rvc
    xor     a5, a5, s0
    add     a5, a5, a4
    sw      a5, 16(a0)
    lw      a3, 20(a1)          /* 2B c.lw avoids BUG2! */
    .option norvc
    sltu    a4, a5, a4
    .option rvc
    xor     a3, a3, s0
    add     a3, a3, a4
    sw      a3, 20(a0)          /* 2B c.sw avoids BUG2! */
    lw      a5, 24(a1)
    .option norvc
    sltu    a4, a3, a4
    .option rvc
    add     a4, a4, a2
    xor     a5, a5, s0
    add     a5, a5, a4
    sw      a5, 24(a0)
    .option norvc
    sltu    a4, a5, a4
    .option rvc
    lw      a3, 28(a1)
    sub     a2, a2, a4
    xor     a3, a3, s0
    sub     a3, a3, a2
    sw      a3, 28(a0)
    ret
#else
    .balign 4
fe_cneg_p:
    .option rvc
    li      a2, 0               /* compressed a2 = borrow */
    li      gp, 0               /* limb 0..7 */
.Lcnp_lp:
    jal     x26, p256_p_limb    /* a5 = P256_P[gp] */
    lw      a3, 0(a0)           /* 2B c.lw! */
    sltu    s0, a5, a2
    sub     a5, a5, a2          /* 2B c.sub! */
    sltu    a2, a5, a3
    sub     a5, a5, a3          /* 2B c.sub! */
    add     a2, a2, s0          /* 2B c.add! */
    xor     a5, a5, a3          /* 2B c.xor! */
    and     a5, a5, a1          /* 2B c.and! */
    xor     a3, a3, a5          /* 2B c.xor! */
    sw      a3, 0(a0)           /* 2B c.sw! */
    addi    a0, a0, 4           /* 2B c.addi! */
    addi    gp, gp, 1
    li      s0, 8
    blt     gp, s0, .Lcnp_lp
    addi    a0, a0, -32         /* restore a0! */
    ret
#endif

/* ============================================================================
 * CT 8-Entry Table Lookup + CT Y-Negate:
 *   lut8_cneg(a0=dst64, a1=tbl512, a2=idx_0_7, t2=neg_mask)
 *   - O1_LUT8: Direct O(1) private-SRAM indexing (RAM_SP_1024_32 has verified 0-cycle
 *              address-independent timing in bio_bdma.sv:1740-1841!) + fused fe_cneg_p!
 *              ONLY ~46 B code, 0 B stack, ~266 cyc!
 * ============================================================================ */
#ifdef O1_LUT8
    .balign 4
lut8_cneg:
    .option rvc
    slli    a2, a2, 6
    add     a1, a1, a2          /* a1 = &tbl[idx].x */
    li      a4, 2
1:
    lw      a3,  0(a1)
    sw      a3,  0(a0)
    lw      a3,  4(a1)
    sw      a3,  4(a0)
    lw      a3,  8(a1)
    sw      a3,  8(a0)
    lw      a3, 12(a1)
    sw      a3, 12(a0)
    addi    a0, a0, 16
    addi    a1, a1, 16
    addi    a4, a4, -1
    bnez    a4, 1b
    /* a0 is now dst.y (+32), a1 is now tbl[idx].y (+32)! */
#ifdef FAST_CNEG_P
    andi    a2, t2, 1           /* flag in {0, 1} */
    j       fe_cneg_p           /* 0 B stack tail call! */
#else
    li      a4, 2
2:
    lw      a3,  0(a1)
    sw      a3,  0(a0)
    lw      a3,  4(a1)
    sw      a3,  4(a0)
    lw      a3,  8(a1)
    sw      a3,  8(a0)
    lw      a3, 12(a1)
    sw      a3, 12(a0)
    addi    a0, a0, 16
    addi    a1, a1, 16
    addi    a4, a4, -1
    bnez    a4, 2b
    addi    a0, a0, -32
    mv      a1, t2
    j       fe_cneg_p
#endif
#elif defined(FAST_LUT8)
    .balign 4
lut8_8w:
    .option rvc
    li      s0, 0
    li      s1, 0
    li      gp, 0
    li      tp, 0
    li      x26, 0
    li      x27, 0
    li      t0, 0
    li      t1, 0
    mv      a4, a1
    li      t2, 0               /* entry counter 0..7 */
.Llut8_lp:
    xor     a5, t2, a2
    seqz    a5, a5
    neg     a5, a5              /* compressed a5 = mask (-1 or 0) */
    lw      a3,  0(a4)          /* 2B c.lw! */
    and     a3, a3, a5          /* 2B c.and! */
    or      s0, s0, a3          /* 2B c.or! */
    lw      a3,  4(a4)
    and     a3, a3, a5
    or      s1, s1, a3
    lw      a3,  8(a4)
    and     a3, a3, a5
    or      gp, gp, a3
    lw      a3, 12(a4)
    and     a3, a3, a5
    or      tp, tp, a3
    addi    a4, a4, 16
    lw      a3,  0(a4)
    and     a3, a3, a5
    or      x26, x26, a3
    lw      a3,  4(a4)
    and     a3, a3, a5
    or      x27, x27, a3
    lw      a3,  8(a4)
    and     a3, a3, a5
    or      t0, t0, a3
    lw      a3, 12(a4)
    and     a3, a3, a5
    or      t1, t1, a3
    addi    a4, a4, 48
    addi    t2, t2, 1
    li      a3, 8
    blt     t2, a3, .Llut8_lp
    sw      s0,  0(a0)
    sw      s1,  4(a0)
    sw      gp,  8(a0)
    sw      tp, 12(a0)
    sw      x26, 16(a0)
    mv      a3, x27
    sw      a3, 20(a0)          /* 2B c.sw avoids BUG2 on off=20! */
    sw      t0, 24(a0)
    sw      t1, 28(a0)
    ret

    .balign 4
lut8_cneg:
    .option rvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      t2, 4(sp)
    jal     ra, lut8_8w         /* x -> 0..31(a0) */
    addi    a0, a0, 32
    addi    a1, a1, 32
    jal     ra, lut8_8w         /* y -> 32..63(a0) */
    lw      a1, 4(sp)
    jal     ra, fe_cneg_p
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret
#elif defined(TINY_LUT8)
/* Ultra-compact 8-pass 2-reg CT 8-entry lookup (~64 B total, saves 76 B on non-critical C2!) */
    .balign 4
lut8_2w:
    .option rvc
    li      s0, 0
    li      s1, 0
    mv      a4, a1
    li      t2, 0
.Llut2_lp:
    xor     a5, t2, a2
    seqz    a5, a5
    neg     a5, a5
    lw      a3, 0(a4)
    and     a3, a3, a5
    or      s0, s0, a3
    lw      a3, 4(a4)
    and     a3, a3, a5
    or      s1, s1, a3
    addi    a4, a4, 64
    addi    t2, t2, 1
    li      a3, 8
    blt     t2, a3, .Llut2_lp
    sw      s0, 0(a0)
    sw      s1, 4(a0)
    ret

    .balign 4
lut8_cneg:
    .option rvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      t2, 4(sp)
    sw      a0, 8(sp)
    li      x26, 8
1:
    jal     ra, lut8_2w
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    x26, x26, -1
    bnez    x26, 1b
    lw      a0, 8(sp)
    addi    a0, a0, 32
    lw      a1, 4(sp)
    jal     ra, fe_cneg_p
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret
#else
    .balign 4
lut8_4w:
    /* Scans 8 entries of 16B (stride 64B) at a1 -> stores 16B at a0. Preserves a0,a1,a2,ra. */
    .option rvc
    li      s0, 0
    li      s1, 0
    li      gp, 0
    li      tp, 0
    mv      a4, a1
    li      t2, 0
.Llut4_lp:
    xor     a5, t2, a2
    seqz    a5, a5
    neg     a5, a5
    lw      a3,  0(a4)
    and     a3, a3, a5
    or      s0, s0, a3
    lw      a3,  4(a4)
    and     a3, a3, a5
    or      s1, s1, a3
    lw      a3,  8(a4)
    and     a3, a3, a5
    or      gp, gp, a3
    lw      a3, 12(a4)
    and     a3, a3, a5
    or      tp, tp, a3
    addi    a4, a4, 64
    addi    t2, t2, 1
    li      a3, 8
    blt     t2, a3, .Llut4_lp
    sw      s0,  0(a0)
    sw      s1,  4(a0)
    sw      gp,  8(a0)
    sw      tp, 12(a0)
    ret

    .balign 4
lut8_cneg:
    .option rvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      t2, 4(sp)
    sw      a0, 8(sp)
    li      x26, 4
1:
    jal     ra, lut8_4w
    addi    a0, a0, 16
    addi    a1, a1, 16
    addi    x26, x26, -1
    bnez    x26, 1b
    lw      a0, 8(sp)
    addi    a0, a0, 32
    lw      a1, 4(sp)
    jal     ra, fe_cneg_p
    lw      ra, 0(sp)
    addi    sp, sp, 16
    ret
#endif

/* ============================================================================
 * Compact RVC Bytecode Point Arithmetic Engine: run_bc(a0=bc_ptr)
 *   Fast bit-extract (srli 3 / slli 1 & 0x1E0) + lh/bltz terminator (-16 B, -10k cyc!)
 *   ZERO indirect jumps! 8 B stack! (~76 B!)
 * ============================================================================ */
    .balign 4
run_bc:
    .option rvc
    lui     a5, 1               /* a0 is signed %lo(bc_sym) in [-2048,-1] -> +0x1000 = exact .rodata addr! */
    add     a0, a0, a5
    addi    sp, sp, -8
    sw      ra, 0(sp)
    sw      a0, 4(sp)
    .balign 4
.Lbc_loop:
    lw      a5, 4(sp)
    lh      a3, 0(a5)
    bltz    a3, .Lbc_done
    addi    a5, a5, 2
    sw      a5, 4(sp)
    addi    a5, sp, 8
    srli    a0, a3, 3
    andi    a0, a0, 0x1e0
    add     a0, a0, a5
    slli    a1, a3, 1
    andi    a1, a1, 0x1e0
    add     a1, a1, a5
    andi    a2, a3, 15
    slli    a2, a2, 5
    add     a2, a2, a5
    srli    a3, a3, 12
    bnez    a3, .Lbc_as
    jal     ra, fe_mul
    j       .Lbc_loop
.Lbc_as:
    addi    a3, a3, -1
    beqz    a3, .Lbc_add
#ifdef USE_XYZZ_7M2S
    jal     ra, fe_sub
    j       .Lbc_loop
#else
    addi    a3, a3, -1
    beqz    a3, .Lbc_sub
    jal     ra, fe_halve
    j       .Lbc_loop
.Lbc_sub:
    jal     ra, fe_sub
    j       .Lbc_loop
#endif
.Lbc_add:
    jal     ra, fe_add
    j       .Lbc_loop
.Lbc_done:
    lw      ra, 0(sp)
    addi    sp, sp, 8
    ret

#define BC_MUL(d,a,b)   ((0 << 12) | ((d) << 8) | ((a) << 4) | (b))
#define BC_SQR(d,a)     ((0 << 12) | ((d) << 8) | ((a) << 4) | (a))
#define BC_ADD(d,a,b)   ((1 << 12) | ((d) << 8) | ((a) << 4) | (b))
#define BC_SUB(d,a,b)   ((2 << 12) | ((d) << 8) | ((a) << 4) | (b))
#define BC_HLV(d,a)     ((3 << 12) | ((d) << 8) | ((a) << 4) | 0)
#define BC_END          0xFFFF

#ifdef NEED_SL_MADD
/* Fused 8B-frame Straight-Line XYZZ Mixed Addition (8M+2S, 0 fe_add!):
 *   Caller slots S0..S7 at 0..255(caller_sp) -> 8+32*k (8..232) inside 8 B frame (all % 32 == 8 -> 0 BUG2!)
 *   0 extra peak stack (8 B == run_bc!), ~112 B via 2B c.jal & c.addi4spn, saves 1,356+ cyc/madd! */
.macro SL_XYZZ_MADD_BODY
    .option rvc
    /* 1. S6 = S4 * S2 */
    addi    a0, sp, 200
    addi    a1, sp, 136
    addi    a2, sp, 72
    jal     ra, fe_mul
    /* 3. S6 = S6 - S0 (a0 already S6=200 -> -2 B!) */
    mv      a1, a0
    addi    a2, sp, 8
    jal     ra, fe_sub
    /* 2. S7 = S5 * S3 */
    addi    a0, sp, 232
    addi    a1, sp, 168
    addi    a2, sp, 104
    jal     ra, fe_mul
    /* 4. S7 = S7 - S1 (a0 already S7=232 -> -2 B!) */
    mv      a1, a0
    addi    a2, sp, 40
    jal     ra, fe_sub
    /* 5. S4 = S6^2 */
    addi    a0, sp, 136
    addi    a1, sp, 200
    mv      a2, a1
    jal     ra, fe_mul
    /* 6. S5 = S6 * S4 */
    addi    a0, sp, 168
    addi    a1, sp, 200
    addi    a2, sp, 136
    jal     ra, fe_mul
    /* 7. S6 = S0 * S4 */
    addi    a0, sp, 200
    addi    a1, sp, 8
    addi    a2, sp, 136
    jal     ra, fe_mul
    /* 8. S2 = S2 * S4 */
    addi    a0, sp, 72
    mv      a1, a0
    addi    a2, sp, 136
    jal     ra, fe_mul
    /* 9. S3 = S3 * S5 */
    addi    a0, sp, 104
    mv      a1, a0
    addi    a2, sp, 168
    jal     ra, fe_mul
    /* 10. S0 = S7^2 */
    addi    a0, sp, 8
    addi    a1, sp, 232
    mv      a2, a1
    jal     ra, fe_mul
    /* 11-13. S0 = S0 - S5 - S6 - S6 */
    mv      a1, a0
    addi    a2, sp, 168
    jal     ra, fe_sub
    mv      a1, a0
    addi    a2, sp, 200
    jal     ra, fe_sub
    mv      a1, a0
    addi    a2, sp, 200
    jal     ra, fe_sub
    /* 14. S4 = S6 - S0 */
    addi    a0, sp, 136
    addi    a1, sp, 200
    addi    a2, sp, 8
    jal     ra, fe_sub
    /* 15. S4 = S7 * S4 */
    addi    a1, sp, 232
    mv      a2, a0
    jal     ra, fe_mul
    /* 16. S6 = S1 * S5 */
    addi    a0, sp, 200
    addi    a1, sp, 40
    addi    a2, sp, 168
    jal     ra, fe_mul
    /* 17. S1 = S4 - S6 */
    addi    a0, sp, 40
    addi    a1, sp, 136
    addi    a2, sp, 200
    jal     ra, fe_sub
    lw      ra, 0(sp)
    addi    sp, sp, 8
    ret
.endm
#endif

    .section .rodata
    .balign 4
#ifdef USE_XYZZ_7M2S
/* Standard XYZZ 7M+2S Doubling (ZERO fe_halve! 2*Sp->-Sp-Sp saves 1 fe_add/dbl! 38 B!) */
bc_dbl:
    .hword BC_ADD(4, 1, 1)      /* U = 2*Y1 */
    .hword BC_SQR(5, 4)         /* V = U^2 */
    .hword BC_MUL(4, 4, 5)      /* W = U*V */
    .hword BC_MUL(1, 4, 1)      /* W*Y1 = 8*Y1^4 */
    .hword BC_MUL(3, 4, 3)      /* ZZZ3 = W*ZZZ1 */
    .hword BC_MUL(6, 0, 5)      /* Sp = X1*V */
    .hword BC_ADD(7, 0, 2)      /* X1 + ZZ1 */
    .hword BC_SUB(0, 0, 2)      /* X1 - ZZ1 */
    .hword BC_MUL(2, 5, 2)      /* ZZ3 = V*ZZ1 */
    .hword BC_ADD(4, 0, 0)      /* 2*(X1 - ZZ1) */
    .hword BC_ADD(4, 4, 0)      /* 3*(X1 - ZZ1) */
    .hword BC_MUL(7, 7, 4)      /* Mm = 3*(X1^2 - ZZ1^2) */
    .hword BC_SQR(0, 7)         /* Mm^2 */
    .hword BC_SUB(0, 0, 6)      /* Mm^2 - Sp (avoids compact fe_add!) */
    .hword BC_SUB(0, 0, 6)      /* X3 = Mm^2 - 2*Sp */
    .hword BC_SUB(4, 6, 0)      /* Sp - X3 */
    .hword BC_MUL(4, 7, 4)      /* Mm*(Sp - X3) */
    .hword BC_SUB(1, 4, 1)      /* Y3 = Mm*(Sp - X3) - W*Y1 */
    .hword BC_END

#ifndef NEED_SL_MADD
/* Standard XYZZ Mixed Addition 8M+2S (0 fe_add! 2*Q->-Q-Q! 8 slots; 36 B!) */
    .balign 2
bc_madd:
    .hword BC_MUL(6, 4, 2)      /* U2 = x2*ZZ1 */
    .hword BC_MUL(7, 5, 3)      /* S2 = y2*ZZZ1 */
    .hword BC_SUB(6, 6, 0)      /* P = U2 - X1 */
    .hword BC_SUB(7, 7, 1)      /* R = S2 - Y1 */
    .hword BC_SQR(4, 6)         /* PP = P^2 */
    .hword BC_MUL(5, 6, 4)      /* PPP = P*PP */
    .hword BC_MUL(6, 0, 4)      /* Q = X1*PP */
    .hword BC_MUL(2, 2, 4)      /* ZZ3 = ZZ1*PP */
    .hword BC_MUL(3, 3, 5)      /* ZZZ3 = ZZZ1*PPP */
    .hword BC_SQR(0, 7)         /* R^2 */
    .hword BC_SUB(0, 0, 5)      /* R^2 - PPP */
    .hword BC_SUB(0, 0, 6)      /* - Q */
    .hword BC_SUB(0, 0, 6)      /* X3 = R^2 - PPP - 2*Q */
    .hword BC_SUB(4, 6, 0)      /* Q - X3 */
    .hword BC_MUL(4, 7, 4)      /* R*(Q - X3) */
    .hword BC_MUL(6, 1, 5)      /* Y1*PPP */
    .hword BC_SUB(1, 4, 6)      /* Y3 */
    .hword BC_END
#endif

#ifndef NO_BC_MMADD
/* Step-0 XYZZ Affine+Affine mmadd 4M+2S (0 fe_add! 8 slots; 28 B!) */
    .balign 2
bc_mmadd:
    .hword BC_SUB(6, 4, 0)      /* P = x2 - x1 */
    .hword BC_SUB(7, 5, 1)      /* R = y2 - y1 */
    .hword BC_SQR(2, 6)         /* ZZ3 = PP */
    .hword BC_MUL(3, 6, 2)      /* ZZZ3 = PPP */
    .hword BC_MUL(6, 0, 2)      /* Q = x1*PP */
    .hword BC_SQR(0, 7)         /* R^2 */
    .hword BC_SUB(0, 0, 3)      /* R^2 - PPP */
    .hword BC_SUB(0, 0, 6)      /* - Q */
    .hword BC_SUB(0, 0, 6)      /* X3 */
    .hword BC_SUB(4, 6, 0)      /* Q - X3 */
    .hword BC_MUL(4, 7, 4)      /* R*(Q - X3) */
    .hword BC_MUL(6, 1, 3)      /* y1*PPP */
    .hword BC_SUB(1, 4, 6)      /* Y3 */
    .hword BC_END
#endif

#ifdef NEED_PL1_A
/* 8-Slot Parallel Level-1 XYZZ Add — Partner A (C0, C2): 32 B total, 7-mul critical path! */
    .balign 2
bc_pl1_a1:
    .hword BC_MUL(6, 0, 4)      /* U1 = X1 * ZZ2 */
    .hword BC_MUL(0, 1, 5)      /* S1 = Y1 * ZZZ2 */
    .hword BC_END
bc_pl1_a2:
    .hword BC_SUB(7, 7, 6)      /* P = U2 - U1 */
    .hword BC_SQR(1, 7)         /* PP = P^2 */
    .hword BC_MUL(6, 6, 1)      /* Q = U1 * PP */
    .hword BC_MUL(7, 7, 1)      /* PPP = P * PP */
    .hword BC_END
bc_pl1_ax:
    .hword BC_SUB(4, 4, 7)      /* RR - PPP */
    .hword BC_SUB(4, 4, 6)      /* - Q */
    .hword BC_SUB(4, 4, 6)      /* X3 -> S4 */
    .hword BC_SUB(6, 6, 4)      /* Q - X3 -> S6 */
    .hword BC_END
bc_pl1_a3:
    .hword BC_MUL(3, 5, 7)      /* ZZZ3 = ZZZ12 * PPP */
    .hword BC_MUL(5, 0, 7)      /* T = S1 * PPP */
    .hword BC_END
#endif

#ifdef NEED_PL1_B
/* 8-Slot Parallel Level-1 XYZZ Add — Partner B (C1, C3): 22 B total, 7-mul critical path! */
    .balign 2
bc_pl1_b1:
    .hword BC_MUL(6, 0, 4)      /* U2 = X2 * ZZ1 */
    .hword BC_MUL(0, 1, 5)      /* S2 = Y2 * ZZZ1 */
    .hword BC_END
bc_pl1_b2:
    .hword BC_SUB(6, 0, 7)      /* R = S2 - S1 */
    .hword BC_SQR(7, 6)         /* RR = R^2 */
    .hword BC_MUL(4, 4, 2)      /* ZZ12 = ZZ1 * ZZ2 */
    .hword BC_MUL(5, 5, 3)      /* ZZZ12 = ZZZ1 * ZZZ2 */
    .hword BC_END
bc_pl1_b3:
    .hword BC_MUL(2, 4, 0)      /* ZZ3 = ZZ12 * PP */
    .hword BC_MUL(1, 6, 1)      /* W = R * (Q - X3) */
    .hword BC_END
#endif

#ifdef NEED_E8_C0
/* Compact E8 Root Merge C0 bytecodes (saves ~76 B vs inline calls!) */
    .balign 2
bc_e8_c0_p:
    .hword BC_SUB(7, 7, 6)      /* P = U2 - U1 */
    .hword BC_SQR(1, 7)         /* PP = P^2 */
    .hword BC_END
bc_e8_c0_q:
    .hword BC_MUL(6, 6, 1)      /* Q = U1 * PP */
    .hword BC_MUL(7, 7, 1)      /* PPP = P * PP */
    .hword BC_END
bc_e8_c0_x:
    .hword BC_SUB(0, 0, 7)      /* RR - PPP */
    .hword BC_SUB(0, 0, 6)      /* - Q */
    .hword BC_SUB(0, 0, 6)      /* - Q = X_add */
    .hword BC_END
#endif

#ifdef NEED_E8_C2
/* Compact E8 Root Merge C2 bytecode (saves ~36 B vs inline calls!) */
    .balign 2
bc_e8_c2_r:
    .hword BC_MUL(4, 4, 2)      /* ZZ12 = ZZ1 * ZZ2 */
    .hword BC_SUB(6, 6, 7)      /* R = S2 - S1 */
    .hword BC_SQR(6, 6)         /* RR = R^2 */
    .hword BC_END
#endif

#ifdef NEED_DBL_XZZ
/* 6-Slot X,ZZ-only XYZZ Doubling (3M+2S = 5 muls, 2*S->-S-S! Preserves S3 & S7!! P1=(0,1,2) -> (0,1); 26 B!) */
    .balign 2
bc_dbl_xzz:
    .hword BC_ADD(4, 1, 1)      /* U = 2*Y1 (S1 dead!) */
    .hword BC_SQR(5, 4)         /* V = U^2 */
    .hword BC_MUL(6, 0, 5)      /* S = X1*V */
    .hword BC_SUB(4, 0, 2)      /* X1 - ZZ1 */
    .hword BC_ADD(1, 0, 2)      /* X1 + ZZ1 -> S1 */
    .hword BC_MUL(4, 4, 1)      /* T = (X1-ZZ1)*(X1+ZZ1) */
    .hword BC_ADD(1, 4, 4)      /* 2*T -> S1 */
    .hword BC_ADD(4, 4, 1)      /* M = 3*T */
    .hword BC_SQR(0, 4)         /* M^2 */
    .hword BC_SUB(0, 0, 6)      /* M^2 - S */
    .hword BC_SUB(0, 0, 6)      /* X_dbl -> S0 (0..31) */
    .hword BC_MUL(1, 5, 2)      /* ZZ_dbl = V*ZZ1 -> S1 (32..63) */
    .hword BC_END
#endif

#ifdef NEED_PT_ADD
/* 8-Slot Full XYZZ Addition 12M+2S (0 fe_add! ZERO extra temp slots -> saves 64 B stack! 44 B!) */
    .balign 4
bc_xyzz_add:
    .hword BC_MUL(0, 0, 6)      /* U1 = X1*ZZ2 -> S0 */
    .hword BC_MUL(4, 4, 2)      /* U2 = X2*ZZ1 -> S4 */
    .hword BC_MUL(1, 1, 7)      /* S1 = Y1*ZZZ2 -> S1 */
    .hword BC_MUL(5, 5, 3)      /* S2 = Y2*ZZZ1 -> S5 */
    .hword BC_MUL(2, 2, 6)      /* ZZ12 = ZZ1*ZZ2 (S6 free!) */
    .hword BC_MUL(3, 3, 7)      /* ZZZ12 = ZZZ1*ZZZ2 (S7 free!) */
    .hword BC_SUB(4, 4, 0)      /* P = U2 - U1 */
    .hword BC_SUB(5, 5, 1)      /* R = S2 - S1 */
    .hword BC_SQR(6, 4)         /* PP = P^2 */
    .hword BC_MUL(7, 4, 6)      /* PPP = P*PP (S4 free!) */
    .hword BC_MUL(2, 2, 6)      /* ZZ3 = ZZ12*PP */
    .hword BC_MUL(3, 3, 7)      /* ZZZ3 = ZZZ12*PPP */
    .hword BC_MUL(6, 0, 6)      /* Q = U1*PP (S0 free!) */
    .hword BC_SQR(0, 5)         /* R^2 */
    .hword BC_SUB(0, 0, 7)      /* R^2 - PPP */
    .hword BC_SUB(0, 0, 6)      /* - Q */
    .hword BC_SUB(0, 0, 6)      /* X3 -> S0 */
    .hword BC_SUB(4, 6, 0)      /* Q - X3 */
    .hword BC_MUL(4, 5, 4)      /* R*(Q - X3) */
    .hword BC_MUL(1, 1, 7)      /* S1*PPP */
    .hword BC_SUB(1, 4, 1)      /* Y3 -> S1 */
    .hword BC_END
#endif
#else
/* Bedrock2 p256_point_double: P=(0,1,2) -> (0,1,2), scratch=(3,4,5) */
bc_dbl:
    .hword BC_ADD(3, 1, 1)
    .hword BC_SQR(4, 2)
    .hword BC_SQR(3, 3)
    .hword BC_MUL(2, 2, 1)
    .hword BC_ADD(2, 2, 2)
    .hword BC_ADD(5, 0, 4)
    .hword BC_SUB(4, 0, 4)
    .hword BC_ADD(1, 4, 4)
    .hword BC_ADD(4, 1, 4)
    .hword BC_SQR(1, 3)
    .hword BC_MUL(5, 5, 4)
    .hword BC_MUL(3, 3, 0)
    .hword BC_SQR(0, 5)
    .hword BC_ADD(4, 3, 3)
    .hword BC_SUB(0, 0, 4)
    .hword BC_SUB(3, 3, 0)
    .hword BC_MUL(3, 3, 5)
    .hword BC_HLV(1, 1)
    .hword BC_SUB(1, 3, 1)
    .hword BC_END

/* Bedrock2 p256_point_add_affine_nz_nz_neq: P=(0,1,2), Q_aff=(3,4) -> (0,1,2), scratch=(5,6) */
    .balign 2
bc_madd:
    .hword BC_SQR(5, 2)
    .hword BC_MUL(6, 3, 5)
    .hword BC_SUB(3, 6, 0)
    .hword BC_MUL(5, 2, 5)
    .hword BC_MUL(2, 3, 2)
    .hword BC_MUL(5, 5, 4)
    .hword BC_SUB(4, 5, 1)
bc_add_tail:
    .hword BC_SQR(5, 3)
    .hword BC_MUL(6, 5, 3)
    .hword BC_MUL(5, 0, 5)
    .hword BC_SQR(0, 4)
    .hword BC_SUB(0, 0, 6)
    .hword BC_SUB(0, 0, 5)
    .hword BC_SUB(0, 0, 5)
    .hword BC_SUB(3, 5, 0)
    .hword BC_MUL(5, 6, 1)
    .hword BC_MUL(3, 3, 4)
    .hword BC_SUB(1, 3, 5)
    .hword BC_END

#ifdef NEED_PL1_A
/* 8-Slot Parallel Level-1 XYZZ Add — Partner A (C0, C2): 32 B total, 7-mul critical path! */
    .balign 2
bc_pl1_a1:
    .hword BC_MUL(6, 0, 4)      /* U1 = X1 * ZZ2 */
    .hword BC_MUL(0, 1, 5)      /* S1 = Y1 * ZZZ2 */
    .hword BC_END
bc_pl1_a2:
    .hword BC_SUB(7, 7, 6)      /* P = U2 - U1 */
    .hword BC_SQR(1, 7)         /* PP = P^2 */
    .hword BC_MUL(6, 6, 1)      /* Q = U1 * PP */
    .hword BC_MUL(7, 7, 1)      /* PPP = P * PP */
    .hword BC_END
bc_pl1_ax:
    .hword BC_SUB(4, 4, 7)      /* RR - PPP */
    .hword BC_SUB(4, 4, 6)      /* - Q */
    .hword BC_SUB(4, 4, 6)      /* X3 -> S4 */
    .hword BC_SUB(6, 6, 4)      /* Q - X3 -> S6 */
    .hword BC_END
bc_pl1_a3:
    .hword BC_MUL(3, 5, 7)      /* ZZZ3 = ZZZ12 * PPP */
    .hword BC_MUL(5, 0, 7)      /* T = S1 * PPP */
    .hword BC_END
#endif

#ifdef NEED_PL1_B
/* 8-Slot Parallel Level-1 XYZZ Add — Partner B (C1, C3): 22 B total, 7-mul critical path! */
    .balign 2
bc_pl1_b1:
    .hword BC_MUL(6, 0, 4)      /* U2 = X2 * ZZ1 */
    .hword BC_MUL(0, 1, 5)      /* S2 = Y2 * ZZZ1 */
    .hword BC_END
bc_pl1_b2:
    .hword BC_SUB(6, 0, 7)      /* R = S2 - S1 */
    .hword BC_SQR(7, 6)         /* RR = R^2 */
    .hword BC_MUL(4, 4, 2)      /* ZZ12 = ZZ1 * ZZ2 */
    .hword BC_MUL(5, 5, 3)      /* ZZZ12 = ZZZ1 * ZZZ2 */
    .hword BC_END
bc_pl1_b3:
    .hword BC_MUL(2, 4, 0)      /* ZZ3 = ZZ12 * PP */
    .hword BC_MUL(1, 6, 1)      /* W = R * (Q - X3) */
    .hword BC_END
#endif

#ifdef NEED_E8_C0
/* Compact E8 Root Merge C0 bytecodes (saves ~76 B vs inline calls!) */
    .balign 2
bc_e8_c0_p:
    .hword BC_SUB(7, 7, 6)      /* P = U2 - U1 */
    .hword BC_SQR(1, 7)         /* PP = P^2 */
    .hword BC_END
bc_e8_c0_q:
    .hword BC_MUL(6, 6, 1)      /* Q = U1 * PP */
    .hword BC_MUL(7, 7, 1)      /* PPP = P * PP */
    .hword BC_END
bc_e8_c0_x:
    .hword BC_SUB(0, 0, 7)      /* RR - PPP */
    .hword BC_SUB(0, 0, 6)      /* - Q */
    .hword BC_SUB(0, 0, 6)      /* - Q = X_add */
    .hword BC_END
#endif

#ifdef NEED_E8_C2
/* Compact E8 Root Merge C2 bytecode (saves ~36 B vs inline calls!) */
    .balign 2
bc_e8_c2_r:
    .hword BC_MUL(4, 4, 2)      /* ZZ12 = ZZ1 * ZZ2 */
    .hword BC_SUB(6, 6, 7)      /* R = S2 - S1 */
    .hword BC_SQR(6, 6)         /* RR = R^2 */
    .hword BC_END
#endif

#ifdef NEED_DBL_XZZ
/* X,ZZ-only XYZZ Doubling (3M+2S = 5 muls! P1=(0,1,2) -> (X_dbl, ZZ_dbl) contiguous at (0,1); 26 B!) */
    .balign 2
bc_dbl_xzz:
    .hword BC_ADD(4, 1, 1)      /* U = 2*Y1 */
    .hword BC_SQR(5, 4)         /* V = U^2 */
    .hword BC_MUL(6, 0, 5)      /* S = X1*V */
    .hword BC_SUB(4, 0, 2)      /* X1 - ZZ1 */
    .hword BC_ADD(7, 0, 2)      /* X1 + ZZ1 */
    .hword BC_MUL(4, 4, 7)      /* T = (X1-ZZ1)*(X1+ZZ1) */
    .hword BC_ADD(7, 4, 4)      /* 2*T */
    .hword BC_ADD(4, 4, 7)      /* M = 3*T */
    .hword BC_SQR(0, 4)         /* M^2 */
    .hword BC_ADD(7, 6, 6)      /* 2*S */
    .hword BC_SUB(0, 0, 7)      /* X_dbl -> S0 (0..31) */
    .hword BC_MUL(1, 5, 2)      /* ZZ_dbl = V*ZZ1 -> S1 (32..63) */
    .hword BC_END
#endif

#ifdef NEED_PT_ADD
/* Bedrock2 p256_point_add_nz_nz_neq prefix: P=(0,1,2), Q=(3,4,5) -> call bc_add_tail! scratch=(6,7) */
    .balign 2
bc_ptadd_pre:
    .hword BC_SQR(6, 2)
    .hword BC_MUL(3, 3, 6)
    .hword BC_SQR(7, 5)
    .hword BC_MUL(0, 0, 7)
    .hword BC_SUB(3, 3, 0)
    .hword BC_MUL(6, 2, 6)
    .hword BC_MUL(2, 3, 2)
    .hword BC_MUL(2, 2, 5)
    .hword BC_MUL(4, 6, 4)
    .hword BC_MUL(5, 5, 7)
    .hword BC_MUL(1, 5, 1)
    .hword BC_SUB(4, 4, 1)
    .hword BC_END
#endif
#endif /* USE_XYZZ_7M2S */

    .text

#if !defined(USE_XYZZ_7M2S) || defined(NEED_INIT_R_MOD_P)
/* ============================================================================
 * Materialize R_mod_p = [1, 0, 0, -1, -1, -1, -2, 0] at 0(a0) (~24 B)
 * ============================================================================ */
    .balign 4
init_R_mod_p:
    .option rvc
    li      a3, 1
    sw      a3,  0(a0)
    li      a3, 0
    sw      a3,  4(a0)          /* 2B c.sw! */
    sw      a3,  8(a0)
    sw      a3, 28(a0)
    li      a3, -1
    sw      a3, 12(a0)
    sw      a3, 16(a0)
    sw      a3, 20(a0)
    li      a3, -2
    sw      a3, 24(a0)
    ret
#endif

#ifdef NEED_INIT_E0_XYZZ
/* ============================================================================
 * Inline sparse synthesis of e0_xyzz = 2^{-344} mod P256_P (0 B .rodata, ~36 B code!)
 *   Limbs: [0x1ff, 0x500, -0x500, 0x400, 0x100, -0x400, 0x500, -0x201]
 *   Preserves a0! 0 BUG2 (sw a3, 20(a0) is 2B c.sw)!
 * ============================================================================ */
    .balign 4
init_e0_xyzz:
    .option rvc
    li      a3, 0x1ff
    sw      a3,  0(a0)
    li      a4, 0x500
    sw      a4,  4(a0)
    sw      a4, 24(a0)
    li      a3, -0x500
    sw      a3,  8(a0)
    li      a3, 0x400
    sw      a3, 12(a0)
    li      a3, 0x100
    sw      a3, 16(a0)
    li      a3, -0x400
    sw      a3, 20(a0)          /* 2B c.sw avoids BUG2! */
    li      a3, -0x201
    sw      a3, 28(a0)
    ret
#endif

/* ============================================================================
 * Compact 1x-Looped SWAR divsteps_n (~216 B, saves 208 B vs 5x-unrolled!)
 *   Inputs:  a0 = m (-delta - 1/2), a1 = f0, a2 = g0 (always 30 = 15+15 steps)
 *   Outputs: a0 = m', s0 = u, s1 = v, t0 = q, t1 = r. Stack: 16 B.
 * ============================================================================ */
#if defined(NEED_DIVSTEPS_1X) || defined(NEED_DIVSTEPS_2X) || defined(NEED_DIVSTEPS_3X)
/* Optimized 0-mis32 SWAR divsteps_n (uses E2 s1<->gp swap: 56B step; 1x=160B, 2x=216B, 3x=272B!) */
.macro DS_SWAR_STEP
    .option norvc
    slli    a3, a2, 31
    srai    a4, a0, 31
    .option rvc
    srai    a3, a3, 31
    and     a4, a4, a3
    xor     a0, a0, a4
    addi    a0, a0, -1
    .option norvc
    and     a5, s0, a3
    .option rvc
    and     a3, a3, a1
    xor     a3, a3, a4
    sub     a3, a3, a4
    xor     a5, a5, a4
    .option norvc
    xor     s1, a1, a2
    .option rvc
    and     s1, s1, a4
    xor     a1, a1, s1
    add     a2, a2, a3
    srai    a2, a2, 1
    .option norvc
    sub     a5, a5, a4
    xor     a3, s0, gp
    .option rvc
    and     a3, a3, a4
    xor     s0, s0, a3
    add     gp, gp, a5
    slli    s0, s0, 1
.endm

    .balign 4
divsteps_swar_15:
    .option rvc
    li      s0, 1
    lui     gp, 16
#ifdef NEED_DIVSTEPS_3X
    li      tp, 5
    .balign 4
.Lds1_loop:
    DS_SWAR_STEP
    DS_SWAR_STEP
    DS_SWAR_STEP
#elif defined(NEED_DIVSTEPS_2X)
    /* 15 = 1 + 7*2 (mid-exit 2x loop -> ONLY +56 B, saves ~2,500 cyc/SafeGCD!) */
    li      tp, 8
    .balign 4
.Lds1_loop:
    DS_SWAR_STEP
    .option norvc
    addi    tp, tp, -1
    beqz    tp, .Lds1_done
    DS_SWAR_STEP
    .option rvc
    j       .Lds1_loop
.Lds1_done:
#else
    li      tp, 15
    .balign 4
.Lds1_loop:
    DS_SWAR_STEP
#endif
#ifndef NEED_DIVSTEPS_2X
    .option norvc
    addi    tp, tp, -1
    .option rvc
    bnez    tp, .Lds1_loop
#endif

    lui     a5, 0x60000
    lui     a4, 6
    add     a3, s0, a4
    slli    a3, a3, 16
    srli    a3, a3, 16
    sub     a3, a3, a4
    sub     s0, s0, a3
    add     s0, s0, a5
    srli    s0, s0, 16
    sub     s0, s0, a4
    mv      a5, gp
    slli    a5, a5, 16
    srai    a5, a5, 16
    sub     s1, gp, a5
    srai    s1, s1, 16
    ret

    .balign 4
divsteps_n:
    .option rvc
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
#endif

/* ============================================================================
 * Fast 123-cyc sg_limb0: out[0] = ((s0*f + s1*g) >> 30)[0] -> a3
 *   Preserves a1, a2, s0, s1!
 * ============================================================================ */
#ifdef NEED_BLEP001_SG_FG
/* ============================================================================
 * BLEP-001 0-Errata, 0-mis32 sg_limb0 + shrinking-limb sg_update_fg
 *   Replaces `srli ..., 30` (phantom-x30 rs2==30!) with paired 2B `c.srli 16; c.srli 14`
 *   (0 C-BUG2, 0 PHANTOM-X30, -4 B smaller than E2's sg_update_fg, 0 mis32!).
 * ============================================================================ */
    .balign 4
sg_limb0:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    add     gp, gp, tp          /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B (0) */
    .option rvc
    srli    a5, a5, 16          /* 2B (0->2) BLEP-001 safe (shamt=16) */
    srli    a5, a5, 14          /* 2B (2->0) BLEP-001 safe (shamt=14) */
    add     gp, gp, a3          /* 2B (0->2) */
    lw      a3, 4(a1)           /* 2B (2->0) */
    .option norvc
    mul     a3, s0, a3          /* 4B (0) */
    .option rvc
    lw      a4, 4(a2)           /* 2B (0->2) */
    add     a3, a3, gp          /* 2B (2->0) */
    .option norvc
    mul     a4, s1, a4          /* 4B (0) */
    .option rvc
    add     a3, a3, a4          /* 2B (0->2) */
    slli    a3, a3, 2           /* 2B (2->0) */
    or      a3, a3, a5          /* 2B (0->2) */
    ret                         /* 2B (2->0) */

    .balign 4
sg_update_fg:
    .option rvc
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     t2, s0, a3          /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
    .option rvc
    add     t2, t2, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    sltu    a3, t2, a3          /* 4B (0) */
    .option rvc
    addi    a2, a2, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    .option norvc
    add     t0, gp, tp          /* 4B (0) */
    add     t0, t0, a3          /* 4B (0) */
    .option rvc
.Lfg_loop:
    lw      a3, 0(a1)           /* 2B (0->2) */
    lw      a4, 0(a2)           /* 2B (2->0) */
    .option norvc
    mul     a5, s0, a3          /* 4B (0) */
    beqz    t1, .Lfg_last_h     /* 4B (0) */
    mulhsu  gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulhsu  tp, s1, a4          /* 4B (0) */
.Lfg_join:
    .option rvc
    add     a5, a5, a3          /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    .option norvc
    sltu    a3, a5, a3          /* 4B (0) */
    .option rvc
    add     a5, a5, t0          /* 2B (0->2) */
    addi    a2, a2, 4           /* 2B (2->0) */
    .option norvc
    sltu    a4, a5, t0          /* 4B (0) */
    srai    t0, t0, 31          /* 4B (0) */
    .option rvc
    add     gp, gp, tp          /* 2B (0->2) */
    add     t0, t0, gp          /* 2B (2->0) */
    add     t0, t0, a3          /* 2B (0->2) */
    add     t0, t0, a4          /* 2B (2->0) */
    mv      a3, t2              /* 2B (0->2) */
    srli    a3, a3, 16          /* 2B (2->0) BLEP-001 safe */
    srli    a3, a3, 14          /* 2B (0->2) BLEP-001 safe */
    mv      a4, a5              /* 2B (2->0) */
    slli    a4, a4, 2           /* 2B (0->2) */
    or      a3, a3, a4          /* 2B (2->0) */
    sw      a3, 0(a0)           /* 2B (0->2) */
    mv      t2, a5              /* 2B (2->0) */
    addi    a0, a0, 4           /* 2B (0->2) */
    addi    t1, t1, -1          /* 2B (2->0) */
    .option norvc
    bgez    t1, .Lfg_loop       /* 4B (0) */

    .option rvc
    mv      a5, t2              /* 2B (0->2) */
    srli    a5, a5, 16          /* 2B (2->0) BLEP-001 safe */
    srli    a5, a5, 14          /* 2B (0->2) BLEP-001 safe */
    slli    t0, t0, 2           /* 2B (2->0) */
    .option norvc
    or      a5, a5, t0          /* 4B (0) */
    .option rvc
    sw      a5, 0(a0)           /* 2B (0->2) */
    ret                         /* 2B (2->0) */
    .balign 4
.Lfg_last_h:
    .option norvc
    mulh    gp, s0, a3          /* 4B (0) */
    mul     a3, s1, a4          /* 4B (0) */
    mulh    tp, s1, a4          /* 4B (0) */
    j       .Lfg_join           /* 4B (0) */
#endif

#ifdef NEED_SG_LIMB0
    .balign 4
sg_limb0:
    .option rvc
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    sltu    a3, a5, a3
    add     gp, gp, tp
    add     gp, gp, a3
    srli    a5, a5, 30
    lw      a3, 4(a1)
    lw      a4, 4(a2)
    mul     a3, s0, a3
    mul     a4, s1, a4
    add     a3, a3, a4
    add     a3, a3, gp
    slli    a3, a3, 2
    or      a3, a3, a5
    ret
#endif

/* ============================================================================
 * Materialize P256_P (9w) / P256_N (9w)
 * ============================================================================ */
#ifdef NEED_INIT_P_9
    .balign 4
init_p_9:
    .option rvc
    li      a3, -1
    sw      a3,  0(a0)
    sw      a3,  4(a0)
    sw      a3,  8(a0)
    sw      zero, 12(a0)
    sw      zero, 16(a0)
    sw      zero, 20(a0)
    li      a4, 1
    sw      a4, 24(a0)
    sw      a3, 28(a0)
    sw      zero, 32(a0)
    ret
#endif

#ifdef NEED_INIT_N_9
    .balign 4
init_n_9:
    .option rvc
    LA_RO   a1, const_N
    li      a2, 8
1:
    lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    sw      zero, 0(a0)
    ret
#endif

/* ============================================================================
 * Compact Mod-N Suite for Core 2 (shares const_N in .rodata! Total ~420 B!)
 *   - csub_n(a0=val, a1=carry_0_1): in-place CT reduction mod N. Preserves a0!
 *   - cneg_n(a0=val, a1=mask): in-place CT negate mod N (val in [1, N-1]). Preserves a0!
 *   - add_mod_n(a0=out, a1=x, a2=y): out = (x + y) mod N. Preserves a0!
 *   - fe_mul_mod_n(a0=out, a1=a, a2=b): Montgomery mul mod N, 48 B stack! Preserves a0!
 * ============================================================================ */
#ifdef NEED_MOD_N_C2
/* Helper sub8_buf(a0=dst, a1=A, a2=B) -> t0 = borrow in {0, 1} */
    .balign 4
sub8_buf:
    .option rvc
    li      t0, 0
    li      a5, 8
1:
    lw      a3, 0(a1)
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
    ret

/* Helper csel8(a0=dst_A, a1=cand_B, t0=keep_A_mask): dst = (keep_A ? dst : cand) */
    .balign 4
csel8:
    .option rvc
    li      a5, 8
1:
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    xor     a3, a3, a4
    and     a3, a3, t0
    xor     a3, a4, a3
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    ret

    .balign 4
csub_n0:
    li      a1, 0
csub_n:
    .option rvc
    addi    sp, sp, -48
    sw      ra, 32(sp)
    sw      a0, 36(sp)
    sw      a1, 40(sp)
    mv      a1, a0              /* A = val */
    mv      a0, sp              /* dst = cand */
    LA_RO   a2, const_N
    jal     ra, sub8_buf        /* t0 = borrow */
    lw      a4, 40(sp)          /* carry_in */
    sub     t0, a4, t0          /* >= 0 iff val >= N */
    srai    t0, t0, 31          /* -1 keep val, 0 use cand */
.Lcsn_fin:
    lw      a0, 36(sp)
    mv      a1, sp
    jal     ra, csel8
    lw      ra, 32(sp)
    lw      a0, 36(sp)
    addi    sp, sp, 48
    ret

    .balign 4
cneg_n:
    .option rvc
    addi    sp, sp, -48
    sw      ra, 32(sp)
    sw      a0, 36(sp)
    sw      a1, 40(sp)          /* neg_mask */
    mv      a2, a0              /* B = val */
    mv      a0, sp              /* dst = N - val */
    LA_RO   a1, const_N
    jal     ra, sub8_buf
    lw      t0, 40(sp)
    not     t0, t0              /* keep val if neg_mask == 0 */
    j       .Lcsn_fin

    .balign 4
add_mod_n:
    .option rvc
    mv      t2, a0
    li      t0, 0
    li      a5, 8
1:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    add     a4, a4, t0
    sltu    s0, a4, t0
    add     a3, a3, a4
    sltu    t0, a3, a4
    add     t0, t0, s0
    sw      a3, 0(t2)
    addi    a1, a1, 4
    addi    a2, a2, 4
    addi    t2, t2, 4
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a1, t0
    j       csub_n

/* Shared MAC loop for CIOS mod N: dst[j] = src_T[j] + s0*B[j] + t0 (x27 limbs) */
    .balign 4
mn2_mac_loop:
    .option rvc
#ifdef NEED_FAST_MUL_MOD_N
    /* Compact mid-exit 2x-unrolled MAC step (ONLY +36 B vs 1x, handles both x27=8 and x27=7!) */
.Lmn2_2x:
    lw      a3, 0(a2)
    mul     a4, s0, a3
    mulhu   a5, s0, a3
    lw      gp, 0(s1)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 0(a0)
    add     t0, a5, tp
    add     t0, t0, a3
    addi    x27, x27, -1
    beqz    x27, .Lmn2_ret
    lw      a3, 4(a2)
    mul     a4, s0, a3
    mulhu   a5, s0, a3
    lw      gp, 4(s1)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 4(a0)
    add     t0, a5, tp
    add     t0, t0, a3
    addi    a0, a0, 8
    addi    s1, s1, 8
    addi    a2, a2, 8
    addi    x27, x27, -1
    bnez    x27, .Lmn2_2x
.Lmn2_ret:
    ret
#else
    lw      a3, 0(a2)
    mul     a4, s0, a3
    mulhu   a5, s0, a3
    lw      gp, 0(s1)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 0(a0)
    add     t0, a5, tp
    add     t0, t0, a3
    addi    a0, a0, 4
    addi    s1, s1, 4
    addi    a2, a2, 4
    addi    x27, x27, -1
    bnez    x27, mn2_mac_loop
    ret
#endif

/* Compact CIOS fe_mul_mod_n(a0=out, a1=a, a2=b) using const_N (48 B stack -> tail-calls csub_n!) */
    .balign 4
fe_mul_mod_n:
    .option rvc
    addi    sp, sp, -48
    sw      ra, 36(sp)
    sw      a0, 40(sp)
    sw      a2, 44(sp)
    mv      a0, sp
    li      a5, 9
1:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a5, a5, -1
    bnez    a5, 1b

    li      x26, 8
.Lmn2_outer:
    lw      s0, 0(a1)           /* a[i] */
    lw      a2, 44(sp)          /* b ptr */
    mv      a0, sp
    mv      s1, sp
    li      t0, 0
    li      x27, 8
    jal     ra, mn2_mac_loop

    lw      gp, 32(sp)
    add     gp, gp, t0
    sltu    t2, gp, t0          /* T[9] */
    sw      gp, 32(sp)
    lw      a3, 0(sp)
    lui     a4, 0xee00c
    addi    a4, a4, -0x3b1      /* n0inv = 0xee00bc4f */
    mul     s0, a3, a4          /* m = T[0]*n0inv */

    LA_RO   a2, const_N
    lw      a3, 0(a2)
    mul     a4, s0, a3
    mulhu   t0, s0, a3
    lw      gp, 0(sp)
    add     gp, gp, a4
    sltu    tp, gp, a4
    add     t0, t0, tp
    mv      a0, sp
    addi    s1, sp, 4
    addi    a2, a2, 4
    li      x27, 7
    jal     ra, mn2_mac_loop

    lw      gp, 32(sp)
    add     gp, gp, t0
    sltu    a3, gp, t0
    sw      gp, 28(sp)
    add     t2, t2, a3
    sw      t2, 32(sp)
    addi    a1, a1, 4
    addi    x26, x26, -1
    bnez    x26, .Lmn2_outer

    /* Copy T[0..7] -> out, free 48B frame, then TAIL-CALL csub_n(out, T[8])! */
    lw      a0, 40(sp)
    mv      a1, sp
    li      a5, 8
1:
    lw      a3, 0(a1)
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a5, a5, -1
    bnez    a5, 1b

    lw      ra, 36(sp)
    lw      a0, 40(sp)
    lw      a1, 32(sp)
    addi    sp, sp, 48
    j       csub_n
#endif

/* ============================================================================
 * Direct-FIFO Subroutine Generators (sw/lw x16..x19: 9.44 cyc/word, 14 B each!)
 * ============================================================================ */
.macro DEF_FIFO_POP name, reg
    .balign 2
\name\()_8:
    li      a2, 8
\name\()_n:
    sw      \reg, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, \name\()_n
    ret
.endm

.macro DEF_FIFO_PUSH name, reg
    .balign 2
\name\()_8:
    li      a2, 8
\name\()_n:
    lw      \reg, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, \name\()_n
    ret
.endm

/* ============================================================================
 * 4-Core Signed 2x4 Comb Driver (d = 8, 64-bit slice at w0_off(sp), w0_off+4(sp))
 *   Uses slots 0..6 at 0..223(sp), loop var j at j_off(sp).
 *   Factored comb4c_lut_madd saves ~90 B per core!
 * ============================================================================ */
#ifdef NEED_COMB_4C
    .balign 4
comb4c_extract:
    /* a0 = w0, a1 = w1, a2 = j_eff (0..7 for lo, 8..15 for hi) -> a2 = idx (0..7), t2 = neg_mask */
    .option rvc
    srl     a3, a0, a2
    srli    a4, a3, 16
    andi    a3, a3, 1
    andi    a4, a4, 1
    slli    a4, a4, 1
    or      a3, a3, a4
    srl     a4, a1, a2
    srli    a5, a4, 16
    andi    a4, a4, 1
    slli    a4, a4, 2
    or      a2, a3, a4
    andi    a5, a5, 1
    addi    a5, a5, -1
    xor     a2, a2, a5
    andi    a2, a2, 7
    mv      t2, a5
    ret

/* comb4c_madd_step(a0=w0, a1=w1, a2=j_eff): lookup -> caller Q slot, falls through to sl_xyzz_madd or run_bc! */
    .balign 4
#ifdef NEED_SL_MADD
comb4c_madd_step:
    .option rvc
    addi    sp, sp, -8
    sw      ra, 0(sp)
    sw      a2, 4(sp)
    jal     ra, comb4c_extract
    LA_RO   a1, tbl_lo
    lw      a3, 4(sp)
    andi    a3, a3, 8
    slli    a3, a3, 6
    add     a1, a1, a3
    addi    a0, sp, 136         /* caller sp + 128 (XYZZ S4..S5) */
    jal     ra, lut8_cneg
sl_xyzz_madd:
    SL_XYZZ_MADD_BODY
#else
#ifdef USE_XYZZ_7M2S
comb4c_mmadd_step:
    addi    a3, zero, %lo(bc_mmadd)
    j       comb4c_bc_step
#endif
comb4c_madd_step:
    addi    a3, zero, %lo(bc_madd)
comb4c_bc_step:
    .option rvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a2, 4(sp)
    sw      a3, 8(sp)
    jal     ra, comb4c_extract
    LA_RO   a1, tbl_lo
    lw      a3, 4(sp)
    andi    a3, a3, 8
    slli    a3, a3, 6
    add     a1, a1, a3
#ifdef USE_XYZZ_7M2S
    addi    a0, sp, 144         /* caller sp + 128 (XYZZ S4..S5) */
#else
    addi    a0, sp, 112         /* caller sp + 96 (Jac S3..S4) */
#endif
    jal     ra, lut8_cneg
    lw      ra, 0(sp)
    lw      a0, 8(sp)
    addi    sp, sp, 16
    j       run_bc
#endif

.macro COMB_RUN_4C w0_off, j_off
#ifdef USE_XYZZ_7M2S
    /* Step 0 (j = 7): P1 = hi(7) -> S0..S1, P2 = lo(7) -> S4..S5, mmadd -> XYZZ S0..S3 (4M+2S!) */
    lw      a0, \w0_off(sp)
    lw      a1, (\w0_off+4)(sp)
    li      a2, 15
    jal     ra, comb4c_extract
    mv      a0, sp
    LA_RO   a1, tbl_hi
    jal     ra, lut8_cneg

    lw      a0, \w0_off(sp)
    lw      a1, (\w0_off+4)(sp)
    li      a2, 7
#ifdef NEED_SL_MADD
    jal     ra, comb4c_extract
    addi    a0, sp, 128
    LA_RO   a1, tbl_lo
    jal     ra, lut8_cneg
    CALL_BC bc_mmadd
#else
    jal     ra, comb4c_mmadd_step
#endif

    li      a3, 6
    sw      a3, \j_off(sp)
.Lc4_loop:
    CALL_BC bc_dbl

    lw      a0, \w0_off(sp)
    lw      a1, (\w0_off+4)(sp)
    lw      a2, \j_off(sp)
    addi    a2, a2, 8
    jal     ra, comb4c_madd_step

    lw      a0, \w0_off(sp)
    lw      a1, (\w0_off+4)(sp)
    lw      a2, \j_off(sp)
    jal     ra, comb4c_madd_step

    lw      a3, \j_off(sp)
    addi    a3, a3, -1
    sw      a3, \j_off(sp)
    bgez    a3, .Lc4_loop
#else
    /* j = 7 init: acc = (hi(7), R_mod_p) -> slots 0,1,2 */
    lw      a0, \w0_off(sp)
    lw      a1, (\w0_off+4)(sp)
    li      a2, 15
    jal     ra, comb4c_extract
    mv      a0, sp
    lui     a1, %hi(tbl_hi)
    addi    a1, a1, %lo(tbl_hi)
    jal     ra, lut8_cneg
    addi    a0, sp, 64
    jal     ra, init_R_mod_p

    li      a3, 7
    sw      a3, \j_off(sp)
    j       .Lc4_lo
.Lc4_loop:
    lui     a0, %hi(bc_dbl)
    addi    a0, a0, %lo(bc_dbl)
    jal     ra, run_bc

    lw      a0, \w0_off(sp)
    lw      a1, (\w0_off+4)(sp)
    lw      a2, \j_off(sp)
    addi    a2, a2, 8
    jal     ra, comb4c_madd_step
.Lc4_lo:
    lw      a0, \w0_off(sp)
    lw      a1, (\w0_off+4)(sp)
    lw      a2, \j_off(sp)
    jal     ra, comb4c_madd_step

    lw      a3, \j_off(sp)
    addi    a3, a3, -1
    sw      a3, \j_off(sp)
    bgez    a3, .Lc4_loop
#endif
.endm
#endif

/* ============================================================================
 * 3-Core Signed 2x4 Comb Driver (d = 11 or 10, 3-word slice at s_off(sp))
 * ============================================================================ */
#ifdef NEED_COMB_3C
#ifndef HAVE_COMB_EXTRACT
#define HAVE_COMB_EXTRACT
    .balign 4
comb3c_extract:
    /* a0 = slice_ptr, a1 = bit_pos, a2 = stride S -> a2 = idx (0..7), t2 = neg_mask */
    .option rvc
    li      s0, 0
    li      s1, 4
    add     a3, a2, a2
    add     a3, a3, a2
    add     a1, a1, a3
1:
    srli    a3, a1, 5
    slli    a3, a3, 2
    add     a3, a3, a0
    lw      a4, 0(a3)
    srl     a4, a4, a1
    andi    a4, a4, 1
    slli    s0, s0, 1
    or      s0, s0, a4
    sub     a1, a1, a2
    addi    s1, s1, -1
    bnez    s1, 1b
    srli    a5, s0, 3
    addi    a5, a5, -1
    xor     a2, s0, a5
    andi    a2, a2, 7
    mv      t2, a5
    ret
#endif

/* comb3c_madd_step / comb3c_mmadd_step(a0=slice_ptr, a1=bit_pos, a2=2*d, t0=tbl_off_0_512) */
    .balign 4
#ifdef NEED_SL_MADD
comb3c_madd_step:
    .option rvc
    addi    sp, sp, -8
    sw      ra, 0(sp)
    jal     ra, comb3c_extract  /* preserves t0! */
    LA_RO   a1, tbl_lo
    add     a1, a1, t0
    addi    a0, sp, 136         /* caller sp + 128 (XYZZ S4..S5) */
    jal     ra, lut8_cneg
sl_xyzz_madd:
    SL_XYZZ_MADD_BODY
#else
#ifdef USE_XYZZ_7M2S
comb3c_mmadd_step:
    addi    a3, zero, %lo(bc_mmadd)
    j       comb3c_bc_step
#endif
comb3c_madd_step:
    addi    a3, zero, %lo(bc_madd)
comb3c_bc_step:
    .option rvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      a3, 8(sp)
    jal     ra, comb3c_extract  /* preserves t0! */
    LA_RO   a1, tbl_lo
    add     a1, a1, t0
#ifdef USE_XYZZ_7M2S
    addi    a0, sp, 144         /* caller sp + 128 (XYZZ S4..S5) */
#else
    addi    a0, sp, 112         /* caller sp + 96 (Jac S3..S4) */
#endif
    jal     ra, lut8_cneg
    lw      ra, 0(sp)
    lw      a0, 8(sp)
    addi    sp, sp, 16
    j       run_bc
#endif

.macro COMB_RUN_3C d_val, s_off, j_off
#ifdef USE_XYZZ_7M2S
    /* Step 0 (j = d-1): P1 = hi(d-1) -> S0..S1, P2 = lo(d-1) -> S4..S5, mmadd -> XYZZ S0..S3 (4M+2S!) */
    addi    a0, sp, \s_off
    li      a1, (2 * \d_val - 1)
    li      a2, (2 * \d_val)
    jal     ra, comb3c_extract
    mv      a0, sp
    LA_RO   a1, tbl_hi
    jal     ra, lut8_cneg

    addi    a0, sp, \s_off
    li      a1, (\d_val - 1)
    li      a2, (2 * \d_val)
#ifdef NEED_SL_MADD
    jal     ra, comb3c_extract
    addi    a0, sp, 128
    LA_RO   a1, tbl_lo
    jal     ra, lut8_cneg
    CALL_BC bc_mmadd
#else
    li      t0, 0
    jal     ra, comb3c_mmadd_step
#endif

    li      a3, (\d_val - 2)
    sw      a3, \j_off(sp)
.Lc3_loop:
    CALL_BC bc_dbl

    addi    a0, sp, \s_off
    lw      a1, \j_off(sp)
    addi    a1, a1, \d_val
    li      a2, (2 * \d_val)
    li      t0, 512
    jal     ra, comb3c_madd_step

    addi    a0, sp, \s_off
    lw      a1, \j_off(sp)
    li      a2, (2 * \d_val)
    li      t0, 0
    jal     ra, comb3c_madd_step

    lw      a3, \j_off(sp)
    addi    a3, a3, -1
    sw      a3, \j_off(sp)
    bgez    a3, .Lc3_loop
#else
    addi    a0, sp, \s_off
    li      a1, (2 * \d_val - 1)
    li      a2, (2 * \d_val)
    jal     ra, comb3c_extract
    mv      a0, sp
    lui     a1, %hi(tbl_hi)
    addi    a1, a1, %lo(tbl_hi)
    jal     ra, lut8_cneg
    addi    a0, sp, 64
    jal     ra, init_R_mod_p

    li      a3, (\d_val - 1)
    sw      a3, \j_off(sp)
    j       .Lc3_lo
.Lc3_loop:
    lui     a0, %hi(bc_dbl)
    addi    a0, a0, %lo(bc_dbl)
    jal     ra, run_bc

    addi    a0, sp, \s_off
    lw      a1, \j_off(sp)
    addi    a1, a1, \d_val
    li      a2, (2 * \d_val)
    li      t0, 512
    jal     ra, comb3c_madd_step
.Lc3_lo:
    addi    a0, sp, \s_off
    lw      a1, \j_off(sp)
    li      a2, (2 * \d_val)
    li      t0, 0
    jal     ra, comb3c_madd_step

    lw      a3, \j_off(sp)
    addi    a3, a3, -1
    sw      a3, \j_off(sp)
    bgez    a3, .Lc3_loop
#endif
.endm
#endif /* NEED_COMB_3C */

/* ============================================================================
 * 3x4 Unequal-Depth Signed Comb Driver (1,536 B: tbl_t0, tbl_t1, tbl_t2, stride S = d0+d1+d2)
 *   Supports d0==d1, d2=d0-1 (e.g. (8,8,7)=92b, (6,6,5)=68b -> Step 0 mmadd)
 *   AND d0>d1==d2=d0-1 (e.g. (6,5,5)=64b -> Step 0 init_R_mod_p, NO bc_mmadd needed!).
 * ============================================================================ */
#ifdef NEED_COMB_3X4
#ifndef HAVE_COMB_EXTRACT
#define HAVE_COMB_EXTRACT
    .balign 4
comb3c_extract:
    .option rvc
    li      s0, 0
    li      s1, 4
    add     a3, a2, a2
    add     a3, a3, a2
    add     a1, a1, a3
1:
    srli    a3, a1, 5
    slli    a3, a3, 2
    add     a3, a3, a0
    lw      a4, 0(a3)
    srl     a4, a4, a1
    andi    a4, a4, 1
    slli    s0, s0, 1
    or      s0, s0, a4
    sub     a1, a1, a2
    addi    s1, s1, -1
    bnez    s1, 1b
    srli    a5, s0, 3
    addi    a5, a5, -1
    xor     a2, s0, a5
    andi    a2, a2, 7
    mv      t2, a5
    ret
#endif

/* comb3x4_madd_step(a0=slice_ptr, a1=bit_pos, a2=S, t0=tbl_off_0_512_1024): lookup -> 128(sp) + madd! */
    .balign 4
comb3x4_madd_step:
    .option rvc
    addi    sp, sp, -16
    sw      ra, 0(sp)
    sw      t0, 4(sp)
    jal     ra, comb3c_extract
    lui     a1, %hi(tbl_t0)
    addi    a1, a1, %lo(tbl_t0)
    lw      a3, 4(sp)
    add     a1, a1, a3
    addi    a0, sp, 144         /* caller sp + 128 (XYZZ S4..S5) */
    jal     ra, lut8_cneg
    lw      ra, 0(sp)
    addi    sp, sp, 16
#ifdef NEED_SL_MADD
    j       sl_xyzz_madd
#else
    lui     a0, %hi(bc_madd)
    addi    a0, a0, %lo(bc_madd)
    j       run_bc
#endif

.macro COMB_RUN_3X4 d0, d1, d2, s_off, j_off
    .equ _C3X4_S, (\d0 + \d1 + \d2)
    .if \d2 == \d0
    /* Step 0 (j = d0-1): all 3 tables active! mmadd(t2, t1) then madd(t0)! */
    addi    a0, sp, \s_off
    li      a1, (\d0 + \d1 + \d0 - 1)
    li      a2, _C3X4_S
    jal     ra, comb3c_extract
    mv      a0, sp
    lui     a1, %hi(tbl_t2)
    addi    a1, a1, %lo(tbl_t2)
    jal     ra, lut8_cneg

    addi    a0, sp, \s_off
    li      a1, (\d0 + \d0 - 1)
    li      a2, _C3X4_S
    jal     ra, comb3c_extract
    addi    a0, sp, 128
    lui     a1, %hi(tbl_t1)
    addi    a1, a1, %lo(tbl_t1)
    jal     ra, lut8_cneg

    lui     a0, %hi(bc_mmadd)
    addi    a0, a0, %lo(bc_mmadd)
    jal     ra, run_bc

    addi    a0, sp, \s_off
    li      a1, (\d0 - 1)
    li      a2, _C3X4_S
    li      t0, 0
    jal     ra, comb3x4_madd_step
    .elseif \d0 == \d1
    /* Step 0 (j = d0-1): P1 = t1(d0 + d0-1) -> S0..S1, P2 = t0(d0-1) -> S4..S5, mmadd! */
    addi    a0, sp, \s_off
    li      a1, (\d0 + \d0 - 1)
    li      a2, _C3X4_S
    jal     ra, comb3c_extract
    mv      a0, sp
    lui     a1, %hi(tbl_t1)
    addi    a1, a1, %lo(tbl_t1)
    jal     ra, lut8_cneg

    addi    a0, sp, \s_off
    li      a1, (\d0 - 1)
    li      a2, _C3X4_S
    jal     ra, comb3c_extract
    addi    a0, sp, 128
    lui     a1, %hi(tbl_t0)
    addi    a1, a1, %lo(tbl_t0)
    jal     ra, lut8_cneg

    lui     a0, %hi(bc_mmadd)
    addi    a0, a0, %lo(bc_mmadd)
    jal     ra, run_bc
    .else
    /* Step 0 (j = d0-1): P1 = t0(d0-1) -> S0..S1, ZZ = R_mod_p (S2), ZZZ = R_mod_p (S3)! */
    addi    a0, sp, \s_off
    li      a1, (\d0 - 1)
    li      a2, _C3X4_S
    jal     ra, comb3c_extract
    mv      a0, sp
    lui     a1, %hi(tbl_t0)
    addi    a1, a1, %lo(tbl_t0)
    jal     ra, lut8_cneg
    addi    a0, sp, 64
    jal     ra, init_R_mod_p
    addi    a0, sp, 96
    jal     ra, init_R_mod_p
    .endif

    li      a3, (\d0 - 2)
    sw      a3, \j_off(sp)
.Lc3x4_loop:
    lui     a0, %hi(bc_dbl)
    addi    a0, a0, %lo(bc_dbl)
    jal     ra, run_bc

    /* Order t2 -> t1 -> t0 (strictly descending 2-adic valuation: exception-free!) */
    addi    a0, sp, \s_off
    lw      a1, \j_off(sp)
    addi    a1, a1, (\d0 + \d1)
    li      a2, _C3X4_S
    li      t0, 1024
    jal     ra, comb3x4_madd_step

    addi    a0, sp, \s_off
    lw      a1, \j_off(sp)
    addi    a1, a1, \d0
    li      a2, _C3X4_S
    li      t0, 512
    jal     ra, comb3x4_madd_step

    addi    a0, sp, \s_off
    lw      a1, \j_off(sp)
    li      a2, _C3X4_S
    li      t0, 0
    jal     ra, comb3x4_madd_step

    lw      a3, \j_off(sp)
    addi    a3, a3, -1
    sw      a3, \j_off(sp)
    bgez    a3, .Lc3x4_loop
.endm
#endif /* NEED_COMB_3X4 */

#endif /* P256_MULTI_COMMON_INC */
