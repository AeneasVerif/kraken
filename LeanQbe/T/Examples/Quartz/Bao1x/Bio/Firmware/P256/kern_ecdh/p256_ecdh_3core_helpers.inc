/*
 * Shared helpers & constants for 3-core P-256 ECDH (Baochip-1x BIO, RV32IMC)
 * Never touches x21..x25 or x30. 0 std errata, 0 ext errata, 0 stack!
 */
#ifndef P256_ECDH_3CORE_HELPERS_INC
#define P256_ECDH_3CORE_HELPERS_INC

#ifndef NO_FIFO_MACROS
.macro FIFO_PUSH8 reg, ptr
    li      a3, 8
91: lw      a4, 0(\ptr)
    mv      \reg, a4
    addi    \ptr, \ptr, 4
    addi    a3, a3, -1
    bnez    a3, 91b
    addi    \ptr, \ptr, -32
.endm

.macro FIFO_POP8 reg, ptr
    li      a3, 8
92: mv      a4, \reg
    sw      a4, 0(\ptr)
    addi    \ptr, \ptr, 4
    addi    a3, a3, -1
    bnez    a3, 92b
    addi    \ptr, \ptr, -32
.endm
#endif

    .option rvc
    .balign 4
copy_w:                         /* a0=src, a1=dst, a2=n_words */
    lw      a3, 0(a0)
    sw      a3, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, copy_w
    ret

    .balign 4
cmov_w:                         /* a0=dst, a1=src, a2=n_words, t0=mask (-1 copy, 0 keep) */
    lw      a3, 0(a0)
    lw      a4, 0(a1)
    xor     a4, a4, a3
    and     a4, a4, t0
    xor     a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, cmov_w
    ret

#ifdef NEED_ZERO_W
    .balign 4
zero_w:                         /* a0=dst, a1=n_words */
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, zero_w
    ret
#endif

#ifdef NEED_IS_ZERO_MASK
    .balign 4
is_zero_mask:                   /* a0=ptr (8w) -> a0 = -1 if all 0, else 0 */
    li      a1, 0
    li      a2, 8
1:  lw      a3, 0(a0)
    or      a1, a1, a3
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    seqz    a0, a1
    neg     a0, a0
    ret
#endif

#ifdef NEED_SG_LIMB0
/* Fast ~75-cyc sg_limb0: returns a3 = ((s0*f + s1*g) >> 30)[0], preserves a1, a2, s0, s1! */
    .balign 4
sg_limb0:
    .option norvc
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     a5, a5, a3
    sltu    t0, a5, a3
    add     gp, gp, tp
    add     gp, gp, t0
    .option rvc
    srli    a5, a5, 16          /* 2B c.srli + 2B c.srli = 4B (avoids BLEP-001 PHANTOM-X30 shamt==30!) */
    srli    a5, a5, 14
    .option norvc
    lw      a3, 4(a1)
    lw      a4, 4(a2)
    mul     t1, s0, a3
    mul     t2, s1, a4
    add     t1, t1, t2
    add     t1, t1, gp
    slli    t1, t1, 2
    or      a3, a5, t1
    .option rvc
    ret
#endif

#ifdef NEED_SG_UPDATE_FG
/* BLEP-001 0-errata sg_update_fg (srli 30 split into 16+14; 0 PHANTOM-X30, 0 BUG2!) */
    .option rvc
    .balign 4
sg_update_fg:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     t2, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
    add     t2, t2, a3
    addi    a1, a1, 4
    sltu    a3, t2, a3
    addi    a2, a2, 4
    addi    t1, t1, -1
    add     t0, gp, tp
    .option norvc
    add     t0, t0, a3
    .option rvc
.Lfg_loop:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    .option norvc
    beqz    t1, .Lfg_last_h
    .option rvc
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
.Lfg_join:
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
    srli    t2, t2, 16          /* split srli 30 -> 16+14 (0 PHANTOM-X30!) */
    srli    t2, t2, 14
    slli    a3, a5, 2
    or      t2, t2, a3
    sw      t2, 0(a0)
    mv      t2, a5
    addi    a0, a0, 4
    .option norvc
    addi    t1, t1, -1
    .option rvc
    bgez    t1, .Lfg_loop

    srli    a5, t2, 16          /* 4B (0) */
    srli    a5, a5, 14          /* 2B c.srli (0->2) */
    slli    t0, t0, 2           /* 2B c.slli (2->0) */
    or      a5, a5, t0
    sw      a5, 0(a0)
    ret
.Lfg_last_h:
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    j       .Lfg_join
#endif

#endif /* P256_ECDH_3CORE_HELPERS_INC */
