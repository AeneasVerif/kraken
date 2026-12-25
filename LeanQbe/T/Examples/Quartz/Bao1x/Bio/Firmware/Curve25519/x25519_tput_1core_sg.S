/*
 * Stage 3 1-Core (Core 0 ONLY) Constant-Time X25519 Accelerator
 *   - 0-mis32 48B-stack 4x-unrolled MUL_WIN4 fe_mul + RED_A/B + RED_STEP_REG 4..6
 *   - 0-mis32 48B-stack Rotating Register-Resident Comba fe_sqr_rot (~2,216 cyc!)
 *   - 0-mis32 Fused single-pass pre-fold fe_addsub (replaces fe_add + fe_sub!)
 *   - 0-mis32 Single-pass b30-centered pre-fold fused fe_e_t2 (~873 cyc!)
 *   - 208 B ladder frame (x1 stashed in x19) + 48 B leaf = 256 B peak stack!
 *   - 208 B in-place SafeGCD frame + SWAR 15+15 m=-delta-1/2 divstep2 + b30-centered sg_update_de
 * Target: Baochip-1x bio_bdma PicoRV32 (RV32IMC, ENABLE_FAST_MUL=1, 4,096 B SRAM)
 */

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

/* === Hot Field Arithmetic === */

/* 100% 4B-aligned 2x-unrolled fe_cswap_xz (16 words = 8 pairs, 0 mis32!) */
fe_cswap_xz:
    neg     s0, a2
    li      a2, 8
    .balign 4
.Lcswap_loop:
    lw      a3, 0(a0)           /* 2B (0->2) */
    lw      a4, 0(a1)           /* 2B (2->0) */
    xor     a5, a3, a4          /* 4B (0) */
    and     a5, a5, s0          /* 2B (0->2) */
    xor     a3, a3, a5          /* 2B (2->0) */
    xor     a4, a4, a5          /* 2B (0->2) */
    sw      a3, 0(a0)           /* 2B (2->0) */
    .option norvc
    sw      a4, 0(a1)           /* 4B (0) */
    .option rvc
    lw      a3, 4(a0)           /* 2B (0->2) */
    lw      a4, 4(a1)           /* 2B (2->0) */
    xor     a5, a3, a4          /* 4B (0) */
    and     a5, a5, s0          /* 2B (0->2) */
    xor     a3, a3, a5          /* 2B (2->0) */
    xor     a4, a4, a5          /* 2B (0->2) */
    sw      a3, 4(a0)           /* 2B (2->0) */
    sw      a4, 4(a1)           /* 2B (0->2) */
    addi    a0, a0, 8           /* 2B (2->0) */
    addi    a1, a1, 8           /* 2B (0->2) */
    addi    a2, a2, -1          /* 2B (2->0) */
    bnez    a2, .Lcswap_loop    /* 2B (0->2) */
    ret                         /* 2B (2->0) */

/* 100% 4B-aligned Single-Pass b30-Centered Pre-Fold Fused fe_e_t2 (~860 cyc, 0 mis32!):
 *   Inputs: a0 = t2 (E = a0+32), a1 = AA (BB = a1+32). Preserves AA & BB.
 *   Starts at pc%4==0 (after fe_cswap_xz ret)! */
fe_e_t2:
    lw      a3, 28(a1)          /* 2B (0->2) */
    lw      a4, 60(a1)          /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a5, a3, a4          /* 4B (0) */
    srli    s1, a5, 31          /* 4B (0) */
    slli    s0, s0, 1           /* 2B (0->2) */
    sub     s0, s0, s1          /* 2B (2->0) */
    addi    s0, s0, 1           /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    mul     s0, s0, s1          /* 4B (0) s0 = E borrow_in */
    lui     gp, 0x80000         /* 4B (0) */
    or      gp, gp, a5          /* 4B (0) gp = e7_base >= 2^31 */

    lui     x26, 0x1e           /* 2B (0->2) */
    li      a2, 7               /* 2B (2->0) aligns addi/mul/mulhu to 0-mis32! */
    addi    x26, x26, -1215     /* 4B (0) */
    mul     a4, gp, x26         /* 4B (0) */
    mulhu   t0, gp, x26         /* 4B (0) */
    .option norvc
    add     a4, a4, a3          /* 4B (0) */
    .option rvc
    sltu    a5, a4, a3          /* 4B (0) */
    add     t0, t0, a5          /* 2B (0->2) */
    slli    t0, t0, 1           /* 2B (2->0) */
    srli    a5, a4, 31          /* 4B (0) */
    add     t0, t0, a5          /* 2B (0->2) top >= 121664 */
    slli    a4, a4, 1           /* 2B (2->0) b30 in bit 31 */
    srli    a5, a4, 31          /* 4B (0) b30 */
    addi    a5, a5, -1          /* 2B (0->2) -add_p in {-1, 0} */
    add     t0, t0, a5          /* 2B (2->0) top - add_p >= 121663 */
    mul     t0, t0, s1          /* 4B (0) t0 = (top - add_p) * 19 */
    srli    a4, a4, 1           /* 2B (0->2) lo & 0x7fffffff */
    slli    a5, a5, 31          /* 2B (2->0) add_p << 31 */
    or      a4, a4, a5          /* 2B (0->2) */
    mv      tp, a4              /* 2B (2->0) tp = rem7 in [2^30, 3*2^30) */
.Let2_loop:
    lw      a3, 0(a1)           /* 2B (0->2) AA[i] */
    lw      a4, 32(a1)          /* 2B (2->0) BB[i] */
    sltu    s1, a3, s0          /* 4B (0) borrow1 */
    sub     a5, a3, s0          /* 4B (0) tmp */
    sltu    s0, a5, a4          /* 4B (0) borrow2 */
    sub     a5, a5, a4          /* 2B (0->2) E[i] */
    sw      a5, 32(a0)          /* 2B (2->0) store E[i] */
    mul     a4, a5, x26         /* 4B (0) */
    mulhu   a5, a5, x26         /* 4B (0) */
    add     s0, s0, s1          /* 2B (0->2) borrow_out */
    add     a4, a4, t0          /* 2B (2->0) */
    sltu    t2, a4, t0          /* 4B (0) */
    add     a3, a3, a4          /* 2B (0->2) t2[i] */
    sw      a3, 0(a0)           /* 2B (2->0) store t2[i] */
    sltu    t0, a3, a4          /* 4B (0) */
    add     t0, t0, t2          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
    addi    a0, a0, 4           /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    addi    a2, a2, -1          /* 2B (0->2) */
    bnez    a2, .Let2_loop      /* 2B (2->0) */

    mv      a3, gp              /* 2B (0->2) */
    sub     a3, a3, s0          /* 2B (2->0) E[7] = e7_base - s0 */
    mul     s0, s0, x26         /* 4B (0) 121665 * s0 */
    sw      a3, 32(a0)          /* 2B (0->2) */
    mv      a4, tp              /* 2B (2->0) */
    add     a4, a4, t0          /* 2B (0->2) */
    sub     a4, a4, s0          /* 2B (2->0) t2[7] = rem7 + t0 - 121665*s0 */
    sw      a4, 0(a0)           /* 2B (0->2) */
    ret                         /* 2B (2->0) */

/* 100% 4B-aligned Duff's-2x Single-Pass Pre-Fold Fused fe_addsub (170 B, 0 mis32!):
 *   Inputs: a0 = out_add (out_sub = a0+32), a1 = a (b = a1+32). In-place safe (a0 == a1)! */
fe_addsub:
    lw      a3, 28(a1)          /* 2B (0->2) */
    lw      a4, 60(a1)          /* 2B (2->0) */
    add     a5, a3, a4          /* 4B (0) */
    sltu    t0, a5, a4          /* 4B (0) */
    srli    s1, a5, 31          /* 4B (0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    add     t0, t0, s1          /* 2B (2->0) */
    slli    a5, a5, 1           /* 2B (0->2) */
    li      t1, 19              /* 2B (2->0) */
    mul     t0, t0, t1          /* 4B (0) */
    srli    a5, a5, 1           /* 2B (0->2) */
    mv      gp, a5              /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    mul     s0, s0, t1          /* 4B (0) */
    lui     tp, 0x80000         /* 4B (0) */
    or      tp, tp, a3          /* 4B (0) */
    addi    a0, a0, -4          /* 2B (0->2) */
    addi    a1, a1, -4          /* 2B (2->0) */
    li      a2, 4               /* 2B (0->2) */
    j       .Las_odd            /* 2B (2->0) */
.Las_loop:
    lw      a3, 0(a1)           /* 2B (0->2) a[i] */
    lw      a4, 32(a1)          /* 2B (2->0) b[i] */
    add     a5, a3, a4          /* 4B (0) */
    sltu    s1, a5, a4          /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 0(a0)           /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    sltu    a5, a3, s0          /* 4B (0) borrow1 */
    add     t0, t0, s1          /* 2B (0->2) */
    sub     a3, a3, s0          /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) borrow2 */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, 32(a0)          /* 2B (2->0) */
    .option norvc
    add     s0, s0, a5          /* 4B (0) keeps .Las_odd 0-mis32 */
    .option rvc
.Las_odd:
    lw      a3, 4(a1)           /* 2B (0->2) a[i+1] */
    lw      a4, 36(a1)          /* 2B (2->0) b[i+1] */
    add     a5, a3, a4          /* 4B (0) */
    sltu    s1, a5, a4          /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 4(a0)           /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    sltu    a5, a3, s0          /* 4B (0) borrow1 */
    add     t0, t0, s1          /* 2B (0->2) */
    sub     a3, a3, s0          /* 2B (2->0) */
    sltu    s0, a3, a4          /* 4B (0) borrow2 */
    sub     a3, a3, a4          /* 2B (0->2) */
    sw      a3, 36(a0)          /* 2B (2->0) */
    add     s0, s0, a5          /* 2B (0->2) */
    addi    a0, a0, 8           /* 2B (2->0) */
    addi    a1, a1, 8           /* 2B (0->2) */
    addi    a2, a2, -1          /* 2B (2->0) */
    bnez    a2, .Las_loop       /* 2B (0->2) -> 0 mis32 epilogue! */

    add     gp, gp, t0          /* 2B (2->0) */
    sw      gp, 0(a0)           /* 4B (0) */
    sub     tp, tp, s0          /* 4B (0) */
    sw      tp, 32(a0)          /* 4B (0) */
    ret                         /* 2B (0->2) */

/* Placed here (2->0, all 2B insns!) to align fe_sqr with zero c.nop! */
copy_w:
    lw      a4, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, copy_w
    ret

/* === 100% 4B-Aligned Rotating Register-Resident Comba fe_sqr (~2,216 cyc, 48 B stack, 0 mis32!) === */
.macro CMAC rx, ry, c0, c1, c2
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    add     \c1, \c1, a4
    sltu    a5, \c0, a3
    sltu    a3, \c1, a4
    add     \c1, \c1, a5
    add     \c2, \c2, a3
    sltu    a4, \c1, a5
    .option norvc
    add     \c2, \c2, a4
    .option rvc
.endm

.macro CMAC_FIRST rx, ry, c0, c1, c2
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    add     \c1, \c1, a4
    sltu    a5, \c0, a3
    sltu    a3, \c1, a4
    .option norvc
    add     \c1, \c1, a5
    .option rvc
    sltu    a4, \c1, a5
    add     \c2, a3, a4
.endm

.macro CMAC_NOC2 rx, ry, c0, c1
    mul     a3, \rx, \ry
    mulhu   a4, \rx, \ry
    add     \c0, \c0, a3
    add     \c1, \c1, a4
    sltu    a5, \c0, a3
    .option norvc
    add     \c1, \c1, a5
    .option rvc
.endm

.macro CMAC_C1Z rx, ry, c0, c1
    mul     a3, \rx, \ry
    mulhu   \c1, \rx, \ry
    .option norvc
    add     \c0, \c0, a3
    .option rvc
    sltu    a5, \c0, a3
    .option norvc
    add     \c1, \c1, a5
    .option rvc
.endm

.macro FIN_EVEN k, ai, c0
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     a4, a4, ra
    sltu    a3, a4, ra
    add     a4, a4, \c0
    sw      a4, (\k*4)(sp)
    sltu    \c0, a4, \c0
    add     ra, a5, a3
    .option norvc
    add     ra, ra, \c0
    .option rvc
.endm

.macro FIN_ODD k, c0
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     \c0, \c0, ra
    sltu    ra, \c0, ra
    .option norvc
    sw      \c0, (\k*4)(sp)
    .option rvc
.endm

.macro FIN_EVEN_REG ai, c0, dst_reg
    mul     a4, \ai, \ai
    mulhu   a5, \ai, \ai
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     a4, a4, ra
    sltu    a3, a4, ra
    add     a4, a4, \c0
    mv      \dst_reg, a4
    sltu    \c0, a4, \c0
    add     ra, a5, a3
    .option norvc
    add     ra, ra, \c0
    .option rvc
.endm

.macro FIN_ODD_REG c0, dst_reg
    srli    a3, \c0, 31
    slli    \c0, \c0, 1
    add     \c0, \c0, a0
    mv      a0, a3
    add     \c0, \c0, ra
    sltu    ra, \c0, ra
    .option norvc
    mv      \dst_reg, \c0
    .option rvc
.endm

    .balign 4
fe_sqr:
    addi    sp, sp, -48         /* 2B (0->2) */
    mv      x18, a0             /* 2B (2->0) */
    mv      x18, ra             /* 2B (0->2) */
    lw      a2,  4(a1)          /* 2B (2->0) */
    lw      s0,  8(a1)          /* 2B (0->2) */
    lw      s1, 12(a1)          /* 2B (2->0) */
    lw      a3, 20(a1)          /* 2B (0->2) 16-bit c.lw avoids phantom rs2==20! */
    mv      tp,  a3             /* 2B (2->0) */
    lw      gp, 16(a1)          /* 4B (0) */
    lw      x26, 24(a1)         /* 4B (0) */
    lw      x27, 28(a1)         /* 4B (0) */
    lw      a1,  0(a1)          /* 2B (0->2) */
    li      a0, 0               /* 2B (2->0) */

    /* Col 0 */
    mul     a3, a1, a1          /* 4B (0) */
    mulhu   ra, a1, a1          /* 4B (0) */
    sw      a3, 0(sp)           /* 2B (0->2) */
    li      t2, 0               /* 2B (2->0) */

    /* Col 1 */
    mul     t0, a1, a2          /* 4B (0) */
    mulhu   t1, a1, a2          /* 4B (0) */
    FIN_ODD 1, t0

    /* Col 2 */
    CMAC_NOC2 a1, s0, t1, t2
    FIN_EVEN 2, a2, t1

    /* Col 3 */
    CMAC_C1Z   a1, s1, t2, t0
    CMAC_FIRST a2, s0, t2, t0, t1
    FIN_ODD 3, t2

    /* Col 4 */
    CMAC_FIRST a1, gp, t0, t1, t2
    CMAC       a2, s1, t0, t1, t2
    FIN_EVEN 4, s0, t0

    /* Col 5 */
    CMAC_FIRST a1, tp, t1, t2, t0
    CMAC       a2, gp, t1, t2, t0
    CMAC       s0, s1, t1, t2, t0
    FIN_ODD 5, t1

    /* Col 6 */
    CMAC_FIRST a1, x26, t2, t0, t1
    CMAC       a2, tp,  t2, t0, t1
    CMAC       s0, gp,  t2, t0, t1
    FIN_EVEN 6, s1, t2

    /* Col 7 */
    CMAC_FIRST a1, x27, t0, t1, t2
    CMAC       a2, x26, t0, t1, t2
    CMAC       s0, tp,  t0, t1, t2
    CMAC       s1, gp,  t0, t1, t2
    FIN_ODD 7, t0

    /* Col 8 */
    CMAC_FIRST a2, x27, t1, t2, t0
    CMAC       s0, x26, t1, t2, t0
    CMAC       s1, tp,  t1, t2, t0
    FIN_EVEN 8, gp, t1

    /* Col 9 */
    CMAC_FIRST s0, x27, t2, t0, t1
    CMAC       s1, x26, t2, t0, t1
    CMAC       gp, tp,  t2, t0, t1
    FIN_ODD 9, t2

    /* Col 10 */
    CMAC_FIRST s1, x27, t0, t1, t2
    CMAC       gp, x26, t0, t1, t2
    FIN_EVEN 10, tp, t0

    /* Col 11 */
    CMAC_FIRST gp, x27, t1, t2, t0
    CMAC       tp, x26, t1, t2, t0
    FIN_ODD 11, t1

    /* Col 12 */
    CMAC_NOC2 tp, x27, t2, t0
    FIN_EVEN_REG x26, t2, gp

    /* Col 13 */
    CMAC_C1Z  x26, x27, t0, t1
    FIN_ODD_REG t0, x26

    /* Col 14 */
    FIN_EVEN_REG x27, t1, s0

    /* Col 15 */
    add     t0, ra, a0          /* t[15] */
    mv      t1, s0              /* t[14] */
    mv      x27, x26            /* t[13] (gp already holds t[12]!) */

    mv      a0, x18
    mv      ra, x18
    j       .Lreduce512

/* === 192 B Ladder Frame (+48 B leaf = 240 B peak!) & 208 B In-Place SafeGCD Frame ===
 * Ladder frame (0..191(sp)):
 *   0..31:   x2        32..63:  z2
 *   64..95:  x3/C/CB   96..127: z3/D/DA
 *   128..159: buf0/A/t2/S1   160..191: buf1/B/E/S2
 *   FIFOs: x16 = [start_cycle, k_word, swap, cnt] (4w), x17 = k[6..0] (7w),
 *          x18 = fe_mul/fe_sqr stash, x19 = x1 (8w)
 * SafeGCD frame (addi sp, sp, -16 -> 208 B, 0..207(sp), 0 B leaf stack!):
 *   0..35: g (9w)    36..71: f_new (9w)   72..107: f (9w)   108: m=-delta-1/2
 *   112..143: d (8w) 144..175: e (8w)     176..207: d_new (8w)
 */
main:
    addi    sp, sp, -192

    /* Zero 0..127(sp) (x2, z2, x3, z3) in ONE call! */
    mv      a0, sp
    li      a1, 32
    jal     ra, zero_w

    /* Read u <- FIFO1 (x17): mask bit 255, store to x3 (64..95) AND stash x1 -> x19! */
    addi    a1, sp, 64
    li      a3, 8
.Lread_u:
    mv      a0, x17
    addi    a3, a3, -1
    bnez    a3, 1f
    slli    a0, a0, 1
    srli    a0, a0, 1
1:
    sw      a0, 0(a1)
    mv      x19, a0
    addi    a1, a1, 4
    bnez    a3, .Lread_u

    /* Read k[0..6] <- FIFO0 (x16) into 128..155(sp), k[7] -> a4 */
    addi    a1, sp, 128
    li      a3, 7
.Lread_k:
    mv      a0, x16
    sw      a0, 0(a1)
    addi    a1, a1, 4
    addi    a3, a3, -1
    bnez    a3, .Lread_k
    mv      a4, x16
    slli    a4, a4, 1
    lui     a1, 0x80000
    or      a4, a4, a1          /* clamped & pre-shifted k[7] */

    /* Stash [k_word=k[7], swap=0] into empty FIFO0 (x16), cnt=255 in a5! */
    mv      x16, a4             /* 1: k_word */
    mv      x16, zero           /* 2: swap = 0 */

    /* Clamp k[0] and push k[6]..k[0] + start_cycle into empty FIFO1 (x17)! */
    lw      a0, 128(sp)
    andi    a0, a0, -8
    sw      a0, 128(sp)
    addi    a1, sp, 152         /* &k[6] */
    li      a3, 7
.Lpush_k:
    lw      a0, 0(a1)
    mv      x17, a0
    addi    a1, a1, -4
    addi    a3, a3, -1
    bnez    a3, .Lpush_k
    mv      a0, x31
    mv      x17, a0             /* 8th word in FIFO1: start_cycle */

    /* Init x2 = 1, z3 = 1, cnt = 255 in a5 */
    li      a0, 1
    sw      a0, 0(sp)
    sw      a0, 96(sp)
    li      a5, 255

    .balign 4
.Lladder:
    mv      a4, x16             /* pop k_word */
    mv      a1, x16             /* pop swap */
    srli    a3, a4, 31          /* k_t */
    slli    a4, a4, 1           /* k_word << 1 */
    xor     a2, a1, a3          /* swap ^ k_t */
    addi    a5, a5, -1          /* cnt-- (254..0) */
    andi    a1, a5, 31
    bnez    a1, 1f
    beqz    a5, 1f
    mv      a4, x17             /* pop next k_word on cnt = 224,192,...,32! */
1:
    mv      x16, a5             /* push cnt' */
    mv      x16, a4             /* push k_word' */
    mv      x16, a3             /* push swap' = k_t */

    mv      a0, sp
    addi    a1, sp, 64
    jal     ra, fe_cswap_xz

    addi    a0, sp, 128         /* A = x2+z2 -> 128, B = x2-z2 -> 160 */
    mv      a1, sp
    jal     ra, fe_addsub

    addi    a0, sp, 64          /* C = x3+z3 -> 64, D = x3-z3 -> 96 (in-place!) */
    mv      a1, a0
    jal     ra, fe_addsub

    addi    a0, sp, 64          /* CB = C * B -> 64 */
    mv      a1, a0
    addi    a2, sp, 160
    jal     ra, fe_mul

    addi    a0, sp, 96          /* DA = A * D -> 96 */
    addi    a1, sp, 128
    mv      a2, a0
    jal     ra, fe_mul

    mv      a0, sp              /* AA = A^2 -> 0 */
    addi    a1, sp, 128
    jal     ra, fe_sqr

    addi    a0, sp, 32          /* BB = B^2 -> 32 */
    addi    a1, sp, 160
    jal     ra, fe_sqr

    addi    a0, sp, 128         /* S1 = CB+DA -> 128, S2 = CB-DA -> 160 */
    addi    a1, sp, 64
    jal     ra, fe_addsub

    addi    a0, sp, 64          /* x3' = S1^2 -> 64 (frees 128!) */
    addi    a1, sp, 128
    jal     ra, fe_sqr

    addi    a0, sp, 160         /* S2^2 = (DA-CB)^2 -> 160 */
    mv      a1, a0
    jal     ra, fe_sqr

    /* 2x-unrolled rotate x1 from x19 into 128(sp) and re-push to x19 */
    addi    a1, sp, 128
    li      a2, 4
.Lrot_x1:
    mv      a3, x19
    sw      a3, 0(a1)
    mv      x19, a3
    mv      a3, x19
    sw      a3, 4(a1)
    mv      x19, a3
    addi    a1, a1, 8
    addi    a2, a2, -1
    bnez    a2, .Lrot_x1

    addi    a0, sp, 96          /* z3' = x1 * (DA-CB)^2 -> 96 */
    addi    a1, sp, 128
    addi    a2, sp, 160
    jal     ra, fe_mul

    addi    a0, sp, 128         /* t2 = AA+121665*E -> 128, E = AA-BB -> 160 */
    mv      a1, sp
    jal     ra, fe_e_t2

    mv      a0, sp              /* x2' = BB * AA -> 0 */
    addi    a1, sp, 32
    mv      a2, a0
    jal     ra, fe_mul

    addi    a0, sp, 32          /* z2' = E * t2 -> 32 */
    addi    a1, sp, 160
    addi    a2, sp, 128
    jal     ra, fe_mul

    mv      a5, x16             /* pop cnt' */
    bnez    a5, .Lladder

    /* Final cswap: x16 has [k_word, swap], x17 has [start_cycle] */
    mv      a3, x16             /* drain k_word */
    mv      a2, x16             /* pop final swap */
    mv      a0, x17             /* move start_cycle from x17 -> empty x16 */
    mv      x16, a0
    mv      a0, sp
    addi    a1, sp, 64
    jal     ra, fe_cswap_xz

    addi    a0, sp, 32
    jal     ra, fe_freeze

    /* Stash x2 (0..31) -> FIFO1 (x17) and drain x1 (8w) from FIFO3 (x19)! */
    mv      a0, sp
    li      a2, 8
.Lstash_x2:
    lw      a3, 0(a0)
    mv      x17, a3
    mv      a3, x19
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lstash_x2

    /* === 208 B In-Place SafeGCD (addi sp, sp, -16; 0 B leaf stack!) === */
    addi    sp, sp, -16
    addi    a0, sp, 48          /* z2 (was 32, now 48) -> g at 0(sp) */
    mv      a1, sp
    li      a2, 8
    jal     ra, copy_w

    addi    a0, sp, 32          /* Zero g[8], f_new, f[0..8], m, d[0..7] (28 words) */
    li      a1, 28
    jal     ra, zero_w

    addi    a0, sp, 72          /* f at 72(sp) (f[8] already 0) */
    jal     ra, init_p

    .balign 4
    jal     a0, .Lafter_e0
    .word   0x75022099, 0xa0f99e23, 0x1d132595, 0xa8c68f3f
    .word   0x05ac5242, 0x6c6c8938, 0x41770615, 0x276508b2
.Lafter_e0:
    addi    a1, sp, 144         /* e = 2^-590 mod p at 144(sp) */
    li      a2, 8
    jal     ra, copy_w

    li      a3, -1
    sw      a3, 108(sp)         /* m = -delta - 1/2 = -1 */
    li      x27, 20             /* rem = 20 in x27 (preserved by algebraic divsteps_n + sg!) */
.Lsg_loop:
    addi    x27, x27, -1
    li      t2, 30
    bnez    x27, 1f
    li      t2, 20
1:
    lw      a0, 108(sp)         /* m */
    lw      a1, 72(sp)          /* f0 */
    lw      a2, 0(sp)           /* g0 */
    jal     ra, divsteps_n
    sw      a0, 108(sp)

    beqz    x27, 3f
    mv      x18, t0             /* q */
    mv      x18, t1             /* r */
3:
    addi    a0, sp, 36          /* f_new */
    jal     ra, sg_update_fg

    addi    a0, sp, 176         /* d_new */
    jal     ra, sg_update_de

    beqz    x27, .Lsg_done

    mv      s0, x18             /* q */
    mv      s1, x18             /* r */
    mv      a0, sp              /* g_new in-place at 0(sp)! */
    jal     ra, sg_update_fg

    addi    a0, sp, 144         /* e_new in-place at 144(sp)! */
    jal     ra, sg_update_de

    addi    a0, sp, 36          /* copy f_new -> f (9w) */
    addi    a1, sp, 72
    li      a2, 9
    jal     ra, copy_w

    addi    a0, sp, 176         /* copy d_new -> d */
    addi    a1, sp, 112
    li      a2, 8
    jal     ra, copy_w
    j       .Lsg_loop

.Lsg_done:
    addi    a0, sp, 176         /* freeze d_new */
    jal     ra, fe_freeze

    addi    a0, sp, 144         /* init_p at 144(sp) (right before d_new at 176!) */
    jal     ra, init_p
    addi    a0, sp, 72          /* 72(sp)=p+d_new (unused), 104(sp)=p-d_new (preserves 44(sp)!) */
    addi    a1, sp, 144
    jal     ra, fe_addsub

    addi    a0, sp, 104         /* push p-d_new -> x18 */
    jal     ra, push8_x18
    addi    a0, sp, 176         /* cmov d_new <- (p-d_new) if f_new[2] < 0 */
    lw      s0, 44(sp)
    srai    s0, s0, 31
    jal     ra, .Lfrz_cmov_call

    /* Shrink stack from 208 B -> 64 B (d_new at 176(sp) becomes 32(sp)!) before fe_mul! */
    addi    sp, sp, 144

    /* Pop x2 <- FIFO1 (x17) into 0..31(sp) */
    mv      a0, sp
    li      a2, 8
.Lpop_x2:
    mv      a3, x17
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lpop_x2

    mv      a0, sp              /* x2 * z2^-1 -> 0(sp) (64+48 = 112 B <= 240 B!) */
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul

    mv      a0, sp
    jal     ra, fe_freeze

    mv      a3, x31
    mv      a4, x16             /* pop start_cycle from FIFO0 */
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    mv      a0, sp
    jal     ra, push8_x18
    mv      x19, a3
    .half   0x0000

/* === Cold helpers === */
init_p:
    li      a3, -19
    sw      a3, 0(a0)
    li      a3, -1
    li      s1, 6
.Lip_l:
    addi    a0, a0, 4
    sw      a3, 0(a0)
    addi    s1, s1, -1
    bnez    s1, .Lip_l
    srli    a3, a3, 1
    sw      a3, 4(a0)
    ret

zero_w:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, zero_w
    ret

/* 0-stack FIFO2-buffered fe_freeze (in-place on a0, preserves nothing needed) */
fe_freeze:
    mv      x27, ra
    lw      a3, 28(a0)
    srli    t0, a3, 31
    slli    a3, a3, 1
    srli    a3, a3, 1
    sw      a3, 28(a0)
    li      t1, 19
    mul     t0, t0, t1
    mv      a5, a0
    li      s1, 8
.Lfrz_p1:
    lw      a3, 0(a5)
    add     a3, a3, t0
    sw      a3, 0(a5)
    sltu    t0, a3, t0
    addi    a5, a5, 4
    addi    s1, s1, -1
    bnez    s1, .Lfrz_p1

    li      t0, 19
    mv      a5, a0
    li      s1, 8
.Lfrz_p2:
    lw      a3, 0(a5)
    add     a3, a3, t0
    sltu    t0, a3, t0
    mv      x18, a3
    addi    a5, a5, 4
    addi    s1, s1, -1
    bnez    s1, .Lfrz_p2
    srai    s0, a3, 31

    jal     ra, .Lfrz_cmov_call
    slli    a3, a3, 1
    srli    a3, a3, 1
    sw      a3, -4(a0)
    mv      ra, x27
    ret

.Lfrz_cmov_call:
    li      s1, 8
.Lfrz_cmov:
    lw      a3, 0(a0)
    mv      a4, x18
    xor     a5, a3, a4
    and     a5, a5, s0
    xor     a3, a3, a5
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, .Lfrz_cmov
    ret

/* === 100% 4B-Aligned 48B-Stack 4x-Unrolled MUL_WIN4 fe_mul + RED_STEP_REG 4..6 (0 mis32!) === */
.macro WMAC_PP ai, w_dst, c_in, c_out
    mul     a3, \ai, x27
    mulhu   \c_out, \ai, x27
    add     a3, a3, \c_in
    add     \w_dst, \w_dst, a3
    sltu    a5, a3, \c_in
    sltu    a3, \w_dst, a3
    add     \c_out, \c_out, a5
    add     \c_out, \c_out, a3
.endm

.macro P1_STEP b_off, sp_off, w0, w1, w2, w3
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    sltu    a5, a3, \w0
    .option norvc
    add     ra, ra, a5
    .option rvc
    WMAC_PP s1, \w1, ra, a4
    WMAC_PP gp, \w2, a4, ra
    WMAC_PP tp, \w3, ra, \w0
.endm

.macro P2_STEP b_off, sp_off, w0, w1, w2, w3
    lw      x27, \b_off(a2)
    mul     a3, s0, x27
    mulhu   ra, s0, x27
    lw      a4, \sp_off(a1)
    add     a3, a3, a4
    sltu    a5, a3, a4
    add     a3, a3, \w0
    sw      a3, \sp_off(a1)
    sltu    a4, a3, \w0
    add     ra, ra, a5
    add     ra, ra, a4
    WMAC_PP s1, \w1, ra, a4
    WMAC_PP gp, \w2, a4, ra
    WMAC_PP tp, \w3, ra, \w0
.endm

    .balign 4
fe_mul:
    addi    sp, sp, -48
    mv      x18, a1
    mv      x18, a0
    mv      x18, ra

    lw      s0,  0(a1)
    lw      s1,  4(a1)
    .balign 4
    lw      gp,  8(a1)
    lw      tp, 12(a1)

    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    mv      a1, sp
    li      a0, 2

    .balign 4
.Lp1_4x:
    P1_STEP  0,  0, t0,  t1,  t2,  x26
    P1_STEP  4,  4, t1,  t2,  x26, t0
    P1_STEP  8,  8, t2,  x26, t0,  t1
    P1_STEP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp1_4x

    sw      t0, 32(sp)
    sw      t1, 36(sp)
    sw      t2, 40(sp)
    sw      x26, 44(sp)

    addi    a2, a2, -32
    mv      a1, x18
    lw      s0, 16(a1)
    lw      s1, 20(a1)
    .balign 4
    lw      gp, 24(a1)
    lw      tp, 28(a1)

    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      x26, 0
    addi    a1, sp, 16
    li      a0, 2

    .balign 4
.Lp2_4x:
    P2_STEP  0,  0, t0,  t1,  t2,  x26
    P2_STEP  4,  4, t1,  t2,  x26, t0
    P2_STEP  8,  8, t2,  x26, t0,  t1
    P2_STEP 12, 12, x26, t0,  t1,  t2
    addi    a2, a2, 16
    addi    a1, a1, 16
    .option norvc
    addi    a0, a0, -1
    .option rvc
    bnez    a0, .Lp2_4x

    mv      gp, t0              /* t[12] */
    mv      x27, t1             /* t[13] */
    mv      t1, t2              /* t[14] */
    mv      t0, x26             /* t[15] */
    mv      a0, x18
    mv      ra, x18

/* 30B 0-mis32 RED_A (0->2), RED_B (2->0), and 26B RED_STEP_REG (0->0)! */
.macro RED_A idx
    lw      a3, (32+\idx*4)(sp)
    lw      a4, (\idx*4)(sp)
    mul     a5, a3, s0
    mulhu   s1, a3, s0
    add     a5, a5, t0
    add     a4, a4, a5
    sltu    t0, a5, t0
    sltu    a5, a4, a5
    add     t0, t0, s1
    add     t0, t0, a5
    sw      a4, (\idx*4)(a0)
.endm

.macro RED_B idx
    lw      a3, (32+\idx*4)(sp)
    mul     a5, a3, s0
    mulhu   s1, a3, s0
    lw      a4, (\idx*4)(sp)
    add     a5, a5, t0
    sltu    t0, a5, t0
    add     a4, a4, a5
    sw      a4, (\idx*4)(a0)
    sltu    a5, a4, a5
    add     t0, t0, s1
    add     t0, t0, a5
.endm

.macro RED_STEP_REG idx, reg
    lw      a4, (\idx*4)(sp)    /* 2B (2->0) */
    mul     a5, \reg, s0        /* 4B (0) */
    mulhu   s1, \reg, s0        /* 4B (0) */
    add     a5, a5, t0          /* 2B (0->2) */
    add     a4, a4, a5          /* 2B (2->0) */
    sltu    t0, a5, t0          /* 4B (0) */
    sltu    a5, a4, a5          /* 4B (0) */
    add     t0, t0, s1          /* 2B (0->2) */
    add     t0, t0, a5          /* 2B (2->0) */
    sw      a4, (\idx*4)(a0)    /* 2B (0->2) */
.endm

    .balign 4
.Lreduce512:
    li      s0, 38              /* 4B (0) */
    mul     a5, t0, s0          /* 4B (0) */
    mulhu   t0, t0, s0          /* 4B (0) */
    lw      a4, 28(sp)          /* 2B (0->2) */
    add     a4, a4, a5          /* 2B (2->0) */
    sltu    t2, a4, a5          /* 4B (0) */
    add     t0, t0, t2          /* 2B (0->2) */
    slli    t0, t0, 1           /* 2B (2->0) */
    srli    a3, a4, 31          /* 4B (0) */
    slli    a4, a4, 1           /* 2B (0->2) */
    li      a5, 19              /* 2B (2->0) */
    add     t0, t0, a3          /* 2B (0->2) */
    srli    a4, a4, 1           /* 2B (2->0) */
    mul     t0, t0, a5          /* 4B (0) */
    mv      a2, a4              /* 2B (0->2) */
    RED_B 0                     /* 2->0 */
    RED_A 1                     /* 0->2 */
    RED_B 2                     /* 2->0 */
    RED_A 3                     /* 0->2 */
    RED_STEP_REG 4, gp          /* 2->2 */
    RED_STEP_REG 5, x27         /* 2->2 */
    RED_STEP_REG 6, t1          /* 2->2 */
    add     a2, a2, t0          /* 2B (2->0) */
    sw      a2, 28(a0)          /* 2B (0->2) */
    addi    sp, sp, 48          /* 2B (2->0) */
    ret                         /* 2B (0->2) */

/* === 0-mis32 Algebraic m = -delta - 1/2 divstep2 (32 insns, 0 B stack, preserves x27!) === */
/* push8_x18 placed here (2->0, all 2B insns!) to align divsteps_n to 0 mod 4 with zero c.nop! */
push8_x18:
    li      s1, 8
1:
    lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, 1b
    ret

divsteps_n:
    li      s0, 1
    li      s1, 0
    li      t0, 0
    li      t1, 1
    .balign 4
.Lds_loop:
    slli    a3, a2, 31          /* 4B (0) */
    srai    a4, a0, 31          /* 4B (0) */
    srai    a3, a3, 31          /* 2B (0->2) */
    and     a4, a4, a3          /* 2B (2->0) */
    xor     a0, a0, a4          /* 2B (0->2) */
    addi    a0, a0, -1          /* 2B (2->0) m' = (m ^ c) - 1! */

    and     a5, a1, a3          /* 4B (0) */
    xor     a5, a5, a4          /* 2B (0->2) */
    sub     a5, a5, a4          /* 2B (2->0) */
    xor     gp, a1, a2          /* 4B (0) */
    and     gp, gp, a4          /* 4B (0) */
    xor     a1, a1, gp          /* 4B (0) */
    add     a2, a2, a5          /* 2B (0->2) */
    srai    a2, a2, 1           /* 2B (2->0) */

    and     a5, s0, a3          /* 4B (0) */
    xor     a5, a5, a4          /* 2B (0->2) */
    sub     a5, a5, a4          /* 2B (2->0) */
    xor     gp, s0, t0          /* 4B (0) */
    and     gp, gp, a4          /* 4B (0) */
    xor     s0, s0, gp          /* 4B (0) */
    add     t0, t0, a5          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */

    and     a5, s1, a3          /* 4B (0) */
    xor     a5, a5, a4          /* 2B (0->2) */
    sub     a5, a5, a4          /* 2B (2->0) */
    xor     a3, s1, t1          /* 4B (0) (a3 is DEAD!) */
    and     a3, a3, a4          /* 2B (0->2) */
    xor     s1, s1, a3          /* 2B (2->0) */
    add     t1, t1, a5          /* 2B (0->2) */
    slli    s1, s1, 1           /* 2B (2->0) */

    addi    t2, t2, -1          /* 2B */
    bnez    t2, .Lds_loop       /* 4B */
    ret

/* === Shared SafeGCD MAC + On-the-fly sg_update_fg + b30-Centered Single-Pass sg_update_de === */
sg_mac_u:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
sg_mac_tail:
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
    ret
sg_update_fg:
    mv      x26, ra
    addi    a1, sp, 72          /* f */
    mv      a2, sp              /* g */
    li      t0, 0
    li      t1, 8
    li      t2, -1
.Lfg_loop:
    jal     ra, sg_mac_u
    bltz    t2, 1f
    slli    a3, a5, 2
    or      a3, a3, t2
    sw      a3, 0(a0)
    addi    a0, a0, 4
1:
    srli    t2, a5, 30
    addi    t1, t1, -1
    bnez    t1, .Lfg_loop

    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    jal     ra, sg_mac_tail
    slli    a3, a5, 2
    or      a3, a3, t2
    sw      a3, 0(a0)
    srli    a5, a5, 30
    slli    t0, t0, 2
    or      a5, a5, t0
    sw      a5, 4(a0)
    mv      ra, x26
    ret

/* 0-mis32 Single-Pass b30-Centered sg_update_de (ZERO 3rd pass!) */
sg_update_de:
    mv      x26, ra
    addi    a1, sp, 112         /* d */
    addi    a2, sp, 144         /* e */
    li      t0, 0
    li      t1, 8
.Lde_loop:
    jal     ra, sg_mac_u
    sw      a5, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Lde_loop
    addi    a0, a0, -32

    srli    a3, a5, 31
    slli    t0, t0, 1
    add     t0, t0, a3          /* q0 */
    slli    a5, a5, 1           /* b30 in bit 31 */
    srli    a3, a5, 31          /* b30 */
    addi    a3, a3, -1          /* -add_p in {-1, 0} */
    add     t0, t0, a3          /* q = q0 - add_p */
    srli    a5, a5, 1           /* a5 & 0x7fffffff */
    slli    a3, a3, 31          /* add_p << 31 */
    or      a5, a5, a3
    sw      a5, 28(a0)

    li      a3, 19
    mul     a4, t0, a3
    mulh    a5, t0, a3
    srai    gp, a5, 31

    mv      a1, a0
    li      t0, 0
    li      a2, 8
.Lde_addm:
    lw      a3, 0(a1)           /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    tp, a3, a4          /* 4B (0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, 0(a1)           /* 2B (2->0) */
    sltu    t1, a3, t0          /* 4B (0) */
    add     t0, tp, t1          /* 2B (0->2) */
    mv      a4, a5              /* 2B (2->0) */
    mv      a5, gp              /* 2B (0->2) */
    addi    a1, a1, 4           /* 2B (2->0) */
    addi    a2, a2, -1          /* 2B (0->2) */
    bnez    a2, .Lde_addm       /* 2B (2->0) */
    mv      ra, x26
    ret
