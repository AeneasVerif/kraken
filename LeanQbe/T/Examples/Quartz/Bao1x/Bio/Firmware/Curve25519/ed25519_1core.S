/*
 * Round 8 1-Core (Core 0 ONLY) Constant-Time Ed25519 Signing Accelerator ([r]B -> encode(R))
 * 2x4-Comb (1,536 B Niels tables, O(1) private-SRAM lookup, 31 dbl + 63 madd)
 * + 0-mis32 48B-stack unrolled-RED fe_mul_win4_sh (gp,x27,t1 + x18)
 * + 0-mis32 Duff's-unrolled pre-fold fe_add/fe_sub
 * + 160 B 5-slot comb frame + 208 B in-place SafeGCD frame (208 B peak stack!)
 * + 590-step divstep2 SafeGCD
 * Target: Baochip-1x bio_bdma PicoRV32 (RV32IMC, 4,096 B SRAM)
 */

    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main                /* 4B + 2B = 6B -> fe_dbl lands at 0x0006 (pc%4==2)! */

/* === 0-mis32 Duff's-2x (7=1+2+2+2) pre-fold fe_add (20 B/step, preserves a0,a1,a2!) === */
.macro ADD_STEP_OFF off
    lw      a3, \off(a1)
    lw      a4, \off(a2)
    add     a4, a4, t0
    add     a3, a3, a4
    sltu    t0, a4, t0
    sltu    s1, a3, a4
    sw      a3, \off(a0)
    add     t0, t0, s1
.endm

fe_dbl:
    mv      a2, a1              /* 2B at pc%4==2 -> fe_add starts at 0x0008 (pc%4==0, 0 mis32!) */
fe_add:
    lw      a3, 28(a1)
    lw      a4, 28(a2)
    add     a5, a3, a4
    sltu    t0, a5, a4
    srli    a3, a5, 31
    .option norvc
    slli    t0, t0, 1
    .option rvc
    or      t0, t0, a3
    slli    a5, a5, 1
    li      s1, 19
    mul     t0, t0, s1
    srli    a5, a5, 1
    addi    a0, a0, -4
    addi    a1, a1, -4
    addi    a2, a2, -4
    li      s0, 4
    j       .Ladd_s1
    .balign 4
.Ladd_2x:
    ADD_STEP_OFF 0
.Ladd_s1:
    ADD_STEP_OFF 4
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    s0, s0, -1
    bnez    s0, .Ladd_2x
    add     a5, a5, t0
.Laddsub_ret:
    sw      a5, 0(a0)
    addi    a0, a0, -28
    addi    a1, a1, -28
    addi    a2, a2, -28
    ret

/* === 0-mis32 Duff's-2x (7=1+2+2+2) pre-fold fe_sub (20 B/step at pc%4==2, preserves a0,a1,a2!) === */
.macro SUB_STEP_OFF off
    lw      a3, \off(a1)
    sltu    s1, a3, s0
    sub     a3, a3, s0
    lw      a4, \off(a2)
    sltu    s0, a3, a4
    sub     a3, a3, a4
    sw      a3, \off(a0)
    add     s0, s0, s1
.endm

    .balign 4
fe_sub:
    lw      a3, 28(a1)
    lw      a4, 28(a2)
    sltu    s0, a3, a4
    sub     a3, a3, a4
    slli    s0, s0, 1
    srli    s1, a3, 31
    sub     s0, s0, s1
    li      s1, 19
    .option norvc
    addi    s0, s0, 1
    .option rvc
    mul     s0, s0, s1
    lui     t0, 0x80000
    or      t0, t0, a3
    addi    a0, a0, -4
    addi    a1, a1, -4
    addi    a2, a2, -4
    li      a5, 4
    j       .Lsub_s1
.Lsub_2x:                       /* lands at pc%4==2 automatically -> 0 mis32, 0 c.nop! */
    SUB_STEP_OFF 0
.Lsub_s1:
    SUB_STEP_OFF 4
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    a5, a5, -1
    bnez    a5, .Lsub_2x
    sub     a5, t0, s0
    j       .Laddsub_ret        /* ends at pc%4==2 -> push8_x18 (14B) puts fe_sqr at pc%4==0! */

push8_x18:
    li      s1, 8
1:
    lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, 1b
    ret

/* === 0-mis32 48B-stack Reg-Cached fe_mul (gp,x27,t1 + x18) === */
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

/* 30B 0-mis32 RED_B_PTR (2->0), RED_A_PTR (0->2), and 28B RED_STEP_REG_A (2->2) */
.macro RED_A_PTR idx
    lw      a3, (32+\idx*4)(a1) /* 2B */
    lw      a4, (\idx*4)(a1)    /* 2B */
    mul     a5, a3, t2          /* 4B */
    mulhu   s1, a3, t2          /* 4B */
    add     a5, a5, t0          /* 2B */
    add     a4, a4, a5          /* 2B */
    sltu    t0, a5, t0          /* 4B */
    sltu    a5, a4, a5          /* 4B */
    add     t0, t0, s1          /* 2B */
    add     t0, t0, a5          /* 2B */
    sw      a4, (\idx*4)(a0)    /* 2B */
.endm

.macro RED_B_PTR idx
    lw      a3, (32+\idx*4)(a1) /* 2B */
    mul     a5, a3, t2          /* 4B */
    mulhu   s1, a3, t2          /* 4B */
    lw      a4, (\idx*4)(a1)    /* 2B */
    add     a5, a5, t0          /* 2B */
    sltu    t0, a5, t0          /* 4B */
    add     a4, a4, a5          /* 2B */
    sw      a4, (\idx*4)(a0)    /* 2B */
    sltu    a5, a4, a5          /* 4B */
    add     t0, t0, s1          /* 2B */
    add     t0, t0, a5          /* 2B */
.endm

.macro RED_STEP_REG_A sp_idx, a0_idx, reg
    lw      a4, (\sp_idx*4)(sp) /* 2B: 2->0 */
    mul     a5, \reg, t2        /* 4B: 0->0 */
    mulhu   s1, \reg, t2        /* 4B: 0->0 */
    add     a5, a5, t0          /* 2B: 0->2 */
    add     a4, a4, a5          /* 2B: 2->0 */
    sltu    t0, a5, t0          /* 4B: 0->0 */
    sltu    a5, a4, a5          /* 4B: 0->0 */
    add     t0, t0, s1          /* 2B: 0->2 */
    add     t0, t0, a5          /* 2B: 2->0 */
    sw      a4, (\a0_idx*4)(a0) /* 2B: 0->2 */
.endm

fe_sqr:
    mv      a2, a0              /* 2B at pc%4==0 -> fe_mul_ip at pc%4==2! */
fe_mul_ip:
    mv      a1, a0              /* 2B at pc%4==2 -> fe_mul at pc%4==0! */
fe_mul:
    addi    sp, sp, -48         /* 2B c.addi16sp (0->2)! */
    mv      x18, a1             /* 2B (2->0) */
    mv      x18, a0             /* 2B (0->2) */
    mv      x18, ra             /* 2B (2->0) */

    sw      zero,  4(sp)        /* 14B (0->2) */
    sw      zero,  8(sp)
    sw      zero, 12(sp)
    sw      zero, 16(sp)
    sw      zero, 20(sp)
    sw      zero, 24(sp)
    sw      zero, 28(sp)

    lw      s0,  0(a1)          /* 2B (2->0) */
    lw      gp,  8(a1)          /* 4B (0->0) */
    lw      tp, 12(a1)          /* 4B (0->0) */
    lw      s1,  4(a1)          /* 2B (0->2) */
    mv      a1, sp              /* 2B (2->0) */

    /* Peeled j = 0 Pass 1 (skip 0(sp) zero-init and zero-adds; shares .Lmul_j0_tail!) */
    lw      x27, 0(a2)          /* 4B (0->0) */
    mul     a3, s0, x27         /* 4B (0->0) */
    mulhu   t0, s0, x27         /* 4B (0->0) */
    sw      a3, 0(a1)           /* 2B (0->2) */
    jal     ra, .Lmul_j0_tail   /* 2B c.jal (2->0) sets t1,t2,x26,t0 and a0=2! */
.Lp_4x:
    P2_STEP  4,  4, t1,  t2,  x26, t0
    P2_STEP  8,  8, t2,  x26, t0,  t1
    P2_STEP 12, 12, x26, t0,  t1,  t2
    addi    a0, a0, -1
    beqz    a0, .Lp_mid_exit
.Lp2_entry:
    P2_STEP 16, 16, t0,  t1,  t2,  x26
    addi    a2, a2, 16
    addi    a1, a1, 16
    j       .Lp_4x

.Lp_mid_exit:
    addi    a3, sp, 16
    bne     a1, a3, .Lpass_done
    sw      t0, 32(sp)          /* 2B c.swsp */
    sw      t1, 36(sp)          /* 2B c.swsp */
    sw      t2, 40(sp)          /* 2B c.swsp */
    sw      x26, 44(sp)         /* 2B c.swsp */
    mv      a0, x18
    lw      s0, 16(a0)
    lw      gp, 24(a0)
    lw      tp, 28(a0)
    lw      s1, 20(a0)
    addi    a2, a2, -16
    /* Peeled j = 0 Pass 2 (shares .Lmul_j0_tail with Pass 1, 0 mis32!) */
    lw      x27, 0(a2)          /* 4B (0->0) */
    mul     a3, s0, x27         /* 4B (0->0) */
    mulhu   t0, s0, x27         /* 4B (0->0) */
    lw      a4, 0(a1)           /* 2B (0->2) 16(sp) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    a5, a3, a4          /* 4B (0->0) */
    sw      a3, 0(a1)           /* 2B (0->2) 16(sp) */
    add     t0, t0, a5          /* 2B (2->0) */
    jal     ra, .Lmul_j0_tail   /* 2B c.jal (0->2) */
    j       .Lp_4x              /* 2B (2->0) */

.Lpass_done:
    mv      gp, t0              /* 2B: 0->2 */
    mv      x27, t1             /* 2B: 2->0 */
    mv      t1, t2              /* 2B: 0->2 */
    mv      a0, x18             /* 2B: 2->0 (pop a0 first!) */
    li      t2, 38              /* 4B: 0->0 */
    mul     a5, x26, t2         /* 4B: 0->0 */
    mulhu   t0, x26, t2         /* 4B: 0->0 */
    lw      a4, 28(sp)          /* 2B: 0->2 */
    add     a4, a4, a5          /* 2B: 2->0 */
    sltu    s0, a4, a5          /* 4B: 0->0 */
    add     t0, t0, s0          /* 2B: 0->2 */
    mv      ra, x18             /* 2B: 2->0 (pop ra second!) */
    srli    a3, a4, 31          /* 4B: 0->0 */
    slli    t0, t0, 1           /* 2B: 0->2 */
    slli    a4, a4, 1           /* 2B: 2->0 */
    or      t0, t0, a3          /* 4B: 0->0 */
    li      a5, 19              /* 2B: 0->2 */
    srli    a4, a4, 1           /* 2B: 2->0 */
    mul     t0, t0, a5          /* 4B: 0->0 */
    mv      a1, sp              /* 2B: 0->2 */
    mv      a2, a4              /* 2B: 2->0 */
    li      s0, 2               /* 2B: 0->2 */
.Lred_2x:
    RED_B_PTR 0                 /* 2->0 */
    RED_A_PTR 1                 /* 0->2 */
    addi    a1, a1, 8           /* 2B: 2->0 */
    addi    a0, a0, 8           /* 2B: 0->2 */
    addi    s0, s0, -1          /* 2B: 2->0 */
    bnez    s0, .Lred_2x        /* 2B: 0->2 */
    RED_STEP_REG_A 4, 0, gp     /* 2->2 */
    RED_STEP_REG_A 5, 1, x27    /* 2->2 */
    RED_STEP_REG_A 6, 2, t1     /* 2->2 */
    add     a2, a2, t0          /* 2B: 2->0 */
    sw      a2, 12(a0)          /* 2B: 0->2 */
    addi    a0, a0, -16         /* 2B: 2->0 (preserve a0!) */
    addi    sp, sp, 48          /* 2B: 0->2 */
    ret                         /* 2B: 2->0 */

.Lmul_j0_tail:
    mul     t1, s1, x27         /* 4B (0->0) */
    mulhu   a4, s1, x27         /* 4B (0->0) */
    add     t1, t1, t0          /* 2B (0->2) */
    li      a0, 2               /* 2B (2->0) */
    sltu    a5, t1, t0          /* 4B (0->0) */
    mul     t2, gp, x27         /* 4B (0->0) */
    mulhu   t0, gp, x27         /* 4B (0->0) */
    add     a4, a4, a5          /* 2B (0->2) */
    add     t2, t2, a4          /* 2B (2->0) */
    sltu    a5, t2, a4          /* 4B (0->0) */
    mul     x26, tp, x27        /* 4B (0->0) */
    add     t0, t0, a5          /* 2B (0->2) */
    add     x26, x26, t0        /* 2B (2->0) */
    sltu    a5, x26, t0         /* 4B (0->0) */
    mulhu   t0, tp, x27         /* 4B (0->0) */
    add     t0, t0, a5          /* 2B (0->2) */
    ret                         /* 2B (2->0) */

/* === Shared FIFO0 rotated k_bits extractor === */
pop_comb_bits:
    li      a3, 0
    li      s0, 4
.Lpcb_loop:
    mv      a4, x16
    slli    a3, a3, 1
    srli    a5, a4, 31
    slli    a4, a4, 1
    mv      x16, a4
    or      a3, a3, a5
    addi    s0, s0, -1
    bnez    s0, .Lpcb_loop
    ret

zero_w8:
    li      a2, 8
zero_w:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, zero_w
    ret

/* === ext_madd(a0 = comb_id*768 in {0, 768}): 160 B 5-slot frame + xori-64 F0/G0 swap === */
ext_madd:
    mv      a1, x17             /* pop cnt */
    mv      a2, ra              /* save ext_madd_ra */
    jal     ra, pop_comb_bits   /* a3 = (c3<<3)|(c2<<2)|(c1<<1)|c0 */

    sltiu   t0, a3, 8           /* neg = (bits < 8) in {0, 1} */
    neg     a4, t0
    xor     a3, a3, a4
    andi    a3, a3, 7
    lui     a4, %hi(comb_table_0)
    addi    a4, a4, %lo(comb_table_0)
    slli    a3, a3, 5
    add     a4, a4, a0
    add     a4, a4, a3

    mv      a5, t0
    slli    a5, a5, 8           /* neg * 256 */
    mv      s0, t0
    add     a3, a4, a5          /* ymx_ptr */
    xori    a5, a5, 256
    mv      x17, a3             /* 1: ymx_ptr */
    add     a5, a4, a5          /* ypx_ptr */
    addi    a4, a4, 512         /* dxy_ptr */
    slli    s0, s0, 6
    addi    s1, sp, 128         /* buf0 (0xfe0) */
    xor     s0, s0, s1          /* p_F = 0xfe0 if neg=0 else 0xfa0 */
    mv      x17, a5             /* 2: ypx_ptr */
    xori    s1, s0, 64          /* p_G = 0xfa0 if neg=0 else 0xfe0 */

    mv      x17, a4             /* 3: dxy_ptr */
    mv      x17, a0             /* 4: want_t */
    mv      x17, s0             /* 5: p_F */
    mv      x17, s1             /* 6: p_G */
    mv      x17, a2             /* 7: ext_madd_ra */
    mv      x17, a1             /* 8: cnt */

    addi    a0, sp, 128         /* buf0 = Y1 - X1 */
    addi    a1, sp, 32
    mv      a2, sp
    jal     ra, fe_sub
    mv      a0, sp              /* X1 = Y1 + X1 */
    jal     ra, fe_add

    addi    a0, sp, 128         /* A = buf0 * ymx */
    mv      a2, x17
    jal     ra, fe_mul_ip
    mv      a0, sp              /* B = X1 * ypx */
    mv      a2, x17
    jal     ra, fe_mul_ip
    addi    a0, sp, 96          /* C = T1 * 2dxy */
    mv      a2, x17
    jal     ra, fe_mul_ip

    addi    a0, sp, 64          /* D = 2*Z1 */
    mv      a1, a0
    jal     ra, fe_dbl
    addi    a0, sp, 32          /* H = B + A -> Y */
    mv      a1, sp
    addi    a2, sp, 128
    jal     ra, fe_add
    mv      a0, sp              /* E = B - A -> X (a1, a2 preserved!) */
    jal     ra, fe_sub

    addi    a0, sp, 128         /* F0 = D - C -> buf0 (0xfe0) */
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, fe_sub
    addi    a0, sp, 64          /* G0 = D + C -> Z (0xfa0) */
    jal     ra, fe_add

    mv      a3, x17             /* want_t */
    beqz    a3, 1f
    addi    a0, sp, 96          /* T3 = E * H */
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul
1:
    mv      a0, sp              /* X3 = E * p_F */
    mv      a2, x17
    jal     ra, fe_mul_ip
    addi    a0, sp, 32          /* Y3 = H * p_G */
    mv      a2, x17
    jal     ra, fe_mul_ip
    addi    a0, sp, 64          /* Z3 = F0 * G0 */
    addi    a1, sp, 128
    mv      a2, a0
    jal     ra, fe_mul

    mv      ra, x17             /* pop ext_madd_ra */
    ret

/* === Main: 160 B comb stack + 32 B fe_mul = 192 B; SafeGCD = 208 B peak stack! === */
main:
    addi    sp, sp, -160

    mv      a3, x16             /* r[0] */
    mv      x19, x31

    andi    a4, a3, 1
    addi    s0, a4, -1          /* -(1 - (r[0]&1)) */

    lui     a1, %hi(const_L)
    addi    a1, a1, %lo(const_L)
    mv      a0, sp
    li      t0, 0
    li      a2, 8
    j       .Lodd_first
.Lodd_adj:
    mv      a3, x16
.Lodd_first:
    lw      a4, 0(a1)
    and     a4, a4, s0
    add     a3, a3, a4
    sltu    s1, a3, a4
    add     a3, a3, t0
    sltu    a4, a3, t0
    add     t0, s1, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lodd_adj

    li      a3, 1
    sw      a3, 32(sp)          /* bit 255 = 1 sentinel at word 8 */
    mv      a0, sp
    li      s1, 8
.Lk_shr:
    lw      a3, 0(a0)
    lw      a4, 4(a0)
    srli    a3, a3, 1
    slli    a4, a4, 31
    or      a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, .Lk_shr

    /* Push [w7, w5, w3, w1, w6, w4, w2, w0] -> FIFO0 (x16) */
    addi    a0, sp, 28
    li      s0, 8
.Lpush_k:
    lw      a4, 0(a0)
    mv      x16, a4
    addi    a0, a0, -8
    addi    s0, s0, -1
    bge     a0, sp, 1f
    addi    a0, sp, 24
1:
    bnez    s0, .Lpush_k

    /* === j = 31 Direct 1-Mul Init for Comb 1 === */
    jal     ra, pop_comb_bits
    andi    a3, a3, 7
    slli    a3, a3, 5

    lui     a4, %hi(comb_table_1)
    addi    a4, a4, %lo(comb_table_1)
    add     a2, a4, a3          /* ymx */
    addi    a1, a2, 256         /* ypx */
    addi    a0, sp, 96          /* x2 = ypx - ymx -> T */
    jal     ra, fe_sub
    addi    a0, sp, 128         /* y2 = ypx + ymx -> buf0 */
    jal     ra, fe_add
    mv      a0, sp              /* X = 2*x2 */
    addi    a1, sp, 96
    jal     ra, fe_dbl
    addi    a0, sp, 32          /* Y = 2*y2 */
    addi    a1, sp, 128
    jal     ra, fe_dbl
    addi    a0, sp, 64          /* Z = 4 */
    jal     ra, zero_w8
    li      a3, 4
    sw      a3, 64(sp)
    addi    a0, sp, 96          /* T = x2 * y2 */
    addi    a2, sp, 128
    jal     ra, fe_mul_ip

    li      a3, -32
    mv      x17, a3
    j       .Lcomb0_madd

.Lcomb_loop:
    /* === DBL (4S + 4M) in 160 B 5-slot frame === */
    addi    a0, sp, 96          /* T = X + Y */
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_add
    jal     ra, fe_sqr          /* S = (X+Y)^2 -> T */
    mv      a0, sp              /* A = X^2 -> X */
    jal     ra, fe_sqr
    addi    a0, sp, 32          /* B = Y^2 -> Y */
    jal     ra, fe_sqr
    addi    a0, sp, 64          /* Z^2 -> Z */
    jal     ra, fe_sqr
    mv      a1, a0              /* C = 2*Z^2 -> Z */
    jal     ra, fe_dbl
    addi    a0, sp, 128         /* H' = A + B -> buf0 */
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_add
    addi    a0, sp, 32          /* G' = A - B -> Y (a1, a2 preserved!) */
    jal     ra, fe_sub
    addi    a0, sp, 96          /* E' = H' - S -> T */
    addi    a1, sp, 128
    mv      a2, a0
    jal     ra, fe_sub
    addi    a0, sp, 64          /* F' = G' + C -> Z */
    addi    a1, sp, 32
    mv      a2, a0
    jal     ra, fe_add
    mv      a0, sp              /* X3 = E' * F' -> X */
    addi    a1, sp, 96
    addi    a2, sp, 64
    jal     ra, fe_mul
    addi    a0, sp, 64          /* Z3 = F' * G' -> Z */
    addi    a2, sp, 32
    jal     ra, fe_mul_ip
    addi    a0, sp, 32          /* Y3 = G' * H' -> Y */
    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    addi    a0, sp, 96          /* T3 = E' * H' -> T */
    addi    a2, sp, 128
    jal     ra, fe_mul_ip

    /* === MADD Comb 1 (with T3) === */
    li      a0, 768
    jal     ra, ext_madd

.Lcomb0_madd:
    /* === MADD Comb 0 (no T3) === */
    li      a0, 0
    jal     ra, ext_madd

    mv      a3, x17
    addi    a3, a3, 1
    beqz    a3, .Lcomb_done
    mv      x17, a3
    j       .Lcomb_loop

.Lcomb_done:
    li      s1, 8
.Ldrain_k:
    mv      a3, x16
    addi    s1, s1, -1
    bnez    s1, .Ldrain_k

    /* Freeze Z -> g, Stash X -> FIFO0, Y -> FIFO1, alloc -48 for 208 B SafeGCD frame! */
    addi    a0, sp, 64
    jal     ra, fe_freeze

    mv      a0, sp
    li      s1, 8
.Lstash_xy:
    lw      a3, 0(a0)
    mv      x16, a3
    lw      a4, 32(a0)
    mv      x17, a4
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, .Lstash_xy

    addi    sp, sp, -48         /* 208 B SafeGCD frame (Z is now at 112(sp)!) */
    addi    a0, sp, 112
    mv      a1, sp              /* g at 0(sp) */
    jal     ra, copy_w8
    sw      zero, 32(sp)

    addi    a0, sp, 72          /* f at 72(sp) */
    jal     ra, init_p
    sw      zero, 104(sp)

    addi    a0, sp, 112         /* d at 112(sp) */
    jal     ra, zero_w8

    .align 2
    jal     a0, .Lafter_e0
    .word   0x75022099, 0xa0f99e23, 0x1d132595, 0xa8c68f3f
    .word   0x05ac5242, 0x6c6c8938, 0x41770615, 0x276508b2
.Lafter_e0:
    addi    a1, sp, 144         /* e at 144(sp) */
    jal     ra, copy_w8

    li      a3, -1
    sw      a3, 108(sp)         /* -2*delta in 108(sp) */
    li      s10, 20

    .balign 4
.Lsg_loop:
    addi    s10, s10, -1
    li      t2, 30
    bnez    s10, 1f
    li      t2, 20
1:
    lw      a0, 108(sp)
    lw      a1, 72(sp)
    lw      a2, 0(sp)
    jal     ra, divsteps_n
    mv      a3, t1              /* r */

    srli    t1, s10, 1
    addi    t1, t1, 2
    li      a4, 8
    bltu    t1, a4, 2f
    li      t1, 8
2:
    sw      a0, 108(sp)
    mv      x18, t1
    mv      x18, t0             /* q */
    mv      x18, a3             /* r */

    addi    a0, sp, 36          /* f_new */
    jal     ra, sg_update_fg

    addi    a0, sp, 176         /* d_new */
    jal     ra, sg_update_de

    mv      t1, x18
    mv      s0, x18             /* q */
    mv      s1, x18             /* r */
    beqz    s10, .Lsg_done

    mv      x18, t1
    mv      a0, sp              /* g_new in-place at 0(sp)! */
    jal     ra, sg_update_fg

    addi    a0, sp, 144         /* e_new in-place at 144(sp) */
    jal     ra, sg_update_de

    addi    a0, sp, 36          /* copy f_new -> f */
    addi    a1, sp, 72
    mv      a2, x18
    addi    a2, a2, 1
    jal     ra, copy_w

    addi    a0, sp, 176         /* copy d_new -> d */
    addi    a1, sp, 112
    jal     ra, copy_w8
    j       .Lsg_loop

.Lsg_done:
    addi    a0, sp, 176
    jal     ra, fe_freeze

    addi    a0, sp, 72
    jal     ra, init_p
    addi    a0, sp, 112
    addi    a1, sp, 72
    addi    a2, sp, 176
    jal     ra, fe_sub
    jal     ra, push8_x18
    mv      a0, a2              /* 176(sp) */
    lw      s0, 44(sp)          /* f_new[2] sign word */
    srai    s0, s0, 31
    jal     ra, .Lfrz_cmov_call

    addi    sp, sp, 48          /* back to 160 B frame! d_new is now at 128(sp)! */

    mv      a0, sp
    li      s1, 8
.Lpop_xy:
    mv      a3, x16
    sw      a3, 0(a0)
    mv      a4, x17
    sw      a4, 32(a0)
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, .Lpop_xy

    mv      a0, sp
    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    mv      a0, sp
    jal     ra, fe_freeze

    addi    a2, sp, 128
    jal     ra, fe_mul_ip
    jal     ra, fe_freeze

    lw      a3, 0(sp)
    slli    a3, a3, 31
    lw      a4, 60(sp)
    or      a4, a4, a3
    sw      a4, 60(sp)

    mv      a3, x31
    mv      a4, x19
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2

    addi    a0, sp, 32
    jal     ra, push8_x18
    mv      x19, a3
    c.unimp

/* === Cold helpers & SafeGCD === */
fe_freeze:
    mv      s11, ra
    lw      a3, 28(a0)
    mv      a5, a0
    srai    s0, a3, 31
    slli    a3, a3, 1
    srli    a3, a3, 1
    sw      a3, 28(a0)
    li      s1, 8
    andi    t0, s0, 19
.Ladd_prop:
    lw      a3, 0(a5)
    add     a3, a3, t0
    sltu    t0, a3, t0
    sw      a3, 0(a5)
    addi    a5, a5, 4
    addi    s1, s1, -1
    bnez    s1, .Ladd_prop

    li      t0, 19
    mv      a5, a0
    li      s1, 8
.Lfrz_p2:
    lw      a3, 0(a0)
    add     a4, a3, t0
    sltu    t0, a4, t0
    mv      x18, a4
    addi    a0, a0, 4
    addi    s1, s1, -1
    bnez    s1, .Lfrz_p2
    srai    s0, a4, 31

    mv      a0, a5
    jal     ra, .Lfrz_cmov_call
    slli    a3, a3, 1
    srli    a3, a3, 1
    sw      a3, -4(a0)
    mv      ra, s11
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

.Lsg_mac_step:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulhsu  gp, s0, a3
    mul     a3, s1, a4
    mulhsu  tp, s1, a4
.Lsg_mac_acc:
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

sg_update_de:
    mv      s11, ra
    addi    a1, sp, 112
    addi    a2, sp, 144
    li      t0, 0
    li      t1, 8
    mv      t2, a0
.Lde_loop:
    jal     ra, .Lsg_mac_step
    sw      a5, 0(t2)
    addi    t2, t2, 4
    addi    t1, t1, -1
    bnez    t1, .Lde_loop

    srli    a3, a5, 31
    slli    a5, a5, 1
    slli    t0, t0, 1
    or      t0, t0, a3
    srli    a3, a5, 31
    xori    a3, a3, 1
    sub     t0, t0, a3
    srli    a5, a5, 1
    slli    a3, a3, 31
    or      a5, a5, a3
    sw      a5, 28(a0)

    mv      a1, a0
    li      a3, 19
    mul     a4, t0, a3
    mulh    a5, t0, a3
    srai    gp, a5, 31

    li      t0, 0
    li      a2, 8
.Lde_addm:
    lw      a3, 0(a1)
    add     a3, a3, a4
    sltu    tp, a3, a4
    add     a3, a3, t0
    sw      a3, 0(a1)
    sltu    t1, a3, t0
    add     t0, tp, t1
    mv      a4, a5
    mv      a5, gp
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lde_addm
    mv      ra, s11
    ret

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

copy_w8:
    li      a2, 8
copy_w:
    lw      a4, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, copy_w
    ret

    .balign 4
divsteps_n:
    li      s0, 1
    li      s1, 0
    li      t0, 0
    li      t1, 1
.Lds_loop:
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
    xor     gp, s0, t0
    and     gp, gp, a4
    xor     s0, s0, gp
    add     t0, t0, a5
    slli    s0, s0, 1

    and     a5, s1, a3
    xor     a5, a5, a4
    sub     a5, a5, a4
    xor     gp, s1, t1
    and     gp, gp, a4
    xor     s1, s1, gp
    add     t1, t1, a5
    slli    s1, s1, 1

    .option norvc
    addi    t2, t2, -1
    .option rvc
    bnez    t2, .Lds_loop
    ret

sg_update_fg:
    mv      s11, ra
    addi    a1, sp, 72
    mv      a2, sp
    li      t0, 0
    jal     ra, .Lsg_mac_step
    mv      t2, a5
    addi    t1, t1, -1
.Lfg_loop:
    beqz    t1, 1f
    jal     ra, .Lsg_mac_step
    j       2f
1:
    lw      a3, 0(a1)
    lw      a4, 0(a2)
    mul     a5, s0, a3
    mulh    gp, s0, a3
    mul     a3, s1, a4
    mulh    tp, s1, a4
    jal     ra, .Lsg_mac_acc
2:
    addi    t1, t1, -1
    srli    a3, t2, 30
    slli    a4, a5, 2
    or      a3, a3, a4
    sw      a3, 0(a0)
    mv      t2, a5
    addi    a0, a0, 4
    bgez    t1, .Lfg_loop
    srli    a5, t2, 30
    slli    a3, t0, 2
    or      a5, a5, a3
    sw      a5, 0(a0)
    mv      ra, s11
    ret

/* === .rodata: 1,568 B (32 B const_L + 768 B comb_table_0 + 768 B comb_table_1) === */
    .section .rodata
    .balign 4
const_L:
    .word 0x5cf5d3ed, 0x5812631a, 0xa2f79cd6, 0x14def9de, 0x00000000, 0x00000000, 0x00000000, 0x10000000
comb_table_0:
    .word 0xdb88d0ad, 0xe3e2a813, 0x5bb14dc1, 0x6f40b13d, 0x551e2bd2, 0xc6715425, 0xc464396d, 0x4005b7ae
    .word 0x9d7134b0, 0xe9ded275, 0x547b0a0d, 0xe7bcb593, 0x027344fb, 0x5ebc65f0, 0x89bc80a7, 0x664f358f
    .word 0x5a0dd5c9, 0x1f331b65, 0xc9862bd3, 0x0b545f61, 0x15737833, 0x399789b3, 0x7743d45c, 0x13507390
    .word 0xbf235b3e, 0x124246f7, 0x1ed87dcb, 0xe87e6e54, 0xc1385592, 0x7852ec34, 0x65425f13, 0x7c185a88
    .word 0x84944a2d, 0x82638f91, 0x97823004, 0x6154aead, 0x2fc0acee, 0x78a349df, 0x47e059c0, 0x11aadda4
    .word 0x2f9a71ab, 0x63f880c4, 0x9102063a, 0x450b91b0, 0xd4291bd1, 0x46e97c82, 0xf8a8fb6e, 0x43d2feb3
    .word 0x271a119d, 0x087e74b0, 0x0b0e1f42, 0x67c0e027, 0x0d2b648f, 0xeedc839d, 0xfb9c8a8b, 0x6ae6a096
    .word 0xdc7ef83c, 0xa2a8cb4b, 0x5f93c226, 0x96b5c6fa, 0x0664e3a5, 0xd4ebeb1b, 0xe5c6cf2f, 0x409b4adc
    .word 0x2473383e, 0x4bb0a2c8, 0xd39a4854, 0x8b93d91c, 0xaa458b51, 0x6483c2ee, 0x48086827, 0x4bce9446
    .word 0xae3e68e7, 0x16d2b559, 0x5847acbd, 0x6fc56273, 0x96290875, 0xb9891f54, 0x6ff38a66, 0x43a8fdcf
    .word 0xac044781, 0x99143e05, 0xc6728652, 0x5580fda6, 0x0c15bcd2, 0x3ef484d9, 0x48ce2657, 0x1d9d9c1e
    .word 0x255f8c9c, 0xadcfce6a, 0xc94488ee, 0x8bd87741, 0x04445bfd, 0x093a94d4, 0xfce9148a, 0x7b2511f3
    .word 0xd8bf0c8d, 0xf7891b1f, 0x9f0baec9, 0xb352278b, 0xaccde233, 0x08261739, 0xf2d9c85c, 0x6e688754
    .word 0x77fdd933, 0xccd2fd68, 0x43759e42, 0x82776efe, 0xe497c374, 0xdec4f49f, 0x48248c1a, 0x5e446957
    .word 0x156053a2, 0x057b2ec8, 0xf2fd9129, 0x0dacb426, 0xbd10ddd5, 0xe30d8d20, 0x079bb32e, 0x27b7969d
    .word 0x47fbb842, 0x137eeb67, 0x60811a8b, 0x79df5c75, 0x71f8c89a, 0x5a2ba76f, 0x3bc8ffc2, 0x09952a56
    .word 0x5bec791c, 0xcc80e182, 0xaf6d7625, 0xe0b4a9d0, 0x2fbb2e98, 0x614d357d, 0x63a643da, 0x1c77bb76
    .word 0x6715ebb4, 0x3dd43964, 0x3be4a3f1, 0x114d92f1, 0x57d4c159, 0xe1438b67, 0x7cef6c85, 0x51b57c9c
    .word 0xf5ad1eab, 0x13e0862f, 0x9071d17a, 0xfefa63b9, 0xf3828ceb, 0xd8376693, 0x4a5d055a, 0x0a56e7b1
    .word 0x9ed9afef, 0x974f818e, 0x6b067c19, 0x03333901, 0xa165f0a5, 0x447c9add, 0x141857b5, 0x596404a0
    .word 0xf254cfb9, 0xa36333d9, 0x0defc3da, 0xbef83c54, 0xf56fcaa2, 0x8e96f8c3, 0x4b77adbb, 0x42ccb223
    .word 0x97091ffe, 0x28bd1674, 0x9d4ba708, 0x702995d0, 0x5f00ed94, 0xfb37d31a, 0x9f1412bc, 0x154efbef
    .word 0x908d8281, 0xa7243e5a, 0x8f518cd1, 0x72e18cda, 0x1f8ddcac, 0xf2e3e83b, 0xbd8f7b3c, 0x70d13dba
    .word 0x834350c4, 0x44d53db9, 0xa5f505b4, 0x89299305, 0x5949ff2f, 0xfb22faa2, 0x04657d64, 0x69b968a7
comb_table_1:
    .word 0xb7c21720, 0x3bb73c0b, 0x03085e76, 0xf416407c, 0x3ca22422, 0x921f9140, 0x576a4960, 0x6b454b96
    .word 0x06795b24, 0xa9b24bf6, 0xce1f1f08, 0x50d82ea7, 0x7d5a1de0, 0x67d7d069, 0xfe5d5392, 0x6f158f16
    .word 0x1d47acd4, 0x8ca72a63, 0x625545a4, 0x771779bf, 0x5447f2e1, 0x43acc521, 0xf27bdaee, 0x68329fba
    .word 0x27eccfba, 0x479bb61c, 0xaef184da, 0x55ee8ce7, 0x326335a5, 0x4a5e5d5f, 0xd7e7b894, 0x1499a70f
    .word 0xcdbf78b4, 0x048b5082, 0xfff7fcae, 0x8c4430c7, 0x5de827e8, 0xdb9e844e, 0xa9fd8c08, 0x29db3ea3
    .word 0xf095345e, 0x150465af, 0xd05854ca, 0x5fc08058, 0xe2f6b830, 0x74e7e214, 0x45071132, 0x3b0521de
    .word 0x0c771f68, 0xddebd6a6, 0x8244f936, 0x4f9462e0, 0xf62d60b7, 0xf651df8a, 0x6aa06742, 0x6a762ca6
    .word 0x72684fb0, 0x3ecadb0a, 0x18c4f682, 0x6ddfb9ed, 0x6dbbbaef, 0xa94247e4, 0xadb3d562, 0x2c63df06
    .word 0x4212a2e9, 0x0b80b594, 0xbd3987f7, 0x319f93b8, 0x60c2bbf8, 0x5f3e2c26, 0x60577b46, 0x7afd8bf3
    .word 0xedbafa5d, 0x7c96c758, 0x0698dd84, 0x8cf117ed, 0x19db880e, 0xa0ff4aa2, 0x4e3317b5, 0x427d63cb
    .word 0xff8cf4cd, 0x869e9351, 0xa07b20b3, 0x107e05e1, 0x90d6be78, 0xccea3422, 0xdc013e33, 0x171b767f
    .word 0xbb1dbe2f, 0xafed9f4c, 0xd482b67b, 0xd1d28daa, 0x31bcb174, 0xb81c0041, 0x7787202f, 0x3f49ef0f
    .word 0x4eaaa29c, 0x2ce35b5e, 0x11083992, 0xba70bd10, 0x05d9cdd6, 0x6b7037f9, 0x7c35d0bb, 0x6e567bdb
    .word 0xc83457c9, 0x0ad01123, 0x05810f4a, 0x19bd453e, 0x12b90fcb, 0x79eded88, 0xd969f7a3, 0x65af1fa2
    .word 0x3279c1dc, 0x68141933, 0xfac0680c, 0x1b9e05fa, 0x3e8c549f, 0xbf297e0b, 0x3f5160ec, 0x03d25d27
    .word 0x2c8cdc4a, 0x2e9b3e1c, 0x39292b8f, 0xf301bddb, 0x6f45b448, 0x908063db, 0x25c80dff, 0x03d2a9b1
    .word 0xca43e286, 0x566116b9, 0xbbd4f4f7, 0xd6a8ca5f, 0xc858a30c, 0x824791e5, 0x19538a2c, 0x35de5c5d
    .word 0x32a272ca, 0xa3d1505c, 0xfc612de9, 0x68057c0a, 0x5dfa34ed, 0x8eae5b85, 0xb10e734b, 0x0d2ad11a
    .word 0x795bb18c, 0x7aa09ead, 0xfc17c1a1, 0x856f45ff, 0x4697e883, 0x8971fc36, 0xc0289e1b, 0x1a2858a1
    .word 0xc7ae63c8, 0x10099aed, 0xca08c37a, 0x9d6e09fe, 0x18b1fee7, 0x1a209b16, 0x71ee96d0, 0x15409ae5
    .word 0xa830954a, 0x36fd5871, 0x4f8cb00b, 0x8b762d2b, 0x2f461d06, 0xbb20f492, 0xa7b9f3df, 0x438cd771
    .word 0x21a4d420, 0x8422ad2e, 0x49d4c071, 0x062d6951, 0xa850bb04, 0xd3b6c90a, 0xc1e4960e, 0x6fe1d685
    .word 0xc82322b7, 0xb7d2174e, 0x62f399a0, 0x7ee90263, 0x1ba440a2, 0xaeb2f04b, 0xf743ef8b, 0x42fda3c8
    .word 0xba8dd8fc, 0xfd788e43, 0x5eb4e217, 0x30fae1c2, 0x00568551, 0xbd60c01e, 0xf35c4364, 0x066f5248
