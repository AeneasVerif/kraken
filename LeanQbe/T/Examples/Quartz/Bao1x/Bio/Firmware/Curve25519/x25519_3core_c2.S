/* Core 2 (3-core X25519 Stage 3): z3 + C/B/CB/t/z3' + b30-centered SafeGCD (d', e') + fe_freeze/cneg offload!
 * Stage-3 wins & Concurrency Hardening:
 *   - Eliminated x18 self-push deadlock via dual-entry fe_mul_mem (-14,280 cyc!)
 *   - Swap-mask forwarding from C0 (mv a2, x18 BEFORE pushing z3 -> x19 closes iter-boundary x19 race!)
 *   - 2-bit alternating event (bits 1 & 2, 2 <-> 4) set after CB[6] -> x19 (closes CB vs E race!)
 *   - 0-mis32 FUSED_C and register-fed FUSED_DACB_SUB_REG -> FE_SQR_REG_INPUT (-13,500 cyc!)
 *   - 156 B b30-centered single-pass sg_update_de (-220 B, d'+e' 100% hidden behind C1!)
 *   - Owns fe_freeze + CT cneg (frees ~158 B on C0 for sg_limb0!)
 * Stack layout (136 B frame -> peak_stack = 196 B):
 *   0(sp):   z3 (32 B)             [safegcd: d0 / freeze buf]
 *   32(sp):  x3 / t (32 B)         [safegcd: e0]
 *   64(sp):  C / CB (32 B)         [safegcd: d1]
 *   96(sp):  x1 (32 B, persistent) [safegcd: e1]
 *   128(sp): iter (4 B)
 *   132(sp): ev_bit (4 B, init 2, alternates 2 <-> 4)
 */
#define MUL_A_DUAL_FIFO x18
#define FE_SQR_REG_INPUT
#define NEED_SAFEGCD_DE
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "x25519_3core_common.inc"
    .align 2
#include "x25519_3core_safegcd.inc"

    .balign 4
    .option norvc
    nop
    nop
    .option rvc
main:
    addi    sp, sp, -136
    /* Pop x1 (96..127) <- FIFO2 (8 words only; k stays on C0!) and init z3 = 1 at 0(sp) */
    mv      gp, sp
    li      t0, 8
.Linit2:
    mv      a4, x18
    sw      a4, 96(gp)
    sw      zero, 0(gp)
    addi    gp, gp, 4
    addi    t0, t0, -1
    bnez    t0, .Linit2
    li      a0, 1
    sw      a0, 0(sp)

    li      a3, 255
    sw      a3, 128(sp)         /* iter = 255 */
    li      a3, 2
    sw      a3, 132(sp)         /* ev_bit = bit 1 (alternates 2 <-> 4) */

    .balign 4
.Lc2_loop:
    /* Pop swap mask a2 <- C0 (x18) FIRST (HB guarantees C0 already finished pushing iter t-1 E -> x19!) */
    mv      a2, x18

    /* Phase 0 + C: Push z3[7, 0..6] -> FIFO3, pop x3_new <- FIFO2 -> 32(sp),
     * then 0-mis32 single-pass pre-fold cswap(z3, pop(z2 <- F2, limb 7 first!)) + x3_new -> 64(sp)! */
.macro FUSED_C_STEP idx
    lw      a3, (\idx*4)(sp)    /* 2B (0->2) */
    mv      a4, x18             /* 2B (2->0) */
    xor     s0, a4, a3          /* 4B (0->0) */
    and     s0, s0, a2          /* 2B (0->2) */
    xor     a3, a3, s0          /* 2B (2->0) */
    lw      a4, (32+\idx*4)(sp) /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    s1, a3, a4          /* 4B (0->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    sw      a3, (64+\idx*4)(sp) /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    .option norvc
    add     t0, t0, s1          /* 4B (0->0) */
    .option rvc
.endm
    mv      a0, sp
    FIFO_PUSH_7FIRST x19, a0
    addi    a0, sp, 32
    FIFO_POP x18, a0
    .balign 4
    lw      a3, 28(sp)          /* 2B (0->2) */
    mv      a4, x18             /* 2B (2->0) */
    xor     s0, a4, a3          /* 4B (0->0) */
    and     s0, s0, a2          /* 2B (0->2) */
    xor     a3, a3, s0          /* 2B (2->0) */
    lw      a4, 60(sp)          /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    add     a5, a3, a4          /* 4B (0->0) */
    sltu    t0, a5, a4          /* 4B (0->0) */
    srli    a3, a5, 31          /* 4B (0->0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a5, a5, 1           /* 2B (2->0) */
    or      t0, t0, a3          /* 4B (0->0) */
    mul     t0, t0, s1          /* 4B (0->0) */
    .option norvc
    srli    a5, a5, 1           /* 4B (0->0) -> pc%4==0 for FUSED_C_STEP 0! */
    .option rvc
    FUSED_C_STEP 0
    FUSED_C_STEP 1
    FUSED_C_STEP 2
    FUSED_C_STEP 3
    FUSED_C_STEP 4
    FUSED_C_STEP 5
    FUSED_C_STEP 6
    add     a5, a5, t0          /* 2B (0->2) */
    sw      a5, 92(sp)          /* 2B (2->0) */

    /* Phase 3: CB = C * pop(B <- FIFO2, sent in-order 0..7!) -> 64(sp) */
    addi    a0, sp, 64
    addi    a2, sp, 64
    jal     ra, fe_mul

    /* Push CB[7 (live in a2!), 0..6] -> Core 1 (x19), THEN set 2-bit alternating event to unblock C0's fe_e_t2! */
    mv      x19, a2
    .irp off, 0, 4, 8, 12, 16, 20, 24
        lw      a4, \off(a0)
        mv      x19, a4
    .endr
    .balign 4
    lw      a3, 132(sp)         /* 2B (0->2) */
    mv      x28, a3             /* 2B (2->0) signal C0: CB[6] pushed -> x19! */
    xori    a3, a3, 6           /* 4B (0->0) */
    sw      a3, 132(sp)         /* 2B (0->2) */

    /* Phase 4: 0-mis32 single-pass pre-fold pop(DA <- x18, 7-first) - CB (64(sp), CB[7] in a2!)
     * directly into fe_sqr input regs (a1, a2, s0, s1, gp, tp, x26, x27)! ZERO store/reload! */
.macro FUSED_DACB_SUB_REG idx, r_dst
    mv      a3, x18             /* 2B (0->2) */
    lw      a4, (64+\idx*4)(sp) /* 2B (2->0) */
    sltu    t1, a3, t0          /* 4B (0->0) */
    sub     a3, a3, t0          /* 4B (0->0) */
    sltu    t0, a3, a4          /* 4B (0->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    mv      \r_dst, a3          /* 2B (2->0) */
    .option norvc
    add     t0, t0, t1          /* 4B (0->0) */
    .option rvc
.endm
    .balign 4
    mv      a3, x18             /* 2B (0->2) DA[7] */
    li      t1, 19              /* 2B (2->0) */
    sltu    t0, a3, a2          /* 4B (0->0) a2 = CB[7] */
    sub     a3, a3, a2          /* 2B (0->2) */
    slli    t0, t0, 1           /* 2B (2->0) */
    srli    a4, a3, 31          /* 4B (0->0) */
    sub     t0, t0, a4          /* 4B (0->0) */
    .option norvc
    addi    t0, t0, 1           /* 4B (0->0) */
    .option rvc
    mul     t0, t0, t1          /* 4B (0->0) */
    lui     a5, 0x80000         /* 4B (0->0) */
    .option norvc
    or      a5, a5, a3          /* 4B (0->0) -> pc%4==0 for FUSED_DACB_SUB_REG 0! */
    .option rvc
    FUSED_DACB_SUB_REG 0, a1
    FUSED_DACB_SUB_REG 1, a2
    FUSED_DACB_SUB_REG 2, s0
    FUSED_DACB_SUB_REG 3, s1
    FUSED_DACB_SUB_REG 4, gp
    FUSED_DACB_SUB_REG 5, tp
    FUSED_DACB_SUB_REG 6, x26
    sub     x27, a5, t0         /* 4B (0->0) */
    .option norvc
    addi    a0, sp, 32          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_sqr          /* 4B (0->0) t = (DA - CB)^2 -> 32(sp)! */

    /* Phase 5: z3' = x1 (96(sp)) * t (32(sp)) -> 0(sp) via fe_mul_mem (ZERO x18 self-push!) */
    .balign 4
    mv      a0, sp              /* 2B (0->2) */
    addi    a1, sp, 96          /* 2B (2->0) */
    .option norvc
    addi    a2, sp, 32          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_mul_mem      /* 4B (0->0) */

    lw      a3, 128(sp)         /* 2B (0->2) */
    .option norvc
    addi    a3, a3, -1          /* 4B -> wait: 2B+4B+2B -> bnez at %0! */
    .option rvc
    sw      a3, 128(sp)         /* 2B */
    bnez    a3, .Lc2_loop       /* 4B (0->0) */
.Lc2_loop_done:
    mv      a2, x18             /* wait for C0 final swap mask (HB guarantees E_254 -> F3 finished!) */

    /* Final cswap: push z3 -> FIFO3 (Core 1) */
    mv      gp, sp
    li      t1, 8
.Lc2_final_sw:
    lw      a3, 0(gp)
    mv      x19, a3
    addi    gp, gp, 4
    addi    t1, t1, -1
    bnez    t1, .Lc2_final_sw

    /* Pop final z2 <- x18 (from C1), freeze z2, push z2[0..7] -> x16 (C0 g) BEFORE z2[0] -> x17 (C1 g0)! */
    jal     ra, .Lc2_pop_x18
    mv      a0, sp
    jal     ra, fe_freeze
    jal     ra, .Lc2_push_x16   /* g[0..7] -> C0 FIRST (strict HB before g0 -> C1!) */
    lw      a4, 0(sp)
    mv      x17, a4             /* g0 -> C1 AFTER g[0..7] -> F0! */

    /* Post-ladder 3-core Bernstein-Yang safegcd worker: BOTH d' and e' locally (b30-centered single-pass)!
     * 19 full iters (30 steps) + stripped 20th iter (20 steps, d_new only) = 590 steps!
     * 0..31(sp)=d, 32..63(sp)=e, 64..95(sp)=d_new, 96..127(sp)=e_new, 128(sp)=iter */
    mv      gp, sp
    li      t1, 8
.Lc2_sg_zero:
    sw      zero, 0(gp)
    addi    gp, gp, 4
    addi    t1, t1, -1
    bnez    t1, .Lc2_sg_zero

    /* Init e = 2^-590 mod p at 32..63(sp) (0 std + 0 ext BIO errata!) */
    li      a3, 0x75022099
    sw      a3, 32(sp)
    li      a3, 0x507ccf11
    slli    a3, a3, 1
    ori     a3, a3, 1
    sw      a3, 36(sp)
    li      a3, 0x1d132595
    sw      a3, 40(sp)
    li      a3, 0xa8c68f3f
    sw      a3, 44(sp)
    li      a3, 0x05ac5242
    sw      a3, 48(sp)
    li      a3, 0x6c6c8938
    sw      a3, 52(sp)
    li      a3, 0x41770615
    sw      a3, 56(sp)
    li      a3, 0x276508b2
    sw      a3, 60(sp)

    li      a3, 10
    sw      a3, 128(sp)

    .balign 4
.Lc2_sg_loop:
    /* Odd step (1, 3, ..., 19): (0, 32) -> (64, 96) */
    mv      s0, x18
    mv      s1, x18
    addi    a0, sp, 64
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, sg_update_de

    mv      s0, x18
    mv      s1, x18
    addi    a0, sp, 96
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, sg_update_de

    /* Even step (2, 4, ..., 20): (64, 96) -> (0, 32); on step 20 skip e_new! */
    mv      s0, x18
    mv      s1, x18
    mv      a0, sp
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, sg_update_de

    lw      t1, 128(sp)
    addi    t1, t1, -1
    sw      t1, 128(sp)
    beqz    t1, .Lc2_out_d_start

    mv      s0, x18
    mv      s1, x18
    addi    a0, sp, 32
    addi    a1, sp, 64
    addi    a2, sp, 96
    jal     ra, sg_update_de
    j       .Lc2_sg_loop

.Lc2_out_d_start:
    /* Freeze d at 0(sp), pop f_sign <- x18 (C0), CT cneg(d, f_sign) -> push z_inv -> x16 (C0)! */
    mv      a0, sp
    jal     ra, fe_freeze

    mv      s0, x18             /* f_sign <- C0 */
    srai    s0, s0, 31
    li      t0, 18
    mv      a0, sp
    li      t1, 8
.Lc2_cneg:
    lw      a4, 0(a0)
    not     a3, a4
    sltu    t2, a3, t0
    sub     a3, a3, t0
    mv      t0, t2
    xor     a3, a3, a4
    and     a3, a3, s0
    xor     a4, a4, a3
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Lc2_cneg
    slli    a4, a4, 1
    srli    a4, a4, 1
    sw      a4, 28(sp)

    jal     ra, .Lc2_push_x16   /* z_inv -> C0 */

    /* Pop final product out = x2 * z_inv <- x18 (C0), freeze, push to host FIFO2 (x18), ack C0 via x16! */
    jal     ra, .Lc2_pop_x18
    mv      a0, sp
    jal     ra, fe_freeze

    mv      gp, sp
    li      t1, 8
.Lc2_out_host:
    lw      a4, 0(gp)
    mv      x18, a4
    addi    gp, gp, 4
    addi    t1, t1, -1
    bnez    t1, .Lc2_out_host
    mv      x16, zero           /* ack C0 to stop x31 timer & halt! */

.Lc2_done:
    j       .Lc2_done

/* Cold-path FIFO helpers (operate on 0..31(sp)) */
.Lc2_pop_x18:
    mv      gp, sp
    li      t1, 8
1:  mv      a4, x18
    sw      a4, 0(gp)
    addi    gp, gp, 4
    addi    t1, t1, -1
    bnez    t1, 1b
    ret

.Lc2_push_x16:
    mv      gp, sp
    li      t1, 8
1:  lw      a4, 0(gp)
    mv      x16, a4
    addi    gp, gp, 4
    addi    t1, t1, -1
    bnez    t1, 1b
    ret

/* Compact fe_freeze (in-place a0, 32 B stack, saves ra in x26) */
fe_freeze:
    addi    sp, sp, -32
    mv      x26, ra
    lw      a5, 28(a0)
    srli    t0, a5, 31
    slli    a5, a5, 1
    srli    a5, a5, 1
    sw      a5, 28(a0)
    li      t1, 19
    mul     t0, t0, t1
    mv      a1, a0
    jal     ra, .Lfrz_add

    li      t0, 19
    mv      a1, sp
    jal     ra, .Lfrz_add

    srai    t0, a4, 31
    slli    a4, a4, 1
    srli    a4, a4, 1
    sw      a4, 28(sp)

    mv      s0, a0
    mv      a1, sp
    li      a2, 8
.Lfrz_sel:
    lw      a3, 0(s0)
    lw      a4, 0(a1)
    xor     a4, a4, a3
    and     a4, a4, t0
    xor     a3, a3, a4
    sw      a3, 0(s0)
    addi    s0, s0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, .Lfrz_sel

    mv      ra, x26
    addi    sp, sp, 32
    ret

.Lfrz_add:
    mv      s0, a0
    li      a2, 8
1:
    lw      a3, 0(s0)
    add     a4, a3, t0
    sltu    t0, a4, t0
    sw      a4, 0(a1)
    addi    s0, s0, 4
    addi    a1, a1, 4
    addi    a2, a2, -1
    bnez    a2, 1b
    ret
