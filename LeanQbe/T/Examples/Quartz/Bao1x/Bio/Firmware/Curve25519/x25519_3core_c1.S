/* Core 1 (3-core X25519 Stage 3): x3, z2 + D/DA/x3'/z2' + pure SWAR divstep2 master (NO sg_update_fg!)
 * Stage-3 wins:
 *   - Swap-mask forwarding from C0 (drops k storage/extract/reload -> frees ~146 B + ~10k cyc!)
 *   - 100 B stack frame (peak_stack = 156 B, -76 B!)
 *   - 0-mis32 FUSED_D_REG_W0 (-1,020 cyc)
 *   - DA[7] kept in a2 across push + FUSED_DACB (-2,550 cyc)
 *   - Register-fed FUSED_DACB_REG -> FE_SQR_REG_INPUT (-13,515 cyc, -26 B!)
 *   - 4x-unrolled fe_mul_bfifo popping E <- x19 directly in Pass 1 (-8,160 cyc!)
 *   - Pure m = -delta - 1/2 SWAR divstep2 master (receives f0, g0 <- x17 in 170 cyc!)
 * Stack layout (100 B frame -> peak_stack = 156 B):
 *   0(sp):   x3 (32 B)         [safegcd: 0=ra, 4=iter]
 *   32(sp):  z2 (32 B)
 *   64(sp):  D / DA / E (32 B)
 *   96(sp):  iter (4 B)
 */
#define MUL_A_ALWAYS_FIFO x17
#define MUL_B_BFIFO       x19
#define FE_SQR_REG_INPUT
#define NEED_SAFEGCD_DIVSTEPS
#define DIVSTEPS_UNROLL1
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "x25519_3core_common.inc"
    .align 2
#include "x25519_3core_safegcd.inc"

    .align 2
main:
    addi    sp, sp, -100
    /* Wait ONCE for Core 0 to finish popping u from FIFO1 (event bit 0);
     * after this mv a0, x30, x30 is never read again so x26 & x27 are 100% free GPRs! */
    li      a0, 1
    mv      x27, a0
    mv      a0, x30

    /* Pop x1 <- FIFO1 -> 0(sp) (initial x3 = x1), init z2 = 0 at 32(sp) */
    mv      a0, sp
    li      a1, 8
.Lpop_x1_1:
    mv      a4, x17
    sw      a4, 0(a0)
    sw      zero, 32(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lpop_x1_1

    li      a3, 255
    sw      a3, 96(sp)          /* iter = 255 */

    .balign 4
.Lc1_loop:
    /* Pop forwarded swap mask a2 <- C0 (x17) */
    .option norvc
    mv      a2, x17             /* 4B (0->0) */
    .option rvc

    /* Phase 0x: Full 8x-unrolled fused cswap(x3, x2) + push x3->F0 + stream x3_new->F2 (0 mis32!) */
    .irp idx, 0, 1, 2, 3, 4, 5, 6, 7
        lw      a3, (\idx*4)(sp)
        mv      x16, a3
        mv      a4, x17
        xor     a4, a4, a3
        and     a4, a4, a2
        xor     a3, a3, a4
        sw      a3, (\idx*4)(sp)
        mv      x18, a3
    .endr

    /* Phase 0z: Full 8x-unrolled fused cswap(z2, z3) limb 7 FIRST -> z3_new in regs (x27, a0, a1, gp, tp, t0, t1, t2), 0 mis32! */
    lw      a3, 60(sp)
    mv      a4, x19
    xor     a5, a4, a3
    mv      x18, a3
    and     a5, a5, a2
    xor     a3, a3, a5
    mv      x16, a3
    xor     x27, a4, a5         /* z3_new[7] -> x27 */
.macro P0Z_REG idx, r_dst
    lw      a3, (32+\idx*4)(sp) /* 2B (0->2) */
    mv      a4, x19             /* 2B (2->0) */
    xor     a5, a4, a3          /* 4B (0->0) */
    mv      x18, a3             /* 2B (0->2) */
    and     a5, a5, a2          /* 2B (2->0) */
    xor     a3, a3, a5          /* 2B (0->2) */
    mv      x16, a3             /* 2B (2->0) */
    xor     \r_dst, a4, a5      /* 4B (0->0) */
.endm
    P0Z_REG 0, a0
    P0Z_REG 1, a1
    P0Z_REG 2, gp
    P0Z_REG 3, tp
    P0Z_REG 4, t0
    P0Z_REG 5, t1
    P0Z_REG 6, t2

    /* Phase 2: Register-fed 0-mis32 single-pass pre-fold D = x3_new (0(sp)) - z3_new (regs) -> 64(sp) */
    .option norvc
    lw      a3, 28(sp)          /* 4B (0->0) */
    .option rvc
    sltu    s0, a3, x27         /* 4B (0->0) */
    sub     a3, a3, x27         /* 4B (0->0) */
    srli    s1, a3, 31          /* 4B (0->0) */
    slli    s0, s0, 1           /* 2B (0->2) */
    sub     s0, s0, s1          /* 2B (2->0) */
    addi    s0, s0, 1           /* 2B (0->2) */
    li      s1, 19              /* 2B (2->0) */
    mul     s0, s0, s1          /* 4B (0->0) */
    lui     a5, 0x80000         /* 4B (0->0) */
    or      a5, a5, a3          /* 2B (0->2) */
.macro FUSED_D_REG_C idx, r_src
    lw      a3, (\idx*4)(sp)    /* 2B (2->0) */
    sltu    s1, a3, s0          /* 4B (0->0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0->0) */
    .option rvc
    sltu    s0, a3, \r_src      /* 4B (0->0) */
    sub     a3, a3, \r_src      /* 2B (0->2) for a0/a1! */
    sw      a3, (64+\idx*4)(sp) /* 2B (2->0) */
    add     s0, s0, s1          /* 2B (0->2) */
.endm
.macro FUSED_D_REG_W2 idx, r_src
    lw      a3, (\idx*4)(sp)    /* 2B (2->0) */
    sltu    s1, a3, s0          /* 4B (0->0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0->0) */
    .option rvc
    sltu    s0, a3, \r_src      /* 4B (0->0) */
    sub     a3, a3, \r_src      /* 4B (0->0) */
    sw      a3, (64+\idx*4)(sp) /* 2B (0->2) */
    add     s0, s0, s1          /* 2B (2->0) */
.endm
.macro FUSED_D_REG_W0 idx, r_src
    .option norvc
    lw      a3, (\idx*4)(sp)    /* 4B (0->0) */
    .option rvc
    sltu    s1, a3, s0          /* 4B (0->0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0->0) */
    .option rvc
    sltu    s0, a3, \r_src      /* 4B (0->0) */
    sub     a3, a3, \r_src      /* 4B (0->0) */
    sw      a3, (64+\idx*4)(sp) /* 2B (0->2) */
    add     s0, s0, s1          /* 2B (2->0) */
.endm
    FUSED_D_REG_C  0, a0
    FUSED_D_REG_C  1, a1
    FUSED_D_REG_W2 2, gp
    FUSED_D_REG_W0 3, tp
    /* Limb 4 + Limb 5: hoist add s0,s0,s1 after 16-bit c.lwsp a3,20(sp) to avoid 32-bit lw imm=20 (BUG2)! */
    .option norvc
    lw      a3, 16(sp)          /* 4B (0->0) */
    .option rvc
    sltu    s1, a3, s0          /* 4B (0->0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0->0) */
    .option rvc
    sltu    s0, a3, t0          /* 4B (0->0) */
    sub     a3, a3, t0          /* 4B (0->0) */
    sw      a3, 80(sp)          /* 2B (0->2) */
    lw      a3, 20(sp)          /* 2B c.lwsp (2->0) — 0 BIO errata! */
    .option norvc
    add     s0, s0, s1          /* 4B (0->0) */
    .option rvc
    sltu    s1, a3, s0          /* 4B (0->0) */
    .option norvc
    sub     a3, a3, s0          /* 4B (0->0) */
    .option rvc
    sltu    s0, a3, t1          /* 4B (0->0) */
    sub     a3, a3, t1          /* 4B (0->0) */
    sw      a3, 84(sp)          /* 2B (0->2) */
    add     s0, s0, s1          /* 2B (2->0) */
    FUSED_D_REG_W0 6, t2
    sub     a5, a5, s0          /* 2B (0->2) */
    sw      a5, 92(sp)          /* 2B (2->0) */

    /* Phase 3: DA = pop(A <- x17) * D -> 64(sp), push DA[7 (live in a2!)] -> Core 2 (x18);
     * DA[0..6] -> x18 push is fused directly into FUSED_DACB_REG_E/O (saves 7x lw/iter!). */
    addi    a0, sp, 64
    addi    a2, sp, 64
    jal     ra, fe_mul
    mv      x18, a2             /* DA[7] live in a2 from .Lreduce512! */

    /* Phase 4: 0-mis32 single-pass pre-fold DA (64(sp), DA[7] in a2!) + push DA[0..6]->x18 + pop(CB <- x19, 7-first!)
     * directly into fe_sqr input registers (a1, a2, s0, s1, gp, tp, x26, x27)! ZERO double-load of DA! */
.macro FUSED_DACB_REG_E idx, r_dst
    lw      a3, (64+\idx*4)(sp) /* 2B (0->2) */
    mv      x18, a3             /* 2B (2->0) push DA[idx] -> C2 */
    mv      a4, x19             /* 2B (0->2) */
    add     a3, a3, a4          /* 2B (2->0) */
    sltu    t1, a3, a4          /* 4B (0->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    mv      \r_dst, a3          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    add     t0, t0, t1          /* 2B (0->2) */
.endm
.macro FUSED_DACB_REG_O idx, r_dst
    lw      a3, (64+\idx*4)(sp) /* 2B (2->0) */
    mv      x18, a3             /* 2B (0->2) push DA[idx] -> C2 */
    mv      a4, x19             /* 2B (2->0) */
    .option norvc
    add     a3, a3, a4          /* 4B (0->0) */
    .option rvc
    sltu    t1, a3, a4          /* 4B (0->0) */
    add     a3, a3, t0          /* 2B (0->2) */
    mv      \r_dst, a3          /* 2B (2->0) */
    sltu    t0, a3, t0          /* 4B (0->0) */
    .option norvc
    add     t0, t0, t1          /* 4B (0->0) */
    .option rvc
.endm
    .balign 4
    mv      a4, x19             /* 2B (0->2) CB[7] */
    li      t1, 19              /* 2B (2->0) */
    add     a5, a2, a4          /* 4B (0->0) DA[7] + CB[7] */
    sltu    t0, a5, a4          /* 4B (0->0) */
    srli    a3, a5, 31          /* 4B (0->0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a5, a5, 1           /* 2B (2->0) */
    or      t0, t0, a3          /* 4B (0->0) */
    mul     t0, t0, t1          /* 4B (0->0) */
    .option norvc
    srli    a5, a5, 1           /* 4B (0->0) -> pc%4==0 for FUSED_DACB_REG_E 0! */
    .option rvc
    FUSED_DACB_REG_E 0, a1
    FUSED_DACB_REG_O 1, a2
    FUSED_DACB_REG_E 2, s0
    FUSED_DACB_REG_O 3, s1
    FUSED_DACB_REG_E 4, gp
    FUSED_DACB_REG_O 5, tp
    FUSED_DACB_REG_E 6, x26
    add     a5, a5, t0          /* 2B (2->0) */
    mv      x27, a5             /* 2B (0->2) */
    mv      a0, sp              /* 2B (2->0) */
    jal     ra, fe_sqr          /* 4B (0->0) x3' = (DA + CB)^2 -> 0(sp)! */

    /* Phase 5: z2' = pop(t2 <- x17) * pop(E <- x19, stored to 64(sp) in Pass 1!) -> 32(sp) */
    addi    a0, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_mul_bfifo

    lw      a3, 96(sp)          /* 2B */
    .option norvc
    addi    a3, a3, -1          /* 4B -> aligns bnez to pc%4==0! */
    .option rvc
    sw      a3, 96(sp)          /* 2B */
    bnez    a3, .Lc1_loop       /* 4B (0->0) */
.Lc1_loop_done:

    /* Final distributed cswap: pop final swap mask <- x17, push x3 -> x16, drain x2 <- x17,
     * cswap(z2, z3 <- x19) and stream final z2 -> x18 (Core 2 freezes & distributes!). */
    mv      a2, x17
    mv      a0, sp
    li      a1, 8
.Lc1_fpush:
    lw      a3, 0(a0)
    mv      x16, a3
    mv      a4, x17
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc1_fpush

    li      a1, 8
.Lc1_fsw_z:
    lw      a3, 0(a0)
    mv      a4, x19
    xor     a4, a4, a3
    and     a4, a4, a2
    xor     a3, a3, a4
    mv      x18, a3             /* final z2 -> Core 2 (x18)! */
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc1_fsw_z

    /* Post-ladder Pure SWAR divstep2 Master (NO sg_update_fg! 0(sp)=ra, 4(sp)=iter):
     * Receives frozen g0 <- x17 from C2, then (f0', g0') <- x17 from C0 in 170 cyc! */
    li      a0, -1              /* m = -delta - 1/2 = -1 */
    li      a1, -19             /* f0 = p[0] = -19 */
    mv      a2, x17             /* g0 = frozen z2[0] <- C2 */
    li      a3, 20
    sw      a3, 4(sp)           /* iter = 20 */

    .balign 4
.Lc1_sg_loop:
    lw      a3, 4(sp)
    addi    a3, a3, -1
    sw      a3, 4(sp)           /* rem = 19..0 */
#ifdef DIVSTEPS_UNROLL5
    li      t2, 3               /* 3*5 = 15 (+15 = 30) */
    bnez    a3, 1f
    li      t2, 2               /* 2*5 = 10 (+10 = 20) */
#else
    li      t2, 15              /* 15 (+15 = 30) */
    bnez    a3, 1f
    li      t2, 10              /* 10 (+10 = 20) */
#endif
1:
    jal     ra, divsteps_n      /* a0=m', s0=u, s1=v, t0=q, t1=r */

    /* Push (u, v) -> C2 (x18) BEFORE C0 (x16) (formally orders x18 before C0's f_sign on rem==0!) */
    mv      x18, s0
    mv      x18, s1
    mv      x16, s0
    mv      x16, s1

    lw      a3, 4(sp)
    beqz    a3, .Lc1_done

    mv      x18, t0
    mv      x18, t1
    mv      x16, t0
    mv      x16, t1

    mv      a1, x17             /* f0' <- C0 (170 cyc sg_limb0!) */
    mv      a2, x17             /* g0' <- C0 */
    j       .Lc1_sg_loop

.Lc1_done:
    j       .Lc1_done
