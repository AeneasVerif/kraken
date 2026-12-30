/* Core 0 (3-core X25519 Stage 3): x2 + B/A/BB/AA/E/a24*E/x2' + swap-mask fwd + pipelined SafeGCD (f,g owner)
 * Concurrency-hardened:
 *   - Swap-mask forwarding: mv x17, a2 BEFORE mv x18, a2 (hardware HB via t2 on x17!)
 *   - B[4..7] -> x18 pushed BEFORE A[7] -> x17 (closes B vs DA race on x18!)
 *   - 2-bit alternating event (bits 1 & 2, 2 <-> 4) before fe_e_t2 (closes CB vs E race on x19!)
 *   - Pipelined SafeGCD: sg_limb0(f0, g0) -> x17 in 170 cyc, local sg_update_fg for f & g; fe_freeze offloaded to C2!
 * Stack layout (148 B ladder -> peak_stack = 208 B; 180 B SafeGCD leaf <= 208 B):
 *   0(sp):   x2 (32 B) [Phase 4: t2 scratch]
 *   32(sp):  z2 (Phase 1..2) -> A / AA (Phase 2..5) (32 B) [post: z_inv]
 *   64(sp):  B / BB / init x1 (32 B)
 *   96(sp):  k[0..6] (28 B), 124(sp): k_word (4 B)
 *   128(sp): inner_cnt (4 B), 132(sp): swap (4 B), 136(sp): k_ptr (4 B), 140(sp): start_cycle (4 B), 144(sp): ev_bit (4 B)
 */
#define NEED_FE_E_T2
#define NEED_SAFEGCD_FG
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "x25519_3core_common.inc"
#include "x25519_3core_safegcd.inc"

    .align 2
main:
    addi    sp, sp, -148

    /* Pop k from FIFO0 -> 96(sp), u from FIFO1 -> 64(sp) */
    addi    a0, sp, 64
    li      a2, 8
.Lpop_ku:
    mv      a4, x16
    sw      a4, 32(a0)
    mv      a4, x17
    sw      a4, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lpop_ku

    /* Signal Core 1 (event bit 0) that FIFO1 is free */
    li      a0, 1
    mv      x28, a0

    /* Start cycle timer */
    mv      a0, x31
    sw      a0, 140(sp)

    /* Clamp k (at 96..127(sp)) */
    lw      a0, 96(sp)
    andi    a0, a0, -8
    sw      a0, 96(sp)
    lw      a0, 124(sp)
    slli    a0, a0, 1
    srli    a0, a0, 1
    lui     a1, 0x40000
    or      a0, a0, a1
    sw      a0, 124(sp)

    /* Clear bit 255 of u (x1 at 64..95(sp)) */
    lw      a0, 92(sp)
    slli    a0, a0, 1
    srli    a0, a0, 1
    sw      a0, 92(sp)

    /* Broadcast ONLY x1 (64..95) -> Core 1 (FIFO1) and Core 2 (FIFO2) (k stays local on C0!) */
    addi    a0, sp, 64
    li      a2, 8
.Lbcast_x1:
    lw      a4, 0(a0)
    mv      x17, a4
    mv      x18, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lbcast_x1

    /* Init x2 = 1 at 0(sp) */
    mv      a0, sp
    li      a2, 8
.Linit_x2:
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Linit_x2
    li      a0, 1
    sw      a0, 0(sp)

    /* Init register-shifted k_word loop: k_word = k[7] << 1 at 124(sp), inner_cnt = 31, k_ptr = &k[7], ev_bit = 2 */
    lw      a3, 124(sp)
    slli    a3, a3, 1
    sw      a3, 124(sp)
    addi    a3, sp, 124
    sw      a3, 136(sp)         /* k_ptr = &k[7] */
    li      a3, 31
    sw      a3, 128(sp)         /* inner_cnt = 31 */
    sw      zero, 132(sp)       /* swap = 0 */
    li      a3, 2
    sw      a3, 144(sp)         /* ev_bit = bit 1 (alternates 2 <-> 4) */

    .balign 4
.Lc0_ladder:
    /* Extract k_t via MSB shift of k_word, then forward swap mask a2 -> C1 (x17) BEFORE C2 (x18)! */
    lw      a4, 124(sp)
    lw      a5, 132(sp)
    srli    a3, a4, 31
    slli    a4, a4, 1
    sw      a4, 124(sp)
    sw      a3, 132(sp)
    xor     a5, a5, a3
    neg     a2, a5
    mv      x17, a2             /* push mask -> C1 (x17) FIRST */
    mv      a4, x16             /* pop x3[0] <- C1 (x16): strict HB after C1 DA[6] -> x18 (E8 safe!) */
    mv      x18, a2             /* push mask -> C2 (x18): strict HB before x2[0] -> x17! */
    lw      a3, 0(sp)
    mv      x17, a3
    xor     a4, a4, a3
    and     a4, a4, a2
    xor     a3, a3, a4
    sw      a3, 0(sp)

    /* Phase 0: fused push x2[1..7]->F1 + cswap(x2[1..7], pop x3[1..7] <- F0) */
    addi    a0, sp, 4
    li      t1, 7
.Lc0_p0:
    lw      a3, 0(a0)
    mv      x17, a3
    mv      a4, x16
    xor     a4, a4, a3
    and     a4, a4, a2
    xor     a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Lc0_p0

    /* Phase 1 + 2 FUSED SINGLE PASS:
     *   Simultaneously compute B = x2_new - pop(z2_new <- x16) -> 64(sp)
     *   AND A = x2_new + z2_new -> registers (a1, a2, a0, gp, tp, x26, x27, a5) & stream A[0..6] -> x17!
     *   Then push B[0..7] -> x18 (STRICTLY AFTER all 8 z2_new popped, STRICTLY BEFORE A[7] -> x17!).
     *   Eliminates 8x sw z2 + 8x lw z2 + 8x lw x2 + 8x sw A + 8x lw A (~184 cyc/iter saved!). */
.macro FUSED_AB_STEP idx, r_dst
    lw      a3, (\idx*4)(sp)    /* 2B (0->2) x2[i] */
    mv      a4, x16             /* 2B (2->0) z2[i] */
    sltu    s1, a3, s0          /* 4B (0->0) B borrow1 */
    sub     t2, a3, s0          /* 4B (0->0) tmp = x2[i] - borrow_B */
    sltu    s0, t2, a4          /* 4B (0->0) B borrow2 */
    sub     t2, t2, a4          /* 4B (0->0) B[i] = tmp - z2[i] */
    sw      t2, (64+\idx*4)(sp) /* 2B (0->2) store B[i] */
    add     s0, s0, s1          /* 2B (2->0) borrow_B_out */
    .option norvc
    add     a3, a3, a4          /* 4B (0->0) A_sum1 */
    .option rvc
    sltu    s1, a3, a4          /* 4B (0->0) A carry1 */
    add     a3, a3, t0          /* 2B (0->2) A[i] */
    mv      \r_dst, a3          /* 2B (2->0) keep A[i] in reg for fe_sqr_reg! */
    sltu    t0, a3, t0          /* 4B (0->0) A carry2 */
    mv      x17, a3             /* 2B (0->2) stream A[i] -> C1! */
    add     t0, t0, s1          /* 2B (2->0) carry_A_out */
.endm
    .balign 4
    lw      a3, 28(sp)          /* 2B (0->2) x2[7] */
    mv      a4, x16             /* 2B (2->0) z2[7] */
    add     a5, a3, a4          /* 4B (0->0) */
    sltu    t0, a5, a4          /* 4B (0->0) */
    srli    s1, a5, 31          /* 4B (0->0) */
    slli    t0, t0, 1           /* 2B (0->2) */
    slli    a5, a5, 1           /* 2B (2->0) */
    or      t0, t0, s1          /* 4B (0->0) */
    li      t2, 19              /* 2B (0->2) */
    srli    a5, a5, 1           /* 2B (2->0) a5 = A7_base < 2^31 */
    mul     t0, t0, t2          /* 4B (0->0) carry_A */
    sltu    s0, a3, a4          /* 4B (0->0) */
    sub     a3, a3, a4          /* 2B (0->2) */
    slli    s0, s0, 1           /* 2B (2->0) */
    srli    s1, a3, 31          /* 4B (0->0) */
    sub     s0, s0, s1          /* 2B (0->2) */
    addi    s0, s0, 1           /* 2B (2->0) */
    mul     s0, s0, t2          /* 4B (0->0) borrow_B */
    lui     t1, 0x80000         /* 4B (0->0) */
    .option norvc
    or      t1, t1, a3          /* 4B (0->0) t1 = B7_base */
    .option rvc
    FUSED_AB_STEP 0, a1
    FUSED_AB_STEP 1, a2
    FUSED_AB_STEP 2, a0
    FUSED_AB_STEP 3, gp
    FUSED_AB_STEP 4, tp
    FUSED_AB_STEP 5, x26
    FUSED_AB_STEP 6, x27
    sub     t1, t1, s0          /* 4B (0->0) B[7] */
    sw      t1, 92(sp)          /* 2B (0->2) */
    add     a5, a5, t0          /* 2B (2->0) A[7] */
    .irp off, 64, 68, 72, 76, 80, 84, 88
        lw      a4, \off(sp)
        mv      x18, a4
    .endr
    mv      x18, t1             /* B[7] -> x18 (live in t1!) */
    mv      x17, a5             /* A[7] -> x17 STRICTLY AFTER B[0..7] -> x18! */

    /* Phase 3: AA = A^2 -> 32(sp) directly from registers (fe_sqr_reg!), then BB = B^2 -> 64(sp)! */
    mv      s0, a0              /* A[2] */
    mv      s1, gp              /* A[3] */
    mv      gp, tp              /* A[4] */
    mv      tp, x26             /* A[5] */
    mv      x26, x27            /* A[6] */
    mv      x27, a5             /* A[7] */
    addi    a0, sp, 32
    jal     ra, fe_sqr_reg
    addi    a0, sp, 64
    addi    a1, sp, 64
    jal     ra, fe_sqr

    /* Phase 4: Wait on 2-bit alternating event (bits 1 & 2) set by C2 after CB[6] -> x19 (closes CB vs E race!),
     * then single-pass pre-fold E = AA - BB (-> F3) + t2 = AA + a24*E (-> F1)! */
    lw      a3, 144(sp)
    mv      x27, a3
    mv      a4, x30
    mv      x29, a3
    xori    a3, a3, 6
    sw      a3, 144(sp)
    mv      a0, sp
    jal     ra, fe_e_t2

    /* Phase 5: x2' = AA * BB -> 0(sp) (MUL_WIN4!) */
    mv      a0, sp
    addi    a1, sp, 32
    addi    a2, sp, 64
    jal     ra, fe_mul

    lw      a3, 128(sp)
    addi    a3, a3, -1
    sw      a3, 128(sp)
    bnez    a3, .Lc0_ladder

    lw      a4, 136(sp)
    addi    a4, a4, -4
    sw      a4, 136(sp)
    addi    a5, sp, 96
    bltu    a4, a5, .Lc0_ladder_done
    lw      a3, 0(a4)
    sw      a3, 124(sp)
    li      a3, 32
    sw      a3, 128(sp)
    j       .Lc0_ladder
.Lc0_ladder_done:

    /* Final distributed cswap(x2, x3) with Core 1: forward final swap mask -> x17, sync x3[0] <- x16, then -> x18! */
    lw      a2, 132(sp)
    neg     a2, a2
    mv      x17, a2             /* push final mask -> C1 (x17) FIRST */
    mv      a4, x16             /* pop x3_fin[0] <- C1 (x16): strict HB after C1 DA_254[6] -> x18 (E8 safe!) */
    mv      x18, a2             /* push final mask -> C2 (x18): strict HB before x2_fin[0] -> x17 & E_254 -> F3! */
    lw      a3, 0(sp)
    mv      x17, a3
    xor     a4, a4, a3
    and     a4, a4, a2
    xor     a3, a3, a4
    sw      a3, 0(sp)
    addi    a0, sp, 4
    li      t1, 7
.Lc0_fsw:
    lw      a3, 0(a0)
    mv      x17, a3
    mv      a4, x16
    xor     a4, a4, a3
    and     a4, a4, a2
    xor     a3, a3, a4
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    t1, t1, -1
    bnez    t1, .Lc0_fsw

    /* Post-ladder Pipelined 3-Core SafeGCD (owns BOTH f & g locally! 180 B frame <= 208 B peak!)
     *   0=u, 4=v, 8=q, 12=r, 16=iter, 20=n, 32..63=x2(preserved!),
     *   64..99=f(36 B), 100..135=g(36 B), 136..171=f_new(36 B), 172=start_cycle(preserved!) */
    addi    sp, sp, -32

    /* Pop frozen g = z2[0..7] <- x16 (from C2) -> 100..131(sp), g[8] = 0 */
    addi    a0, sp, 100
    li      t1, 8
    jal     ra, .Lc0_pop_f0
    sw      zero, 132(sp)

    /* Init f = p at 64..99(sp) */
    li      a3, -19
    sw      a3, 64(sp)
    addi    a0, sp, 68
    li      a3, -1
    li      a1, 6
.Lip_loop:
    sw      a3, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lip_loop
    srli    a3, a3, 1
    sw      a3, 92(sp)
    sw      zero, 96(sp)

    li      a0, 20
    sw      a0, 16(sp)          /* iter = 20 */

    .balign 4
.Lc0_sg_loop:
    mv      s0, x16             /* u <- C1 */
    mv      s1, x16             /* v <- C1 */
    lw      t0, 16(sp)
    addi    t0, t0, -1
    sw      t0, 16(sp)          /* rem = 19..0 */
    beqz    t0, .Lc0_sg_last

    mv      a3, x16             /* q <- C1 */
    mv      a4, x16             /* r <- C1 */
    sw      s0, 0(sp)
    sw      s1, 4(sp)
    sw      a3, 8(sp)
    sw      a4, 12(sp)

    /* Fast-path 170-cyc sg_limb0: compute f_new[0] & g_new[0] -> x17 (wakes C1 IMMEDIATELY!) */
    addi    a1, sp, 64
    addi    a2, sp, 100
    jal     ra, sg_limb0
    mv      x17, a3             /* f_new[0] -> C1 */
    lw      s0, 8(sp)
    lw      s1, 12(sp)
    jal     ra, sg_limb0
    mv      x17, a3             /* g_new[0] -> C1 */

    /* Full f_new & g_new (100% hidden behind C1's divsteps_n!) */
    lw      a3, 16(sp)
    srli    t1, a3, 1
    addi    t1, t1, 2
    li      a4, 8
    blt     t1, a4, 1f
    li      t1, 8
1:
    sw      t1, 20(sp)
    lw      s0, 0(sp)
    lw      s1, 4(sp)
    addi    a0, sp, 136         /* f_new -> 136(sp) */
    addi    a1, sp, 64
    addi    a2, sp, 100
    jal     ra, sg_update_fg

    lw      t1, 20(sp)
    lw      s0, 8(sp)
    lw      s1, 12(sp)
    addi    a0, sp, 100         /* g_new in-place -> 100(sp)! */
    addi    a1, sp, 64
    mv      a2, a0
    jal     ra, sg_update_fg

    /* Copy f_new[0..n] -> f[0..n] */
    lw      t1, 20(sp)
    addi    t1, t1, 1
    addi    a0, sp, 136
    addi    a1, sp, 64
.Lc0_sg_cpy:
    lw      a4, 0(a0)
    sw      a4, 0(a1)
    addi    a0, a0, 4
    addi    a1, a1, 4
    addi    t1, t1, -1
    bnez    t1, .Lc0_sg_cpy
    j       .Lc0_sg_loop

.Lc0_sg_last:
    /* rem == 0: compute f_new (n = 2) -> push f_new[2] sign (a5) -> x18 (C2)! */
    li      t1, 2
    addi    a0, sp, 136
    addi    a1, sp, 64
    addi    a2, sp, 100
    jal     ra, sg_update_fg
    mv      x18, a5             /* f_sign -> C2 */
    addi    sp, sp, 32          /* restore 148 B frame: x2 at 0(sp), start_cycle at 140(sp)! */

    /* Pop z_inv = cneg(freeze(d), f_sign) <- x16 (from C2) -> 32(sp), compute out = x2 * z_inv -> 0(sp) */
    addi    a0, sp, 32
    li      t1, 8
    jal     ra, .Lc0_pop_f0

    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, 32
    jal     ra, fe_mul

    /* Push out[0..7] -> x18 (C2 freezes and pushes final result to host FIFO2!), wait for C2 ack <- x16 */
    mv      a0, sp
    li      a2, 8
.Lc0_out:
    lw      a4, 0(a0)
    mv      x18, a4
    addi    a0, a0, 4
    addi    a2, a2, -1
    bnez    a2, .Lc0_out

    mv      a4, x16             /* wait for C2 to finish fe_freeze(out) & push to host x18! */

    mv      a3, x31
    lw      a4, 140(sp)
    sub     a3, a3, a4
    slli    a3, a3, 2
    srli    a3, a3, 2
    mv      x19, a3
    .word   0x00000000

.Lc0_pop_f0:
    mv      a1, a0
1:
    mv      a4, x16
    sw      a4, 0(a1)
    addi    a1, a1, 4
    addi    t1, t1, -1
    bnez    t1, 1b
    ret
