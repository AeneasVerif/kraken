/* Core 3 (Stage 3): Distributed cswap + MUL_WIN4_B + Fully Fused Zero-Reload lo2+merge + Causal ev_x3_done + Packed 0-mis32 Barrier!
 * Stack layout (100 B frame + 56 B MUL_FRAME_SZ = 156 B peak stack):
 *   0(sp):   z3 (32 B)
 *   32(sp):  C / CB / t (32 B)
 *   64(sp):  x1 (32 B)
 *   96(sp):  (iter << 7) | b_cur_all (4 B: iter=254..0, b_cur_all = 0x2A even / 0x54 odd, XOR toggle 0x7E!)
 *            bits 1,2 (mask 6):  ladder barrier (b_cur_barrier)
 *            bits 3,4 (mask 24): ev_x3_done (set by C3 after fe_add_x19, waited by C1 before push B -> x19)
 *            bits 5,6 (mask 96): ev_aa_done (set by C1 after pop AA[7], waited by C2 before split z3' -> x17)
 */
#define NEED_FE_ADD_X19
#define NEED_FE_SUB_X19_A
#define MUL_WIN4_B
#define MUL_WIN4_B_FAST_J0
#define MUL_WIN4_B_FAST_J0_P2
#define MUL_A_FIFO x19
#define MUL_A0_FIXED_32
#define FE_SQR_REG_INPUT
#define SQR_STREAM_SPLIT_T
#define NEED_SPLIT_MUL_LO2_FUSED
    .text
    .align 2
    .globl _start
_start:
    lui     sp, 1
    j       main

#include "x25519_4core_common.inc"

    .balign 4
main:
    addi    sp, sp, -100
    /* Pop x1 <- FIFO3 -> 64(sp) & zero z3 = 0(sp) in one merged cold init loop! */
    mv      a0, sp
    li      a1, 8
    .balign 4
1:  mv      a4, x19
    sw      a4, 64(a0)
    sw      zero, 0(a0)
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, 1b
    li      a0, 1
    sw      a0, 0(sp)

    /* Init 96(sp) = (254 << 9) | 0xAA = 130218 = (32 << 12) - 854 (even iter: bits 1, 3, 5, 7) */
    .balign 4
    .option norvc
    lui     a0, 32
    .option rvc
    addi    a0, a0, -854
    sw      a0, 96(sp)

    .balign 4
.Lc3_loop:
    /* Pop swap mask a2 <- FIFO3 (forwarded from Core 1!) */
    mv      a2, x19             /* 2B (0->2) */

    /* Phase 0: Fused distributed cswap(z3, z2) with Core 1 (4x unrolled!) */
    CSWAP_SP_FUSED_2X x17, x19  /* 66B (2->2) */

    /* [CONCURRENCY] Wait on 2-bit alternating ev_cswap_done (bits 7 & 8) BEFORE pushing z3[7] -> x18! */
    lw      a3, 96(sp)          /* 2B (2->0) c.lwsp! */
    andi    a3, a3, 0x180       /* 4B (0->0) 128 (even) or 256 (odd) */
    mv      x27, a3             /* 2B (0->2) */
    mv      a3, x30             /* 2B (2->0) wait for C0/C2 to finish cswap! */

    /* Phase 1+2: Fused C = z3(sp) + pop(x3 <- FIFO3) & push z3 -> FIFO2 (Core 2) -> 32(sp);
     * sets 2-bit alternating ev_x3_done (bits 3 & 4) IMMEDIATELY after popping x3[6]! */
    .option norvc
    addi    a0, sp, 32          /* 4B (0->0) */
    .option rvc
    jal     ra, fe_add_x19      /* 4B (0->0) reads z3 directly from sp! */

    /* Phase 3+4: CB = pop(B <- FIFO3) * C -> 32(sp), register-fed t = pop(DA <- FIFO3) - CB & push CB -> FIFO2
     * tail-chains directly into fe_sqr (writes t[0..1] to 32..36(sp), streams t[2..4] -> FIFO2 & t[5..7] -> FIFO0)
     * -> fe_mul_lo2_3way -> .Lreduce512 -> z3' at 0(sp)! */
    .option norvc
    mv      a2, a0              /* 4B (0->0) */
    .option rvc
    jal     ra, fe_mul          /* 4B (0->0) returns a0 = sp+32, a2 = CB[7]! */
    .option norvc
    jal     ra, fe_sub_x19_a    /* 4B (0->0) -> fe_sqr -> .Lred_stream_t -> fe_mul_lo2_3way -> z3'! */
    .option rvc

    /* Packed 0-mis32 2-bit alternating barrier: clears b_prev_all (bits 1..8 via XOR 0x1FE) & sets b_cur_barrier! */
    .option norvc
    lw      a0, 96(sp)          /* 4B (0->0) (iter << 9) | b_cur_all */
    .option rvc
    andi    a2, a0, 6           /* 4B (0->0) b_cur_barrier (2 or 4) */
    xori    a3, a0, 0x1FE       /* 4B (0->0) (iter << 9) | b_prev_all (next b_cur_all!) */
    mv      x29, a3             /* 2B (0->2) clear b_prev_barrier | b_prev_x3 | b_prev_aa | b_prev_cswap! */
    mv      x28, a2             /* 2B (2->0) set b_cur_barrier (wakes C0, C1, C2 1 insn earlier!) */
    addi    a0, a3, -512        /* 4B (0->0) ((iter - 1) << 9) | next_b_cur_all */
    .option norvc
    sw      a0, 96(sp)          /* 4B (0->0) */
    .option rvc
    bgez    a0, .Lc3_loop       /* 4B (0->0) */

    /* Final distributed cswap(z3, z2) with Core 1 (drain x19 FIRST so F3 is empty before C1 exits .Lc1_fsw!) */
    mv      a0, sp
    li      a1, 8
.Lc3_fpush:
    lw      a4, 0(a0)
    mv      a3, x19
    mv      x17, a4
    addi    a0, a0, 4
    addi    a1, a1, -1
    bnez    a1, .Lc3_fpush

.Lc3_done:
    j       .Lc3_done
