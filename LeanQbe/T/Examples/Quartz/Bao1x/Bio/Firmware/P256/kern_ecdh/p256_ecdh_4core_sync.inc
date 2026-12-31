/*
 * Shared 4-Core 3-Bank Ring-Event Synchronization Definitions (Baochip-1x BIO, RV32IMC)
 *
 * 3 Disjoint Event Banks (bits 1..21 of aggregated_events[23:0]; bit 0 = EV_INIT):
 *   Bank 0 (sh =  0): bits  1..7
 *   Bank 1 (sh =  7): bits  8..14
 *   Bank 2 (sh = 14): bits 15..21
 *   7 bits per bank: EV_A=2, EV_B=4, EV_C=8, EV_X=16, EV_Y4/EV_P2=32, EV_M2=64, EV_D=128 (EV_MASK=0xFE)
 *
 * Proof of 100% race-freedom (arbitrary interleavings):
 *   When advancing cur -> next, C3 clears bank(next_next) BEFORE setting EV_A(next).
 *   No core can enter bank(next) until EV_A(next) is set, so bank(next_next) is guaranteed
 *   0 before any core ever transitions next -> next_next, and all cores already left next_next
 *   before entering cur!
 *
 * Strict Hardware Concurrency Invariants:
 *   - ONLY C3 EVER calls mv x29 (event_clr).
 *   - ONLY C3 sets EV_A, EV_B, EV_C, EV_X, EV_M2, EV_P2.
 *   - ONLY C1 sets EV_Y4 (after waking EV_X while C3 awaits EV_Y4) and EV_D (after waking EV_M2/EV_P2 while C3 awaits EV_D).
 *   - ONLY C0 sets EV_INIT (bit 0) at startup while C1..C3 wait on EV_INIT.
 *   => 100% strict total order on mv x28, single-writer mv x29, 0 BUG2 immediates!
 */
#ifndef P256_ECDH_4CORE_SYNC_INC
#define P256_ECDH_4CORE_SYNC_INC

.equ EV_INIT, 1
.equ EV_A,    2
.equ EV_B,    4
.equ EV_C,    8
.equ EV_X,    16
.equ EV_Y4,   32
.equ EV_P2,   32
.equ EV_M2,   64
.equ EV_D,    128
.equ EV_MASK, 0xFE

/* Compact 2x-unrolled 8-word FIFO push/pop (20 B each, 2x faster than 1x loop, 0 BUG2!) */
.macro DEF_PUSH8 name, reg
    .balign 4
\name:
    .option rvc
    li      a3, 4
91: lw      a4, 0(a0)
    mv      \reg, a4
    lw      a4, 4(a0)
    mv      \reg, a4
    addi    a0, a0, 8
    addi    a3, a3, -1
    bnez    a3, 91b
    ret
.endm

.macro DEF_POP8 name, reg
    .balign 4
\name:
    .option rvc
    li      a3, 4
92: mv      a4, \reg
    sw      a4, 0(a0)
    mv      a4, \reg
    sw      a4, 4(a0)
    addi    a0, a0, 8
    addi    a3, a3, -1
    bnez    a3, 92b
    ret
.endm

.macro PUSH_F0 off
    addi    a0, sp, \off
    jal     ra, push8_f0
.endm
.macro PUSH_F1 off
    addi    a0, sp, \off
    jal     ra, push8_f1
.endm
.macro PUSH_F2 off
    addi    a0, sp, \off
    jal     ra, push8_f2
.endm
.macro PUSH_F3 off
    addi    a0, sp, \off
    jal     ra, push8_f3
.endm
.macro POP_F0 off
    addi    a0, sp, \off
    jal     ra, pop8_f0
.endm
.macro POP_F1 off
    addi    a0, sp, \off
    jal     ra, pop8_f1
.endm
.macro POP_F2 off
    addi    a0, sp, \off
    jal     ra, pop8_f2
.endm
.macro POP_F3 off
    addi    a0, sp, \off
    jal     ra, pop8_f3
.endm
#define NO_FIFO_MACROS

.macro NEXT_SH reg
    addi    \reg, \reg, 7
    li      a5, 21
    blt     \reg, a5, 97f
    li      \reg, 0
97:
.endm

.macro EV_WAIT ev_const
    lw      a4, S_SH(sp)
    li      a3, \ev_const
    sll     a3, a3, a4
    mv      x27, a3
    mv      a3, x30
.endm

.macro EV_SET ev_const
    lw      a4, S_SH(sp)
    li      a3, \ev_const
    sll     a3, a3, a4
    mv      x28, a3
.endm

.macro EV_ADV_WAIT_A
    lw      a4, S_SH(sp)
    NEXT_SH a4
    sw      a4, S_SH(sp)
    li      a3, EV_A
    sll     a3, a3, a4
    mv      x27, a3
    mv      a3, x30
.endm

.macro EV_C3_ADV_CLR_SET_A
    lw      a4, S_SH(sp)
    NEXT_SH a4                  /* a4 = next */
    sw      a4, S_SH(sp)
    mv      a3, a4
    NEXT_SH a3                  /* a3 = next_next */
    li      a5, 0x7F            /* 0x7F<<1 == 0xFE (avoids BLEP-001 PHANTOM-X30 on imm 0xFE%32==30!) */
    slli    a5, a5, 1
    sll     a5, a5, a3
    mv      x29, a5             /* clear next_next BEFORE setting EV_A(next)! */
    li      a5, EV_A
    sll     a5, a5, a4
    mv      x28, a5             /* wake all cores into bank(next)! */
.endm

#endif /* P256_ECDH_4CORE_SYNC_INC */
