/*
 * Baochip-1x BIO Core 3 Persistent IFRAM0-DMA 22-Bit (4,6,6,6) Shoup GHASH Co-Processor
 * Target: PicoRV32 RV32IMC @ 700 MHz, 4,096 B Fixed-Latency Private SRAM (`Ram_1rw_s`)
 *
 * Architecture & Hardware Safety Invariants:
 *   - 18 + 5x22 = 128-bit (4,6,6,6) Shoup GHASH (NIST SP 800-38D):
 *       4 power-of-2-aligned tables in Core 3 private uncached SRAM (`sp+48 .. sp+3375` = 3,328 B):
 *         T0[16] @ 0x0300 (256 B)   -> indexed via `ori a2, a2, 0x300` (frees `gp`!)
 *         T3[64] @ 0x0400 (1,024 B) -> indexed via `ori a2, a2, 0x400` (frees `t1`!)
 *         T2[64] @ 0x0800 (1,024 B) -> base in `t0`
 *         T1[64] @ 0x0C00 (1,024 B) -> base in `tp`
 *       Window 0 processes 18 bits (`T1` direct load + `T2, T3` via `step12_xor`, skipping `T0`!),
 *       followed by FIVE identical 22-bit windows (`step22_xor` = `REDUCE_22 + T0 + T1 + T2 + T3`)!
 *       -> Eliminates `REDUCE_18` completely (-44 B code!)
 *       -> Eliminates ALL `shamt==20` BUG2 double-shift workarounds across all 6 windows
 *       -> Uses ONLY 23 table lookups (92 SRAM loads) per 16-byte block (vs 28 / 112 loads)
 *       -> Freeing `gp` and `t1` via `ori 0x300`/`ori 0x400` keeps `win1(a5), win3(gp),
 *          win4(t1), win5(t2)` in registers -> ONLY 1 stack spill (`win2`) per 128-bit block!
 *   - ZERO FIFO instructions (`x16..x19`) and ZERO quanta/GPIO/event instructions (`x20..x30`)!
 *     Uses strictly GPRs `x0..x15` and read-only `x31` cycle counter -> 0% contention with
 *     Cores 0..2 running 3-core BIO P-256 ECDSA (`p256_3core_c{0,1,2}.bin`).
 *   - Constant-time: pointer-walk branchless Gray-tree table precomputation + fixed-latency
 *     private SRAM table lookups -> 0-cycle timing jitter across keys and inputs.
 *   - Errata-free: 0 std (`BUG1`/`BUG2`), 0 ext (`x16..x20, x30`), 0 C-BUG2 (`shamt==20`),
 *     0 OOB stack accesses, 0 fence/SYSTEM, 0 hot-loop `mis32`, 0 `c.nop`, SRAM <= 4,096 B.
 *   - BUG2 (`imm % 32 == 20`) avoidance:
 *       * Mailbox `data_ptr` (+0x14 = 20) accessed via `(mb+0x10) + 4`
 *       * Mailbox `tag_y[1]` (+0x34 = 52) accessed via `(mb+0x30) + 4`
 *       * Stack slot `20(sp)` left unused
 *       * All 6 window shifts are in {2, 4, 6, 14, 16, 18, 22, 26} -> ZERO shift-by-20!
 *
 * IframMailbox ABI (`0x5000_0000`, `crates/bao1x-bio-loader/src/mailbox.rs`):
 *   +0x00: magic              (0x4249_4F4D)
 *   +0x04: cmd_seq            (host doorbell: Core 3 polls until cmd_seq != last_ack_seq)
 *   +0x08: ack_seq            (Core 3 writes ack_seq = cmd_seq as FINAL store!)
 *   +0x0C: opcode             (0=Nop, 1=GhashSetKey, 2=GhashUpdate, 3=GhashOneShot, 4=GhashResetState)
 *   +0x10: status             (0=OK, 1=BUSY, 2=INVALID_OPCODE, 3=INVALID_ADDR, 4=INVALID_LEN)
 *   +0x14: data_ptr           (IFRAM0 phys addr: 4B-aligned, [0x5000_0080, 0x5001_F000))
 *   +0x18: num_blocks         (16B block count: >= 1 and data_ptr + num_blocks*16 <= 0x5001_F000)
 *   +0x1C: flags              (bit0=RESET_ACC_Y, bit1=RELOAD_H_KEY)
 *   +0x20..+0x2C: h_key[0..3] (128-bit H in BIO word order: w0=LSW .. w3=MSW)
 *   +0x30..+0x3C: tag_y[0..3] (128-bit accumulator / tag Y in BIO word order)
 *   +0x40: cycles_x31         (elapsed Core-3 x31 cycles for last job)
 *   +0x44: precomp_cycles_x31 (elapsed Core-3 x31 cycles for Shoup table build, or 0)
 *   +0x48: jobs_completed     (monotonic count of successful jobs)
 *   +0x4C: peri_gutter_sink   (NEVER touched by Core 3!)
 *
 * Stack Frame = 3,376 B (`0xD30`, `sp = 0x02D0`):
 *    0(sp): num_blocks (also 0 for GhashSetKey dispatch after rebuild_tables_from_mb)
 *    4(sp): data_ptr
 *    8(sp): op_t0 (`x31` at job start)
 *   12(sp): precomp_cycles
 *   16(sp): cmd_seq (active job)
 *   20(sp): [UNUSED - dodges BUG2 offset 20]
 *   24(sp)..36(sp): 4-word scratch (V[0..3] in build_table; 24(sp)=win2 in block loop)
 *   40(sp): jobs_completed (persistent)
 *   44(sp): last_ack_seq (persistent)
 *   48(sp)..3375(sp): T0[16]@0x0300(256B), T3[64]@0x0400(1024B), T2[64]@0x0800(1024B), T1[64]@0x0C00(1024B)
 */

    .text
    .balign 4
    .globl _start

.macro LOOKUP_XOR
    c.lw    a3,  0(a2); c.xor s0, a3
    c.lw    a3,  4(a2); c.xor s1, a3
    c.lw    a3,  8(a2); c.xor a0, a3
    c.lw    a3, 12(a2); c.xor a1, a3
.endm

/* =========================================================================
 * Entry Point (`PC = 0`): initialize stack & persistent state, fall into poll
 * ========================================================================= */
    .option norvc
    .balign 4
_start:
    lui     sp, 1               /* sp = 0x1000 */
    addi    sp, sp, -2048       /* sp = 0x0800 */
    addi    sp, sp, -1328       /* sp = 0x02D0 (frame = 3,376 B = 48 B locals + 3,328 B tables) */
    .option rvc
    c.swsp  zero, 40(sp)        /* jobs_completed = 0 */
    c.swsp  zero, 44(sp)        /* last_ack_seq = 0 */

/* =========================================================================
 * Persistent IframMailbox Poll & Dispatch Loop (`0x5000_0000`)
 * ========================================================================= */
mailbox_poll:
    lui     a3, 0x50000         /* a3 = 0x5000_0000 (IframMailbox base) */
    c.lwsp  a5, 44(sp)          /* a5 = last_ack_seq */
.Lpoll_spin:
    c.lw    a4, 4(a3)           /* a4 = cmd_seq (+0x04) */
    bne     a4, a5, .Lgot_cmd
    c.li    a2, 16
.Lpoll_backoff:
    c.addi  a2, -1
    c.bnez  a2, .Lpoll_backoff
    c.j     .Lpoll_spin

.Lgot_cmd:
    c.swsp  a4, 16(sp)          /* save cmd_seq */
    c.mv    a2, x31
    c.swsp  a2,  8(sp)          /* op_t0 */
    c.swsp  zero, 12(sp)        /* precomp_cycles = 0 */

    c.lw    a1, 12(a3)          /* a1 = opcode (+0x0C) */
    c.beqz  a1, .Lfinish_ok     /* opcode 0: Nop */
    c.addi  a1, -1
    c.beqz  a1, .Lop_set_key    /* opcode 1: GhashSetKey */
    c.addi  a1, -1
    c.beqz  a1, .Lop_ghash      /* opcode 2: GhashUpdate (a1 == 0) */
    c.addi  a1, -1
    c.beqz  a1, .Lop_oneshot    /* opcode 3: GhashOneShot */
    c.addi  a1, -1
    c.beqz  a1, .Lop_reset_state/* opcode 4: GhashResetState */
    c.li    a2, 2               /* status = INVALID_OPCODE (2) */
    c.j     .Lwrite_status_and_ack

.Lop_reset_state:
    c.li    s0, 0
    c.li    s1, 0
    c.li    a0, 0
    c.li    a1, 0
.Lstore_tag_y:
    addi    a2, a3, 0x30        /* &tag_y[0] */
    c.sw    s0,  0(a2)
    c.sw    s1,  4(a2)
    c.sw    a0,  8(a2)
    c.sw    a1, 12(a2)

.Lfinish_ok:
    c.mv    a4, x31
    c.lwsp  a5,  8(sp)          /* op_t0 */
    c.sub   a4, a5              /* elapsed cycles_x31 */
    c.lwsp  a5, 12(sp)          /* precomp_cycles_x31 */
    c.lwsp  a2, 40(sp)          /* jobs_completed */
    c.addi  a2, 1
    c.swsp  a2, 40(sp)

    c.sw    a4, 64(a3)          /* +0x40: cycles_x31 (64%32=0 -> 0 BUG2) */
    c.sw    a5, 68(a3)          /* +0x44: precomp_cycles_x31 (68%32=4 -> 0 BUG2) */
    c.sw    a2, 72(a3)          /* +0x48: jobs_completed (72%32=8 -> 0 BUG2) */
    c.li    a2, 0               /* status = OK (0) */
    c.j     .Lwrite_status_and_ack

.Lerr_addr:
    c.li    a2, 3               /* status = INVALID_ADDR (3) */
    c.j     .Lwrite_status_and_ack
.Lerr_len:
    c.li    a2, 4               /* status = INVALID_LEN (4) */

.Lwrite_status_and_ack:
    c.sw    a2, 16(a3)          /* status (+0x10) */
    c.lwsp  a5, 16(sp)          /* cmd_seq */
    c.swsp  a5, 44(sp)          /* last_ack_seq = cmd_seq */
    c.sw    a5,  8(a3)          /* FINAL WRITE: ack_seq = cmd_seq (+0x08) */
    c.j     mailbox_poll

.Lop_set_key:
    c.swsp  zero, 0(sp)         /* num_blocks = 0 -> dispatch to .Lop_reset_state after rebuild */

/* =========================================================================
 * rebuild_tables_from_mb (inline tail-dispatched via 0(sp)):
 *   Loads h_key[0..3] from 0x5000_0020..0x2C, builds T3(0x400), T2(0x800),
 *   T1(0xC00), T0(0x300) in Core-3 SRAM, stores elapsed x31 cycles into 12(sp).
 * ========================================================================= */
rebuild_tables_from_mb:
    c.mv    a5, x31
    c.swsp  a5, 12(sp)          /* precomp_t0 */

    /* Load H[0..3] from 0x5000_0020..0x2C (a3 = 0x5000_0000; 32,36,40,44 -> 0 BUG2) */
    c.lw    s0, 32(a3)          /* H0 */
    c.lw    s1, 36(a3)          /* H1 */
    c.lw    a0, 40(a3)          /* H2 */
    c.lw    a1, 44(a3)          /* H3 */

    .option norvc
    lui     gp, 0xE1000         /* gp = 0xE1000000 */
    .option rvc

    /* Loop: Build 3x 6-bit tables T3(0x0400), T2(0x0800), T1(0x0C00); a2 preserved! */
    addi    a2, zero, 1024      /* a2 = 0x0400 = &T3 */
    addi    tp, zero, 32        /* tp = half_entries = 32 (preserved by build_table!) */
.Lb6_loop:
    c.jal   build_table
    addi    a2, a2, 1024        /* 0x0400 -> 0x0800 -> 0x0C00 -> 0x1000 */
    srli    a4, a2, 12          /* 0 until a2 == 0x1000 */
    c.beqz  a4, .Lb6_loop

    /* Build 1x 4-bit table T0(sp+48 = 0x0300) */
    addi    a2, sp, 48
    c.li    tp, 8
    c.jal   build_table

    /* precomp_cycles = x31 - precomp_t0 */
    c.mv    a5, x31
    c.lwsp  a4, 12(sp)
    c.sub   a5, a4
    c.swsp  a5, 12(sp)

    lui     a3, 0x50000         /* restore mailbox base in a3 */
    c.lwsp  a2, 0(sp)
    c.beqz  a2, .Lop_reset_state
    c.j     .Lskip_reload

.Lop_oneshot:
    c.li    a1, 1               /* a1 = 1: GhashOneShot; a1 = 0: GhashUpdate */
.Lop_ghash:
    /* Load data_ptr (+0x14), num_blocks (+0x18), flags (+0x1C) via mb+0x10 (0 BUG2!) */
    addi    a2, a3, 0x10
    c.lw    s0,  4(a2)          /* s0 = data_ptr */
    c.lw    s1,  8(a2)          /* s1 = num_blocks */
    c.lw    a0, 12(a2)          /* a0 = flags */

    /* Validate data_ptr: 4B-aligned and in [0x5000_0080, 0x5001_F000) */
    andi    a4, s0, 3
    c.bnez  a4, .Lerr_addr
    addi    a4, a3, 0x80        /* 0x5000_0080 */
    bltu    s0, a4, .Lerr_addr
    lui     a5, 0x5001F         /* 0x5001_F000 */
    bgeu    s0, a5, .Lerr_addr

    /* Validate num_blocks: >= 1, < 8192 (overflow-free), end_ptr <= 0x5001_F000 */
    c.beqz  s1, .Lerr_len
    srli    a4, s1, 13
    c.bnez  a4, .Lerr_len
    c.swsp  s1,  0(sp)          /* save num_blocks (dead on error) */
    c.slli  s1, 4               /* byte_len = num_blocks * 16 (<= 0x1FFF0) */
    c.add   s1, s0              /* end_ptr (overflow-free) */
    bltu    a5, s1, .Lerr_len
    c.swsp  s0,  4(sp)          /* data_ptr */

    /* If GhashOneShot (a1 != 0) && (flags & RELOAD_H_KEY (2)), rebuild Shoup tables */
    c.beqz  a1, .Lskip_reload
    c.andi  a0, 2
    c.bnez  a0, rebuild_tables_from_mb

.Lskip_reload:
    /* Persistent table base pointers: t0=&T2(0x0800), tp=&T1(0x0C00); T0=0x300, T3=0x400 via ori! */
    c.li    t0, 2
    c.slli  t0, 10              /* t0 = 0x0800 = &T2 */
    addi    tp, t0, 1024        /* tp = 0x0C00 = &T1 */

    /* Initialize Y in (s0, s1, a0, a1): zero if (flags & RESET_ACC_Y), else load tag_y */
    c.li    s0, 0
    c.li    s1, 0
    c.li    a0, 0
    c.li    a1, 0
    lw      a4, 0x1C(a3)        /* flags (+0x1C = 28 != 20 -> 0 BUG2) */
    c.andi  a4, 1
    c.bnez  a4, .Lblock_loop
    addi    a2, a3, 0x30        /* &tag_y[0] */
    c.lw    s0,  0(a2)
    c.lw    s1,  4(a2)
    c.lw    a0,  8(a2)
    c.lw    a1, 12(a2)

/* =========================================================================
 * Bulk AHB-DMA 18+5x22 (4,6,6,6) Shoup GHASH Block Loop (0 mis32, 0 c.nop!)
 * Only 1 stack spill (`win2` @ 24(sp)): win1=a5, win3=gp, win4=t1, win5=t2!
 * ========================================================================= */
    .balign 4
block_loop_hot:
.Lblock_loop:
    c.lwsp  a2,  4(sp)          /* 2B (0): data_ptr */
    c.lw    a4,  0(a2)          /* 2B (2): X0 */
    c.lw    a3,  4(a2)          /* 2B (0): X1 */
    c.lw    a5,  8(a2)          /* 2B (2): X2 */
    c.xor   a4, s0              /* 2B (0): w0 = X0 ^ Y0 */
    c.xor   a3, s1              /* 2B (2): w1 = X1 ^ Y1 */
    c.xor   a5, a0              /* 2B (0): w2 = X2 ^ Y2 */
    c.lw    s0, 12(a2)          /* 2B (2): X3 */
    c.xor   s0, a1              /* 2B (0): w3 = X3 ^ Y3 */
    c.addi  a2, 16              /* 2B (2): data_ptr += 16 */
    .option norvc
    sw      a2,  4(sp)          /* 4B (0): save data_ptr (aligned!) */
    .option rvc

    /* Pre-pack Win 1..5 (pre-shifted left by 4, ZERO shift-by-20 BUG2!):
     *   win1 -> a5 (survives step12_xor!), win2 -> 24(sp), win3 -> gp, win4 -> t1, win5 -> t2 */
    slli    a2, a5, 6           /* 4B (0): w2[19:0]  -> [25:6] */
    srli    a1, a3, 26          /* 4B (0): w1[31:30] -> [5:4] */
    .option norvc
    or      gp, a2, a1          /* 4B (0): win3 -> gp (4 cyc!) */
    .option rvc
    slli    a1, s0, 16          /* 4B (0): w3[9:0]   -> [25:16] */
    srli    t2, s0, 6           /* 4B (0): win5 = w3[31:10] -> [25:4] */
    slli    a2, a3, 18          /* 4B (0): w1[7:0]   -> [25:18] */
    c.srli  a5, 16              /* 2B (0): w2[31:20] -> [15:4] (in-place!) */
    c.srli  a3, 4               /* 2B (2): win2 = w1[29:8] -> [25:4] */
    .option norvc
    or      t1, a5, a1          /* 4B (0): win4 -> t1 (4 cyc!) */
    .option rvc
    srli    a5, a4, 14          /* 4B (0): w0[31:18] -> [17:4] */
    c.or    a5, a2              /* 2B (0): win1 -> a5 (0 spills!) */
    c.swsp  a3, 24(sp)          /* 2B (2): save win2 (ONLY stack spill! -> pc%4==0) */

    /* Win 0 (18b: w0[17:0]): T1 direct load into s0..a1, then T2,T3 via step12_xor */
    slli    a2, a4, 4           /* 4B (0) */
    andi    a2, a2, 0x3F0       /* 4B (0) */
    c.add   a2, tp              /* 2B (0): &T1[w0[5:0]] */
    c.srli  a4, 2               /* 2B (2): w0[17:6] -> [15:4] */
    c.lw    s0,  0(a2)          /* 2B (0) */
    c.lw    s1,  4(a2)          /* 2B (2) */
    c.lw    a0,  8(a2)          /* 2B (0) */
    c.lw    a1, 12(a2)          /* 2B (2) */
    c.jal   step12_xor          /* 2B (0 -> 2): a5 (win1) preserved! */

    /* Win 1..5 (5 x 22b = 110b): 4 from GPRs, ONLY 1 from stack! */
    c.mv    a4, a5              /* 2B (2 -> 0): win1 */
    c.jal   step22_xor          /* 2B (0 -> 2) */
    c.lwsp  a4, 24(sp)          /* 2B (2 -> 0): win2 */
    c.jal   step22_xor          /* 2B (0 -> 2) */
    c.mv    a4, gp              /* 2B (2 -> 0): win3 */
    c.jal   step22_xor          /* 2B (0 -> 2) */
    c.mv    a4, t1              /* 2B (2 -> 0): win4 */
    c.jal   step22_xor          /* 2B (0 -> 2) */
    c.mv    a4, t2              /* 2B (2 -> 0): win5 */
    c.jal   step22_xor          /* 2B (0 -> 2) */

    /* Decrement num_blocks and loop */
    c.lwsp  a2,  0(sp)          /* 2B (2 -> 0) */
    c.addi  a2, -1              /* 2B (0 -> 2) */
    c.swsp  a2,  0(sp)          /* 2B (2 -> 0) */
    .option norvc
    bnez    a2, .Lblock_loop    /* 4B (0 -> 0) */
    .option rvc

    /* Write final Y[0..3] to tag_y (+0x30..+0x3C) */
    lui     a3, 0x50000
    c.j     .Lstore_tag_y

/* =========================================================================
 * Hot-Path Subroutines (0 mis32, 0 c.nop, 0 x16..x30!)
 *   step12_xor preserves a5 (win1), gp (win3), t1 (win4), t2 (win5)!
 *   step22_xor preserves gp (win3), t1 (win4), t2 (win5)!
 * ========================================================================= */
    .balign 4
step22_xor:
    /* REDUCE_22: multiply Z by x^22 mod P (44B, 0 mis32, 0 c.nop, 0 -> 0) */
    slli    a5, s0, 10          /* 4B (0): rem22 << 10 */
    slli    a3, s1, 10          /* 4B (0) */
    c.srli  s0, 22; c.or s0, a3 /* 2B+2B */
    slli    a3, a0, 10          /* 4B (0) */
    c.srli  s1, 22; c.or s1, a3 /* 2B+2B */
    slli    a3, a1, 10          /* 4B (0) */
    c.srli  a0, 22; c.or a0, a3 /* 2B+2B */
    c.srli  a1, 22; c.xor a1, a5/* 2B+2B */
    c.srli  a5, 1;  c.xor a1, a5/* 2B+2B */
    c.srli  a5, 1;  c.xor a1, a5/* 2B+2B */
    c.srli  a5, 5;  c.xor a1, a5/* 2B+2B -> 0 */

    /* T0 @ 0x0300: a4[7:4] (4b, pre-shifted left by 4; ori frees gp!) */
    andi    a2, a4, 0xF0        /* 4B (0) */
    ori     a2, a2, 0x300       /* 4B (0) */
    .option norvc
    srli    a4, a4, 4           /* 4B (0): keeps LOOKUP_XOR 4B-aligned! */
    .option rvc
    LOOKUP_XOR                  /* 16B (0 -> 0) */

    /* T1 @ 0x0C00 (tp): a4[9:4] (6b) */
    andi    a2, a4, 0x3F0       /* 4B (0) */
    c.add   a2, tp              /* 2B (0) */
    c.srli  a4, 6               /* 2B (2) */
    LOOKUP_XOR                  /* 16B (0 -> 0) */

step12_xor:
    /* T2 @ 0x0800 (t0): a4[9:4] (6b) */
    andi    a2, a4, 0x3F0       /* 4B (0) */
    c.add   a2, t0              /* 2B (0) */
    c.srli  a4, 6               /* 2B (2) */
    LOOKUP_XOR                  /* 16B (0 -> 0) */

    /* T3 @ 0x0400: a4[9:4] (6b; ori frees t1 and keeps LOOKUP_XOR at pc%4==0!) */
    andi    a2, a4, 0x3F0       /* 4B (0) */
    ori     a2, a2, 0x400       /* 4B (0) */
    LOOKUP_XOR                  /* 16B (0 -> 0) */
    c.jr    ra                  /* 2B (0 -> 2) */

/* =========================================================================
 * build_table(a2 = base_ptr, tp = half_entries [32 or 8])
 *   Constant-time pointer-walk branchless Gray-tree Shoup table builder.
 *   Inputs:  V in (s0, s1, a0, a1); gp = 0xE1000000.
 *   Outputs: updated V = mul_x^(w)(V) in (s0, s1, a0, a1).
 *   Preserves: a2, tp, gp, sp, ra! Clobbers: a3, a4, a5, t0, t1.
 * ========================================================================= */
    .balign 4
build_table:
    /* T[0] = 0 */
    c.li    a4, 0
    c.sw    a4,  0(a2)
    c.sw    a4,  4(a2)
    c.sw    a4,  8(a2)
    c.sw    a4, 12(a2)

    /* Step 1: Fill power-of-2 entries p = half_entries, ..., 1 */
    c.mv    a3, tp
.Lbt_pow2:
    slli    a5, a3, 4
    c.add   a5, a2
    c.sw    s0,  0(a5)
    c.sw    s1,  4(a5)
    c.sw    a0,  8(a5)
    c.sw    a1, 12(a5)

    /* Branchless V = mul_x(V) in GF(2^128) using gp = 0xE1000000 */
    c.mv    a4, s0
    c.andi  a4, 1
    sub     a4, zero, a4        /* 0 or 0xFFFFFFFF */
    and     a4, a4, gp          /* 0 or 0xE1000000 */

    c.srli  s0, 1; slli a5, s1, 31; c.or s0, a5
    c.srli  s1, 1; slli a5, a0, 31; c.or s1, a5
    c.srli  a0, 1; slli a5, a1, 31; c.or a0, a5
    c.srli  a1, 1; c.xor a1, a4

    c.srli  a3, 1
    c.bnez  a3, .Lbt_pow2

    /* Save updated V on stack 24..36(sp) */
    c.swsp  s0, 24(sp)
    c.swsp  s1, 28(sp)
    c.swsp  a0, 32(sp)
    c.swsp  a1, 36(sp)

    /* Step 2: Pointer-walk Gray combinations T[p + j] = T[p] ^ T[j] (j = 1..p-1) */
    c.li    t0, 2
.Lbt_outer:
    slli    t1, t0, 4
    c.add   t1, a2              /* t1 = &T[p] */
    c.mv    a3, t1
    c.lw    s0,  0(a3)
    c.lw    s1,  4(a3)
    c.lw    a0,  8(a3)
    c.lw    a1, 12(a3)

    addi    a5, a2, 16          /* a5 = &T[1] */
    c.addi  a3, 16              /* a3 = &T[p+1] */
.Lbt_inner:
    c.lw    a4,  0(a5); c.xor a4, s0; c.sw a4,  0(a3)
    c.lw    a4,  4(a5); c.xor a4, s1; c.sw a4,  4(a3)
    c.lw    a4,  8(a5); c.xor a4, a0; c.sw a4,  8(a3)
    c.lw    a4, 12(a5); c.xor a4, a1; c.sw a4, 12(a3)
    c.addi  a5, 16
    c.addi  a3, 16
    blt     a5, t1, .Lbt_inner

    c.slli  t0, 1
    ble     t0, tp, .Lbt_outer

    /* Restore updated V */
    c.lwsp  s0, 24(sp)
    c.lwsp  s1, 28(sp)
    c.lwsp  a0, 32(sp)
    c.lwsp  a1, 36(sp)
    c.jr    ra
