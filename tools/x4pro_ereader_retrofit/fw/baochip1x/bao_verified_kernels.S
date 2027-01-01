/*
 * bao_verified_kernels.S — Verbatim Silicon-Verified RV32IM Machine-Code Kernels (M1 + M8)
 *
 * Closes R1-H11:
 *   Emits the exact, byte-for-byte machine-code ByteArrays proven end-to-end on the 11,548-FF
 *   `qBaochip1xSiliconWrap` SoC and TSMC 22nm gate-level netlist in:
 *     - proofs/baochip1x/BaoX4ProSiliconKernelsProof.lean     (Kernels 1..4, 116 B = 29 insns)
 *     - proofs/baochip1x/BaoX4ProBootSiliconKernelsProof.lean (Kernels 5..7, 100 B = 25 insns)
 *
 *   Placed in `.text.verified_kernels` with `KEEP(*(.text.verified_kernels))` in `bao_x4p.ld`
 *   and `bao_boot0.ld` under `.option norvc` so zero RVC compression or compiler instruction
 *   reordering can alter a single verified bit!
 */

.section .text.verified_kernels, "ax"
.option push
.option norvc

/* =========================================================================
 * Kernel 1: cw2017MvKernelBytes (20 bytes / 5 RV32I instructions)
 *   slli t0, a0, 2; add a0, a0, t0; addi a0, a0, 8; srli a0, a0, 4; ret
 * ========================================================================= */
.p2align 2
.globl bao_verified_cw2017_mv
.type  bao_verified_cw2017_mv, @function
bao_verified_cw2017_mv:
    .byte 0x93, 0x12, 0x25, 0x00
    .byte 0x33, 0x05, 0x55, 0x00
    .byte 0x13, 0x05, 0x85, 0x00
    .byte 0x13, 0x55, 0x45, 0x00
    .byte 0x67, 0x80, 0x00, 0x00
.size bao_verified_cw2017_mv, . - bao_verified_cw2017_mv

/* =========================================================================
 * Kernel 2: flWarmCoolSplitKernelBytes (44 bytes / 11 RV32IM instructions)
 *   mul t0, a0, a1; addi t0, t0, 50; srli t0, t0, 2; lui t1, 1;
 *   addi t1, t1, 1147; mul t0, t0, t1; srli t0, t0, 17; sub a1, a0, t0;
 *   slli t1, a1, 16; or a0, t1, t0; ret
 * ========================================================================= */
.p2align 2
.globl bao_verified_fl_warm_cool_split
.type  bao_verified_fl_warm_cool_split, @function
bao_verified_fl_warm_cool_split:
    .byte 0xb3, 0x02, 0xb5, 0x02
    .byte 0x93, 0x82, 0x22, 0x03
    .byte 0x93, 0xd2, 0x22, 0x00
    .byte 0x37, 0x13, 0x00, 0x00
    .byte 0x13, 0x03, 0xb3, 0x47
    .byte 0xb3, 0x82, 0x62, 0x02
    .byte 0x93, 0xd2, 0x12, 0x01
    .byte 0xb3, 0x05, 0x55, 0x40
    .byte 0x13, 0x93, 0x05, 0x01
    .byte 0x33, 0x65, 0x53, 0x00
    .byte 0x67, 0x80, 0x00, 0x00
.size bao_verified_fl_warm_cool_split, . - bao_verified_fl_warm_cool_split

/* =========================================================================
 * Kernel 3: mscLbaBoundsKernelBytes (32 bytes / 8 RV32I instructions)
 *   sltu t0, a2, a0; sub t1, a2, a0; sltu t2, t1, a1; sltu t3, x0, a1;
 *   or t0, t0, t2; sltiu t0, t0, 1; and a0, t0, t3; ret
 * ========================================================================= */
.p2align 2
.globl bao_verified_msc_lba_bounds
.type  bao_verified_msc_lba_bounds, @function
bao_verified_msc_lba_bounds:
    .byte 0xb3, 0x32, 0xa6, 0x00
    .byte 0x33, 0x03, 0xa6, 0x40
    .byte 0xb3, 0x33, 0xb3, 0x00
    .byte 0x33, 0x3e, 0xb0, 0x00
    .byte 0xb3, 0xe2, 0x72, 0x00
    .byte 0x93, 0xb2, 0x12, 0x00
    .byte 0x33, 0xf5, 0xc2, 0x01
    .byte 0x67, 0x80, 0x00, 0x00
.size bao_verified_msc_lba_bounds, . - bao_verified_msc_lba_bounds

/* =========================================================================
 * Kernel 4: gt911TransformKernelBytes (20 bytes / 5 RV32I instructions)
 *   addi t0, x0, 479; sub t0, t0, a1; slli t0, t0, 16; or a0, t0, a0; ret
 * ========================================================================= */
.p2align 2
.globl bao_verified_gt911_transform
.type  bao_verified_gt911_transform, @function
bao_verified_gt911_transform:
    .byte 0x93, 0x02, 0xf0, 0x1d
    .byte 0xb3, 0x82, 0xb2, 0x40
    .byte 0x93, 0x92, 0x02, 0x01
    .byte 0x33, 0xe5, 0xa2, 0x00
    .byte 0x67, 0x80, 0x00, 0x00
.size bao_verified_gt911_transform, . - bao_verified_gt911_transform

/* =========================================================================
 * Kernel 5: ctEq4WordsKernelBytes (36 bytes / 9 RV32I instructions)
 *   xor t0, a0, a4; xor t1, a1, a5; or t0, t0, t1; xor t1, a2, a6;
 *   or t0, t0, t1; xor t1, a3, a7; or t0, t0, t1; sltiu a0, t0, 1; ret
 * ========================================================================= */
.p2align 2
.globl bao_verified_ct_eq4_words
.type  bao_verified_ct_eq4_words, @function
bao_verified_ct_eq4_words:
    .byte 0xb3, 0x42, 0xe5, 0x00
    .byte 0x33, 0xc3, 0xf5, 0x00
    .byte 0xb3, 0xe2, 0x62, 0x00
    .byte 0x33, 0x43, 0x06, 0x01
    .byte 0xb3, 0xe2, 0x62, 0x00
    .byte 0x33, 0xc3, 0x16, 0x01
    .byte 0xb3, 0xe2, 0x62, 0x00
    .byte 0x13, 0xb5, 0x12, 0x00
    .byte 0x67, 0x80, 0x00, 0x00
.size bao_verified_ct_eq4_words, . - bao_verified_ct_eq4_words

/* =========================================================================
 * Kernel 6: bootHdrGateKernelBytes (48 bytes / 12 RV32I instructions)
 *   xor t0, a0, a3; andi t1, a1, 3; or t0, t0, t1; sltu t1, a1, a4;
 *   or t0, t0, t1; add t2, a1, a2; sltu t1, a5, t2; or t0, t0, t1;
 *   sltiu t0, t0, 1; sltu t1, a1, t2; and a0, t0, t1; ret
 * ========================================================================= */
.p2align 2
.globl bao_verified_boot_hdr_gate
.type  bao_verified_boot_hdr_gate, @function
bao_verified_boot_hdr_gate:
    .byte 0xb3, 0x42, 0xd5, 0x00
    .byte 0x13, 0xf3, 0x35, 0x00
    .byte 0xb3, 0xe2, 0x62, 0x00
    .byte 0x33, 0xb3, 0xe5, 0x00
    .byte 0xb3, 0xe2, 0x62, 0x00
    .byte 0xb3, 0x83, 0xc5, 0x00
    .byte 0x33, 0xb3, 0x77, 0x00
    .byte 0xb3, 0xe2, 0x62, 0x00
    .byte 0x93, 0xb2, 0x12, 0x00
    .byte 0x33, 0xb3, 0x75, 0x00
    .byte 0x33, 0xf5, 0x62, 0x00
    .byte 0x67, 0x80, 0x00, 0x00
.size bao_verified_boot_hdr_gate, . - bao_verified_boot_hdr_gate

/* =========================================================================
 * Kernel 7: wdtReloadKernelBytes (16 bytes / 4 RV32IM instructions)
 *   lui t0, 11; addi t0, t0, -1306; mul a0, a0, t0; ret
 * ========================================================================= */
.p2align 2
.globl bao_verified_wdt_reload
.type  bao_verified_wdt_reload, @function
bao_verified_wdt_reload:
    .byte 0xb7, 0xb2, 0x00, 0x00
    .byte 0x93, 0x82, 0x62, 0xae
    .byte 0x33, 0x05, 0x55, 0x02
    .byte 0x67, 0x80, 0x00, 0x00
.size bao_verified_wdt_reload, . - bao_verified_wdt_reload

.option pop
