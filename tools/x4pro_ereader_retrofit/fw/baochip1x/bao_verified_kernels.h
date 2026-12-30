/*
 * bao_verified_kernels.h — All 7 Silicon-Verified RV32IM Machine-Code Kernels (M1 + M8)
 *
 * Closes R1-H11:
 *   Declares the exact 7 compiled RV32IM functions proven end-to-end on the 11,548-FF
 *   `qBaochip1xSiliconWrap` SoC and TSMC 22nm gate-level netlist in:
 *     - proofs/baochip1x/BaoX4ProSiliconKernelsProof.lean     (M1 Kernels 1..4)
 *     - proofs/baochip1x/BaoX4ProBootSiliconKernelsProof.lean (M8 Kernels 5..7)
 *
 *   On RV32 bare-metal (`!defined(BAO_HOST_MOCK)`), these resolve directly to the verbatim
 *   uncompressed RV32IM machine-code words in `bao_verified_kernels.S` (`KEEP(*(.text.verified_kernels))`),
 *   verified at build time by `build_and_verify.py` byte-search inside `bao_x4p_firmware.bin`
 *   and `bao_boot0_rom.bin`.
 *   On x86-64 ASan+UBSan host builds (`defined(BAO_HOST_MOCK)`), inline C specifications
 *   matching the Lean `*Spec` definitions 1:1 provide host test execution.
 */

#ifndef BAO_VERIFIED_KERNELS_H
#define BAO_VERIFIED_KERNELS_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if !defined(BAO_HOST_MOCK)

/* M1 Kernel 1 (`cw2017MvKernelBytes`, 20 B / 5 RV32I insns): ((raw14 * 5) + 8) >> 4 */
uint32_t bao_verified_cw2017_mv(uint32_t raw14);

/* M1 Kernel 2 (`flWarmCoolSplitKernelBytes`, 44 B / 11 RV32IM insns): (cool10 << 16) | warm10 */
uint32_t bao_verified_fl_warm_cool_split(uint32_t total10, uint32_t warm_pct);

/* M1 Kernel 3 (`mscLbaBoundsKernelBytes`, 32 B / 8 RV32I insns): count != 0 && lba + count <= total */
uint32_t bao_verified_msc_lba_bounds(uint32_t lba, uint32_t count, uint32_t total_sectors);

/* M1 Kernel 4 (`gt911TransformKernelBytes`, 20 B / 5 RV32I insns): ((479 - ry) << 16) | rx */
uint32_t bao_verified_gt911_transform(uint32_t rx, uint32_t ry);

/* M8 Kernel 5 (`ctEq4WordsKernelBytes`, 36 B / 9 RV32I insns): constant-time 128-bit equality */
uint32_t bao_verified_ct_eq4_words(uint32_t w0, uint32_t w1, uint32_t w2, uint32_t w3,
                                   uint32_t v0, uint32_t v1, uint32_t v2, uint32_t v3);

/* M8 Kernel 6 (`bootHdrGateKernelBytes`, 48 B / 12 RV32I insns): constant-time .boot_sig gate */
uint32_t bao_verified_boot_hdr_gate(uint32_t magic, uint32_t entry_addr, uint32_t image_size,
                                    uint32_t exp_magic, uint32_t min_entry, uint32_t rram_end);

/* M8 Kernel 7 (`wdtReloadKernelBytes`, 16 B / 4 RV32IM insns): timeout_ms * 43750 @ 43.75 MHz */
uint32_t bao_verified_wdt_reload(uint32_t timeout_ms);

#else /* defined(BAO_HOST_MOCK) — exact Lean spec mirrors for x86-64 ASan+UBSan host suite */

static inline uint32_t bao_verified_cw2017_mv(uint32_t raw14) {
    return ((raw14 * 5u) + 8u) >> 4;
}

static inline uint32_t bao_verified_fl_warm_cool_split(uint32_t total10, uint32_t warm_pct) {
    uint32_t t0 = (total10 * warm_pct + 50u) >> 2;
    uint32_t warm10 = (t0 * 5243u) >> 17; /* exact magic multiplier 4096 + 1147 = 5243 */
    uint32_t cool10 = total10 - warm10;
    return (cool10 << 16) | warm10;
}

static inline uint32_t bao_verified_msc_lba_bounds(uint32_t lba, uint32_t count,
                                                   uint32_t total_sectors) {
    uint32_t t0 = (total_sectors < lba) ? 1u : 0u;
    uint32_t t1 = total_sectors - lba;
    uint32_t t2 = (t1 < count) ? 1u : 0u;
    uint32_t t3 = (0u < count) ? 1u : 0u;
    uint32_t ok = ((t0 | t2) == 0u) ? 1u : 0u;
    return ok & t3;
}

static inline uint32_t bao_verified_gt911_transform(uint32_t rx, uint32_t ry) {
    return ((479u - ry) << 16) | rx;
}

static inline uint32_t bao_verified_ct_eq4_words(uint32_t w0, uint32_t w1, uint32_t w2, uint32_t w3,
                                                 uint32_t v0, uint32_t v1, uint32_t v2, uint32_t v3) {
    uint32_t diff = (w0 ^ v0) | (w1 ^ v1) | (w2 ^ v2) | (w3 ^ v3);
    return (diff == 0u) ? 1u : 0u;
}

static inline uint32_t bao_verified_boot_hdr_gate(uint32_t magic, uint32_t entry_addr,
                                                  uint32_t image_size, uint32_t exp_magic,
                                                  uint32_t min_entry, uint32_t rram_end) {
    uint32_t t0 = (magic ^ exp_magic) | (entry_addr & 3u) |
                  ((entry_addr < min_entry) ? 1u : 0u);
    uint32_t t2 = entry_addr + image_size;
    t0 |= ((rram_end < t2) ? 1u : 0u);
    uint32_t ok0 = (t0 == 0u) ? 1u : 0u;
    uint32_t no_wrap_nonzero = (entry_addr < t2) ? 1u : 0u;
    return ok0 & no_wrap_nonzero;
}

static inline uint32_t bao_verified_wdt_reload(uint32_t timeout_ms) {
    return timeout_ms * 43750u;
}

#endif /* !defined(BAO_HOST_MOCK) */

#ifdef __cplusplus
}
#endif

#endif /* BAO_VERIFIED_KERNELS_H */
