/*
 * bao_boot0_rom.h — Two-Hop Signed Stage-A Boot Verifier (`bao_boot0_rom.elf` @ `0x6006_0000`)
 *
 * Closes R1-H13, R1-M30, R1-L23r, R2K-H1 (a)+(b) & R2K-L2 (1)-(4):
 *   1. Linked at `LOADER_START = 0x6006_0000..0x6006_7FFF` (`32 KiB`) with exact upstream `768 B`
 *      (`0x300`) `SignatureInFlash` (`Ed25519ph`, `FunctionCode::Loader = 4`,
 *      `_jal_instruction = 0x3000006F`), `.text.entry` at `0x6006_0300` (`0x1000006F`),
 *      and `_boot0_start` at `0x6006_0400`.
 *      - Hop 1 (`factory boot1 @ 0x6002_0000 -> Stage-A @ 0x6006_0000`): outer `signature[64]` is
 *        signed with upstream `xous-core` `boot1` developer key `developer::PUB` (`1c9beae3...58bb`,
 *        Slot 3 `"dev "` in `boot1`'s `0x6002_0000` header) for stock Baochip-1x engineering
 *        bring-up (locked OEM production units substitute Baochip OEM countersigning).
 *      - Hop 2 (`Stage-A @ 0x6006_0000 -> Stage-B @ 0x6006_8000`): `Stage-A.sealed.pubkeys[0]`
 *        embeds the project HSM public key (`3d595cf7...4d8f`, tag `"x4p1"`, slots `1..3` zeroed)
 *        and validates Stage-B (`LOADER_TO_DETACHED_APP`: `{ App = 0x100000, UpdatedApp = 0x100001 }`)
 *        with double-checked `Ed25519ph`, rejecting `"dev "` / `developer::PUB` and RFC 8032 test keys!
 *   2. Commits & read-back-verifies the dual-copy `A/B` redundant 32-byte staged NV anti-rollback
 *      journal at `0x6016_0000` (Slot A) + `0x6016_0020` (Slot B) on BOTH normal boot and USB DFU 1.1!
 *   3. Executes ZERO RISC-V PMP CSRs (`0x3A0..0x3BF`, unimplemented on taped-out `VexRiscvAxi4`
 *      37-CSR `CsrId.all`); Stage-A protection relies on factory `boot1` re-verification on reset,
 *      `[0x6006_8000, 0x603D_A000)` bounds in `bao_rram_write_32b_staged()`, and complete link-time
 *      exclusion of RRAM writers from Stage-B `bao_x4p_firmware.elf`!
 */

#ifndef BAO_BOOT0_ROM_H
#define BAO_BOOT0_ROM_H

#include "bao_boot_stage.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef void (*bao_boot0_app_entry_fn_t)(void);

typedef struct {
    bao_boot_ctx_t boot_ctx;
    bool           stage_a_rram_bounds_guarded;
    bool           dfu_recovery_entered;
    bool           dfu_image_programmed;
    bool           nonsec_retry_armed;
    bool           fail_closed_halted;
    bool           anti_rollback_committed;
    bool           jumped_to_app;
    uint32_t       jump_target_addr;
    uint32_t       committed_monotonic_ver;
    uint32_t       dfu_programmed_bytes;
    int            result_code;
} bao_boot0_handoff_t;

#if defined(BAO_HOST_MOCK)
typedef void (*bao_boot0_dfu_host_pump_fn_t)(bao_usb_msc_ctx_t *udc, uint32_t poll_iter);

/* Optional host-test hooks for jump target verification & EP0 DFU host packet pumping */
void bao_boot0_set_mock_jump_hook(bao_boot0_app_entry_fn_t hook);
void bao_boot0_set_mock_dfu_pump_hook(bao_boot0_dfu_host_pump_fn_t hook);
#endif

/* Program Stage-B RRAM [0x6006_8000..0x6015_FFFF] via 32-byte staged RRAM commits + readback */
int  bao_boot0_program_stage_b_rram(uint32_t dst_rram_addr,
                                    const uint8_t *src_sram,
                                    uint32_t total_len);

/* Real USB DFU 1.1 EP0 recovery loop staging in Main SRAM 0x6102_0000 -> verify -> RRAM -> jump */
int  bao_boot0_run_usb_dfu_loop(bao_boot0_handoff_t *st, uint32_t max_poll_iters);

/* Execute Stage-A Boot0 verification & jump handoff (bare-metal defaults to 0x6006_8000) */
int  bao_boot0_verify_and_handoff(const uint8_t *stage_b_image_opt,
                                  size_t stage_b_len,
                                  bao_boot0_handoff_t *out_handoff_opt);

/* Bare-metal Stage-A entry points called from `bao_boot0_crt0.S` (`_boot0_start` @ `0x6006_0400`) */
int  bao_boot0_rom_main(void);
int  bao_boot0_entry(void);

#if defined(BAO_BUILDING_BOOT0_ROM)
uint32_t bao_boot0_verified_kernels_selftest(void);
#endif

#ifdef __cplusplus
}
#endif

#endif /* BAO_BOOT0_ROM_H */
