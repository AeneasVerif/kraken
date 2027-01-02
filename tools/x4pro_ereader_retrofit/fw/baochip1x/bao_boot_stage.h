/*
 * bao_boot_stage.h — Baochip-1x (BaoInk-X4P Rev K) Two-Hop SignatureInFlash (Ed25519ph),
 *                    32-Byte Staged RRAM, Dual-Slot A/B 0x6016_0000 Anti-Rollback & Handoff
 *
 * Closes R1-H13, R1-M30, R1-L23r, R2K-H1 (a)+(b) & R2K-L2 (1)-(4):
 *   1. Exact upstream `betrusted-io/xous-core` (`libs/bao1x-api/src/signatures.rs`) 768-byte
 *      (`0x300`) `SignatureInFlash` (`bao_sig_in_flash_t`) layout on BOTH Stage-A (`0x6006_0000`,
 *      `FunctionCode::Loader = 4`) AND Stage-B (`0x6006_8000`, `FunctionCode::App = 0x10_0000`):
 *        - `+0x000` (`4 B`)  : `jal_instruction = 0x3000006F` (`jal x0, +0x300` -> `.text.entry`)
 *        - `+0x004` (`64 B`) : RFC 8032 §5.1 `Ed25519ph` signature (`aad_len == 0`)
 *        - `+0x044` (`64 B`) : `aad_len = 0` + 60-byte zero `aad`
 *        - `+0x084` (`220 B`): `sealed` (`version=0x100`, `magic={"yumy","Bao3"}`,
 *                              `signed_len = total_bytes - 132`, `function_code`, `anti_rollback`,
 *                              `min_semver`, `semver`, `pubkeys[4]`, `toolchain`)
 *        - `+0x160` (`416 B`): zero `padding` through `+0x2FF`
 *   2. Two-Hop Cryptographic Trust Chain (`boot1` -> Stage-A -> Stage-B):
 *        - Hop 1 (`factory boot1 @ 0x6002_0000` -> `Stage-A @ 0x6006_0000`): Stage-A's outer
 *          `signature[64]` is signed with upstream `xous-core` `boot1` developer key
 *          `developer::PUB` (`1c9beae3...58bb`, Slot 3 `"dev "` in `boot1`'s `0x6002_0000`
 *          `PUBKEY_HEADER`) for stock Baochip-1x engineering bring-up (locked OEM production
 *          units replace `--signing-key-file` with Baochip OEM countersigning).
 *        - Hop 2 (`Stage-A @ 0x6006_0000` -> `Stage-B @ 0x6006_8000`): `Stage-A.sealed.pubkeys[0]`
 *          embeds `{ pk = 3d595cf7...4d8f, tag = "x4p1" }` (`pubkeys[1..3]` zeroed) and verifies
 *          Stage-B (`LOADER_TO_DETACHED_APP` = `{ App = 0x10_0000, UpdatedApp = 0x10_0001 }` ONLY)
 *          with double-checked `Ed25519ph`, rejecting `"dev "` / `developer::PUB` & RFC 8032 test keys!
 *   3. Real 32-byte (`256-bit` / `8 x u32`) interrupt-masked staged RRAM writes
 *      (`bao_rram_write_32b_staged()`) enforcing `[0x6006_8000, 0x603D_A000)` bounds, write-only
 *      `SFR_RRCCR` (`0x5200` / `0x9528`), `.word 0x500F` cache flush, 8-word read-back (`BAO_ERR_IO`),
 *      and completely EXCLUDED (unlinked) from Stage-B `bao_x4p_firmware.elf`!
 *   4. Dual-copy `A/B` redundant 32-byte staged RRAM anti-rollback journal at `0x6016_0000` (Slot A)
 *      + `0x6016_0020` (Slot B) (power-loss-resilient software-enforced RRAM journal for Stage-B;
 *      factory `boot1` enforces only Stage-A's Loader ACRAM one-way counter, while hardware
 *      `APP_ANTI_ROLLBACK` ACRAM OWC burning is deferred to `PROD-KEY` OEM production provisioning).
 *   5. ZERO RISC-V PMP CSRs (`0x3A0..0x3BF`): taped-out `VexRiscvAxi4` implements 37 CSRs (`CsrId.all`).
 */

#ifndef BAO_BOOT_STAGE_H
#define BAO_BOOT_STAGE_H

#include "bao_x4p_board.h"
#include "bao_verified_kernels.h"
#include "bao_ed25519.h"
#include "bao_epd_driver.h"
#include "bao_i2c_sensors.h"
#include "bao_sd_spi_bio_dma.h"
#include "bao_usb_msc_udc.h"

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Two-Stage Vendor-Compliant RRAM Layout & `SignatureInFlash` (`768 B`)
 *    - Stage-A Loader/Verifier    : 0x6006_0000..0x6006_7FFF (32 KiB, SignatureInFlash @ +0x000)
 *    - Stage-B Signed Application : 0x6006_8000..0x6015_FFFF (992 KiB, SignatureInFlash @ +0x000)
 *    - Stage-A NV Anti-Rollback   : 0x6016_0000..0x6016_003F (Dual-copy A/B 2x32 B staged journal)
 * ========================================================================= */
#define BAO_BOOT0_ROM_ADDR          BAO_RRAM_STAGE_A_BASE   /* 0x6006_0000 (LOADER_START) */
#define BAO_BOOT0_ROM_SIZE          BAO_RRAM_STAGE_A_SIZE   /* 32 KiB boot1-verified Stage-A slot */
#define BAO_BOOT0_ENTRY_ADDR        0x60060300u             /* Stage-A .text.entry */
#define BAO_BOOT0_START_ADDR        0x60060400u             /* Stage-A _boot0_start */
#define BAO_BOOT0_ROM_REV           1u

#define BAO_APP_SLOT_BASE           BAO_RRAM_APP_SLOT_BASE  /* 0x6006_8000 */
#define BAO_APP_ENTRY_ADDR          0x60068300u             /* Stage-B .text.entry */
#define BAO_APP_START_ADDR          0x60068400u             /* Stage-B _start */
#define BAO_BOOT1_HDR_ADDR          BAO_APP_SLOT_BASE       /* 0x6006_8000 */
#define BAO_BOOT1_HDR_SIZE          0x00000300u             /* 768 B exact (SIGBLOCK_LEN) */
#define BAO_BOOT1_ENTRY_DEFAULT     BAO_APP_ENTRY_ADDR      /* 0x6006_8300 */
#define BAO_BOOT1_MAX_IMAGE_SIZE    (BAO_STAGE_B_MAX_BYTES - BAO_BOOT1_HDR_SIZE)
#define BAO_DFU_MAX_IMAGE_BYTES     (96u * 1024u)           /* Bounded Main SRAM 0x6102_0000 DFU arena */

/* Preserved M7 constant-parity anchors + exact upstream `betrusted-io/xous-core` signature constants */
#define BAO_BOOT1_HDR_MAGIC         0x42414F31u             /* Legacy M7 model tag */
#define BAO_BOOT1_HDR_VER_1_0       0x00010000u

#define BAO_SIGBLOCK_LEN            768u                    /* 0x300 bytes */
#define BAO_SIG_UNSIGNED_LEN        132u                    /* 0x084 = offsetof(bao_sig_in_flash_t, sealed) */
#define BAO_SIG_SEALED_LEN          220u                    /* 0x0DC = sizeof(bao_sealed_fields_t) */
#define BAO_SIG_STRUCT_UNPADDED_LEN 352u                    /* 0x160 = 132 + 220 */
#define BAO_SIG_PADDING_LEN         416u                    /* 0x1A0 = 768 - 352 */
#define BAO_SIG_AAD_MAX_LEN         60u
#define BAO_SIG_PUBKEY_SLOTS        4u
#define BAO_BOOT1_DEV_KEY_SLOT      3u                      /* Slot 3 ("dev ") erases secrets / forbidden */

#define BAO_SIG_JAL_OVER_SIGBLOCK   0x3000006Fu             /* jal x0, +0x300 (0x...000 -> 0x...300) */
#define BAO_SIG_JAL_ENTRY_TO_START  0x1000006Fu             /* jal x0, +0x100 (0x...300 -> 0x...400) */
#define BAO_SIG_JAL_TO_START_DIRECT 0x4000006Fu             /* jal x0, +0x400 (0x...000 -> 0x...400) */

#define BAO_SIG_VERSION             0x00000100u             /* BAOCHIP_SIG_VERSION = 0x100 */
#define BAO_SIG_MAGIC_0             0x79756D79u             /* u32::from_be_bytes(*b"yumy") */
#define BAO_SIG_MAGIC_1             0x42616F33u             /* u32::from_be_bytes(*b"Bao3") */

/* Upstream `FunctionCode` (`libs/bao1x-api/src/signatures.rs`) */
typedef enum {
    BAO_FUNC_INVALID           = 0u,
    BAO_FUNC_BOOT0             = 1u,
    BAO_FUNC_BOOT1             = 2u,
    BAO_FUNC_UPDATED_BOOT1     = 3u,
    BAO_FUNC_LOADER            = 4u,
    BAO_FUNC_UPDATED_LOADER    = 5u,
    BAO_FUNC_BAREMETAL         = 6u,
    BAO_FUNC_UPDATED_BAREMETAL = 7u,
    BAO_FUNC_KERNEL            = 0x00000100u,
    BAO_FUNC_UPDATED_KERNEL    = 0x00000101u,
    BAO_FUNC_SWAP              = 0x00008000u,
    BAO_FUNC_UPDATED_SWAP      = 0x00008001u,
    BAO_FUNC_APP               = 0x00100000u,
    BAO_FUNC_UPDATED_APP       = 0x00100001u
} bao_function_code_t;

typedef struct {
    uint8_t pk[BAO_ED25519_PUBKEY_LEN]; /* 32 B Ed25519 public key */
    uint8_t tag[4];                     /* 4 B slot tag ("bao1", "bao2", "beta", "dev ") */
} bao_sig_pubkey_t;

_Static_assert(sizeof(bao_sig_pubkey_t) == 36u, "bao_sig_pubkey_t must be 36 bytes");

typedef struct {
    uint32_t         version;        /* +0x084 (4 B): BAO_SIG_VERSION (0x00000100) */
    uint32_t         magic[2];       /* +0x088 (8 B): { 0x79756D79u, 0x42616F33u } */
    uint32_t         signed_len;     /* +0x090 (4 B): total_image_bytes - 132 */
    uint32_t         function_code;  /* +0x094 (4 B): bao_function_code_t */
    uint32_t         anti_rollback;  /* +0x098 (4 B): monotonic anti-rollback version */
    uint8_t          min_semver[16]; /* +0x09C (16 B) */
    uint8_t          semver[16];     /* +0x0AC (16 B) */
    bao_sig_pubkey_t pubkeys[4];     /* +0x0BC (144 B = 4 * 36 B) */
    uint8_t          toolchain[20];  /* +0x14C (20 B) */
} bao_sealed_fields_t;

_Static_assert(sizeof(bao_sealed_fields_t) == 220u, "bao_sealed_fields_t must be 220 bytes");

typedef struct {
    uint32_t            jal_instruction;               /* +0x000 (4 B): 0x3000006F (jal x0, +0x300) */
    uint8_t             signature[BAO_ED25519_SIG_LEN];/* +0x004 (64 B): RFC 8032 §5.1 Ed25519ph sig */
    uint32_t            aad_len;                       /* +0x044 (4 B): 0 = pure Ed25519ph */
    uint8_t             aad[BAO_SIG_AAD_MAX_LEN];      /* +0x048 (60 B): zero when aad_len == 0 */
    bao_sealed_fields_t sealed;                        /* +0x084 (220 B): signed from +0x084 onward */
    uint8_t             padding[BAO_SIG_PADDING_LEN];  /* +0x160..+0x2FF (416 B): zero padding */
} bao_sig_in_flash_t;

_Static_assert(sizeof(bao_sig_in_flash_t) == 768u,
               "bao_sig_in_flash_t must match 768-byte (0x300) vendor SignatureInFlash block");
_Static_assert(offsetof(bao_sig_in_flash_t, sealed) == 132u,
               "bao_sig_in_flash_t.sealed must sit at exact byte offset 132 (0x84)");
_Static_assert(offsetof(bao_sig_in_flash_t, padding) == 352u,
               "bao_sig_in_flash_t.padding must sit at exact byte offset 352 (0x160)");

/* 32-Byte (8 x u32) Staged Non-Volatile Anti-Rollback Record at BAO_NV_ANTIROLLBACK_ADDR (0x6016_0000) */
#define BAO_NV_ARB_MAGIC_0          0x42415242u /* 'BARB' */
#define BAO_NV_ARB_MAGIC_1          0x31584E56u /* '1XNV' */
#define BAO_OTP_THERM_AOBUREG_IDX   2u          /* Diagnostic AOBUREG mirror only (never sole trust!) */
#define BAO_OTP_VER_AOBUREG_IDX     3u          /* Diagnostic AOBUREG mirror only (never sole trust!) */

typedef struct {
    uint32_t magic0;      /* +0x00: BAO_NV_ARB_MAGIC_0 ('BARB') */
    uint32_t magic1;      /* +0x04: BAO_NV_ARB_MAGIC_1 ('1XNV') */
    uint32_t version;     /* +0x08: monotonic anti-rollback floor */
    uint32_t version_inv; /* +0x0C: ~version */
    uint32_t commit_seq;  /* +0x10: monotonic commit count */
    uint32_t berger_tag;  /* +0x14: Berger weight check over version */
    uint32_t reserved;    /* +0x18: 0 */
    uint32_t crc32;       /* +0x1C: IEEE 802.3 CRC-32 of bytes [0..27] */
} bao_nv_antirollback_rec_t;

_Static_assert(sizeof(bao_nv_antirollback_rec_t) == 32u,
               "bao_nv_antirollback_rec_t must match 32-byte RRAM staging buffer");

/* Boot-stage & Stage-0 error codes (matches BootAndBridgeProof.lean!) */
#define BAO_ERR_BAD_HEADER         -20
#define BAO_ERR_LOW_BATTERY        -21
#define BAO_ERR_CLOCK_FAIL         -22
#define BAO_ERR_BAD_SIG            -23 /* Real RFC 8032 Ed25519ph signature verification failed */
#define BAO_ERR_ROLLBACK           -24 /* Monotonic anti-rollback check rejected older version */
#define BAO_ERR_DEV_KEY_FORBIDDEN  -25 /* Rejected RFC 8032 Test-1 or developer slot-3 key! */

/* Pre-boot HV-LiPo (TW 236257 3.00–4.35 V) & brownout thresholds */
#define BAO_BOOT_BROWNOUT_MV        3100u /* < 3.10 V without VBUS -> Low-Batt icon + 0.5 mA PD */
#define BAO_BOOT_WIFI_SAFE_MV       3200u /* Defer high-surge Wi-Fi below 3.20 V during trickle */
#define BAO_BOOT_HV_LIPO_MIN_MV     BAO_BAT_EMPTY_MV /* 3000 mV */
#define BAO_BOOT_HV_LIPO_MAX_MV     BAO_BAT_FULL_MV  /* 4350 mV (BQ25185DLHR R_ILIM_VSET=33.0k) */
#define BAO_BOOT_HV_LIPO_OVP_MV     4420u            /* 4.35 V + 1.6% tolerance */

/* Persistent cookies in safe AORAM (0x5030_0010, NEVER 0x5030_0000 / 0x5030_2000!) */
#define BAO_BOOT_COOKIE_NORMAL        0xBA01B007u
#define BAO_BOOT_COOKIE_BOOT0_HANDOFF 0xB0070001u
#define BAO_BOOT_COOKIE_LOW_BATT      0xB00710BAu
#define BAO_BOOT_COOKIE_RECOVERY      0xB007DF01u
#define BAO_BOOT_COOKIE_NONSEC_RETRY  0xB007E721u
#define BAO_BOOT_COOKIE_TRAP_FATAL    0xDEAD72A9u
#define BAO_BOOT_COOKIE_FAIL_CLOSED   0xBAD5EC01u

/* Stage-A -> Stage-B Safe AORAM Handoff Mailbox (0x5030_0020..0x5030_0037, NEW-10) */
#define BAO_AORAM_HANDOFF_BASE        0x50300020u
#define BAO_AORAM_HANDOFF_MAGIC       0x42484E44u /* 'BHND' */
#define BAO_AORAM_HANDOFF_CAUSE_ADDR  (BAO_AORAM_HANDOFF_BASE + 0x04u)
#define BAO_AORAM_HANDOFF_BCNT_ADDR   (BAO_AORAM_HANDOFF_BASE + 0x08u)
#define BAO_AORAM_HANDOFF_COOKIE_ADDR (BAO_AORAM_HANDOFF_BASE + 0x0Cu)
#define BAO_AORAM_HANDOFF_VER_ADDR    (BAO_AORAM_HANDOFF_BASE + 0x10u)
#define BAO_AORAM_HANDOFF_ENTRY_ADDR  (BAO_AORAM_HANDOFF_BASE + 0x14u)

/* Crash-log AORAM offsets (disjoint from 0x5030_0020 handoff & 0x5030_0040 e-reader sleep!) */
#define BAO_AORAM_TRAP_MAGIC_ADDR   (BAO_AORAM_SAFE_CTX_BASE + 0x50u)
#define BAO_AORAM_TRAP_MCAUSE_ADDR  (BAO_AORAM_SAFE_CTX_BASE + 0x54u)
#define BAO_AORAM_TRAP_MEPC_ADDR    (BAO_AORAM_SAFE_CTX_BASE + 0x58u)
#define BAO_AORAM_TRAP_MTVAL_ADDR   (BAO_AORAM_SAFE_CTX_BASE + 0x5Cu)

/* Default CMSDK Watchdog timeouts (ms) */
#define BAO_BOOT_DEFAULT_WDT_MS     5000u
#define BAO_BOOT_FAULT_RETRY_WDT_MS 2000u

/*
 * Project `"x4p1"` Stage-B Verifying Ed25519 Public Key (`3d595cf7...4d8f`, embedded in
 * `Stage-A.sealed.pubkeys[0]` at `0x6006_00BC`; legacy symbol names retained for parity)
 * & Upstream `xous-core` `boot1` Slot-3 Developer Key (`1c9beae3...58bb`).
 */
extern const uint8_t BAO_BOOT0_OTP_ROOT_PUBKEY[BAO_ED25519_PUBKEY_LEN];
extern const uint8_t BAO_BOOT1_ROOT_PUBKEY[BAO_ED25519_PUBKEY_LEN];
extern const uint8_t BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY[BAO_ED25519_PUBKEY_LEN];
#define BAO_STAGE_A_EMBEDDED_X4P1_PUBKEY BAO_BOOT0_OTP_ROOT_PUBKEY
#define BAO_STAGE_B_SIGNING_X4P1_PUBKEY  BAO_BOOT1_ROOT_PUBKEY

typedef enum {
    BAO_RST_COLD_POR      = 0,
    BAO_RST_AORSTN_PIN    = 1,
    BAO_RST_WDT_TIMEOUT   = 2,
    BAO_RST_PMU_WAKE_PF0  = 3,
    BAO_RST_PMU_WAKE_PF1  = 4,
    BAO_RST_PMU_WAKE_RTC  = 5,
    BAO_RST_SW_REBOOT     = 6
} bao_reset_cause_t;

typedef enum {
    BAO_BOOT_ACTION_NORMAL              = 0, /* Full system boot allowed */
    BAO_BOOT_ACTION_RECOVERY_DFU        = 1, /* PC13 SW_PROG held LOW -> Stage-A USB DFU recovery */
    BAO_BOOT_ACTION_LOW_BATT_POWERDOWN  = 2, /* < 3.10 V w/o VBUS -> Low-batt icon + 0.5 mA PD */
    BAO_BOOT_ACTION_TRICKLE_CHARGE_BOOT = 3, /* < 3.10 V w/ VBUS PowerPath -> safe charge-only boot */
    BAO_BOOT_ACTION_NONSEC_WDT_RETRY    = 4  /* Non-security HW fault -> bounded WDT retry / sleep */
} bao_boot_action_t;

typedef struct {
    uint32_t xosc_hz;
    uint32_t fclk_bio_hz;
    uint32_t aclk_cpu_hz;
    uint32_t pclk_apb_hz;
    uint32_t perclk_udma_hz;
    uint32_t rtc_xtal_hz;
    bool     cgu_committed;
    bool     rtc_ext_xtal_active;
    bool     ticktimer_enabled;
} bao_boot_clock_info_t;

typedef struct {
    bool     tamper_guards_ok;
    bool     boot1_ifram_preserved;
    bool     bio_filter_enabled;
    uint32_t ifram0_zeroed_bytes;
    uint32_t ifram1_zeroed_bytes;
} bao_boot_ifram_audit_t;

typedef struct {
    bao_reset_cause_t      reset_cause;
    bao_boot_action_t      action;
    uint32_t               boot_count;
    uint32_t               prev_wake_cookie;
    bool                   header_verified;
    bool                   ed25519_verified;
    bool                   anti_rollback_ok;
    uint32_t               monotonic_version_floor;
    uint32_t               verified_entry_addr;
    bao_boot_clock_info_t  clocks;
    bao_boot_ifram_audit_t ifram_audit;
    bool                   pc13_prog_held_low;
    bool                   usb_disconnected_at_boot;
    bool                   battery_ok;
    bool                   low_batt_icon_drawn;
    bool                   used_adc_vbat_fallback;
    bool                   vbus_present;
    bool                   wifi_itwt_wake_detected; /* Rev K K6: PF1 AON wake asserted by WIFI_DATA_READY */
    bao_battery_status_t   battery;
    bool                   periph_rail_latched;
    bool                   epd_dispatched;
    bao_epd_controller_t   epd_controller;
    bool                   wdt_armed;
    uint32_t               wdt_timeout_ms;
} bao_boot_ctx_t;

/* =========================================================================
 * 2. Vendor SignatureInFlash (Ed25519ph), 32B Staged RRAM & Boot Stage APIs
 * ========================================================================= */

uint32_t bao_crc32_ieee(const uint8_t *data, size_t len);

/* True RFC 8032 §5.1 Ed25519ph verification (`dom2(1, "")` + `SHA-512(msg)`) */
bool     bao_ed25519ph_verify(const uint8_t sig[BAO_ED25519_SIG_LEN],
                              const uint8_t *msg, size_t msg_len,
                              const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

/* 32-byte (256-bit / 8 x u32) interrupt-masked staged RRAM commit + cache flush + 8-word read-back */
int      bao_rram_write_32b_staged(uintptr_t dst_addr, const uint32_t words[8]);

/* Returns true iff pubkey equals the banned public RFC 8032 Section 7.1 Test-1 vector */
bool     bao_boot_is_forbidden_rfc8032_test_pubkey(const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

/* Non-volatile 0x6016_0000 anti-rollback readers & fail-closed staged commit helper */
uint32_t bao_otp_read_monotonic_version(void);
uint32_t bao_otp_read_min_boot1_rev(void);
int      bao_boot0_commit_anti_rollback(uint32_t new_version);

/* Validate any vendor `SignatureInFlash` image (Stage-A or Stage-B) with double-checked Ed25519ph */
int bao_boot_verify_sig_in_flash(const uint8_t *image_buf,
                                 size_t available_bytes,
                                 uint32_t partition_base_addr,
                                 uint32_t max_partition_bytes,
                                 const uint32_t *allowed_func_codes,
                                 size_t allowed_func_count,
                                 const bao_sig_in_flash_t *pk_src_opt,
                                 bool check_anti_rollback,
                                 uint32_t *out_valid_key_slot,
                                 uint32_t *out_masked_entry_addr,
                                 uint32_t *out_key_tag_le32);

/* Validate Stage-B (@ 0x6006_8000) against Stage-A's own `SignatureInFlash` pubkeys (@ 0x6006_0000) */
int bao_boot_verify_stage_b_image(const uint8_t *image_buf,
                                  size_t available_bytes,
                                  const bao_sig_in_flash_t *pk_src_opt,
                                  uint32_t *out_masked_entry_addr,
                                  uint32_t *out_key_tag_le32);

bao_reset_cause_t bao_boot_classify_reset(bao_boot_ctx_t *boot);
int      bao_boot_ticktimer_init(void);
int      bao_boot_clocks_init(bao_boot_clock_info_t *out_info);
int      bao_boot_check_pc13_recovery(bao_boot_ctx_t *boot, bool *out_enter_recovery);
int      bao_boot_tamper_audit_and_zero_ifram(bao_boot_ifram_audit_t *out_audit);
uint16_t bao_boot_read_vbat_adc_mv(void);
void     bao_boot_render_low_batt_icon(uint8_t *fb_48k);
int      bao_boot_battery_gate(bao_boot_ctx_t *boot, bao_epd_ctx_t *epd_opt, uint8_t *fb_scratch_opt);
void     bao_boot_latch_periph_rail(bool enable);
int      bao_boot_dispatch_xteink_display(bao_boot_ctx_t *boot, bao_epd_ctx_t *epd);

int  bao_wdt_arm(uint32_t timeout_ms);
void bao_wdt_pet(void);
void bao_wdt_disable(void);

/* Bounded WDT retry / timed low-power sleep for non-security hardware faults (R1-M17) */
int  bao_boot_nonsec_fault_retry_or_sleep(bao_boot_ctx_t *boot_opt, int fault_rc);

/* Fail-closed secure boot halt — reserved STRICTLY for security/crypto/tamper failures! */
void bao_boot_fail_closed_halt(void);

uint32_t bao_trap_dispatch(uint32_t mcause, uint32_t mepc, uint32_t mtval);

int bao_cold_boot_sequence(bao_boot_ctx_t *boot,
                           const uint8_t *image_opt, size_t image_len,
                           bao_epd_ctx_t *epd_opt,
                           uint8_t *fb_scratch_opt,
                           uint32_t wdt_timeout_ms);

/* Stage-B entry handoff consumer: reads Stage-A 'BHND' AORAM mailbox without redundant self-verify! */
int bao_boot_stage_b_consume_handoff(bao_boot_ctx_t *boot,
                                     bao_epd_ctx_t *epd_opt,
                                     uint8_t *fb_scratch_opt,
                                     uint32_t wdt_timeout_ms);

#ifdef __cplusplus
}
#endif

#endif /* BAO_BOOT_STAGE_H */
