/*
 * bao_boot_stage.c — Baochip-1x Two-Hop `SignatureInFlash` (`Ed25519ph`), 32-Byte Staged RRAM,
 *                    Dual-Copy A/B `0x6016_0000` Anti-Rollback Journal & Cold-Boot Orchestrator
 */

#include "bao_boot_stage.h"
#include "bao_frontlight_wifi_companion.h"

/*
 * Project `"x4p1"` Stage-B Verifying Ed25519 Public Key (`3d595cf7...4d8f`, tag `"x4p1"`, 32 bytes).
 * Closes R1-C03 / R2-M7 / R1-H13 / R2K-H1 (b) / R2K-L3:
 *   Embedded in `Stage-A.sealed.pubkeys[0]` (`0x6006_00BC`, tag `"x4p1"`, slots `1..3` zeroed)
 *   to verify Stage-B (`0x6006_8000`); legacy C symbol name `BAO_BOOT0_OTP_ROOT_PUBKEY` is retained
 *   alongside `BAO_STAGE_A_EMBEDDED_X4P1_PUBKEY` for parity. Derived from external HSM key stored
 *   strictly OUTSIDE the repository; ZERO private seed exists anywhere in `fw/`.
 */
const uint8_t BAO_BOOT0_OTP_ROOT_PUBKEY[BAO_ED25519_PUBKEY_LEN]
    __attribute__((section(".rodata.otp_root_pubkey"))) = {
    0x3du, 0x59u, 0x5cu, 0xf7u, 0xb8u, 0x14u, 0x8du, 0x3cu,
    0xa3u, 0x95u, 0x6au, 0x06u, 0xfeu, 0x79u, 0x81u, 0x3cu,
    0x5cu, 0xadu, 0xa6u, 0x81u, 0xdcu, 0xf9u, 0xa3u, 0xe0u,
    0xe7u, 0xbfu, 0xc4u, 0x49u, 0x29u, 0xabu, 0x4du, 0x8fu
};

const uint8_t BAO_BOOT1_ROOT_PUBKEY[BAO_ED25519_PUBKEY_LEN] = {
    0x3du, 0x59u, 0x5cu, 0xf7u, 0xb8u, 0x14u, 0x8du, 0x3cu,
    0xa3u, 0x95u, 0x6au, 0x06u, 0xfeu, 0x79u, 0x81u, 0x3cu,
    0x5cu, 0xadu, 0xa6u, 0x81u, 0xdcu, 0xf9u, 0xa3u, 0xe0u,
    0xe7u, 0xbfu, 0xc4u, 0x49u, 0x29u, 0xabu, 0x4du, 0x8fu
};

/*
 * Official upstream `betrusted-io/xous-core` (`libs/bao1x-api/src/pubkeys/developer.rs`)
 * `boot1` Slot 3 (`"dev "`) public key (`1c9beae3...58bb`).
 * Accepted by factory `boot1` (`0x6002_0000`) for Hop 1 (`boot1 -> Stage-A @ 0x6006_0000`)
 * on stock Baochip-1x engineering silicon, and STRICTLY FORBIDDEN by Stage-A for Hop 2
 * (`Stage-A -> Stage-B @ 0x6006_8000`)!
 */
const uint8_t BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY[BAO_ED25519_PUBKEY_LEN] = {
    0x1cu, 0x9bu, 0xeau, 0xe3u, 0x2au, 0xeau, 0xc8u, 0x75u,
    0x07u, 0xc1u, 0x80u, 0x94u, 0x38u, 0x7eu, 0xffu, 0x1cu,
    0x74u, 0x61u, 0x42u, 0x82u, 0xafu, 0xfdu, 0x81u, 0x52u,
    0xd8u, 0x71u, 0x35u, 0x2eu, 0xdfu, 0x3fu, 0x58u, 0xbbu
};

/* Explicitly banned public RFC 8032 Section 7.1 Vector #1 public key (R1-C03 guard) */
static const uint8_t k_forbidden_rfc8032_test1_pubkey[BAO_ED25519_PUBKEY_LEN] = {
    0xd7u, 0x5au, 0x98u, 0x01u, 0x82u, 0xb1u, 0x0au, 0xb7u,
    0xd5u, 0x4bu, 0xfeu, 0xd3u, 0xc9u, 0x64u, 0x07u, 0x3au,
    0x0eu, 0xe1u, 0x72u, 0xf3u, 0xdau, 0xa6u, 0x23u, 0x25u,
    0xafu, 0x02u, 0x1au, 0x68u, 0xf7u, 0x07u, 0x51u, 0x1au
};

#if !defined(BAO_HOST_MOCK) && defined(BAO_BUILDING_BOOT0_ROM)
/*
 * Loadable 768-byte (`0x300`) upstream `SignatureInFlash` header placed at `0x6006_0000`
 * in Stage-A (`bao_boot0_rom.{elf,bin}`):
 *   - Outer `signature[64]` verified by factory `boot1` (`0x6002_0000`) via
 *     `BOOT1_TO_LOADER_OR_BAREMETAL` (`FunctionCode::Loader = 4`) against `boot1`'s Slot 3
 *     (`developer::PUB = 1c9beae3...58bb`, `"dev "`) on engineering silicon (or OEM countersign).
 *   - `sealed.pubkeys[0]` (`0x6006_00BC`) embeds `{ 3d595cf7...4d8f, "x4p1" }` (`pubkeys[1..3]`
 *     zeroed), used as `pubkey_ptr = LOADER_START` (`0x6006_0000`) when Stage-A validates Stage-B!
 */
const bao_sig_in_flash_t g_bao_stage_a_sig_header __attribute__((section(".boot_sig"), used)) = {
    .jal_instruction = BAO_SIG_JAL_OVER_SIGBLOCK, /* 0x3000006F: jal x0, +0x300 -> 0x6006_0300 */
    .signature       = { 0u },
    .aad_len         = 0u,
    .aad             = { 0u },
    .sealed = {
        .version       = BAO_SIG_VERSION,
        .magic         = { BAO_SIG_MAGIC_0, BAO_SIG_MAGIC_1 },
        .signed_len    = 0u,
        .function_code = (uint32_t)BAO_FUNC_LOADER,
        .anti_rollback = 1u,
        .min_semver    = { 0u, 1u, 0u },
        .semver        = { 0u, 1u, 0u },
        .pubkeys = {
            [0] = {
                .pk = {
                    0x3du, 0x59u, 0x5cu, 0xf7u, 0xb8u, 0x14u, 0x8du, 0x3cu,
                    0xa3u, 0x95u, 0x6au, 0x06u, 0xfeu, 0x79u, 0x81u, 0x3cu,
                    0x5cu, 0xadu, 0xa6u, 0x81u, 0xdcu, 0xf9u, 0xa3u, 0xe0u,
                    0xe7u, 0xbfu, 0xc4u, 0x49u, 0x29u, 0xabu, 0x4du, 0x8fu
                },
                .tag = { 'x', '4', 'p', '1' }
            }
        },
        .toolchain = { 0u }
    },
    .padding = { 0u }
};
#endif

#if !defined(BAO_HOST_MOCK) && !defined(BAO_BUILDING_BOOT0_ROM)
/*
 * Loadable 768-byte (`0x300`) upstream `SignatureInFlash` header placed at `0x6006_8000`
 * in Stage-B (`bao_x4p_firmware.{elf,bin}`), verified by Stage-A via `LOADER_TO_DETACHED_APP`
 * (`FunctionCode::App = 0x10_0000`) against `Stage-A.sealed.pubkeys[0]` (`"x4p1"`).
 */
const bao_sig_in_flash_t g_bao_stage_b_sig_header __attribute__((section(".boot_sig"), used)) = {
    .jal_instruction = BAO_SIG_JAL_OVER_SIGBLOCK, /* 0x3000006F: jal x0, +0x300 -> 0x6006_8300 */
    .signature       = { 0u },
    .aad_len         = 0u,
    .aad             = { 0u },
    .sealed = {
        .version       = BAO_SIG_VERSION,
        .magic         = { BAO_SIG_MAGIC_0, BAO_SIG_MAGIC_1 },
        .signed_len    = 0u,
        .function_code = (uint32_t)BAO_FUNC_APP,
        .anti_rollback = 1u,
        .min_semver    = { 0u, 1u, 0u },
        .semver        = { 0u, 1u, 0u },
        .pubkeys = {
            [0] = {
                .pk = {
                    0x3du, 0x59u, 0x5cu, 0xf7u, 0xb8u, 0x14u, 0x8du, 0x3cu,
                    0xa3u, 0x95u, 0x6au, 0x06u, 0xfeu, 0x79u, 0x81u, 0x3cu,
                    0x5cu, 0xadu, 0xa6u, 0x81u, 0xdcu, 0xf9u, 0xa3u, 0xe0u,
                    0xe7u, 0xbfu, 0xc4u, 0x49u, 0x29u, 0xabu, 0x4du, 0x8fu
                },
                .tag = { 'x', '4', 'p', '1' }
            }
        },
        .toolchain = { 0u }
    },
    .padding = { 0u }
};
#endif

/* =========================================================================
 * 1. IEEE 802.3 CRC-32, RFC 8032 §5.1 Ed25519ph & 32-Byte Staged RRAM
 * ========================================================================= */

static uint32_t crc32_update(uint32_t crc, const uint8_t *data, size_t len) {
    for (size_t i = 0u; i < len; ++i) {
        crc ^= (uint32_t)data[i];
        for (uint32_t b = 0u; b < 8u; ++b) {
            uint32_t mask = (uint32_t)-(int32_t)(crc & 1u);
            crc = (crc >> 1) ^ (0xEDB88320u & mask);
        }
    }
    return crc;
}

uint32_t bao_crc32_ieee(const uint8_t *data, size_t len) {
    if (!data && len > 0u) {
        return 0u;
    }
    uint32_t crc = 0xFFFFFFFFu;
    crc = crc32_update(crc, data, len);
    return ~crc;
}

__attribute__((noinline))
bool bao_ed25519ph_verify(const uint8_t sig[BAO_ED25519_SIG_LEN],
                          const uint8_t *msg, size_t msg_len,
                          const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    if (!sig || !pubkey || (msg_len > 0u && !msg)) {
        return false;
    }
    uint8_t sha512_digest[BAO_SHA512_DIGEST_LEN];
    bao_sha512(msg, msg_len, sha512_digest);
    return bao_ed25519_verify_prehashed(sig, sha512_digest, pubkey);
}

__attribute__((noinline))
bool bao_boot_is_forbidden_rfc8032_test_pubkey(const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    if (!pubkey) {
        return true;
    }
    return bao_ct_eq32(pubkey, k_forbidden_rfc8032_test1_pubkey);
}

#if defined(BAO_BUILDING_BOOT0_ROM) || defined(BAO_HOST_MOCK)
__attribute__((noinline))
int bao_rram_write_32b_staged(uintptr_t dst_addr, const uint32_t words[8]) {
    if (!words || ((dst_addr & (uintptr_t)(BAO_RRAM_ALIGNMENT - 1u)) != 0u)) {
        return BAO_ERR_INVAL;
    }
    uint32_t addr32 = (uint32_t)dst_addr;
    /*
     * Allowed writable RRAM partitions ONLY (`docs/baochip1x_hw_and_proof_spec.md:371-373`):
     *   - Stage-B DFU slot : 0x6006_8000 .. 0x6015_FFFF
     *   - Runtime Storage  : 0x6016_0000 .. 0x603D_9FFF
     * Rejects < 0x6006_8000 (protects 0x6000_0000..0x6005_FFFF boot0/boot1 AND
     * 0x6006_0000..0x6006_7FFF Stage-A!) and >= 0x603D_A000 (Security & Counters)!
     */
    if (addr32 < BAO_APP_SLOT_BASE ||
        addr32 > (BAO_RRAM_WRITABLE_LIMIT - BAO_RRAM_ALIGNMENT) ||
        bao_addr_is_tamper_write_forbidden(addr32, BAO_RRAM_ALIGNMENT)) {
        return BAO_ERR_TAMPER_ADDR;
    }

#if defined(__riscv) && !defined(BAO_HOST_MOCK)
    /* Mask M-mode interrupts across 256-bit staging buffer load + RRC commit (`rram.rs`) */
    uint32_t prev_mstatus = 0u;
    __asm__ volatile("csrrc %0, mstatus, 8" : "=r"(prev_mstatus) :: "memory");

    volatile uint32_t *dst32 = (volatile uint32_t *)dst_addr;
    for (uint32_t i = 0u; i < BAO_RRAM_STAGE_WORDS; ++i) {
        dst32[i] = words[i];
        __asm__ volatile("" ::: "memory");
    }
    bao_fence();

    /*
     * Write-only `utra::rrc::SFR_RRCCR` (`0x4000_0000`) commit sequence (`libs/bao1x-hal/src/rram.rs`):
     *   WARNING (`docs/baochip1x_hw_and_proof_spec.md:382`): NEVER *read* `0x4000_0000..0x4000_0FFF`!
     */
    volatile uint32_t *rrc_cr_wo = (volatile uint32_t *)(uintptr_t)BAO_RRC_SFR_RRCCR_WO;
    *rrc_cr_wo = (BAO_RRC_CR_WRITE_CMD | BAO_RRC_SECURITY_MODE);
    __asm__ volatile("fence rw, rw" ::: "memory");
    dst32[0] = BAO_RRC_LOAD_BUFFER;
    __asm__ volatile("fence rw, rw" ::: "memory");
    dst32[0] = BAO_RRC_WRITE_BUFFER;
    __asm__ volatile("fence rw, rw" ::: "memory");
    *rrc_cr_wo = (BAO_RRC_CR_NORMAL | BAO_RRC_SECURITY_MODE);

    /* Flush VexRiscv D-cache (`.word 0x500F`) + I-cache (`fence.i`) */
    bao_dcache_flush();
    __asm__ volatile("fence.i" ::: "memory");

    if ((prev_mstatus & 0x8u) != 0u) {
        __asm__ volatile("csrsi mstatus, 8" ::: "memory");
    }

    /* Mandatory 8-word read-back verification (`rram.rs::write_slice_retry`) */
    volatile const uint32_t *rb32 = (volatile const uint32_t *)dst_addr;
    uint32_t diff = 0u;
    for (uint32_t i = 0u; i < BAO_RRAM_STAGE_WORDS; ++i) {
        diff |= (rb32[i] ^ words[i]);
    }
    return (diff == 0u) ? BAO_OK : BAO_ERR_IO;
#else
    int mrc = bao_mock_rram_stage_commit_32b(addr32, words);
    if (mrc != BAO_OK) {
        return mrc;
    }
    bao_dcache_flush();
    const uint8_t *rb_ptr = bao_mock_rram_read_ptr(addr32, BAO_RRAM_ALIGNMENT);
    if (!rb_ptr) {
        return BAO_ERR_IO;
    }
    uint32_t diff = 0u;
    for (uint32_t i = 0u; i < BAO_RRAM_STAGE_WORDS; ++i) {
        uint32_t rb_w = 0u;
        memcpy(&rb_w, rb_ptr + (i * 4u), 4u);
        diff |= (rb_w ^ words[i]);
    }
    return (diff == 0u) ? BAO_OK : BAO_ERR_IO;
#endif
}
#endif /* BAO_BUILDING_BOOT0_ROM || BAO_HOST_MOCK */

/* =========================================================================
 * 2. Dual-Copy A/B Redundant 32-Byte Staged Anti-Rollback Journal
 *    (`0x6016_0000` Slot A + `0x6016_0020` Slot B, `R2K-L2 (1)` & `R1-L23r`)
 *
 *    Honest Scope Note (`R1-L23r`):
 *      `0x6016_0000..0x6016_003F` is a power-loss-resilient software-enforced
 *      redundant RRAM journal managed by Stage-A (`bao_rram_write_32b_staged` is
 *      excluded from Stage-B `bao_x4p_firmware.elf`). Factory `boot1` enforces only
 *      Stage-A's Loader ACRAM one-way counter (`0x603D_B000`); advancing hardware
 *      `APP_ANTI_ROLLBACK` ACRAM fuses for Stage-B is deferred to `PROD-KEY` OEM
 *      production provisioning so engineering bring-up units do not burn irreversible fuses.
 * ========================================================================= */

static uint32_t popcount_u32(uint32_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        c += (x & 1u);
        x >>= 1;
    }
    return c;
}

static uint32_t nv_arb_berger_tag(uint32_t version) {
    uint32_t inv_w = 32u - popcount_u32(version);
    return (1u << 31) | ((inv_w & 0x3Fu) << 24) | (version & 0x00FFFFFFu);
}

static bool nv_arb_read_slot_raw32(uint32_t slot_addr, uint8_t out32[32]) {
#if defined(BAO_HOST_MOCK)
    const uint8_t *p = bao_mock_rram_read_ptr(slot_addr, 32u);
    if (!p) {
        return false;
    }
    memcpy(out32, p, 32u);
    return true;
#else
    memcpy(out32, (const void *)(uintptr_t)slot_addr, 32u);
    return true;
#endif
}

static bool nv_arb_inspect_slot(uint32_t slot_addr,
                                uint32_t *out_ver,
                                uint32_t *out_seq,
                                bool *out_is_blank,
                                bool *out_is_valid) {
    uint8_t raw32[32];
    if (!nv_arb_read_slot_raw32(slot_addr, raw32)) {
        if (out_is_blank) { *out_is_blank = false; }
        if (out_is_valid) { *out_is_valid = false; }
        return false;
    }

    bool all_zero = true;
    bool all_ff   = true;
    for (uint32_t i = 0u; i < 32u; ++i) {
        if (raw32[i] != 0x00u) {
            all_zero = false;
        }
        if (raw32[i] != 0xFFu) {
            all_ff = false;
        }
    }
    if (all_zero || all_ff) {
        if (out_is_blank) { *out_is_blank = true;  }
        if (out_is_valid) { *out_is_valid = false; }
        if (out_ver)      { *out_ver      = 0u;    }
        if (out_seq)      { *out_seq      = 0u;    }
        return true;
    }

    if (out_is_blank) { *out_is_blank = false; }

    bao_nv_antirollback_rec_t rec;
    memcpy(&rec, raw32, sizeof(rec));
    if (rec.magic0 != BAO_NV_ARB_MAGIC_0 ||
        rec.magic1 != BAO_NV_ARB_MAGIC_1 ||
        rec.version_inv != ~rec.version ||
        rec.berger_tag != nv_arb_berger_tag(rec.version) ||
        rec.reserved != 0u ||
        bao_crc32_ieee(raw32, 28u) != rec.crc32) {
        if (out_is_valid) { *out_is_valid = false; }
        if (out_ver)      { *out_ver      = 0u;    }
        if (out_seq)      { *out_seq      = 0u;    }
        return true;
    }

    if (out_is_valid) { *out_is_valid = true;           }
    if (out_ver)      { *out_ver      = rec.version;    }
    if (out_seq)      { *out_seq      = rec.commit_seq; }
    return true;
}

uint32_t bao_otp_read_monotonic_version(void) {
    uint32_t a_ver = 0u, a_seq = 0u, b_ver = 0u, b_seq = 0u;
    bool a_blank = false, a_valid = false, b_blank = false, b_valid = false;

    if (!nv_arb_inspect_slot(BAO_NV_ANTIROLLBACK_SLOT_A_ADDR, &a_ver, &a_seq, &a_blank, &a_valid) ||
        !nv_arb_inspect_slot(BAO_NV_ANTIROLLBACK_SLOT_B_ADDR, &b_ver, &b_seq, &b_blank, &b_valid)) {
        return 0xFFFFFFFFu;
    }
    if (a_valid && b_valid) {
        return (a_ver >= b_ver) ? a_ver : b_ver;
    }
    if (a_valid) {
        return a_ver; /* Clean recovery from valid Slot A when Slot B was torn mid-write! */
    }
    if (b_valid) {
        return b_ver; /* Clean recovery from valid Slot B when Slot A was torn mid-write! */
    }
    if (!a_blank && !b_blank) {
        return 0xFFFFFFFFu; /* Fail closed ONLY when BOTH slots are non-blank and BOTH fail integrity! */
    }
    return 0u; /* Unprovisioned (both blank, or torn initial write on otherwise blank journal) */
}

__attribute__((noinline))
uint32_t bao_otp_read_min_boot1_rev(void) {
    uint32_t rev = BAO_BOOT0_ROM_REV;
#if !defined(BAO_HOST_MOCK)
    __asm__ volatile("" : "+r"(rev));
#endif
    return rev;
}

#if defined(BAO_BUILDING_BOOT0_ROM) || defined(BAO_HOST_MOCK)
static int nv_arb_write_and_verify_slot(uint32_t slot_addr, uint32_t ver, uint32_t seq) {
    bao_nv_antirollback_rec_t rec;
    rec.magic0      = BAO_NV_ARB_MAGIC_0;
    rec.magic1      = BAO_NV_ARB_MAGIC_1;
    rec.version     = ver;
    rec.version_inv = ~ver;
    rec.commit_seq  = seq;
    rec.berger_tag  = nv_arb_berger_tag(ver);
    rec.reserved    = 0u;
    rec.crc32       = bao_crc32_ieee((const uint8_t *)&rec, 28u);

    uint32_t words[8];
    memcpy(words, &rec, sizeof(words));
    int wrc = bao_rram_write_32b_staged((uintptr_t)slot_addr, words);
    if (wrc != BAO_OK) {
        return BAO_ERR_IO;
    }

    uint32_t rb_ver = 0u, rb_seq = 0u;
    bool rb_blank = true, rb_valid = false;
    if (!nv_arb_inspect_slot(slot_addr, &rb_ver, &rb_seq, &rb_blank, &rb_valid) ||
        !rb_valid || rb_blank || rb_ver != ver || rb_seq != seq) {
        return BAO_ERR_IO;
    }
    return BAO_OK;
}

int bao_boot0_commit_anti_rollback(uint32_t new_version) {
    if (new_version < bao_otp_read_min_boot1_rev()) {
        return BAO_ERR_ROLLBACK;
    }

    uint32_t a_ver = 0u, a_seq = 0u, b_ver = 0u, b_seq = 0u;
    bool a_blank = false, a_valid = false, b_blank = false, b_valid = false;
    if (!nv_arb_inspect_slot(BAO_NV_ANTIROLLBACK_SLOT_A_ADDR, &a_ver, &a_seq, &a_blank, &a_valid) ||
        !nv_arb_inspect_slot(BAO_NV_ANTIROLLBACK_SLOT_B_ADDR, &b_ver, &b_seq, &b_blank, &b_valid)) {
        return BAO_ERR_IO;
    }
    if (!a_valid && !b_valid && !a_blank && !b_blank) {
        return BAO_ERR_IO; /* Both slots corrupted -> fail closed */
    }

    uint32_t cur_ver = 0u;
    uint32_t cur_seq = 0u;
    if (a_valid && b_valid) {
        cur_ver = (a_ver >= b_ver) ? a_ver : b_ver;
        cur_seq = (a_seq >= b_seq) ? a_seq : b_seq;
    } else if (a_valid) {
        cur_ver = a_ver;
        cur_seq = a_seq;
    } else if (b_valid) {
        cur_ver = b_ver;
        cur_seq = b_seq;
    }

    if (new_version < cur_ver) {
        return BAO_ERR_ROLLBACK;
    }

    /*
     * Ping-pong / dual-slot power-loss-safe commit order:
     *   NEVER overwrite the sole valid (or newer) slot first! Commit & read-back-verify
     *   the invalid/older slot FIRST, then bring the second slot up to `new_version`.
     */
    if (!(a_valid && b_valid && a_ver == new_version && b_ver == new_version)) {
        if (a_valid && (!b_valid || b_ver < a_ver || (b_ver == a_ver && b_seq < a_seq))) {
            int rc = nv_arb_write_and_verify_slot(BAO_NV_ANTIROLLBACK_SLOT_B_ADDR, new_version, ++cur_seq);
            if (rc != BAO_OK) {
                return rc;
            }
            if (a_ver < new_version) {
                rc = nv_arb_write_and_verify_slot(BAO_NV_ANTIROLLBACK_SLOT_A_ADDR, new_version, ++cur_seq);
                if (rc != BAO_OK) {
                    return rc;
                }
            }
        } else if (b_valid) {
            int rc = nv_arb_write_and_verify_slot(BAO_NV_ANTIROLLBACK_SLOT_A_ADDR, new_version, ++cur_seq);
            if (rc != BAO_OK) {
                return rc;
            }
            if (b_ver < new_version) {
                rc = nv_arb_write_and_verify_slot(BAO_NV_ANTIROLLBACK_SLOT_B_ADDR, new_version, ++cur_seq);
                if (rc != BAO_OK) {
                    return rc;
                }
            }
        } else {
            int rc = nv_arb_write_and_verify_slot(BAO_NV_ANTIROLLBACK_SLOT_A_ADDR, new_version, ++cur_seq);
            if (rc != BAO_OK) {
                return rc;
            }
            rc = nv_arb_write_and_verify_slot(BAO_NV_ANTIROLLBACK_SLOT_B_ADDR, new_version, ++cur_seq);
            if (rc != BAO_OK) {
                return rc;
            }
        }
    }

    uint32_t rb_floor = bao_otp_read_monotonic_version();
    if (rb_floor == 0xFFFFFFFFu || rb_floor < new_version) {
        return BAO_ERR_IO;
    }

    /* Update diagnostic AOBUREG shadow (non-authoritative; dual-slot RRAM journal is sole truth!) */
    uint32_t therm32 = (rb_floor >= 32u) ? 0xFFFFFFFFu : ((rb_floor == 0u) ? 0u : ((1u << rb_floor) - 1u));
    bao_mmio_write32(BAO_AOBUREG(BAO_OTP_THERM_AOBUREG_IDX), therm32);
    bao_mmio_write32(BAO_AOBUREG(BAO_OTP_VER_AOBUREG_IDX), rb_floor);
    bao_fence();
    return BAO_OK;
}
#endif /* BAO_BUILDING_BOOT0_ROM || BAO_HOST_MOCK */

/* =========================================================================
 * 3. Vendor `SignatureInFlash` (`768 B`) + Double-Checked `Ed25519ph` Verifier
 * ========================================================================= */

static const bao_sig_in_flash_t *resolve_stage_a_pubkey_record(void) {
#if defined(BAO_HOST_MOCK)
    const uint8_t *p = bao_mock_rram_read_ptr(BAO_BOOT0_ROM_ADDR, sizeof(bao_sig_in_flash_t));
    return (const bao_sig_in_flash_t *)(const void *)p;
#else
    return (const bao_sig_in_flash_t *)(uintptr_t)BAO_BOOT0_ROM_ADDR;
#endif
}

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
                                 uint32_t *out_key_tag_le32) {
    if (!image_buf || available_bytes <= BAO_SIGBLOCK_LEN ||
        !allowed_func_codes || allowed_func_count == 0u ||
        max_partition_bytes <= BAO_SIGBLOCK_LEN) {
        return BAO_ERR_BAD_HEADER;
    }

    const bao_sig_in_flash_t *pk_src = pk_src_opt ? pk_src_opt : resolve_stage_a_pubkey_record();
    if (!pk_src ||
        pk_src->sealed.version != BAO_SIG_VERSION ||
        pk_src->sealed.magic[0] != BAO_SIG_MAGIC_0 ||
        pk_src->sealed.magic[1] != BAO_SIG_MAGIC_1) {
        return BAO_ERR_BAD_HEADER;
    }

    bao_sig_in_flash_t sig;
    memcpy(&sig, image_buf, sizeof(sig));

    /* 1. Verify forward jump instruction at +0x000, sealed version/magic, aad_len==0 & zero padding */
    if (sig.jal_instruction != BAO_SIG_JAL_OVER_SIGBLOCK &&
        sig.jal_instruction != BAO_SIG_JAL_TO_START_DIRECT) {
        return BAO_ERR_BAD_HEADER;
    }
    if (sig.sealed.version != BAO_SIG_VERSION ||
        sig.sealed.magic[0] != BAO_SIG_MAGIC_0 ||
        sig.sealed.magic[1] != BAO_SIG_MAGIC_1) {
        return BAO_ERR_BAD_HEADER;
    }
    if (sig.aad_len != 0u ||
        !bao_ct_is_zero(sig.aad, sizeof(sig.aad)) ||
        !bao_ct_is_zero(sig.padding, sizeof(sig.padding))) {
        return BAO_ERR_BAD_HEADER;
    }

    /* 2. Domain-separating FunctionCode gate (`libs/bao1x-hal/src/sigcheck.rs:120`) */
    bool func_allowed = false;
    for (size_t i = 0u; i < allowed_func_count; ++i) {
        if (sig.sealed.function_code == allowed_func_codes[i]) {
            func_allowed = true;
            break;
        }
    }
    if (!func_allowed) {
        return BAO_ERR_BAD_HEADER;
    }

    /* 3. Bounds & integer-overflow check backed by silicon-verified M8 Kernel 6 (`bootHdrGateKernel`) */
    const uint32_t min_signed_len = (BAO_SIGBLOCK_LEN - BAO_SIG_UNSIGNED_LEN) + 4u;
    const uint32_t max_signed_len = max_partition_bytes - BAO_SIG_UNSIGNED_LEN;
    if (sig.sealed.signed_len < min_signed_len || sig.sealed.signed_len > max_signed_len) {
        return BAO_ERR_BAD_HEADER;
    }
    const uint32_t total_image_bytes = BAO_SIG_UNSIGNED_LEN + sig.sealed.signed_len;
    if ((size_t)total_image_bytes > available_bytes) {
        return BAO_ERR_BAD_HEADER;
    }

    const uint32_t entry_addr = (sig.jal_instruction == BAO_SIG_JAL_TO_START_DIRECT)
                                    ? (partition_base_addr + 0x400u)
                                    : (partition_base_addr + BAO_SIGBLOCK_LEN);
    const uint32_t code_bytes = total_image_bytes - BAO_SIGBLOCK_LEN;
    const uint32_t part_end   = partition_base_addr + max_partition_bytes;

    uint32_t gate0 = bao_verified_boot_hdr_gate(
        sig.sealed.magic[0], entry_addr, code_bytes, BAO_SIG_MAGIC_0, entry_addr, part_end);
    uint32_t gate1 = bao_verified_boot_hdr_gate(
        sig.sealed.magic[1], partition_base_addr, total_image_bytes, BAO_SIG_MAGIC_1,
        partition_base_addr, part_end);
    if (gate0 != 1u || gate1 != 1u || bao_addr_is_tamper_forbidden(entry_addr, 4u)) {
        return BAO_ERR_BAD_HEADER;
    }

    /* 4. Double-checked (`bollard`-style redundant pass) RFC 8032 §5.1 `Ed25519ph` over [132..132+signed_len) */
    const uint8_t *signed_slice = image_buf + BAO_SIG_UNSIGNED_LEN;
    bool matched               = false;
    bool saw_forbidden_dev_key = false;
    uint32_t valid_slot        = 0u;
    uint32_t valid_slot_inv    = 0u;

    for (uint32_t slot = 0u; slot < BAO_SIG_PUBKEY_SLOTS; ++slot) {
        const bao_sig_pubkey_t *key = &pk_src->sealed.pubkeys[slot];
        if (bao_ct_is_zero(key->tag, sizeof(key->tag)) &&
            bao_ct_is_zero(key->pk, sizeof(key->pk))) {
            continue;
        }
        if (bao_ct_is_zero(key->tag, sizeof(key->tag))) {
            continue;
        }
        if (slot == BAO_BOOT1_DEV_KEY_SLOT ||
            bao_ct_memeq(key->tag, (const uint8_t *)"dev ", 4u) ||
            bao_ct_eq32(key->pk, BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY) ||
            bao_boot_is_forbidden_rfc8032_test_pubkey(key->pk)) {
            saw_forbidden_dev_key = true;
            continue;
        }
        if (bao_ed25519_is_small_order_point(key->pk)) {
            continue;
        }

        bool pass1 = bao_ed25519ph_verify(sig.signature, signed_slice, sig.sealed.signed_len, key->pk);
        bao_fence();
        if (pass1) {
            /* Paranoid redundant verification pass (`bao1x-boot/boot1/src/secboot.rs:104`) */
            bool pass2 = bao_ed25519ph_verify(sig.signature, signed_slice, sig.sealed.signed_len, key->pk);
            bao_fence();
            if (pass2) {
                valid_slot     = slot;
                valid_slot_inv = ~slot;
                matched        = true;
                break;
            }
        }
    }

    if (!matched || (valid_slot != ~valid_slot_inv)) {
        return saw_forbidden_dev_key ? BAO_ERR_DEV_KEY_FORBIDDEN : BAO_ERR_BAD_SIG;
    }

    /* 5. Check anti-rollback floor ONLY AFTER signature confirmation (`sigcheck.rs:264`) */
    if (check_anti_rollback) {
        uint32_t floor_v = bao_otp_read_monotonic_version();
        if (floor_v == 0xFFFFFFFFu) {
            return BAO_ERR_IO;
        }
        if (sig.sealed.anti_rollback < floor_v ||
            sig.sealed.anti_rollback < bao_otp_read_min_boot1_rev()) {
            return BAO_ERR_ROLLBACK;
        }
    }

    /* 6. Masked jump target derivation (`(entry_addr) ^ u32::from_le_bytes(tag)`) */
    const uint8_t *vtag = pk_src->sealed.pubkeys[valid_slot].tag;
    uint32_t tag_le = (uint32_t)vtag[0] | ((uint32_t)vtag[1] << 8) |
                      ((uint32_t)vtag[2] << 16) | ((uint32_t)vtag[3] << 24);
    if (out_valid_key_slot) {
        *out_valid_key_slot = valid_slot;
    }
    if (out_key_tag_le32) {
        *out_key_tag_le32 = tag_le;
    }
    if (out_masked_entry_addr) {
        *out_masked_entry_addr = entry_addr ^ tag_le;
    }
    return BAO_OK;
}

int bao_boot_verify_stage_b_image(const uint8_t *image_buf,
                                  size_t available_bytes,
                                  const bao_sig_in_flash_t *pk_src_opt,
                                  uint32_t *out_masked_entry_addr,
                                  uint32_t *out_key_tag_le32) {
    /*
     * Strict `LOADER_TO_DETACHED_APP` (`R2K-L2 (2)`):
     *   Matches upstream `libs/bao1x-api/src/pubkeys/mod.rs` 1:1 — accepts ONLY
     *   `{ FunctionCode::App (0x00100000), FunctionCode::UpdatedApp (0x00100001) }`,
     *   rejecting `Loader (4)` and `Baremetal (6)` on Stage-B!
     */
    static const uint32_t k_stage_b_allowed_funcs[2] = {
        (uint32_t)BAO_FUNC_APP,
        (uint32_t)BAO_FUNC_UPDATED_APP
    };
    return bao_boot_verify_sig_in_flash(
        image_buf,
        available_bytes,
        BAO_APP_SLOT_BASE,
        BAO_STAGE_B_MAX_BYTES,
        k_stage_b_allowed_funcs,
        2u,
        pk_src_opt,
        true,
        NULL,
        out_masked_entry_addr,
        out_key_tag_le32);
}

/* =========================================================================
 * 4. Reset-Cause Classification & AOBUREG / Safe-AORAM Accounting
 * ========================================================================= */

bao_reset_cause_t bao_boot_classify_reset(bao_boot_ctx_t *boot) {
    uint32_t rcu_stat  = bao_mmio_read32(BAO_RCU_RST_STAT);
    uint32_t wkup_stat = bao_mmio_read32(BAO_PMU_WKUPSTAT);

    bao_gpio_set_af(PIN_BAO_WIFI_DATA_READY, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BAO_WIFI_DATA_READY, false);
    bao_gpio_set_pullup(PIN_BAO_WIFI_DATA_READY, false);

    if (rcu_stat == 0u && bao_mmio_read32(BAO_AORAM_HANDOFF_BASE) == BAO_AORAM_HANDOFF_MAGIC) {
        bao_reset_cause_t h_cause =
            (bao_reset_cause_t)bao_mmio_read32(BAO_AORAM_HANDOFF_CAUSE_ADDR);
        uint32_t h_bcnt   = bao_mmio_read32(BAO_AORAM_HANDOFF_BCNT_ADDR);
        uint32_t h_cookie = bao_mmio_read32(BAO_AORAM_HANDOFF_COOKIE_ADDR);
        bao_mmio_write32(BAO_AORAM_HANDOFF_BASE, 0u);
        if (boot) {
            boot->reset_cause             = h_cause;
            boot->prev_wake_cookie        = h_cookie;
            boot->boot_count              = h_bcnt;
            boot->wifi_itwt_wake_detected = (h_cause == BAO_RST_PMU_WAKE_PF1) &&
                                            bao_gpio_read(PIN_BAO_WIFI_DATA_READY);
        }
        return h_cause;
    }

    bao_reset_cause_t cause = BAO_RST_COLD_POR;
    if ((rcu_stat & BAO_RCU_STAT_WDT) != 0u) {
        cause = BAO_RST_WDT_TIMEOUT;
    } else if ((rcu_stat & BAO_RCU_STAT_PMU_WAKE) != 0u) {
        if ((wkup_stat & BAO_PMU_WAKE_PF1) != 0u) {
            cause = BAO_RST_PMU_WAKE_PF1;
        } else if ((wkup_stat & BAO_PMU_WAKE_RTC) != 0u) {
            cause = BAO_RST_PMU_WAKE_RTC;
        } else {
            cause = BAO_RST_PMU_WAKE_PF0;
        }
    } else if ((rcu_stat & BAO_RCU_STAT_SW) != 0u) {
        cause = BAO_RST_SW_REBOOT;
    } else if ((rcu_stat & BAO_RCU_STAT_AORSTN) != 0u) {
        cause = BAO_RST_AORSTN_PIN;
    } else {
        cause = BAO_RST_COLD_POR;
    }

    uint32_t cookie = bao_mmio_read32(BAO_AORAM_SAFE_CTX_BASE);
    uint32_t bcnt   = bao_mmio_read32(BAO_AOBUREG(0u));
    if (cause == BAO_RST_COLD_POR || cause == BAO_RST_AORSTN_PIN) {
        bcnt = 1u;
    } else {
        bcnt += 1u;
    }
    bao_mmio_write32(BAO_AOBUREG(0u), bcnt);

    bao_mmio_write32(BAO_AORAM_HANDOFF_CAUSE_ADDR,  (uint32_t)cause);
    bao_mmio_write32(BAO_AORAM_HANDOFF_BCNT_ADDR,   bcnt);
    bao_mmio_write32(BAO_AORAM_HANDOFF_COOKIE_ADDR, cookie);
    bao_mmio_write32(BAO_AORAM_HANDOFF_BASE,        BAO_AORAM_HANDOFF_MAGIC);
    bao_fence();

    if (rcu_stat != 0u) {
        bao_mmio_write32(BAO_RCU_RST_STAT, rcu_stat);
    }

    if (boot) {
        boot->reset_cause             = cause;
        boot->prev_wake_cookie        = cookie;
        boot->boot_count              = bcnt;
        boot->wifi_itwt_wake_detected = (cause == BAO_RST_PMU_WAKE_PF1) &&
                                        bao_gpio_read(PIN_BAO_WIFI_DATA_READY);
    }
    return cause;
}

/* =========================================================================
 * 5. Clock, PLL, RTC & TickTimer Bring-Up
 * ========================================================================= */

__attribute__((noinline))
int bao_boot_ticktimer_init(void) {
    bao_mmio_write32(BAO_TICKTIMER_EV_ENABLE, 0u);
    bao_mmio_write32(BAO_TICKTIMER_CLOCKS_PER_TICK, BAO_TICKTIMER_CLKS_1MS);
    bao_mmio_write32(BAO_TICKTIMER_CONTROL, BAO_TICKTIMER_CTRL_RESET);
    bao_fence();
    bao_mmio_write32(BAO_TICKTIMER_CONTROL, 0u);
    bao_fence();
    if (bao_mmio_read32(BAO_TICKTIMER_CLOCKS_PER_TICK) != BAO_TICKTIMER_CLKS_1MS) {
        return BAO_ERR_CLOCK_FAIL;
    }
    return BAO_OK;
}

int bao_boot_clocks_init(bao_boot_clock_info_t *out_info) {
    bao_mmio_write32(BAO_CGU_OSC_CTRL, BAO_CGU_XOSC_EN);
    uint32_t guard = 50000u;
    while ((bao_mmio_read32(BAO_CGU_OSC_CTRL) & BAO_CGU_XOSC_RDY) == 0u) {
        if (--guard == 0u) {
            return BAO_ERR_CLOCK_FAIL;
        }
    }

    uint32_t pll_mn = (175u << 8) | 12u;
    bao_mmio_write32(BAO_CGU_PLL_MN, pll_mn);
    bao_mmio_write32(BAO_CGU_PLL_CTRL, BAO_CGU_PLL_EN);

    guard = 50000u;
    while ((bao_mmio_read32(BAO_CGU_PLL_CTRL) & BAO_CGU_PLL_LOCK) == 0u) {
        if (--guard == 0u) {
            return BAO_ERR_CLOCK_FAIL;
        }
    }

    bao_mmio_write32(BAO_CGU_FD_FCLK,   BAO_CGU_FD_FCLK_700M_FAST);
    bao_mmio_write32(BAO_CGU_FD_ACLK,   BAO_CGU_FD_ACLK_DIV2);
    bao_mmio_write32(BAO_CGU_FD_PCLK,   BAO_CGU_FD_PCLK_DIV8);
    bao_mmio_write32(BAO_CGU_FD_PERCLK, BAO_CGU_FD_PERCLK_INT7);

    bao_mmio_write32(BAO_CGU_SET, BAO_CGU_SET_COMMIT);
    bao_fence();

    int trc = bao_boot_ticktimer_init();
    if (trc != BAO_OK) {
        return trc;
    }

    uint32_t uart2_setup = bao_mmio_read32(BAO_UDMA_UART2_BASE + BAO_UART_SETUP);
    uint32_t uart2_div   = (uart2_setup >> 16) & 0xFFFFu;
    uint32_t detected_perclk = BAO_PERCLK_UDMA_HZ;
    if (uart2_div >= 80u && uart2_div <= 120u) {
        detected_perclk = uart2_div * 1000000u;
    }

    bao_int_rtc_init_32k_xtal();

    if (out_info) {
        out_info->xosc_hz             = BAO_XOSC_HZ;
        out_info->fclk_bio_hz         = BAO_FCLK_BIO_HZ;
        out_info->aclk_cpu_hz         = BAO_ACLK_CPU_HZ;
        out_info->pclk_apb_hz         = BAO_PCLK_APB_HZ;
        out_info->perclk_udma_hz      = detected_perclk;
        out_info->rtc_xtal_hz         = BAO_RTC_XTAL_HZ;
        out_info->cgu_committed       = true;
        out_info->rtc_ext_xtal_active = (bao_mmio_read32(BAO_AON_CLK32K_SEL) == 1u) &&
                                        (bao_mmio_read32(BAO_AON_CLK1HZ_FD) == BAO_RTC_CLK1HZ_FD_32K);
        out_info->ticktimer_enabled   = true;
    }
    return BAO_OK;
}

/* =========================================================================
 * 6. PC13 (SW_PROG / EMS4000RSW SE0) Stage-A DFU Check
 *    (Note: holding PC13 low at cold reset enters factory `boot1` USB UF2
 *     recovery before `0x6006_0000` runs; Stage-A DFU handles Stage-B updates!)
 * ========================================================================= */

int bao_boot_check_pc13_recovery(bao_boot_ctx_t *boot, bool *out_enter_recovery) {
    bao_gpio_set_biosel(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_af(PIN_USB_SE0_PROG_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_USB_SE0_PROG_N, false);
    bao_gpio_write(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_pullup(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_schmitt(PIN_USB_SE0_PROG_N, true);
    bao_delay_us(100u);

    uint32_t low_votes = 0u;
    for (uint32_t s = 0u; s < 3u; ++s) {
        if (!bao_gpio_read(PIN_USB_SE0_PROG_N)) {
            low_votes++;
        }
        bao_delay_ms(1u);
    }
    bool prog_held = (low_votes == 3u);

    bao_usb_se0_disconnect(NULL, 150u);

    if (prog_held) {
        bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_RECOVERY);
    }
    if (boot) {
        boot->pc13_prog_held_low       = prog_held;
        boot->usb_disconnected_at_boot = true;
        if (prog_held) {
            boot->action = BAO_BOOT_ACTION_RECOVERY_DFU;
        }
    }
    if (out_enter_recovery) {
        *out_enter_recovery = prog_held;
    }
    return BAO_OK;
}

/* =========================================================================
 * 7. Tamper-Guard Audit, BIO BDMA Filter Init, Pin Setup & IFRAM Zero
 * ========================================================================= */

int bao_boot_tamper_audit_and_zero_ifram(bao_boot_ifram_audit_t *out_audit) {
    bool guards_ok =
        bao_addr_is_tamper_forbidden(BAO_RRC_BASE, 4u) &&
        bao_addr_is_tamper_forbidden(BAO_EVC_BASE, 4u) &&
        bao_addr_is_tamper_forbidden(BAO_UDMA_SDIO_BASE, 4u) &&
        bao_addr_is_tamper_forbidden(BAO_IFRAM0_BOOT1_BASE, 4u) &&
        bao_addr_is_tamper_forbidden(BAO_RRAM_BOOT0_BASE, 4u) &&
        bao_addr_is_tamper_forbidden(BAO_RRAM_BOOT1_BASE, 4u) &&
        bao_addr_is_tamper_write_forbidden(0x60050000u, 4u) &&
        !bao_addr_is_tamper_write_forbidden(BAO_BOOT0_ROM_ADDR, BAO_BOOT0_ROM_SIZE) &&
        !bao_addr_is_tamper_write_forbidden(BAO_NV_ANTIROLLBACK_ADDR, BAO_NV_ANTIROLLBACK_JOURNAL_LEN) &&
        bao_addr_is_tamper_forbidden(BAO_RRAM_SEC_BASE, 4u) &&
        !bao_addr_is_tamper_forbidden(BAO_RRAM_UUID_BASE, 64u) &&
        bao_addr_is_tamper_write_forbidden(BAO_RRAM_UUID_BASE, 4u) &&
        bao_addr_is_safe_dma(BAO_IFRAM0_BASE, BAO_IFRAM0_USABLE_SIZE) &&
        !bao_addr_is_safe_dma(BAO_IFRAM0_BOOT1_BASE, 4096u) &&
        bao_addr_is_safe_dma(BAO_IFRAM1_BASE, BAO_IFRAM1_SIZE);

    if (!guards_ok) {
        return BAO_ERR_TAMPER_ADDR;
    }

    int bio_rc = bao_bio_configure_tamper_filter();
    if (bio_rc != BAO_OK) {
        return bio_rc;
    }

    bao_mmio_write32(BAO_KPC_CTRL, 0u);

    const bao_pin_t in_pins[6] = {
        PIN_VBAT_DIV_ADC, PIN_CHG_STAT1_N, PIN_CHG_STAT2_N, PIN_PA6_SPARE_NC,
        PIN_CW_ALRT_N, PIN_PC6_SPARE_NC
    };
    for (size_t i = 0u; i < 6u; ++i) {
        bao_gpio_set_af(in_pins[i], BAO_IOX_AF0);
        bao_gpio_set_dir(in_pins[i], false);
        bao_gpio_set_pullup(in_pins[i], false);
    }

    bao_wifi_park_isolated_pins_off();

    const bao_pin_t sd_iso_pins[4] = {
        PIN_SD_MOSI, PIN_SD_MISO, PIN_SD_CLK, PIN_SD_CS_N
    };
    for (size_t i = 0u; i < 4u; ++i) {
        bao_gpio_set_biosel(sd_iso_pins[i], false);
        bao_gpio_set_af(sd_iso_pins[i], BAO_IOX_AF0);
        bao_gpio_set_dir(sd_iso_pins[i], false);
        bao_gpio_write(sd_iso_pins[i], false);
        bao_gpio_set_pullup(sd_iso_pins[i], false);
    }

    bao_gpio_set_af(PIN_TOUCH_RST_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_TOUCH_RST_N, false);
    bao_gpio_write(PIN_TOUCH_RST_N, false);
    bao_gpio_set_dir(PIN_TOUCH_RST_N, true);
    bao_gpio_set_af(PIN_TOUCH_INT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_TOUCH_INT_N, false);
    bao_gpio_set_pullup(PIN_TOUCH_INT_N, false);

    bao_gpio_set_af(PIN_VBAT_SENSE_EN_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_VBAT_SENSE_EN_N, false);
    bao_gpio_write(PIN_VBAT_SENSE_EN_N, true);
    bao_gpio_set_dir(PIN_VBAT_SENSE_EN_N, true);

    bao_gpio_set_af(PIN_PC6_SPARE_NC, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_PC6_SPARE_NC, false);
    bao_gpio_set_pullup(PIN_PC6_SPARE_NC, false);

    bao_gpio_set_af(PIN_FL_BOOST_EN, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_FL_BOOST_EN, false);
    bao_gpio_write(PIN_FL_BOOST_EN, false);
    bao_gpio_set_dir(PIN_FL_BOOST_EN, true);

    bao_epd_park_pins_zero_backfeed();
    /* Rev K K5: Explicitly clear GPIOPU=0 & drive 0 on all 4x TPS22919DCKR rails (PA2/PC9/PB0/PB15) */
    bao_power_init_switched_rails_off();
    /* Rev K K6: Configure PF0 (BTN_PWR_SENSE_N) & PF1 (VBUS / WIFI_DATA_READY) AON wake inputs */
    bao_aon_configure_wake_inputs();

    memset(bao_ifram_ptr(BAO_IFRAM0_BASE), 0, BAO_IFRAM0_USABLE_SIZE);
    memset(bao_ifram_ptr(BAO_IFRAM1_BASE), 0, BAO_IFRAM1_SIZE);
    bao_dcache_flush();

    if (out_audit) {
        out_audit->tamper_guards_ok      = true;
        out_audit->boot1_ifram_preserved = true;
        out_audit->bio_filter_enabled    = true;
        out_audit->ifram0_zeroed_bytes   = BAO_IFRAM0_USABLE_SIZE;
        out_audit->ifram1_zeroed_bytes   = BAO_IFRAM1_SIZE;
    }
    return BAO_OK;
}

/* =========================================================================
 * 8. Pre-Boot Battery Brownout / OVP Gate (R1-M17: Bounded Retry on OVP!)
 * ========================================================================= */

static bool adc_sample_ch3_eoc(uint16_t *out_raw10) {
    bao_mmio_write32(BAO_ADC_CR_CFG, (3u << 0) | BAO_ADC_CR_START);
    bao_delay_us(5u);
    uint32_t guard = 10000u;
    while ((bao_mmio_read32(BAO_ADC_STATUS) & BAO_ADC_STATUS_EOC) == 0u) {
        if (--guard == 0u) {
            return false;
        }
    }
    *out_raw10 = (uint16_t)(bao_mmio_read32(BAO_ADC_DATA_RAW) & 0x3FFu);
    return true;
}

uint16_t bao_boot_read_vbat_adc_mv(void) {
    bao_gpio_set_af(PIN_VBAT_DIV_ADC, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_VBAT_DIV_ADC, false);
    bao_gpio_set_pullup(PIN_VBAT_DIV_ADC, false);

    bao_gpio_set_af(PIN_VBAT_SENSE_EN_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_VBAT_SENSE_EN_N, true);
    bao_gpio_write(PIN_VBAT_SENSE_EN_N, false);
    bao_delay_us(50u);

    uint32_t cg = bao_mmio_read32(BAO_UDMA_CTRL_CG);
    bao_mmio_write32(BAO_UDMA_CTRL_CG, cg | BAO_UDMA_CG_ADC);

    uint16_t dummy = 0u;
    (void)adc_sample_ch3_eoc(&dummy);

    uint32_t sum = 0u;
    uint32_t ok_samples = 0u;
    for (uint32_t s = 0u; s < 4u; ++s) {
        uint16_t raw = 0u;
        if (adc_sample_ch3_eoc(&raw)) {
            sum += raw;
            ok_samples++;
        }
    }

    bao_gpio_write(PIN_VBAT_SENSE_EN_N, true);

    if (ok_samples == 0u) {
        return 0u;
    }
    uint32_t avg_raw = (sum + (ok_samples >> 1)) / ok_samples;
    uint32_t mv      = (avg_raw * 1208u * 49u + 5115u) / 10230u;
    return (uint16_t)mv;
}

static void fb_clear_pixel_black(uint8_t *fb, uint32_t x, uint32_t y) {
    if (x >= BAO_EPD_WIDTH || y >= BAO_EPD_HEIGHT) {
        return;
    }
    uint32_t byte_idx = (y * BAO_EPD_ROW_BYTES) + (x >> 3);
    uint8_t  bit_mask = (uint8_t)(0x80u >> (x & 7u));
    fb[byte_idx] &= (uint8_t)~bit_mask;
}

static void fb_fill_rect_black(uint8_t *fb, uint32_t x0, uint32_t y0, uint32_t w, uint32_t h) {
    for (uint32_t y = y0; y < y0 + h; ++y) {
        for (uint32_t x = x0; x < x0 + w; ++x) {
            fb_clear_pixel_black(fb, x, y);
        }
    }
}

void bao_boot_render_low_batt_icon(uint8_t *fb_48k) {
    if (!fb_48k) {
        return;
    }
    memset(fb_48k, 0xFF, BAO_EPD_PLANE_BYTES);

    const uint32_t bx = 290u, by = 185u, bw = 220u, bh = 110u, t = 10u;
    fb_fill_rect_black(fb_48k, bx, by, bw, t);
    fb_fill_rect_black(fb_48k, bx, by + bh - t, bw, t);
    fb_fill_rect_black(fb_48k, bx, by, t, bh);
    fb_fill_rect_black(fb_48k, bx + bw - t, by, t, bh);
    fb_fill_rect_black(fb_48k, bx + bw, by + 33u, 18u, 44u);
    fb_fill_rect_black(fb_48k, bx + 20u, by + 20u, 14u, 70u);
    fb_fill_rect_black(fb_48k, 394u, by + 22u, 14u, 42u);
    fb_fill_rect_black(fb_48k, 394u, by + 74u, 14u, 14u);
}

static void boot_enter_low_batt_power_down(void) {
    (void)bao_wifi_power_off(NULL);
    bao_epd_park_pins_zero_backfeed();
    bao_gpio_set_af(PIN_TOUCH_RST_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_TOUCH_RST_N, false);
    bao_gpio_write(PIN_TOUCH_RST_N, false);
    bao_gpio_set_dir(PIN_TOUCH_RST_N, true);
    bao_gpio_set_af(PIN_TOUCH_INT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_TOUCH_INT_N, false);
    bao_gpio_set_pullup(PIN_TOUCH_INT_N, false);

    bao_gpio_set_af(PIN_VBAT_SENSE_EN_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_VBAT_SENSE_EN_N, false);
    bao_gpio_write(PIN_VBAT_SENSE_EN_N, true);
    bao_gpio_set_dir(PIN_VBAT_SENSE_EN_N, true);

    bao_gpio_set_af(PIN_FL_BOOST_EN, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_FL_BOOST_EN, false);
    bao_gpio_write(PIN_FL_BOOST_EN, false);
    bao_gpio_set_dir(PIN_FL_BOOST_EN, true);

    /* Rev K K5: Cut all 4x TPS22919DCKR load switches (PA2/PC9/PB0/PB15 = 0, GPIOPU = 0) */
    bao_power_init_switched_rails_off();

    bao_gpio_set_af(PIN_PC6_SPARE_NC, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_PC6_SPARE_NC, false);
    bao_gpio_set_pullup(PIN_PC6_SPARE_NC, false);

    bao_gpio_set_af(PIN_USB_SE0_PROG_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_USB_SE0_PROG_N, false);
    bao_gpio_write(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_pullup(PIN_USB_SE0_PROG_N, false);

    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_LOW_BATT);

    bao_aon_configure_wake_inputs();

    uint32_t wake_src = BAO_PMU_WAKE_PF0 | BAO_PMU_WAKE_PF1;
    uint32_t wkupmask = ((0x3FFu & ~wake_src) << 8);
    bao_mmio_write32(BAO_PMU_WKUPMASK, wkupmask);
    bao_mmio_write32(BAO_PMU_CRPD, BAO_PMU_CRPD_DEFAULT);
    bao_fence();
    bao_mmio_write32(BAO_PMU_PDAR, BAO_PMU_PDAR_ENTER);
}

int bao_boot_battery_gate(bao_boot_ctx_t *boot, bao_epd_ctx_t *epd_opt, uint8_t *fb_scratch_opt) {
    if (!boot) {
        return BAO_ERR_INVAL;
    }

    bao_aon_configure_wake_inputs();

    bao_gpio_set_af(PIN_BAO_WIFI_DATA_READY, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BAO_WIFI_DATA_READY, false);
    bao_gpio_set_pullup(PIN_BAO_WIFI_DATA_READY, false);

    bao_gpio_set_af(PIN_CHG_STAT1_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CHG_STAT1_N, false);
    bao_gpio_set_pullup(PIN_CHG_STAT1_N, false);

    bao_gpio_set_af(PIN_CHG_STAT2_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CHG_STAT2_N, false);
    bao_gpio_set_pullup(PIN_CHG_STAT2_N, false);

    bool pf1_low      = !bao_gpio_read(PIN_AON_VBUS_WIFI_WAKE_N);
    bool wifi_dr_high = bao_gpio_read(PIN_BAO_WIFI_DATA_READY);
    bao_chg_state_t chg_state = bao_charger_read_state();
    bool chg_active = (chg_state == BAO_CHG_STATE_CHARGING);
    if (boot->reset_cause == BAO_RST_PMU_WAKE_PF1 && wifi_dr_high) {
        boot->wifi_itwt_wake_detected = true;
    }
    /* Rev K K6: Disambiguate wired-OR PF1 (VBUS detect vs Q_WIFI_ISO1 Ch2 WIFI_DATA_READY wake) */
    bool vbus_present = pf1_low && (!wifi_dr_high || chg_state != BAO_CHG_STATE_IDLE);

    int rc = bao_i2c0_init(BAO_I2C0_SPEED_HZ);
    bool uploaded_profile = false;
    if (rc == BAO_OK) {
        rc = bao_cw2017_init(&uploaded_profile);
    }
    bao_battery_status_t batt;
    memset(&batt, 0, sizeof(batt));
    if (rc == BAO_OK) {
        rc = bao_cw2017_read(&batt);
    }

    bool used_adc = false;
    if (rc != BAO_OK || batt.vcell_mv == 0u) {
        batt.vcell_mv  = bao_boot_read_vbat_adc_mv();
        batt.chg_state = chg_state;
        batt.charging  = chg_active;
        if (batt.vcell_mv <= BAO_BOOT_HV_LIPO_MIN_MV) {
            batt.soc_pct = 0u;
        } else if (batt.vcell_mv >= BAO_BOOT_HV_LIPO_MAX_MV) {
            batt.soc_pct = 100u;
        } else {
            batt.soc_pct = (uint8_t)(((uint32_t)(batt.vcell_mv - BAO_BOOT_HV_LIPO_MIN_MV) * 100u) /
                                     (BAO_BOOT_HV_LIPO_MAX_MV - BAO_BOOT_HV_LIPO_MIN_MV));
        }
        used_adc = true;
    }

    boot->battery                = batt;
    boot->vbus_present           = vbus_present;
    boot->used_adc_vbat_fallback = used_adc;

    if (batt.vcell_mv > BAO_BOOT_HV_LIPO_OVP_MV) {
        if (used_adc) {
            uint16_t retry_mv = bao_boot_read_vbat_adc_mv();
            if (retry_mv > 0u && retry_mv <= BAO_BOOT_HV_LIPO_OVP_MV) {
                batt.vcell_mv = retry_mv;
                boot->battery = batt;
            }
        }
        if (batt.vcell_mv > BAO_BOOT_HV_LIPO_OVP_MV) {
            boot->battery_ok = false;
            return BAO_ERR_IO;
        }
    }

    if (batt.vcell_mv < BAO_BOOT_BROWNOUT_MV) {
        boot->battery_ok = false;
        if (batt.charging || vbus_present) {
            boot->action = BAO_BOOT_ACTION_TRICKLE_CHARGE_BOOT;
            return BAO_OK;
        }

#if !defined(BAO_BUILDING_BOOT0_ROM)
        if (epd_opt != NULL && fb_scratch_opt != NULL) {
            bao_boot_latch_periph_rail(true);
            if (bao_epd_init(epd_opt, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK) {
                boot->epd_controller = epd_opt->controller;
                bao_boot_render_low_batt_icon(fb_scratch_opt);
                if (bao_epd_refresh_full(epd_opt, fb_scratch_opt, true) == BAO_OK) {
                    boot->low_batt_icon_drawn = true;
                }
                (void)bao_epd_deep_sleep(epd_opt);
                (void)bao_epd_arbiter_release(epd_opt);
            }
            bao_boot_latch_periph_rail(false);
        }
#else
        (void)epd_opt;
        (void)fb_scratch_opt;
#endif

        boot->action = BAO_BOOT_ACTION_LOW_BATT_POWERDOWN;
        boot_enter_low_batt_power_down();
        return BAO_ERR_LOW_BATTERY;
    }

    boot->battery_ok = true;
    return BAO_OK;
}

/* =========================================================================
 * 9. Peripheral Rail Latch (PA2), XteinkDetect Dispatch, WDT & Fault Handling
 * ========================================================================= */

void bao_boot_latch_periph_rail(bool enable) {
    if (!enable) {
        bao_epd_park_pins_zero_backfeed();
    }
    /* Rev K K5: U_PERIPH_SW (TPS22919DCKR on PA2, 1.0k R_PERIPH_EN_PD, active-HIGH, GPIOPU=0) */
    bao_power_set_rail_tps22919(PIN_PERIPH_PWR_EN, enable);
    if (enable) {
        bao_delay_ms(5u);
    }
}

int bao_boot_dispatch_xteink_display(bao_boot_ctx_t *boot, bao_epd_ctx_t *epd) {
    if (!boot || !epd) {
        return BAO_ERR_INVAL;
    }
    if (!boot->periph_rail_latched) {
        bao_boot_latch_periph_rail(true);
        boot->periph_rail_latched = true;
    }
    int rc = bao_epd_init(epd, BAO_EPD_DEFAULT_SPI_HZ);
    if (rc != BAO_OK) {
        return rc;
    }
    boot->epd_dispatched = true;
    boot->epd_controller = epd->controller;
    bao_mmio_write32(BAO_AOBUREG(1u), (uint32_t)epd->controller);
    return BAO_OK;
}

int bao_wdt_arm(uint32_t timeout_ms) {
    if (timeout_ms == 0u || timeout_ms > 90000u) {
        return BAO_ERR_INVAL;
    }
    uint32_t load_ticks = bao_verified_wdt_reload(timeout_ms);
    bao_mmio_write32(BAO_WDT_LOCKCR,  BAO_WDT_UNLOCK_KEY);
    bao_mmio_write32(BAO_WDT_CONTROL, 0u);
    bao_mmio_write32(BAO_WDT_LOAD,    load_ticks);
    bao_mmio_write32(BAO_WDT_INTCLR,  1u);
    bao_mmio_write32(BAO_WDT_CONTROL, BAO_WDT_CTRL_INTEN | BAO_WDT_CTRL_RESEN);
    bao_mmio_write32(BAO_WDT_LOCKCR,  BAO_WDT_LOCK_VAL);
    return BAO_OK;
}

void bao_wdt_pet(void) {
    bao_mmio_write32(BAO_WDT_LOCKCR, BAO_WDT_UNLOCK_KEY);
    bao_mmio_write32(BAO_WDT_INTCLR, 1u);
    bao_mmio_write32(BAO_WDT_LOCKCR, BAO_WDT_LOCK_VAL);
}

void bao_wdt_disable(void) {
    bao_mmio_write32(BAO_WDT_LOCKCR,  BAO_WDT_UNLOCK_KEY);
    bao_mmio_write32(BAO_WDT_CONTROL, 0u);
    bao_mmio_write32(BAO_WDT_INTCLR,  1u);
    bao_mmio_write32(BAO_WDT_LOCKCR,  BAO_WDT_LOCK_VAL);
}

int bao_boot_nonsec_fault_retry_or_sleep(bao_boot_ctx_t *boot_opt, int fault_rc) {
    bao_fl_prepare_deep_sleep(NULL);
    (void)bao_wifi_power_off(NULL);
    bao_epd_park_pins_zero_backfeed();
    bao_gpio_set_af(PIN_TOUCH_RST_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_TOUCH_RST_N, false);
    bao_gpio_write(PIN_TOUCH_RST_N, false);
    bao_gpio_set_dir(PIN_TOUCH_RST_N, true);
    bao_gpio_set_af(PIN_VBAT_SENSE_EN_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_VBAT_SENSE_EN_N, false);
    bao_gpio_write(PIN_VBAT_SENSE_EN_N, true);
    bao_gpio_set_dir(PIN_VBAT_SENSE_EN_N, true);
    bao_power_init_switched_rails_off();
    bao_aon_configure_wake_inputs();

    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_NONSEC_RETRY);
    (void)bao_wdt_arm(BAO_BOOT_FAULT_RETRY_WDT_MS);

    if (boot_opt) {
        boot_opt->action         = BAO_BOOT_ACTION_NONSEC_WDT_RETRY;
        boot_opt->wdt_armed      = true;
        boot_opt->wdt_timeout_ms = BAO_BOOT_FAULT_RETRY_WDT_MS;
        if (boot_opt->boot_count >= 3u) {
            bao_int_rtc_init_32k_xtal();
            bao_int_rtc_set_alarm(bao_int_rtc_get_epoch() + 5u);
            uint32_t wake_src = BAO_PMU_WAKE_PF0 | BAO_PMU_WAKE_PF1 | BAO_PMU_WAKE_RTC;
            bao_mmio_write32(BAO_PMU_WKUPMASK, ((0x3FFu & ~wake_src) << 8));
            bao_mmio_write32(BAO_PMU_CRPD, BAO_PMU_CRPD_DEFAULT);
            bao_fence();
            bao_mmio_write32(BAO_PMU_PDAR, BAO_PMU_PDAR_ENTER);
        }
    }
    bao_fence();
#if !defined(BAO_HOST_MOCK)
    __asm__ volatile("wfi" ::: "memory");
#endif
    return fault_rc;
}

void bao_boot_fail_closed_halt(void) {
    bao_wdt_disable();
    bao_fl_prepare_deep_sleep(NULL);
    (void)bao_wifi_power_off(NULL);
    bao_epd_park_pins_zero_backfeed();
    bao_gpio_set_af(PIN_TOUCH_RST_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_TOUCH_RST_N, false);
    bao_gpio_write(PIN_TOUCH_RST_N, false);
    bao_gpio_set_dir(PIN_TOUCH_RST_N, true);
    bao_gpio_set_af(PIN_VBAT_SENSE_EN_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_VBAT_SENSE_EN_N, false);
    bao_gpio_write(PIN_VBAT_SENSE_EN_N, true);
    bao_gpio_set_dir(PIN_VBAT_SENSE_EN_N, true);
    bao_power_init_switched_rails_off();
    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_FAIL_CLOSED);
    bao_fence();
#if !defined(BAO_HOST_MOCK)
    for (;;) {
        __asm__ volatile("csrci mstatus, 8\n\twfi" ::: "memory");
    }
#endif
}

uint32_t bao_trap_dispatch(uint32_t mcause, uint32_t mepc, uint32_t mtval) {
    if ((mcause & 0x80000000u) != 0u) {
        uint32_t irq1 = bao_mmio_read32(BAO_IRQARRAY1_BASE + BAO_IRQARRAY_EV_PENDING);
        if (irq1 != 0u) {
            bao_mmio_write32(BAO_UDC_USBSTS, BAO_UDC_STS_EINT);
            bao_mmio_write32(BAO_UDC_IMAN,   BAO_UDC_IMAN_IE | BAO_UDC_IMAN_IP);
            bao_mmio_write32(BAO_IRQARRAY1_BASE + BAO_IRQARRAY_EV_PENDING, irq1);
        }
        uint32_t irq10 = bao_mmio_read32(BAO_IRQARRAY10_BASE + BAO_IRQARRAY_EV_PENDING);
        if (irq10 != 0u) {
            uint32_t intfr = bao_mmio_read32(BAO_IOX_INTFR);
            if (intfr != 0u) {
                bao_mmio_write32(BAO_IOX_INTFR, intfr);
            }
            bao_mmio_write32(BAO_IRQARRAY10_BASE + BAO_IRQARRAY_EV_PENDING, irq10);
        }
        uint32_t tt_pend = bao_mmio_read32(BAO_TICKTIMER_EV_PENDING);
        if (tt_pend != 0u) {
            bao_mmio_write32(BAO_TICKTIMER_EV_PENDING, tt_pend);
        }
        return 0u;
    }

    bao_mmio_write32(BAO_AORAM_TRAP_MAGIC_ADDR,  BAO_BOOT_COOKIE_TRAP_FATAL);
    bao_mmio_write32(BAO_AORAM_TRAP_MCAUSE_ADDR, mcause);
    bao_mmio_write32(BAO_AORAM_TRAP_MEPC_ADDR,   mepc);
    bao_mmio_write32(BAO_AORAM_TRAP_MTVAL_ADDR,  mtval);
    bao_fl_prepare_deep_sleep(NULL);
    bao_boot_latch_periph_rail(false);
    bao_fence();
    return 1u;
}

/* =========================================================================
 * 10. Verified Cold-Boot Orchestrator & Stage-B Handoff Consumer
 * ========================================================================= */

int bao_cold_boot_sequence(bao_boot_ctx_t *boot,
                           const uint8_t *image_opt, size_t image_len,
                           bao_epd_ctx_t *epd_opt,
                           uint8_t *fb_scratch_opt,
                           uint32_t wdt_timeout_ms) {
    if (!boot) {
        return BAO_ERR_INVAL;
    }
    memset(boot, 0, sizeof(*boot));
    boot->action                  = BAO_BOOT_ACTION_NORMAL;
    boot->monotonic_version_floor = bao_otp_read_monotonic_version();

    (void)bao_boot_classify_reset(boot);

    /* Rev K K5: Ensure all 4x TPS22919DCKR rails clear GPIOPU=0 even on direct Stage-B entry */
    if (!boot->wifi_itwt_wake_detected) {
        bao_wifi_park_isolated_pins_off();
        bao_power_set_rail_tps22919(PIN_WIFI_PWR_EN, false);
    } else {
        bao_gpio_set_pullup(PIN_WIFI_PWR_EN, false);
    }
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN, false);
    bao_power_set_rail_tps22919(PIN_TOUCH_PWR_EN, false);
    bao_gpio_set_pullup(PIN_PERIPH_PWR_EN, false);

    int rc = bao_boot_clocks_init(&boot->clocks);
    if (rc != BAO_OK) {
        return bao_boot_nonsec_fault_retry_or_sleep(boot, rc);
    }

    bool enter_recovery = false;
    rc = bao_boot_check_pc13_recovery(boot, &enter_recovery);
    if (rc != BAO_OK) {
        return bao_boot_nonsec_fault_retry_or_sleep(boot, rc);
    }
    if (enter_recovery) {
        (void)bao_boot_tamper_audit_and_zero_ifram(&boot->ifram_audit);
        bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_RECOVERY);
        return BAO_OK;
    }

    rc = bao_boot_tamper_audit_and_zero_ifram(&boot->ifram_audit);
    if (rc != BAO_OK) {
        return rc;
    }

    const uint8_t *img = image_opt;
    size_t         len = image_len;
#if !defined(BAO_HOST_MOCK)
    if (img == NULL) {
        img = (const uint8_t *)(uintptr_t)BAO_APP_SLOT_BASE;
        len = BAO_STAGE_B_MAX_BYTES;
    }
#endif
    if (img != NULL) {
        uint32_t masked_entry = 0u;
        uint32_t tag_le       = 0u;
        rc = bao_boot_verify_stage_b_image(img, len, NULL, &masked_entry, &tag_le);
        if (rc != BAO_OK) {
            return rc;
        }
        boot->header_verified     = true;
        boot->ed25519_verified    = true;
        boot->anti_rollback_ok    = true;
        boot->verified_entry_addr = masked_entry ^ tag_le;
    }

    rc = bao_boot_battery_gate(boot, epd_opt, fb_scratch_opt);
    if (rc == BAO_ERR_LOW_BATTERY) {
        return rc;
    }
    if (rc != BAO_OK) {
        return bao_boot_nonsec_fault_retry_or_sleep(boot, rc);
    }

    bao_boot_latch_periph_rail(true);
    boot->periph_rail_latched = true;

    if (epd_opt != NULL) {
        rc = bao_boot_dispatch_xteink_display(boot, epd_opt);
        if (rc != BAO_OK) {
            return bao_boot_nonsec_fault_retry_or_sleep(boot, rc);
        }
    }

    if (wdt_timeout_ms == 0u) {
        wdt_timeout_ms = BAO_BOOT_DEFAULT_WDT_MS;
    }
    rc = bao_wdt_arm(wdt_timeout_ms);
    if (rc != BAO_OK) {
        return rc;
    }
    boot->wdt_armed      = true;
    boot->wdt_timeout_ms = wdt_timeout_ms;
    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_NORMAL);
    return BAO_OK;
}

int bao_boot_stage_b_consume_handoff(bao_boot_ctx_t *boot,
                                     bao_epd_ctx_t *epd_opt,
                                     uint8_t *fb_scratch_opt,
                                     uint32_t wdt_timeout_ms) {
    if (!boot) {
        return BAO_ERR_INVAL;
    }
    memset(boot, 0, sizeof(*boot));
    boot->action                  = BAO_BOOT_ACTION_NORMAL;
    boot->monotonic_version_floor = bao_otp_read_monotonic_version();

    bool from_stage_a = (bao_mmio_read32(BAO_AORAM_HANDOFF_BASE) == BAO_AORAM_HANDOFF_MAGIC);
    uint32_t h_entry  = from_stage_a ? bao_mmio_read32(BAO_AORAM_HANDOFF_ENTRY_ADDR)
                                     : BAO_APP_ENTRY_ADDR;

    (void)bao_boot_classify_reset(boot);

    /* Rev K K5: Ensure all 4x TPS22919DCKR rails clear GPIOPU=0 even on direct Stage-B entry */
    if (!boot->wifi_itwt_wake_detected) {
        bao_wifi_park_isolated_pins_off();
        bao_power_set_rail_tps22919(PIN_WIFI_PWR_EN, false);
    } else {
        bao_gpio_set_pullup(PIN_WIFI_PWR_EN, false);
    }
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN, false);
    bao_power_set_rail_tps22919(PIN_TOUCH_PWR_EN, false);
    bao_gpio_set_pullup(PIN_PERIPH_PWR_EN, false);

    int rc = bao_boot_clocks_init(&boot->clocks);
    if (rc != BAO_OK) {
        return bao_boot_nonsec_fault_retry_or_sleep(boot, rc);
    }

    boot->header_verified     = true;
    boot->ed25519_verified    = true;
    boot->anti_rollback_ok    = true;
    boot->verified_entry_addr = (h_entry != 0u) ? h_entry : BAO_APP_ENTRY_ADDR;

    rc = bao_boot_battery_gate(boot, epd_opt, fb_scratch_opt);
    if (rc == BAO_ERR_LOW_BATTERY) {
        return rc;
    }
    if (rc != BAO_OK) {
        return bao_boot_nonsec_fault_retry_or_sleep(boot, rc);
    }

    bao_boot_latch_periph_rail(true);
    boot->periph_rail_latched = true;
    if (epd_opt != NULL) {
        rc = bao_boot_dispatch_xteink_display(boot, epd_opt);
        if (rc != BAO_OK) {
            return bao_boot_nonsec_fault_retry_or_sleep(boot, rc);
        }
    }

    if (wdt_timeout_ms == 0u) {
        wdt_timeout_ms = BAO_BOOT_DEFAULT_WDT_MS;
    }
    rc = bao_wdt_arm(wdt_timeout_ms);
    if (rc != BAO_OK) {
        return rc;
    }
    boot->wdt_armed      = true;
    boot->wdt_timeout_ms = wdt_timeout_ms;
    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_NORMAL);
    return BAO_OK;
}
