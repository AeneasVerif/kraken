/*
 * c5_bootloader_2nd_stage.c — Real RV32IMAC ESP32-C5 2nd-Stage Bootloader (@ Flash 0x2000)
 *
 * Linked at 0x4085_0000 .. 0x4085_7FFF (strictly disjoint from app 0x4080_0000 .. 0x4084_FFFF
 * and below SOC_ROM_STACK_START = 0x4085e5a0).
 *
 * Boot sequence on real ESP32-C5 silicon:
 *   1. Disarms ROM-enabled flashboot watchdogs (TIMG0 MWDT, TIMG1 MWDT, LP_WDT RWDT) and enables
 *      LP_WDT Super-Watchdog hardware auto-feed (BIT(18)).
 *   2. Calls official ESP32-C5 mask-ROM `esp_rom_spiflash_read` (`0x40000160` from
 *      `esp-idf/components/esp_rom/esp32c5/ld/esp32c5.rom.ld`) to parse the binary partition
 *      table at flash `0x8000` (`magic == 0x50AA`, `type == 0x00`, `subtype == 0x00` `factory`).
 *   3. Validates the `factory` application's 24-byte `esp_image_header_t` (`magic == 0xE9`,
 *      `chip_id == 0x0017` [`ESP_CHIP_ID_ESP32C5`], `1..16` segments, entry in `[0x40800000, 0x40850000)`).
 *   4. Loads all internal-SRAM segments into `0x4080_0000 .. 0x4084_FFFF`, verifies the 16-byte
 *      aligned `0xEF` XOR checksum across all segment bytes, executes `fence rw, rw; fence.i`,
 *      and jumps to `hdr.entry_addr` (`0x4080_0000`).
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "c5_tt_boot_mux.h"

/* Official ESP32-C5 Mask-ROM Entry Points (esp-idf/components/esp_rom/esp32c5/ld/esp32c5.rom.ld) */
#define C5_ROM_ETS_PRINTF_ADDR            0x40000024u
#define C5_ROM_ESP_SPIFLASH_READ_ADDR     0x40000160u

typedef int (*c5_rom_ets_printf_fn_t)(const char *fmt, ...);
typedef int (*c5_rom_spiflash_read_fn_t)(uint32_t src_addr, uint32_t *dest, int32_t len);
typedef void __attribute__((noreturn)) (*c5_app_entry_fn_t)(void);

/* Official Espressif Flash Layout & Header Constants (esp_app_format.h, esp_flash_partitions.h) */
#define C5_PARTITION_TABLE_FLASH_OFFSET   0x00008000u
#define C5_PARTITION_TABLE_MAX_ENTRIES    95u
#define C5_PARTITION_MAGIC                0x50AAu
#define C5_PARTITION_MAGIC_MD5            0xEBEBu
#define C5_PART_TYPE_APP                  0x00u
#define C5_PART_SUBTYPE_FACTORY           0x00u

#define C5_ESP_IMAGE_HEADER_MAGIC         0xE9u
#define C5_ESP_CHIP_ID_ESP32C5            0x0017u
#define C5_ESP_IMAGE_MAX_SEGMENTS         16u
#define C5_ESP_CHECKSUM_INIT              0xEFu

#define C5_APP_SRAM_LOW                   0x40800000u
#define C5_APP_SRAM_HIGH                  0x40850000u /* Strictly below bootloader @ 0x40850000! */

typedef struct __attribute__((packed)) {
    uint16_t magic;
    uint8_t  type;
    uint8_t  subtype;
    uint32_t offset;
    uint32_t size;
    uint8_t  label[16];
    uint32_t flags;
} c5_esp_partition_entry_t;

typedef struct __attribute__((packed)) {
    uint8_t  magic;
    uint8_t  segment_count;
    uint8_t  spi_mode;
    uint8_t  spi_speed_size;
    uint32_t entry_addr;
    uint8_t  wp_pin;
    uint8_t  spi_pin_drv[3];
    uint16_t chip_id;
    uint8_t  min_chip_rev;
    uint16_t min_chip_rev_full;
    uint16_t max_chip_rev_full;
    uint8_t  reserved[4];
    uint8_t  hash_appended;
} c5_esp_image_header_t;

typedef struct __attribute__((packed)) {
    uint32_t load_addr;
    uint32_t data_len;
} c5_esp_image_segment_hdr_t;

_Static_assert(sizeof(c5_esp_partition_entry_t) == 32u, "esp_partition_info_t must be 32 bytes");
_Static_assert(sizeof(c5_esp_image_header_t) == 24u, "esp_image_header_t must be 24 bytes");
_Static_assert(sizeof(c5_esp_image_segment_hdr_t) == 8u, "esp_image_segment_header_t must be 8 bytes");

static inline uint32_t bl_mmio_rd32(uint32_t addr) {
    return *(volatile uint32_t *)(uintptr_t)addr;
}

static inline void bl_mmio_wr32(uint32_t addr, uint32_t val) {
    *(volatile uint32_t *)(uintptr_t)addr = val;
}

static void bl_wdt_disarm_and_feed(void) {
    /* TIMG0 MWDT (0x60008000) */
    bl_mmio_wr32(C5_TIMG0_WDTWPROTECT_REG, C5_WDT_WKEY_VALUE);
    uint32_t tg0 = bl_mmio_rd32(C5_TIMG0_WDTCONFIG0_REG);
    tg0 = (tg0 & ~(C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN)) | C5_TIMG_WDT_CONF_UPDATE_EN;
    bl_mmio_wr32(C5_TIMG0_WDTCONFIG0_REG, tg0);
    bl_mmio_wr32(C5_TIMG0_WDTFEED_REG, 1u);
    bl_mmio_wr32(C5_TIMG0_WDTWPROTECT_REG, 0u);

    /* TIMG1 MWDT (0x60009000) */
    bl_mmio_wr32(C5_TIMG1_WDTWPROTECT_REG, C5_WDT_WKEY_VALUE);
    uint32_t tg1 = bl_mmio_rd32(C5_TIMG1_WDTCONFIG0_REG);
    tg1 = (tg1 & ~(C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN)) | C5_TIMG_WDT_CONF_UPDATE_EN;
    bl_mmio_wr32(C5_TIMG1_WDTCONFIG0_REG, tg1);
    bl_mmio_wr32(C5_TIMG1_WDTFEED_REG, 1u);
    bl_mmio_wr32(C5_TIMG1_WDTWPROTECT_REG, 0u);

    /* LP_WDT RWDT (0x600B1C00) */
    bl_mmio_wr32(C5_LP_WDT_WPROTECT_REG, C5_WDT_WKEY_VALUE);
    uint32_t lpw = bl_mmio_rd32(C5_LP_WDT_CONFIG0_REG);
    lpw &= ~(C5_LP_WDT_FLASHBOOT_MOD_EN | C5_LP_WDT_EN);
    bl_mmio_wr32(C5_LP_WDT_CONFIG0_REG, lpw);
    bl_mmio_wr32(C5_LP_WDT_FEED_REG, C5_LP_WDT_RTC_FEED_BIT);
    bl_mmio_wr32(C5_LP_WDT_WPROTECT_REG, 0u);

    /* LP_WDT Super Watchdog (0x600B1C1C): enable hardware auto-feed BIT(18) */
    bl_mmio_wr32(C5_LP_WDT_SWD_WPROTECT_REG, C5_LP_WDT_SWD_WKEY_VALUE);
    uint32_t swd = bl_mmio_rd32(C5_LP_WDT_SWD_CONFIG_REG);
    bl_mmio_wr32(C5_LP_WDT_SWD_CONFIG_REG,
                 swd | C5_LP_WDT_SWD_AUTO_FEED_EN | C5_LP_WDT_SWD_FEED_BIT);
    bl_mmio_wr32(C5_LP_WDT_SWD_WPROTECT_REG, 0u);
}

static bool bl_find_factory_partition(c5_rom_spiflash_read_fn_t rom_flash_read,
                                      uint32_t *out_offset,
                                      uint32_t *out_size) {
    c5_esp_partition_entry_t entry __attribute__((aligned(4)));
    for (uint32_t idx = 0u; idx < C5_PARTITION_TABLE_MAX_ENTRIES; ++idx) {
        uint32_t flash_addr = C5_PARTITION_TABLE_FLASH_OFFSET +
                              (idx * (uint32_t)sizeof(c5_esp_partition_entry_t));
        if (rom_flash_read(flash_addr, (uint32_t *)(void *)&entry,
                           (int32_t)sizeof(entry)) != 0) {
            return false;
        }
        if (entry.magic == C5_PARTITION_MAGIC_MD5 || entry.magic == 0xFFFFu) {
            break;
        }
        if (entry.magic != C5_PARTITION_MAGIC) {
            return false;
        }
        if (entry.type == C5_PART_TYPE_APP && entry.subtype == C5_PART_SUBTYPE_FACTORY) {
            if (entry.offset < 0x00010000u || entry.size < 64u) {
                return false;
            }
            *out_offset = entry.offset;
            *out_size   = entry.size;
            return true;
        }
    }
    return false;
}

void c5_bootloader_2nd_stage_main(void);

void c5_bootloader_2nd_stage_main(void) {
    bl_wdt_disarm_and_feed();

    c5_rom_ets_printf_fn_t rom_printf =
        (c5_rom_ets_printf_fn_t)(uintptr_t)C5_ROM_ETS_PRINTF_ADDR;
    c5_rom_spiflash_read_fn_t rom_flash_read =
        (c5_rom_spiflash_read_fn_t)(uintptr_t)C5_ROM_ESP_SPIFLASH_READ_ADDR;

    uint32_t app_off  = 0u;
    uint32_t app_size = 0u;
    if (!bl_find_factory_partition(rom_flash_read, &app_off, &app_size)) {
        (void)rom_printf("C5-BL2: ERR missing factory partition @ 0x8000\n");
        return;
    }

    c5_esp_image_header_t hdr __attribute__((aligned(4)));
    if (rom_flash_read(app_off, (uint32_t *)(void *)&hdr, (int32_t)sizeof(hdr)) != 0) {
        (void)rom_printf("C5-BL2: ERR flash read hdr\n");
        return;
    }
    if (hdr.magic != C5_ESP_IMAGE_HEADER_MAGIC ||
        hdr.chip_id != C5_ESP_CHIP_ID_ESP32C5 ||
        hdr.segment_count == 0u ||
        hdr.segment_count > C5_ESP_IMAGE_MAX_SEGMENTS ||
        hdr.entry_addr < C5_APP_SRAM_LOW ||
        hdr.entry_addr >= C5_APP_SRAM_HIGH) {
        (void)rom_printf("C5-BL2: ERR invalid ESP32-C5 app hdr (magic=0x%02x chip=0x%04x)\n",
                         (unsigned)hdr.magic, (unsigned)hdr.chip_id);
        return;
    }

    uint8_t  xor_chk   = C5_ESP_CHECKSUM_INIT;
    uint32_t flash_pos = app_off + (uint32_t)sizeof(hdr);

    for (uint32_t s = 0u; s < (uint32_t)hdr.segment_count; ++s) {
        c5_esp_image_segment_hdr_t seg __attribute__((aligned(4)));
        if (rom_flash_read(flash_pos, (uint32_t *)(void *)&seg, (int32_t)sizeof(seg)) != 0) {
            (void)rom_printf("C5-BL2: ERR seg hdr %u\n", (unsigned)s);
            return;
        }
        flash_pos += (uint32_t)sizeof(seg);

        if ((seg.data_len & 3u) != 0u ||
            (seg.load_addr & 3u) != 0u ||
            seg.load_addr < C5_APP_SRAM_LOW ||
            seg.data_len > (C5_APP_SRAM_HIGH - C5_APP_SRAM_LOW) ||
            seg.load_addr > (C5_APP_SRAM_HIGH - seg.data_len) ||
            (flash_pos - app_off + seg.data_len) > app_size) {
            (void)rom_printf("C5-BL2: ERR seg %u range 0x%08x+%u\n",
                             (unsigned)s, (unsigned)seg.load_addr, (unsigned)seg.data_len);
            return;
        }

        if (seg.data_len > 0u) {
            uint32_t *dst_words = (uint32_t *)(uintptr_t)seg.load_addr;
            if (rom_flash_read(flash_pos, dst_words, (int32_t)seg.data_len) != 0) {
                (void)rom_printf("C5-BL2: ERR seg %u payload\n", (unsigned)s);
                return;
            }
            const uint8_t *dst_bytes = (const uint8_t *)dst_words;
            for (uint32_t i = 0u; i < seg.data_len; ++i) {
                xor_chk ^= dst_bytes[i];
            }
            flash_pos += seg.data_len;
        }
        bl_wdt_disarm_and_feed();
    }

    /* Verify 16-byte padded 0xEF XOR checksum byte located at (aligned_len - 1) */
    uint32_t body_len    = flash_pos - app_off;
    uint32_t pad_zeros   = 15u - (body_len & 15u);
    uint32_t aligned_len = body_len + pad_zeros + 1u;
    uint32_t tail_word   = 0u;
    if (aligned_len < 16u ||
        rom_flash_read(app_off + aligned_len - 4u, &tail_word, 4) != 0) {
        (void)rom_printf("C5-BL2: ERR read checksum\n");
        return;
    }
    uint8_t expected_chk = (uint8_t)((tail_word >> 24) & 0xFFu);
    if (expected_chk != xor_chk) {
        (void)rom_printf("C5-BL2: ERR checksum got=0x%02x exp=0x%02x\n",
                         (unsigned)xor_chk, (unsigned)expected_chk);
        return;
    }

    (void)rom_printf("C5-BL2: OK factory@0x%x -> 0x%08x\n",
                     (unsigned)app_off, (unsigned)hdr.entry_addr);
    __asm__ volatile("fence rw, rw\n\tfence.i" ::: "memory");

    c5_app_entry_fn_t app_entry = (c5_app_entry_fn_t)(uintptr_t)hdr.entry_addr;
    app_entry();
}
