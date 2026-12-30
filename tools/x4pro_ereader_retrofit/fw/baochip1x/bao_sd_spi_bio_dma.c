/*
 * bao_sd_spi_bio_dma.c — SPIM1 microSD SPI Driver & BIO Core 3 Mem2Mem DMA
 */

#include "bao_sd_spi_bio_dma.h"

extern void bao_wdt_pet(void);

/* =========================================================================
 * 1. microSD 4-Wire SPI on SPIM1 (Bypasses 3 Broken Baochip-1x SDIO RTL Bugs)
 * ========================================================================= */

static void sd_pins_to_spim1(void) {
    /* Ensure BIOSEL=0 on PC7, PC8, PC11, PC12 */
    bao_gpio_set_biosel(PIN_SD_MOSI, false);
    bao_gpio_set_biosel(PIN_SD_MISO, false);
    bao_gpio_set_biosel(PIN_SD_CLK,  false);
    bao_gpio_set_biosel(PIN_SD_CS_N, false);

    bao_gpio_set_af(PIN_SD_CLK,  BAO_IOX_AF1); /* SPIM1_CLK_A */
    bao_gpio_set_af(PIN_SD_MOSI, BAO_IOX_AF1); /* SPIM1_SD0_A */
    bao_gpio_set_af(PIN_SD_MISO, BAO_IOX_AF1); /* SPIM1_SD1_A */
    bao_gpio_set_af(PIN_SD_CS_N, BAO_IOX_AF1); /* SPIM1_CSN0_A */

    bao_gpio_set_pullup(PIN_SD_MOSI, true);
    bao_gpio_set_pullup(PIN_SD_MISO, true);
    bao_gpio_set_pullup(PIN_SD_CS_N, true);
    bao_gpio_set_pullup(PIN_SD_CLK,  false);

    /* Card detect PC10: Hirose DM3NW-SF-PEJ Normally-Closed (NC) switch:
     * 1 = card inserted (switch open, R_SD_CD_PU 47k pulls HIGH), 0 = empty slot (closed to GND). */
    bao_gpio_set_af(PIN_SD_CD_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_SD_CD_N, false);
    bao_gpio_set_pullup(PIN_SD_CD_N, true);
}

__attribute__((noinline))
bool bao_sd_card_inserted(void) {
    /* Hirose DM3NW-SF-PEJ Normally-Closed (NC) switch: 1 = card inserted, 0 = empty slot */
    return bao_gpio_read(PIN_SD_CD_N) != 0u;
}

/* SD Physical Layer Spec §7.2.2 Data CRC-16-CCITT (poly 0x1021 non-reflected, init 0x0000) */
__attribute__((noinline))
uint16_t bao_sd_crc16_ccitt(const uint8_t *data, size_t len) {
    uint16_t crc = 0x0000u;
    if (!data) {
        return 0u;
    }
    for (size_t i = 0u; i < len; ++i) {
        crc ^= (uint16_t)((uint16_t)data[i] << 8);
        for (uint32_t b = 0u; b < 8u; ++b) {
            if ((crc & 0x8000u) != 0u) {
                crc = (uint16_t)(((uint32_t)crc << 1) ^ 0x1021u);
            } else {
                crc = (uint16_t)((uint32_t)crc << 1);
            }
        }
    }
    return crc;
}

static int spim1_xfer(uint8_t clkdiv, const uint8_t *tx, uint8_t *rx, size_t len,
                      bool assert_cs, bool cs_keep) {
    if (len == 0u || len > 1024u) {
        return BAO_ERR_INVAL;
    }
    if (!bao_addr_is_safe_dma(BAO_DMA_SD_CMD_ADDR, 16u) ||
        !bao_addr_is_safe_dma(BAO_DMA_SD_TX_ADDR, (uint32_t)len) ||
        !bao_addr_is_safe_dma(BAO_DMA_SD_RX_ADDR, (uint32_t)len)) {
        return BAO_ERR_DMA_UNSAFE;
    }

    uint8_t *tx_buf = (uint8_t *)bao_ifram_ptr(BAO_DMA_SD_TX_ADDR);
    if (tx) {
        memcpy(tx_buf, tx, len);
    } else {
        memset(tx_buf, 0xFFu, len);
    }

    /* If assert_cs==false (e.g. 80-clock init ramp), force PC12 AF0 HIGH */
    if (!assert_cs) {
        bao_gpio_set_af(PIN_SD_CS_N, BAO_IOX_AF0);
        bao_gpio_set_dir(PIN_SD_CS_N, true);
        bao_gpio_write(PIN_SD_CS_N, true);
    } else {
        bao_gpio_set_af(PIN_SD_CS_N, BAO_IOX_AF1);
    }

    uint32_t *cmd = (uint32_t *)bao_ifram_ptr(BAO_DMA_SD_CMD_ADDR);
    uint32_t n = 0u;
    cmd[n++] = BAO_SPI_CMD_CFG(0u, 0u, clkdiv);
    if (assert_cs) {
        cmd[n++] = BAO_SPI_CMD_SOT(0u);
    }
    /* Erratum #3: FULL_DUPLEX opcode is 0xC (NOT 0x8!), EOT evt MUST be 0! */
    cmd[n++] = BAO_SPI_CMD_FULL_DUPLEX(0u, 8u, (uint32_t)len);
    cmd[n++] = BAO_SPI_CMD_EOT(cs_keep ? 1u : 0u);

    bao_fence();

    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_RX_SADDR, BAO_DMA_SD_RX_ADDR);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_RX_SIZE,  (uint32_t)len);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_RX_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_8);

    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_TX_SADDR, BAO_DMA_SD_TX_ADDR);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_TX_SIZE,  (uint32_t)len);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_TX_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_8);

    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_CMD_SADDR, BAO_DMA_SD_CMD_ADDR);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_CMD_SIZE,  n * 4u);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_CMD_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_32);

    uint32_t guard = 500000u;
    while (bao_mmio_read32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_CMD_SIZE) != 0u ||
           bao_mmio_read32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_RX_SIZE) != 0u) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
    }
    bao_fence();

    if (rx) {
        memcpy(rx, bao_ifram_ptr(BAO_DMA_SD_RX_ADDR), len);
    }
    return BAO_OK;
}

static int sd_send_cmd(uint8_t clkdiv, uint8_t cmd_idx, uint32_t arg, uint8_t crc,
                       uint8_t *out_r1, uint8_t *extra_rx, size_t extra_len, bool keep_cs) {
    uint8_t frame[6] = {
        (uint8_t)(0x40u | (cmd_idx & 0x3Fu)),
        (uint8_t)(arg >> 24),
        (uint8_t)(arg >> 16),
        (uint8_t)(arg >> 8),
        (uint8_t)(arg & 0xFFu),
        crc
    };
    uint8_t rx[6];
    int rc = spim1_xfer(clkdiv, frame, rx, sizeof(frame), true, true);
    if (rc != BAO_OK) {
        return rc;
    }

    uint8_t r1 = 0xFFu;
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint8_t b = 0xFFu;
        rc = spim1_xfer(clkdiv, NULL, &b, 1u, true, true);
        if (rc != BAO_OK) {
            return rc;
        }
        if ((b & 0x80u) == 0u) {
            r1 = b;
            break;
        }
    }
    if (out_r1) {
        *out_r1 = r1;
    }
    if ((r1 & 0x80u) != 0u) {
        uint8_t dummy = 0xFFu;
        (void)spim1_xfer(clkdiv, NULL, &dummy, 1u, true, false);
        return BAO_ERR_TIMEOUT;
    }
    if (extra_rx && extra_len > 0u) {
        rc = spim1_xfer(clkdiv, NULL, extra_rx, extra_len, true, keep_cs);
        if (rc != BAO_OK) {
            return rc;
        }
    } else if (!keep_cs) {
        uint8_t dummy = 0xFFu;
        (void)spim1_xfer(clkdiv, NULL, &dummy, 1u, true, false);
    }
    return BAO_OK;
}

static int sd_read_single_block(bao_sd_ctx_t *ctx, uint32_t lba, uint8_t *dst) {
    uint32_t addr = ctx->is_sdhc ? lba : (lba * BAO_SD_SECTOR_SIZE);
    uint8_t r1 = 0xFFu;
    int rc = sd_send_cmd(ctx->clkdiv, 17u, addr, 0x01u, &r1, NULL, 0u, true);
    if (rc != BAO_OK || r1 != 0x00u) {
        uint8_t d = 0xFFu;
        (void)spim1_xfer(ctx->clkdiv, NULL, &d, 1u, true, false);
        return (rc != BAO_OK) ? rc : BAO_ERR_IO;
    }

    /* Wait for 0xFE data start token (>= 100 ms poll budget at 16.5 MHz, R1-L13!) */
    uint8_t tok = 0xFFu;
    for (uint32_t i = 0u; i < 65536u; ++i) {
        rc = spim1_xfer(ctx->clkdiv, NULL, &tok, 1u, true, true);
        if (rc != BAO_OK) {
            return rc;
        }
        if (tok == 0xFEu) {
            break;
        }
        if (tok != 0xFFu) {
            uint8_t d = 0xFFu;
            (void)spim1_xfer(ctx->clkdiv, NULL, &d, 1u, true, false);
            return BAO_ERR_IO;
        }
    }
    if (tok != 0xFEu) {
        uint8_t d = 0xFFu;
        (void)spim1_xfer(ctx->clkdiv, NULL, &d, 1u, true, false);
        return BAO_ERR_TIMEOUT;
    }

    /* Read 512 bytes + 2-byte big-endian CRC-16 in one IFRAM full-duplex burst & verify CRC-16! */
    uint8_t block_and_crc[BAO_SD_SECTOR_SIZE + 2u];
    rc = spim1_xfer(ctx->clkdiv, NULL, block_and_crc, sizeof(block_and_crc), true, false);
    if (rc != BAO_OK) {
        return rc;
    }
    uint16_t rx_crc   = (uint16_t)(((uint16_t)block_and_crc[BAO_SD_SECTOR_SIZE] << 8) |
                                   (uint16_t)block_and_crc[BAO_SD_SECTOR_SIZE + 1u]);
    uint16_t calc_crc = bao_sd_crc16_ccitt(block_and_crc, BAO_SD_SECTOR_SIZE);
    if (rx_crc != calc_crc) {
        return BAO_ERR_CRC;
    }
    memcpy(dst, block_and_crc, BAO_SD_SECTOR_SIZE);
    return BAO_OK;
}

static int sd_write_single_block(bao_sd_ctx_t *ctx, uint32_t lba, const uint8_t *src) {
    uint32_t addr = ctx->is_sdhc ? lba : (lba * BAO_SD_SECTOR_SIZE);
    uint8_t r1 = 0xFFu;
    int rc = sd_send_cmd(ctx->clkdiv, 24u, addr, 0x01u, &r1, NULL, 0u, true);
    if (rc != BAO_OK || r1 != 0x00u) {
        uint8_t d = 0xFFu;
        (void)spim1_xfer(ctx->clkdiv, NULL, &d, 1u, true, false);
        return (rc != BAO_OK) ? rc : BAO_ERR_IO;
    }

    uint8_t pkt[1u + BAO_SD_SECTOR_SIZE + 2u + 1u];
    uint16_t wr_crc = bao_sd_crc16_ccitt(src, BAO_SD_SECTOR_SIZE);
    pkt[0] = 0xFEu;
    memcpy(&pkt[1], src, BAO_SD_SECTOR_SIZE);
    pkt[1u + BAO_SD_SECTOR_SIZE]     = (uint8_t)(wr_crc >> 8);
    pkt[1u + BAO_SD_SECTOR_SIZE + 1] = (uint8_t)(wr_crc & 0xFFu);
    pkt[1u + BAO_SD_SECTOR_SIZE + 2] = 0xFFu; /* Clocks in data response token */

    uint8_t rx[sizeof(pkt)];
    rc = spim1_xfer(ctx->clkdiv, pkt, rx, sizeof(pkt), true, true);
    if (rc != BAO_OK) {
        return rc;
    }
    uint8_t data_resp = rx[sizeof(pkt) - 1u];
    if ((data_resp & 0x1Fu) != 0x05u) {
        uint8_t d = 0xFFu;
        (void)spim1_xfer(ctx->clkdiv, NULL, &d, 1u, true, false);
        return BAO_ERR_IO;
    }

    /* Poll card busy (MISO == 0x00) until 0xFF (R3-R2-LOW-02: >= 500 ms wall-clock deadline + WDT pet) */
    uint8_t busy = 0x00u;
    uint32_t t0 = bao_millis();
    uint32_t last_pet = t0;
    for (uint32_t i = 0u; i < 500000u; ++i) {
        rc = spim1_xfer(ctx->clkdiv, NULL, &busy, 1u, true, true);
        if (rc != BAO_OK) {
            return rc;
        }
        if (busy == 0xFFu) {
            break;
        }
        if ((i & 0x3Fu) == 0x3Fu) {
            bao_delay_ms(1u);
            uint32_t now = bao_millis();
            if ((uint32_t)(now - last_pet) >= 100u) {
                bao_wdt_pet();
                last_pet = now;
            }
            if ((uint32_t)(now - t0) >= 500u) {
                break;
            }
        }
    }
    uint8_t d = 0xFFu;
    (void)spim1_xfer(ctx->clkdiv, NULL, &d, 1u, true, false);
    return (busy == 0xFFu) ? BAO_OK : BAO_ERR_TIMEOUT;
}

static void sd_float_bus_pins_zero_backfeed(void) {
    const bao_pin_t sd_pins[4] = { PIN_SD_MOSI, PIN_SD_MISO, PIN_SD_CLK, PIN_SD_CS_N };
    for (size_t i = 0u; i < 4u; ++i) {
        bao_gpio_set_biosel(sd_pins[i], false);
        bao_gpio_set_af(sd_pins[i], BAO_IOX_AF0);
        bao_gpio_set_dir(sd_pins[i], false);
        bao_gpio_write(sd_pins[i], false);
        bao_gpio_set_pullup(sd_pins[i], false);
    }
}

static int sd_try_mount_once(bao_sd_ctx_t *ctx) {
    /* Rev K K5 OEM X4 Pro power-cycle pulse on PC9 (U_SD_SW TPS22919DCKR, active-HIGH, 150R QOD, 1.0k PD):
     * Float SPIM1 pads first so 0 mA back-feeds VDD_3V3_SD during 80ms LOW QOD discharge -> 120ms HIGH ON! */
    sd_float_bus_pins_zero_backfeed();
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN, false); /* Active-HIGH OFF (0 V, GPIOPU=0) */
    bao_delay_ms(BAO_SD_PWR_OFF_PULSE_MS);
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN, true);  /* Active-HIGH ON (3.3 V, GPIOPU=0) */
    bao_delay_ms(BAO_SD_PWR_ON_SETTLE_MS);

    sd_pins_to_spim1();

    uint8_t init_div = bao_spi_calc_clkdiv(BAO_SD_INIT_SPI_HZ);
    ctx->clkdiv = init_div;

    /* >= 74 dummy clocks (10 bytes = 80 clocks) with CS# HIGH */
    uint8_t dummy10[10];
    memset(dummy10, 0xFFu, sizeof(dummy10));
    int rc = spim1_xfer(init_div, dummy10, NULL, sizeof(dummy10), false, false);
    if (rc != BAO_OK) {
        return rc;
    }

    /* CMD0: GO_IDLE_STATE -> R1 == 0x01 */
    uint8_t r1 = 0xFFu;
    rc = sd_send_cmd(init_div, 0u, 0u, 0x95u, &r1, NULL, 0u, false);
    if (rc != BAO_OK || r1 != 0x01u) {
        return BAO_ERR_IO;
    }

    /* CMD8: SEND_IF_COND (2.7-3.6V, check pattern 0xAA) */
    uint8_t r7[4] = {0};
    rc = sd_send_cmd(init_div, 8u, 0x000001AAu, 0x87u, &r1, r7, 4u, false);
    if (rc != BAO_OK || r1 != 0x01u || r7[2] != 0x01u || r7[3] != 0xAAu) {
        return BAO_ERR_UNSUPPORTED;
    }

    /* ACMD41 (CMD55 + CMD41 with HCS=1) until R1 == 0x00 */
    bool ready = false;
    for (uint32_t i = 0u; i < 200u; ++i) {
        rc = sd_send_cmd(init_div, 55u, 0u, 0x65u, &r1, NULL, 0u, false);
        if (rc != BAO_OK) {
            return rc;
        }
        rc = sd_send_cmd(init_div, 41u, 0x40000000u, 0x77u, &r1, NULL, 0u, false);
        if (rc != BAO_OK) {
            return rc;
        }
        if (r1 == 0x00u) {
            ready = true;
            break;
        }
        bao_delay_ms(5u);
    }
    if (!ready) {
        return BAO_ERR_TIMEOUT;
    }

    /* CMD58: READ_OCR -> check CCS bit 30 (SDHC/SDXC block addressing) */
    uint8_t ocr_raw[4] = {0};
    rc = sd_send_cmd(init_div, 58u, 0u, 0xFDu, &r1, ocr_raw, 4u, false);
    if (rc != BAO_OK || r1 != 0x00u) {
        return BAO_ERR_IO;
    }
    ctx->ocr = ((uint32_t)ocr_raw[0] << 24) | ((uint32_t)ocr_raw[1] << 16) |
               ((uint32_t)ocr_raw[2] << 8)  | (uint32_t)ocr_raw[3];
    ctx->is_sdhc = (ctx->ocr & (1u << 30)) != 0u;

    /* Promote SPIM1 clock from 400 kHz -> <= 20 MHz data speed (clkdiv=3 -> 16.5 MHz) */
    ctx->clkdiv = bao_spi_calc_clkdiv(BAO_SD_DATA_SPI_HZ);

    /* Query CSD (CMD9) for real sector capacity when available, fallback to 2048 sectors */
    ctx->sector_count = 0u;
    if (sd_send_cmd(ctx->clkdiv, 9u, 0u, 0xAFu, &r1, NULL, 0u, true) == BAO_OK && r1 == 0x00u) {
        uint8_t tok = 0xFFu;
        for (uint32_t i = 0u; i < 512u; ++i) {
            if (spim1_xfer(ctx->clkdiv, NULL, &tok, 1u, true, true) == BAO_OK && tok == 0xFEu) {
                break;
            }
        }
        if (tok == 0xFEu) {
            uint8_t csd[18] = {0};
            if (spim1_xfer(ctx->clkdiv, NULL, csd, sizeof(csd), true, false) == BAO_OK) {
                uint16_t csd_rx_crc   = (uint16_t)(((uint16_t)csd[16] << 8) | (uint16_t)csd[17]);
                uint16_t csd_calc_crc = bao_sd_crc16_ccitt(csd, 16u);
                if (csd_rx_crc == csd_calc_crc) {
                    uint8_t csd_ver = (uint8_t)(csd[0] >> 6);
                    if (csd_ver == 1u) { /* CSD v2.0 (SDHC/SDXC) */
                        uint32_t c_size = (((uint32_t)(csd[7] & 0x3Fu)) << 16) |
                                          ((uint32_t)csd[8] << 8) | (uint32_t)csd[9];
                        ctx->sector_count = (c_size + 1u) * 1024u;
                    } else if (csd_ver == 0u) { /* R1-L13: CSD v1.0 (SDSC <= 2 GiB) */
                        uint32_t read_bl_len = (uint32_t)(csd[5] & 0x0Fu);
                        uint32_t c_size      = (((uint32_t)(csd[6] & 0x03u)) << 10) |
                                               ((uint32_t)csd[7] << 2) |
                                               ((uint32_t)(csd[8] >> 6));
                        uint32_t c_size_mult = (((uint32_t)(csd[9] & 0x03u)) << 1) |
                                               ((uint32_t)(csd[10] >> 7));
                        if (read_bl_len >= 9u && read_bl_len <= 11u) {
                            uint32_t shift = (c_size_mult + 2u) + (read_bl_len - 9u);
                            ctx->sector_count = (c_size + 1u) << shift;
                        }
                    }
                }
            }
        } else {
            uint8_t d = 0xFFu;
            (void)spim1_xfer(ctx->clkdiv, NULL, &d, 1u, true, false);
        }
    }
    if (ctx->sector_count == 0u) {
        ctx->sector_count = 32768u;
    }

    /* Mandatory X4 Pro check: prove real block I/O via CMD17 sector-0 read! */
    uint8_t sec0[BAO_SD_SECTOR_SIZE];
    rc = sd_read_single_block(ctx, 0u, sec0);
    if (rc != BAO_OK) {
        return rc;
    }
    ctx->sector0_sig[0] = sec0[510];
    ctx->sector0_sig[1] = sec0[511];
    return BAO_OK;
}

int bao_sd_mount(bao_sd_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    memset(ctx, 0, sizeof(*ctx));

    /* Rev K K5: Enable U_PERIPH_SW (PA2 active-HIGH TPS22919DCKR, GPIOPU=0) & SPIM1 clock gate (NOT SDIO!) */
    bao_power_set_rail_tps22919(PIN_PERIPH_PWR_EN, true);

    uint32_t cg = bao_mmio_read32(BAO_UDMA_CTRL_CG);
    bao_mmio_write32(BAO_UDMA_CTRL_CG, cg | BAO_UDMA_CG_SPIM1);

    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_CMD_CFG, BAO_UDMA_CFG_CLR);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_TX_CFG,  BAO_UDMA_CFG_CLR);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_RX_CFG,  BAO_UDMA_CFG_CLR);

    /* Hirose DM3NW-SF-PEJ Normally-Closed (NC) switch: 1 = card inserted, 0 = empty slot */
    bao_gpio_set_af(PIN_SD_CD_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_SD_CD_N, false);
    bao_gpio_set_pullup(PIN_SD_CD_N, true);
    if (!bao_sd_card_inserted()) {
        sd_float_bus_pins_zero_backfeed();
        bao_power_set_rail_tps22919(PIN_SD_PWR_EN, false);
        return BAO_ERR_NO_CARD;
    }

    int last_rc = BAO_ERR_IO;
    for (uint8_t attempt = 1u; attempt <= BAO_SD_MOUNT_MAX_ATTEMPTS; ++attempt) {
        ctx->mount_attempts_used = attempt;
        last_rc = sd_try_mount_once(ctx);
        if (last_rc == BAO_OK) {
            ctx->mounted = true;
            return BAO_OK;
        }
    }
    sd_float_bus_pins_zero_backfeed();
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN, false);
    return last_rc;
}

static int sd_wait_card_not_busy(uint8_t clkdiv) {
    uint8_t busy = 0x00u;
    uint32_t t0 = bao_millis();
    uint32_t last_pet = t0;
    for (uint32_t i = 0u; i < 500000u; ++i) {
        int rc = spim1_xfer(clkdiv, NULL, &busy, 1u, true, true);
        if (rc != BAO_OK) {
            return rc;
        }
        if (busy == 0xFFu) {
            return BAO_OK;
        }
        if ((i & 0x3Fu) == 0x3Fu) {
            bao_delay_ms(1u);
            uint32_t now = bao_millis();
            if ((uint32_t)(now - last_pet) >= 100u) {
                bao_wdt_pet();
                last_pet = now;
            }
            if ((uint32_t)(now - t0) >= 500u) {
                break;
            }
        }
    }
    return BAO_ERR_TIMEOUT;
}

static void sd_release_cs(uint8_t clkdiv) {
    uint8_t d = 0xFFu;
    (void)spim1_xfer(clkdiv, NULL, &d, 1u, true, false);
}

/* R1-M15: Always send 0xFD STOP_TRAN token + 1 stuff byte before releasing CS on CMD25 error! */
static void sd_abort_cmd25_stop_tran(bao_sd_ctx_t *ctx) {
    uint8_t stop_pkt[2] = { 0xFDu, 0xFFu };
    (void)spim1_xfer(ctx->clkdiv, stop_pkt, NULL, sizeof(stop_pkt), true, true);
    (void)sd_wait_card_not_busy(ctx->clkdiv);
    sd_release_cs(ctx->clkdiv);
}

static int sd_send_cmd12_stop(bao_sd_ctx_t *ctx) {
    /* SD SPI Spec 7.2.3: CMD12 + 1 stuff byte before R1 response + busy poll */
    uint8_t frame[7] = { 0x4Cu, 0x00u, 0x00u, 0x00u, 0x00u, 0x61u, 0xFFu };
    uint8_t rx[7];
    int rc = spim1_xfer(ctx->clkdiv, frame, rx, sizeof(frame), true, true);
    if (rc != BAO_OK) {
        sd_release_cs(ctx->clkdiv);
        return rc;
    }
    uint8_t r1 = 0xFFu;
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint8_t b = 0xFFu;
        rc = spim1_xfer(ctx->clkdiv, NULL, &b, 1u, true, true);
        if (rc != BAO_OK) {
            sd_release_cs(ctx->clkdiv);
            return rc;
        }
        if ((b & 0x80u) == 0u) {
            r1 = b;
            break;
        }
    }
    if ((r1 & 0x80u) != 0u) {
        sd_release_cs(ctx->clkdiv);
        return BAO_ERR_TIMEOUT;
    }
    rc = sd_wait_card_not_busy(ctx->clkdiv);
    sd_release_cs(ctx->clkdiv);
    if (rc == BAO_OK) {
        ctx->cmd12_stops++;
    }
    return rc;
}

int bao_sd_read_multi_blocks(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, uint8_t *dst) {
    if (!ctx || !ctx->mounted || !dst || count == 0u) {
        return BAO_ERR_INVAL;
    }
    if (lba >= ctx->sector_count || count > (ctx->sector_count - lba)) {
        return BAO_ERR_INVAL;
    }
    if (count == 1u) {
        return sd_read_single_block(ctx, lba, dst);
    }

    uint32_t addr = ctx->is_sdhc ? lba : (lba * BAO_SD_SECTOR_SIZE);
    uint8_t r1 = 0xFFu;
    int rc = sd_send_cmd(ctx->clkdiv, 18u, addr, 0x01u, &r1, NULL, 0u, true);
    if (rc != BAO_OK || r1 != 0x00u) {
        sd_release_cs(ctx->clkdiv);
        return (rc != BAO_OK) ? rc : BAO_ERR_IO;
    }
    ctx->cmd18_multi_reads++;

    uint8_t *stage0 = (uint8_t *)bao_ifram_ptr(BAO_SD_IFRAM_STAGE0_ADDR);
    uint32_t done_sec = 0u;
    while (done_sec < count) {
        uint32_t chunk_sec = count - done_sec;
        if (chunk_sec > BAO_SD_MULTI_CHUNK_SECTORS) {
            chunk_sec = BAO_SD_MULTI_CHUNK_SECTORS;
        }

        for (uint32_t s = 0u; s < chunk_sec; ++s) {
            uint8_t tok = 0xFFu;
            for (uint32_t i = 0u; i < 65536u; ++i) {
                rc = spim1_xfer(ctx->clkdiv, NULL, &tok, 1u, true, true);
                if (rc != BAO_OK) {
                    (void)sd_send_cmd12_stop(ctx);
                    return rc;
                }
                if (tok == 0xFEu) {
                    break;
                }
                if (tok != 0xFFu) {
                    (void)sd_send_cmd12_stop(ctx);
                    return BAO_ERR_IO;
                }
            }
            if (tok != 0xFEu) {
                (void)sd_send_cmd12_stop(ctx);
                return BAO_ERR_TIMEOUT;
            }

            uint8_t block_and_crc[BAO_SD_SECTOR_SIZE + 2u];
            rc = spim1_xfer(ctx->clkdiv, NULL, block_and_crc, sizeof(block_and_crc), true, true);
            if (rc != BAO_OK) {
                (void)sd_send_cmd12_stop(ctx);
                return rc;
            }
            uint16_t rx_crc   = (uint16_t)(((uint16_t)block_and_crc[BAO_SD_SECTOR_SIZE] << 8) |
                                           (uint16_t)block_and_crc[BAO_SD_SECTOR_SIZE + 1u]);
            uint16_t calc_crc = bao_sd_crc16_ccitt(block_and_crc, BAO_SD_SECTOR_SIZE);
            if (rx_crc != calc_crc) {
                (void)sd_send_cmd12_stop(ctx);
                return BAO_ERR_CRC;
            }
            memcpy(stage0 + (s * BAO_SD_SECTOR_SIZE), block_and_crc, BAO_SD_SECTOR_SIZE);
        }

        /* BIO Core 3 700 MHz mem2mem DMA per 4 KiB (<= 8 sector) chunk */
        uint32_t chunk_bytes = chunk_sec * BAO_SD_SECTOR_SIZE;
        uint8_t *dst_ptr = dst + (done_sec * BAO_SD_SECTOR_SIZE);
#if defined(BAO_HOST_MOCK)
        rc = bao_bio_dma_memcpy(BAO_SD_IFRAM_STAGE1_ADDR, BAO_SD_IFRAM_STAGE0_ADDR, chunk_bytes);
        if (rc != BAO_OK) {
            (void)sd_send_cmd12_stop(ctx);
            return rc;
        }
        ctx->bio_dma_4k_chunks++;
        memcpy(dst_ptr, bao_ifram_ptr(BAO_SD_IFRAM_STAGE1_ADDR), chunk_bytes);
#else
        uint32_t dst_phys = (uint32_t)(uintptr_t)dst_ptr;
        if ((dst_phys & 3u) == 0u && bao_addr_is_safe_bio_dma(dst_phys, chunk_bytes, true)) {
            rc = bao_bio_dma_memcpy(dst_phys, BAO_SD_IFRAM_STAGE0_ADDR, chunk_bytes);
            if (rc != BAO_OK) {
                (void)sd_send_cmd12_stop(ctx);
                return rc;
            }
            ctx->bio_dma_4k_chunks++;
        } else {
            memcpy(dst_ptr, stage0, chunk_bytes);
        }
#endif
        done_sec += chunk_sec;
    }

    return sd_send_cmd12_stop(ctx);
}

int bao_sd_write_multi_blocks(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, const uint8_t *src) {
    if (!ctx || !ctx->mounted || !src || count == 0u) {
        return BAO_ERR_INVAL;
    }
    if (lba >= ctx->sector_count || count > (ctx->sector_count - lba)) {
        return BAO_ERR_INVAL;
    }
    if (count == 1u) {
        return sd_write_single_block(ctx, lba, src);
    }

    /* Pre-erase block count via ACMD23 (CMD55 + CMD23) */
    uint8_t r1 = 0xFFu;
    if (sd_send_cmd(ctx->clkdiv, 55u, 0u, 0x65u, &r1, NULL, 0u, false) == BAO_OK && r1 <= 0x01u) {
        if (sd_send_cmd(ctx->clkdiv, 23u, count, 0x01u, &r1, NULL, 0u, false) == BAO_OK && r1 == 0x00u) {
            ctx->acmd23_pre_erases++;
        }
    }

    uint32_t addr = ctx->is_sdhc ? lba : (lba * BAO_SD_SECTOR_SIZE);
    int rc = sd_send_cmd(ctx->clkdiv, 25u, addr, 0x01u, &r1, NULL, 0u, true);
    if (rc != BAO_OK || r1 != 0x00u) {
        sd_release_cs(ctx->clkdiv);
        return (rc != BAO_OK) ? rc : BAO_ERR_IO;
    }
    ctx->cmd25_multi_writes++;

    /* N_WR >= 1 byte idle before first 0xFC data token */
    uint8_t idle_ff = 0xFFu;
    if ((rc = spim1_xfer(ctx->clkdiv, &idle_ff, NULL, 1u, true, true)) != BAO_OK) {
        sd_abort_cmd25_stop_tran(ctx);
        return rc;
    }

    uint8_t *stage1 = (uint8_t *)bao_ifram_ptr(BAO_SD_IFRAM_STAGE1_ADDR);
    uint32_t done_sec = 0u;
    while (done_sec < count) {
        uint32_t chunk_sec = count - done_sec;
        if (chunk_sec > BAO_SD_MULTI_CHUNK_SECTORS) {
            chunk_sec = BAO_SD_MULTI_CHUNK_SECTORS;
        }
        uint32_t chunk_bytes = chunk_sec * BAO_SD_SECTOR_SIZE;
        const uint8_t *src_ptr = src + (done_sec * BAO_SD_SECTOR_SIZE);

        /* Stage up to 4 KiB into IFRAM0 via BIO Core 3 700 MHz mem2mem DMA */
#if defined(BAO_HOST_MOCK)
        memcpy(bao_ifram_ptr(BAO_SD_IFRAM_STAGE0_ADDR), src_ptr, chunk_bytes);
        rc = bao_bio_dma_memcpy(BAO_SD_IFRAM_STAGE1_ADDR, BAO_SD_IFRAM_STAGE0_ADDR, chunk_bytes);
        if (rc != BAO_OK) {
            sd_abort_cmd25_stop_tran(ctx);
            return rc;
        }
        ctx->bio_dma_4k_chunks++;
#else
        uint32_t src_phys = (uint32_t)(uintptr_t)src_ptr;
        if ((src_phys & 3u) == 0u && bao_addr_is_safe_bio_dma(src_phys, chunk_bytes, false)) {
            rc = bao_bio_dma_memcpy(BAO_SD_IFRAM_STAGE1_ADDR, src_phys, chunk_bytes);
            if (rc != BAO_OK) {
                sd_abort_cmd25_stop_tran(ctx);
                return rc;
            }
            ctx->bio_dma_4k_chunks++;
        } else {
            memcpy(stage1, src_ptr, chunk_bytes);
        }
#endif

        for (uint32_t s = 0u; s < chunk_sec; ++s) {
            uint8_t pkt[1u + BAO_SD_SECTOR_SIZE + 2u + 1u];
            uint8_t rx[sizeof(pkt)];
            const uint8_t *blk_src = stage1 + (s * BAO_SD_SECTOR_SIZE);
            uint16_t wr_crc = bao_sd_crc16_ccitt(blk_src, BAO_SD_SECTOR_SIZE);
            pkt[0] = 0xFCu; /* CMD25 multi-block start token */
            memcpy(&pkt[1], blk_src, BAO_SD_SECTOR_SIZE);
            pkt[1u + BAO_SD_SECTOR_SIZE]     = (uint8_t)(wr_crc >> 8);
            pkt[1u + BAO_SD_SECTOR_SIZE + 1] = (uint8_t)(wr_crc & 0xFFu);
            pkt[1u + BAO_SD_SECTOR_SIZE + 2] = 0xFFu;

            rc = spim1_xfer(ctx->clkdiv, pkt, rx, sizeof(pkt), true, true);
            if (rc != BAO_OK) {
                sd_abort_cmd25_stop_tran(ctx);
                return rc;
            }
            if ((rx[sizeof(pkt) - 1u] & 0x1Fu) != 0x05u) {
                sd_abort_cmd25_stop_tran(ctx);
                return BAO_ERR_IO;
            }
            rc = sd_wait_card_not_busy(ctx->clkdiv);
            if (rc != BAO_OK) {
                sd_abort_cmd25_stop_tran(ctx);
                return rc;
            }
        }
        done_sec += chunk_sec;
    }

    /* Send 0xFD STOP_TRAN token + 1 stuff byte before busy poll */
    uint8_t stop_pkt[2] = { 0xFDu, 0xFFu };
    rc = spim1_xfer(ctx->clkdiv, stop_pkt, NULL, sizeof(stop_pkt), true, true);
    if (rc != BAO_OK) {
        sd_release_cs(ctx->clkdiv);
        return rc;
    }
    rc = sd_wait_card_not_busy(ctx->clkdiv);
    sd_release_cs(ctx->clkdiv);
    return rc;
}

int bao_sd_read_sectors(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, uint8_t *dst) {
    if (!ctx || !ctx->mounted || !dst || count == 0u) {
        return BAO_ERR_INVAL;
    }
    if (lba >= ctx->sector_count || count > (ctx->sector_count - lba)) {
        return BAO_ERR_INVAL;
    }
    if (count == 1u) {
        return sd_read_single_block(ctx, lba, dst);
    }
    return bao_sd_read_multi_blocks(ctx, lba, count, dst);
}

int bao_sd_write_sectors(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, const uint8_t *src) {
    if (!ctx || !ctx->mounted || !src || count == 0u) {
        return BAO_ERR_INVAL;
    }
    if (lba >= ctx->sector_count || count > (ctx->sector_count - lba)) {
        return BAO_ERR_INVAL;
    }
    if (count == 1u) {
        return sd_write_single_block(ctx, lba, src);
    }
    return bao_sd_write_multi_blocks(ctx, lba, count, src);
}

int bao_sd_sync(bao_sd_ctx_t *ctx) {
    if (!ctx || !ctx->mounted) {
        return BAO_ERR_INVAL;
    }
    /* Clock 8 idle bits with CS# HIGH to flush card internal write state */
    uint8_t ff = 0xFFu;
    return spim1_xfer(ctx->clkdiv, &ff, NULL, 1u, false, false);
}

int bao_sd_shutdown(bao_sd_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (ctx->mounted) {
        (void)bao_sd_sync(ctx);
    }

    /* Stop SPIM1 DMA channels */
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_CMD_CFG, BAO_UDMA_CFG_CLR);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_TX_CFG,  BAO_UDMA_CFG_CLR);
    bao_mmio_write32(BAO_UDMA_SPIM1_BASE + BAO_UDMA_RX_CFG,  BAO_UDMA_CFG_CLR);

    /*
     * CRITICAL ANTI-BACKFEED ISOLATION (SDCardManager::shutdown, Rev K K5):
     * Float ALL SPI SD bus pins (PC7, PC8, PC11, PC12) to AF0 INPUT with
     * internal pull-ups DISABLED before cutting U_SD_SW TPS22919DCKR (PC9 = 0, GPIOPU = 0)!
     */
    sd_float_bus_pins_zero_backfeed();

    /* Cut SD VDD rail (Rev K K5 U_SD_SW TPS22919DCKR active-HIGH PC9 -> 0, GPIOPU=0 -> 0.00 uA in 1.0k PD) */
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN, false);

    ctx->mounted = false;
    return BAO_OK;
}

static int sd_blk_read(void *priv, uint32_t lba, uint32_t count, uint8_t *dst) {
    return bao_sd_read_sectors((bao_sd_ctx_t *)priv, lba, count, dst);
}
static int sd_blk_write(void *priv, uint32_t lba, uint32_t count, const uint8_t *src) {
    return bao_sd_write_sectors((bao_sd_ctx_t *)priv, lba, count, src);
}
static int sd_blk_sync(void *priv) {
    return bao_sd_sync((bao_sd_ctx_t *)priv);
}
static int sd_blk_ensure_ready(void *priv, uint32_t *out_sector_count) {
    bao_sd_ctx_t *sd = (bao_sd_ctx_t *)priv;
    if (!sd) {
        return BAO_ERR_INVAL;
    }
    if (!sd->mounted) {
        uint32_t prev_cap = sd->sector_count;
        int rc = bao_sd_mount(sd);
        if (rc != BAO_OK) {
            return rc;
        }
        if (prev_cap > 0u && prev_cap < sd->sector_count) {
            sd->sector_count = prev_cap;
        }
    }
    if (out_sector_count) {
        *out_sector_count = sd->sector_count;
    }
    return BAO_OK;
}

void bao_sd_fill_blkdev(bao_sd_ctx_t *ctx, bao_blkdev_t *out_dev) {
    if (!ctx || !out_dev) {
        return;
    }
    out_dev->priv          = ctx;
    out_dev->sector_count  = ctx->sector_count;
    out_dev->read_sectors  = sd_blk_read;
    out_dev->write_sectors = sd_blk_write;
    out_dev->sync          = sd_blk_sync;
    out_dev->ensure_ready  = sd_blk_ensure_ready;
}

/* =========================================================================
 * 2. BIO Core 3 (mach_3, 700 MHz PicoRV32) Mem2Mem DMA Engine
 *
 * Replaces bare-metal-unusable PL230 MDMA.
 * Verified errata-free (checkBioWords == true, checkBioRefinableWords == true):
 *   0x00: addi x10, x19, 0     # dst = pop(FIFO3)
 *   0x04: addi x11, x19, 0     # src = pop(FIFO3)
 *   0x08: addi x12, x19, 0     # nwords = pop(FIFO3)
 *   0x0C: beq  x12, x0, done
 *   0x10: lw   x13, 0(x11)     # BDMA load
 *   0x14: sw   x13, 0(x10)     # BDMA store
 *   0x18: addi x11, x11, 4
 *   0x1C: addi x10, x10, 4
 *   0x20: addi x12, x12, -1
 *   0x24: bne  x12, x0, 0x10
 *   0x28: addi x14, x0, 8      # bit 3 = BIO_DMA_EVENT_DONE
 *   0x2C: addi x28, x14, 0     # eventSet |= (1<<3)
 *   0x30: addi x18, x10, 0     # push final dst to FIFO2 (RXF2)
 *   0x34: jal  x0, 0x00        # loop
 * ========================================================================= */
const uint32_t BAO_BIO_CORE3_DMA_IMEM[BAO_BIO_DMA_IMEM_WORDS] = {
    0x00098513u,
    0x00098593u,
    0x00098613u,
    0x00060E63u,
    0x0005A683u,
    0x00D52023u,
    0x00458593u,
    0x00450513u,
    0xFFF60613u,
    0xFE0616E3u,
    0x00800713u,
    0x00070E13u,
    0x00050913u,
    0xFCDFF06Fu
};

static bool s_bio_dma_initialized = false;
static bool s_bio_dma_inflight    = false;

static void bio_allow_window(uint32_t win, uint32_t base_addr, uint32_t size_bytes) {
    if (win >= 4u) {
        return;
    }
    /* Filter regs are write-only (E11), programmed in 4 KiB page units */
    uint32_t base_page  = base_addr >> 12;
    uint32_t page_count = (size_bytes + 4095u) >> 12;
    bao_mmio_write32(BAO_BIO_FILTER_BASE(win), base_page);
    bao_mmio_write32(BAO_BIO_FILTER_BOUNDS(win), page_count);
}

int bao_bio_configure_tamper_filter(void) {
    /*
     * R3-HIGH-01 closure (discharges hEn ∧ hMemG ∧ hPeriG in
     * BaoX4ProFiveCoreAndPeriphsProof.lean::x4pro_qBioBdma_bdma_filter_tamper_exclusion):
     *   1. Program write-only memGutter & periGutter to safe IFRAM0 base (0x5000_0000)
     *   2. Program all 4 BDMA whitelist windows (excluding boot1 IFRAM top 4 KiB & tamper!)
     *   3. Explicitly clear DISABLE_FILTER_MEM (bit 7) & DISABLE_FILTER_PERI (bit 6) in
     *      BAO_BIO_CONFIG (0x5012_4008) and read back to assert hardware filter active!
     */
    bao_mmio_write32(BAO_BIO_MEM_GUTTER,  BAO_IFRAM0_BASE);
    bao_mmio_write32(BAO_BIO_PERI_GUTTER, BAO_IFRAM0_BASE);

    bio_allow_window(0u, BAO_SRAM_BASE,       BAO_SRAM_SIZE);          /* 2 MiB Main SRAM */
    bio_allow_window(1u, BAO_IFRAM0_BASE,     BAO_IFRAM0_USABLE_SIZE); /* 124 KiB IFRAM0 */
    bio_allow_window(2u, BAO_IFRAM1_BASE,     BAO_IFRAM1_SIZE);        /* 128 KiB IFRAM1 */
    bio_allow_window(3u, BAO_RRAM_PROG_BASE,  (BAO_RRAM_STORAGE_END - BAO_RRAM_PROG_BASE + 1u));

    uint32_t cfg = bao_mmio_read32(BAO_BIO_CONFIG);
    cfg &= ~(BAO_BIO_CFG_DISABLE_FILTER_MEM | BAO_BIO_CFG_DISABLE_FILTER_PERI);
    bao_mmio_write32(BAO_BIO_CONFIG, cfg);
    bao_fence();

    if ((bao_mmio_read32(BAO_BIO_CONFIG) & BAO_BIO_CFG_DISABLE_FILTER_MEM) != 0u) {
        return BAO_ERR_TAMPER_ADDR;
    }
    return BAO_OK;
}

void bao_bio_park_and_stop_core(uint32_t core_id) {
    if (core_id >= 4u) {
        return;
    }
    /*
     * BIO Erratum E15 workaround (synchronous ICG-gated PicoRV32 reset):
     *   1. If core is currently enabled & potentially stalled on a blocking FIFO read,
     *      inject a harmless zero-length no-op command to unblock its pipeline.
     *   2. Disable core, place RV32I `ebreak` (0x0010_0073) park sentinel at IMEM[0],
     *      briefly enable + restart so PicoRV32 cleanly halts at ebreak, then disable
     *      and clear the core's dedicated FIFOs.
     */
    uint32_t ctrl = bao_mmio_read32(BAO_BIO_CTRL) & 0x0Fu;
    if ((ctrl & BAO_BIO_CTRL_EN(core_id)) != 0u) {
        if (core_id == BAO_BIO_DMA_CORE_ID) {
            /* Zero-word DMA sentinel unblocks FIFO3 wait without touching memory */
            bao_mmio_write32(BAO_BIO_TXF(3u), BAO_IFRAM0_BASE);
            bao_mmio_write32(BAO_BIO_TXF(3u), BAO_IFRAM0_BASE);
            bao_mmio_write32(BAO_BIO_TXF(3u), 0u);
            bao_delay_us(2u);
        } else if (core_id == 0u) {
            /* Zero-length SPI header sentinel unblocks FIFO0 wait without toggling CS */
            bao_mmio_write32(BAO_BIO_TXF(0u), 0u);
            bao_delay_us(2u);
        }
    }

    uint32_t stopped = ctrl & ~BAO_BIO_CTRL_EN(core_id);
    bao_mmio_write32(BAO_BIO_CTRL, stopped);
    bao_fence();

    /* Load ebreak sentinel at IMEM[0] while disabled, pulse EN|RESTART to park core */
    uint32_t imem0 = BAO_BIO_IMEM_BASE(core_id);
    bao_mmio_write32(imem0, BAO_BIO_E15_PARK_EBREAK_INSN);
    bao_fence();
    bao_mmio_write32(BAO_BIO_CTRL, stopped | BAO_BIO_CTRL_EN(core_id) | BAO_BIO_CTRL_RESTART(core_id));
    bao_delay_us(1u);
    bao_mmio_write32(BAO_BIO_CTRL, stopped);
    bao_fence();
    if (core_id == BAO_BIO_DMA_CORE_ID) {
        s_bio_dma_initialized = false;
        s_bio_dma_inflight    = false;
    }
}

int bao_bio_dma_init(void) {
    /* Stop Core 3 cleanly via E15 ebreak park sentinel while preserving other BIO cores */
    bao_bio_park_and_stop_core(BAO_BIO_DMA_CORE_ID);

    /* Clear FIFOs 2 & 3 (Core 3 dedicated single-writer channels) and event bit 3 */
    bao_mmio_write32(BAO_BIO_FIFO_CLR, (1u << 2) | (1u << 3));
    bao_mmio_write32(BAO_BIO_EVENT_CLR, BAO_BIO_DMA_EVENT_DONE);

    /* Explicitly program BDMA filter, gutters (0x5000_0000), and BAO_BIO_CONFIG[7]=0 */
    int frc = bao_bio_configure_tamper_filter();
    if (frc != BAO_OK) {
        return frc;
    }

    /* Load BIO Core 3 IMEM with double-read verify (FiveCoreSpec imem_load_verify_sound) */
    uint32_t imem_base = BAO_BIO_IMEM_BASE(BAO_BIO_DMA_CORE_ID);
    for (uint32_t i = 0u; i < BAO_BIO_DMA_IMEM_WORDS; ++i) {
        uint32_t addr = imem_base + (i * 4u);
        bao_mmio_write32(addr, BAO_BIO_CORE3_DMA_IMEM[i]);
        (void)bao_mmio_read32(addr); /* First read flushes stale imemLatch */
        if (bao_mmio_read32(addr) != BAO_BIO_CORE3_DMA_IMEM[i]) {
            return BAO_ERR_IO;
        }
    }

    /* Full speed (QDIV3 = 0 -> 700 MHz BIO FCLK) */
    bao_mmio_write32(BAO_BIO_QDIV(BAO_BIO_DMA_CORE_ID), 0u);

    /* Enable + restart Core 3 */
    uint32_t ctrl = bao_mmio_read32(BAO_BIO_CTRL) & 0x0Fu;
    ctrl |= BAO_BIO_CTRL_EN(BAO_BIO_DMA_CORE_ID);
    bao_mmio_write32(BAO_BIO_CTRL, ctrl | BAO_BIO_CTRL_RESTART(BAO_BIO_DMA_CORE_ID));

    s_bio_dma_initialized = true;
    s_bio_dma_inflight    = false;
    return BAO_OK;
}

int bao_bio_dma_start(uint32_t dst_addr, uint32_t src_addr, uint32_t len_bytes) {
    if (!s_bio_dma_initialized ||
        (bao_mmio_read32(BAO_BIO_CTRL) & BAO_BIO_CTRL_EN(BAO_BIO_DMA_CORE_ID)) == 0u) {
        s_bio_dma_inflight = false;
        int rc = bao_bio_dma_init();
        if (rc != BAO_OK) {
            return rc;
        }
    }
    if (s_bio_dma_inflight) {
        return BAO_ERR_BUSY;
    }
    /* Strict tamper + alignment + read-only RRAM guard */
    if (!bao_addr_is_safe_bio_dma(dst_addr, len_bytes, true) ||
        !bao_addr_is_safe_bio_dma(src_addr, len_bytes, false)) {
        return BAO_ERR_TAMPER_ADDR;
    }

    /* Mandatory VexRiscv D-cache flush (.word 0x500F) BEFORE BDMA reads SRAM */
    bao_dcache_flush();

    bao_mmio_write32(BAO_BIO_EVENT_CLR, BAO_BIO_DMA_EVENT_DONE);
    bao_mmio_write32(BAO_BIO_TXF(3u), dst_addr);
    bao_mmio_write32(BAO_BIO_TXF(3u), src_addr);
    bao_mmio_write32(BAO_BIO_TXF(3u), len_bytes >> 2);
    s_bio_dma_inflight = true;
    return BAO_OK;
}

bool bao_bio_dma_busy(void) {
    if (!s_bio_dma_inflight) {
        return false;
    }
    return (bao_mmio_read32(BAO_BIO_EVENT_STATUS) & BAO_BIO_DMA_EVENT_DONE) == 0u;
}

int bao_bio_dma_wait(uint32_t *out_final_dst) {
    if (!s_bio_dma_inflight) {
        return BAO_OK;
    }
    uint32_t guard = 1000000u;
    while (bao_bio_dma_busy()) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
    }
    uint32_t final_dst = bao_mmio_read32(BAO_BIO_RXF(2u));
    bao_mmio_write32(BAO_BIO_EVENT_CLR, BAO_BIO_DMA_EVENT_DONE);
    s_bio_dma_inflight = false;

    /* Mandatory VexRiscv D-cache flush (.word 0x500F) AFTER BDMA writes SRAM */
    bao_dcache_flush();

    if (out_final_dst) {
        *out_final_dst = final_dst;
    }
    return BAO_OK;
}

int bao_bio_dma_memcpy(uint32_t dst_addr, uint32_t src_addr, uint32_t len_bytes) {
    int rc = bao_bio_dma_start(dst_addr, src_addr, len_bytes);
    if (rc != BAO_OK) {
        return rc;
    }
    uint32_t final_dst = 0u;
    rc = bao_bio_dma_wait(&final_dst);
    if (rc != BAO_OK) {
        return rc;
    }
    if (final_dst != (dst_addr + len_bytes)) {
        return BAO_ERR_IO;
    }
    return BAO_OK;
}
