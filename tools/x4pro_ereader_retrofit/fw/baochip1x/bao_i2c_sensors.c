/*
 * bao_i2c_sensors.c — I2C0 uDMA, GT911 Touch, CW2017 Gauge, & Baochip-1x Internal 32.768 kHz AO-RTC
 *                     (BaoInk-X4P Rev K: active-HIGH U_PERIPH_SW/U_TOUCH_SW TPS22919DCKR, internal Y2 AO-RTC)
 */

#include "bao_i2c_sensors.h"

/* Verbatim XTEink X4 Pro 80-byte OEM CW2017 BATINFO (app1 DROM 0x3c5d8d00) */
const uint8_t BAO_CW2017_OEM_BATINFO[BAO_CW2017_BATINFO_LEN] = {
    0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xaa, 0xbf, 0xb5, 0xb4, 0xa4, 0x9c, 0xeb, 0xe2,
    0xdf, 0xe5, 0xca, 0xa0, 0x8a, 0x62, 0x53, 0x48, 0x40, 0x3a, 0x32, 0xb1, 0xae, 0xda, 0xb5, 0xff,
    0xff, 0xff, 0xe8, 0xdb, 0xd9, 0xd6, 0xd4, 0xd2, 0xd0, 0xcb, 0xc3, 0xbc, 0x9e, 0x87, 0x7b, 0x71,
    0x72, 0x7c, 0x8c, 0xa3, 0xb7, 0xc8, 0xa5, 0x4f, 0x00, 0x00, 0xab, 0x02, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x64, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x23
};

static uint16_t s_i2c0_div = 48u; /* 99 MHz / (5 * 400 kHz) - 1 = 48 */

/* =========================================================================
 * 1. I2C0 uDMA Master (PB11/PB12 AF1, 400 kHz, IRQ_ARRAY12 NACK + BUSY_RISE)
 * ========================================================================= */

int bao_i2c0_init(uint32_t speed_hz) {
    if (speed_hz == 0u) {
        speed_hz = BAO_I2C0_SPEED_HZ;
    }
    uint32_t q = BAO_PERCLK_UDMA_HZ / (5u * speed_hz);
    s_i2c0_div = (q > 1u) ? (uint16_t)(q - 1u) : 1u;

    /* Map PB11/PB12 to AF1 (I2C0_SCL_B / I2C0_SDA_B), ensure BIOSEL=0 */
    bao_gpio_set_biosel(PIN_I2C0_SCL, false);
    bao_gpio_set_biosel(PIN_I2C0_SDA, false);
    bao_gpio_set_af(PIN_I2C0_SCL, BAO_IOX_AF1);
    bao_gpio_set_af(PIN_I2C0_SDA, BAO_IOX_AF1);
    bao_gpio_set_pullup(PIN_I2C0_SCL, true);
    bao_gpio_set_pullup(PIN_I2C0_SDA, true);

    /* Enable UDMA I2C0 clock gate (bit 8) */
    uint32_t cg = bao_mmio_read32(BAO_UDMA_CTRL_CG);
    bao_mmio_write32(BAO_UDMA_CTRL_CG, cg | BAO_UDMA_CG_I2C0);

    /* Soft-reset I2C0 engine */
    bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_I2C_SETUP, BAO_I2C_SETUP_RESET);
    bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_I2C_SETUP, 0u);

    /* Latch IRQ_ARRAY12 NACK [11:8] + BUSY_RISE [15:12] without enabling CPU MIM */
    uint32_t ev_en = bao_mmio_read32(BAO_IRQARRAY12_BASE + BAO_IRQARRAY_EV_ENABLE);
    bao_mmio_write32(BAO_IRQARRAY12_BASE + BAO_IRQARRAY_EV_ENABLE,
                     ev_en | BAO_IRQ12_I2C_NACK(0u) | BAO_IRQ12_I2C_BUSY(0u));
    bao_mmio_write32(BAO_IRQARRAY12_BASE + BAO_IRQARRAY_EV_PENDING,
                     BAO_IRQ12_I2C_NACK(0u) | BAO_IRQ12_I2C_BUSY(0u));
    return BAO_OK;
}

static int i2c0_exec_cmd_list(uint32_t ncmds, size_t tx_len, size_t rx_len) {
    uint32_t cmd_bytes = ncmds * 4u;
    if (!bao_addr_is_safe_dma(BAO_DMA_I2C0_CMD_ADDR, cmd_bytes)) {
        return BAO_ERR_DMA_UNSAFE;
    }
    if (tx_len > 0u && !bao_addr_is_safe_dma(BAO_DMA_I2C0_TX_ADDR, (uint32_t)tx_len)) {
        return BAO_ERR_DMA_UNSAFE;
    }
    if (rx_len > 0u && !bao_addr_is_safe_dma(BAO_DMA_I2C0_RX_ADDR, (uint32_t)rx_len)) {
        return BAO_ERR_DMA_UNSAFE;
    }

    /* Clear latched NACK & BUSY_RISE events before launching UDMA */
    bao_mmio_write32(BAO_IRQARRAY12_BASE + BAO_IRQARRAY_EV_PENDING,
                     BAO_IRQ12_I2C_NACK(0u) | BAO_IRQ12_I2C_BUSY(0u));
    bao_fence();

    if (rx_len > 0u) {
        bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_RX_SADDR, BAO_DMA_I2C0_RX_ADDR);
        bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_RX_SIZE,  (uint32_t)rx_len);
        bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_RX_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_8);
    }
    if (tx_len > 0u) {
        bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_TX_SADDR, BAO_DMA_I2C0_TX_ADDR);
        bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_TX_SIZE,  (uint32_t)tx_len);
        bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_TX_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_8);
    }

    bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_CMD_SADDR, BAO_DMA_I2C0_CMD_ADDR);
    bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_CMD_SIZE,  cmd_bytes);
    bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_UDMA_CMD_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_32);

    /*
     * Baochip-1x I2C Erratum #8: CMD channel idle is NOT sufficient (2+4 CDC FIFOs).
     * Must poll until IRQ12 BUSY_RISE has latched AND I2C_STATUS.BUSY == 0!
     */
    uint32_t guard = 200000u;
    for (;;) {
        uint32_t pend = bao_mmio_read32(BAO_IRQARRAY12_BASE + BAO_IRQARRAY_EV_PENDING);
        uint32_t st   = bao_mmio_read32(BAO_UDMA_I2C0_BASE + BAO_I2C_STATUS);
        if (((pend & BAO_IRQ12_I2C_BUSY(0u)) != 0u) && ((st & BAO_I2C_STATUS_BUSY) == 0u)) {
            break;
        }
        if (--guard == 0u) {
            bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_I2C_SETUP, BAO_I2C_SETUP_RESET);
            bao_mmio_write32(BAO_UDMA_I2C0_BASE + BAO_I2C_SETUP, 0u);
            return BAO_ERR_TIMEOUT;
        }
    }

    bao_fence();
    uint32_t pend = bao_mmio_read32(BAO_IRQARRAY12_BASE + BAO_IRQARRAY_EV_PENDING);
    bao_mmio_write32(BAO_IRQARRAY12_BASE + BAO_IRQARRAY_EV_PENDING,
                     BAO_IRQ12_I2C_NACK(0u) | BAO_IRQ12_I2C_BUSY(0u));
    if ((pend & BAO_IRQ12_I2C_NACK(0u)) != 0u) {
        return BAO_ERR_NACK;
    }
    return BAO_OK;
}

int bao_i2c0_write(uint8_t addr7, const uint8_t *tx, size_t len) {
    if (len > 512u || (len > 0u && !tx)) {
        return BAO_ERR_INVAL;
    }
    uint32_t *cmd = (uint32_t *)bao_ifram_ptr(BAO_DMA_I2C0_CMD_ADDR);
    uint32_t n = 0u;

    cmd[n++] = BAO_I2C_CMD_CFG(s_i2c0_div);
    cmd[n++] = BAO_I2C_CMD_START;
    cmd[n++] = BAO_I2C_CMD_WRB((uint8_t)(((uint32_t)addr7 << 1) | 0u));
    if (len > 0u) {
        memcpy(bao_ifram_ptr(BAO_DMA_I2C0_TX_ADDR), tx, len);
        if (len > 1u) {
            cmd[n++] = BAO_I2C_CMD_REPEAT((uint32_t)len);
        }
        cmd[n++] = BAO_I2C_CMD_WR;
    }
    cmd[n++] = BAO_I2C_CMD_STOP;
    cmd[n++] = BAO_I2C_CMD_EOT;

    return i2c0_exec_cmd_list(n, len, 0u);
}

int bao_i2c0_read(uint8_t addr7, uint8_t *rx, size_t len) {
    if (!rx || len == 0u || len > 512u) {
        return BAO_ERR_INVAL;
    }
    uint32_t *cmd = (uint32_t *)bao_ifram_ptr(BAO_DMA_I2C0_CMD_ADDR);
    uint32_t n = 0u;

    cmd[n++] = BAO_I2C_CMD_CFG(s_i2c0_div);
    cmd[n++] = BAO_I2C_CMD_START;
    cmd[n++] = BAO_I2C_CMD_WRB((uint8_t)(((uint32_t)addr7 << 1) | 1u));
    if (len > 1u) {
        if (len > 2u) {
            cmd[n++] = BAO_I2C_CMD_REPEAT((uint32_t)(len - 1u));
        }
        cmd[n++] = BAO_I2C_CMD_RD_ACK;
    }
    cmd[n++] = BAO_I2C_CMD_RD_NACK;
    cmd[n++] = BAO_I2C_CMD_STOP;
    cmd[n++] = BAO_I2C_CMD_EOT;

    int rc = i2c0_exec_cmd_list(n, 0u, len);
    if (rc == BAO_OK) {
        memcpy(rx, bao_ifram_ptr(BAO_DMA_I2C0_RX_ADDR), len);
    }
    return rc;
}

int bao_i2c0_write_read(uint8_t addr7, const uint8_t *tx, size_t tx_len,
                        uint8_t *rx, size_t rx_len) {
    if (!tx || tx_len == 0u || tx_len > 512u || !rx || rx_len == 0u || rx_len > 512u) {
        return BAO_ERR_INVAL;
    }
    uint32_t *cmd = (uint32_t *)bao_ifram_ptr(BAO_DMA_I2C0_CMD_ADDR);
    uint32_t n = 0u;

    memcpy(bao_ifram_ptr(BAO_DMA_I2C0_TX_ADDR), tx, tx_len);

    cmd[n++] = BAO_I2C_CMD_CFG(s_i2c0_div);
    cmd[n++] = BAO_I2C_CMD_START;
    cmd[n++] = BAO_I2C_CMD_WRB((uint8_t)(((uint32_t)addr7 << 1) | 0u));
    if (tx_len > 1u) {
        cmd[n++] = BAO_I2C_CMD_REPEAT((uint32_t)tx_len);
    }
    cmd[n++] = BAO_I2C_CMD_WR;
    /* Repeated START into read phase */
    cmd[n++] = BAO_I2C_CMD_START;
    cmd[n++] = BAO_I2C_CMD_WRB((uint8_t)(((uint32_t)addr7 << 1) | 1u));
    if (rx_len > 1u) {
        if (rx_len > 2u) {
            cmd[n++] = BAO_I2C_CMD_REPEAT((uint32_t)(rx_len - 1u));
        }
        cmd[n++] = BAO_I2C_CMD_RD_ACK;
    }
    cmd[n++] = BAO_I2C_CMD_RD_NACK;
    cmd[n++] = BAO_I2C_CMD_STOP;
    cmd[n++] = BAO_I2C_CMD_EOT;

    int rc = i2c0_exec_cmd_list(n, tx_len, rx_len);
    if (rc == BAO_OK) {
        memcpy(rx, bao_ifram_ptr(BAO_DMA_I2C0_RX_ADDR), rx_len);
    }
    return rc;
}

bool bao_i2c0_probe(uint8_t addr7) {
    return bao_i2c0_write(addr7, NULL, 0u) == BAO_OK;
}

/* =========================================================================
 * 2. Goodix GT911 Capacitive Touch + Capacitive Home Key
 * ========================================================================= */

static void gt911_reset_with_int_level(bool int_high) {
    /* PA0 (RST#) & PA1 (INT#) share balls C6/F2 with PF9/PF8; keep KPC disabled */
    bao_gpio_set_af(PIN_TOUCH_RST_N, BAO_IOX_AF0);
    bao_gpio_set_af(PIN_TOUCH_INT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_TOUCH_RST_N, true);
    bao_gpio_set_dir(PIN_TOUCH_INT_N, true);

    /* Exact X4 Pro reset + INT address-strap dance (0=0x5D, 1=0x14) */
    bao_gpio_write(PIN_TOUCH_RST_N, false);
    bao_gpio_write(PIN_TOUCH_INT_N, int_high);
    bao_delay_ms(10u);

    bao_gpio_write(PIN_TOUCH_RST_N, true);
    bao_delay_ms(10u);

    bao_gpio_write(PIN_TOUCH_INT_N, int_high);
    bao_delay_ms(50u); /* Required for GT911 internal flash config self-load */

    bao_gpio_set_dir(PIN_TOUCH_INT_N, false);
    bao_gpio_set_pullup(PIN_TOUCH_INT_N, false);
    bao_delay_ms(50u);
}

int bao_gt911_read_reg16(const bao_gt911_ctx_t *ctx, uint16_t reg, uint8_t *buf, size_t len) {
    if (!ctx || !buf || len == 0u) {
        return BAO_ERR_INVAL;
    }
    uint8_t reg_be[2] = { (uint8_t)(reg >> 8), (uint8_t)(reg & 0xFFu) };
    return bao_i2c0_write_read(ctx->addr7, reg_be, 2u, buf, len);
}

int bao_gt911_write_reg16(const bao_gt911_ctx_t *ctx, uint16_t reg, const uint8_t *buf, size_t len) {
    if (!ctx || len > 510u || (len > 0u && !buf)) {
        return BAO_ERR_INVAL;
    }
    uint8_t tmp[512];
    tmp[0] = (uint8_t)(reg >> 8);
    tmp[1] = (uint8_t)(reg & 0xFFu);
    if (len > 0u) {
        memcpy(&tmp[2], buf, len);
    }
    return bao_i2c0_write(ctx->addr7, tmp, 2u + len);
}

int bao_gt911_init(bao_gt911_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    memset(ctx, 0, sizeof(*ctx));

    /* Disable KPC so PF9/PF8/PF7 never contend with PA0/PA1/PA2 */
    bao_mmio_write32(BAO_KPC_BASE, 0u);

    /* Rev K K5: Enable U_PERIPH_SW (PA2) & U_TOUCH_SW (PB0) active-HIGH TPS22919DCKR (1=ON, GPIOPU=0) */
    bao_power_set_rail_tps22919(PIN_PERIPH_PWR_EN, true);
    bao_power_set_rail_tps22919(PIN_TOUCH_PWR_EN, true);
    bao_delay_ms(50u);

    /* Try INT=LOW -> probe 0x5D then 0x14; fallback INT=HIGH -> probe 0x5D then 0x14 */
    uint8_t found = 0u;
    for (int pass = 0; pass < 2 && found == 0u; ++pass) {
        gt911_reset_with_int_level(pass == 1);
        if (bao_i2c0_probe(BAO_GT911_ADDR_DEFAULT)) {
            found = BAO_GT911_ADDR_DEFAULT;
        } else if (bao_i2c0_probe(BAO_GT911_ADDR_ALT)) {
            found = BAO_GT911_ADDR_ALT;
        }
    }
    if (found == 0u) {
        return BAO_ERR_NACK;
    }

    ctx->addr7 = found;
    uint8_t info[6] = {0};
    int rc = bao_gt911_read_reg16(ctx, 0x8140u, info, sizeof(info));
    if (rc != BAO_OK) {
        return rc;
    }
    memcpy(ctx->product_id, info, 4u);
    ctx->product_id[4] = '\0';
    ctx->fw_version = (uint16_t)((uint16_t)info[4] | ((uint16_t)info[5] << 8));
    ctx->initialized = true;

    /* Clear any boot status */
    uint8_t zero = 0u;
    (void)bao_gt911_write_reg16(ctx, 0x814Eu, &zero, 1u);
    return BAO_OK;
}

int bao_gt911_power_off(bao_gt911_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    /* Drive TOUCH_RST_N LOW (0.00 V, PU=0) & float TOUCH_INT_N BEFORE cutting VDD_3V3_TOUCH! */
    bao_gpio_set_af(PIN_TOUCH_RST_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_TOUCH_RST_N, false);
    bao_gpio_write(PIN_TOUCH_RST_N, false);
    bao_gpio_set_dir(PIN_TOUCH_RST_N, true);

    bao_gpio_set_af(PIN_TOUCH_INT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_TOUCH_INT_N, false);
    bao_gpio_set_pullup(PIN_TOUCH_INT_N, false);

    /* Rev K K5: Cut U_TOUCH_SW TPS22919DCKR (PB0 active-HIGH: 0 = OFF, GPIOPU = 0 -> 0.00 uA in 1.0k PD!) */
    bao_power_set_rail_tps22919(PIN_TOUCH_PWR_EN, false);
    ctx->initialized = false;
    return BAO_OK;
}

int bao_gt911_poll(bao_gt911_ctx_t *ctx, bao_touch_snapshot_t *out) {
    if (!ctx || !ctx->initialized || !out) {
        return BAO_ERR_INVAL;
    }
    memset(out, 0, sizeof(*out));

    uint32_t now = bao_millis();
    uint8_t status = 0u;
    int rc = bao_gt911_read_reg16(ctx, 0x814Eu, &status, 1u);
    if (rc != BAO_OK) {
        ctx->status_fault = true;
        return rc;
    }
    ctx->status_fault = false;

    /*
     * Evaluate capacitive Home key long-press BEFORE status & 0x80 ready gate
     * because a motionless hold stops emitting fresh frames (x4pro_ground_truth §7.3).
     */
    bool ready = (status & 0x80u) != 0u;
    out->buffer_ready = ready;

    if (ready) {
        bool home_now = (status & 0x10u) != 0u;
        out->home_down = home_now;
        if (home_now && !ctx->home_was_down) {
            ctx->home_was_down   = true;
            ctx->home_long_fired = false;
            ctx->home_down_at_ms = now;
        } else if (!home_now && ctx->home_was_down) {
            ctx->home_was_down = false;
            if (!ctx->home_long_fired && (uint32_t)(now - ctx->home_down_at_ms) < BAO_GT911_HOME_LONG_MS) {
                out->home_tap_event = true;
            }
            ctx->home_long_fired = false;
        }
    } else {
        out->home_down = ctx->home_was_down;
    }

    if (ctx->home_was_down && !ctx->home_long_fired &&
        (uint32_t)(now - ctx->home_down_at_ms) >= BAO_GT911_HOME_LONG_MS) {
        ctx->home_long_fired       = true;
        out->home_long_press_event = true;
    }

    if (!ready) {
        /* R1-M16: Signal "no new frame" explicitly so gesture tracking NEVER synthesizes a false lift! */
        return BAO_TOUCH_NO_NEW_FRAME;
    }

    uint8_t raw_n = status & 0x0Fu;
    out->raw_count = raw_n;
    uint8_t n = raw_n;
    if (n > BAO_GT911_MAX_CONTACTS) {
        n = BAO_GT911_MAX_CONTACTS;
    }
    if (n > 0u) {
        /* X4 Pro: gt911CoordsAtByte0=true -> read bounded snapshot at 0x8150 */
        uint8_t raw[BAO_GT911_MAX_CONTACTS * 8u];
        rc = bao_gt911_read_reg16(ctx, 0x8150u, raw, (size_t)n * 8u);
        if (rc != BAO_OK) {
            return rc;
        }
        for (uint8_t i = 0u; i < n; ++i) {
            const uint8_t *rec = &raw[i * 8u];
            uint16_t raw_x = (uint16_t)((uint16_t)rec[0] | ((uint16_t)rec[1] << 8));
            uint16_t raw_y = (uint16_t)((uint16_t)rec[2] | ((uint16_t)rec[3] << 8));
            uint16_t sz    = (uint16_t)((uint16_t)rec[4] | ((uint16_t)rec[5] << 8));

            /* Hardware-confirmed X4 Pro transform via M1 Kernel 4 (`gt911TransformKernel`) */
            uint16_t sx = raw_y;
            uint16_t sy = raw_x;
            if (sx > 799u) sx = 799u;
            if (sy > 479u) sy = 479u;
            uint32_t packed_xy  = bao_verified_gt911_transform((uint32_t)sx, (uint32_t)sy);
            out->points[i].x    = (uint16_t)(packed_xy & 0xFFFFu);
            out->points[i].y    = (uint16_t)((packed_xy >> 16) & 0xFFFFu);
            out->points[i].size = sz;
        }
        out->count = n;
    }

    /* Mandatory status clear to release INT */
    uint8_t zero = 0u;
    rc = bao_gt911_write_reg16(ctx, 0x814Eu, &zero, 1u);
    if (rc != BAO_OK) {
        ctx->status_fault = true;
    }
    return rc;
}

int bao_gt911_configure_int_wake(bao_gt911_ctx_t *ctx) {
    if (!ctx || !ctx->initialized) {
        return BAO_ERR_INVAL;
    }

    /* Read 185 bytes (0x8047..0x80FF) in <= 64-byte chunks */
    uint8_t cfg[185];
    for (size_t off = 0u; off < sizeof(cfg); off += 64u) {
        size_t chunk = sizeof(cfg) - off;
        if (chunk > 64u) {
            chunk = 64u;
        }
        int rc = bao_gt911_read_reg16(ctx, (uint16_t)(0x8047u + off), &cfg[off], chunk);
        if (rc != BAO_OK) {
            return rc;
        }
    }

    /* Verify existing 8-bit checksum: sum(0x8047..0x80FF) mod 256 == 0 */
    uint8_t sum = 0u;
    for (size_t i = 0u; i < sizeof(cfg); ++i) {
        sum = (uint8_t)(sum + cfg[i]);
    }
    if (sum != 0u) {
        return BAO_ERR_CRC;
    }

    uint8_t sw1 = cfg[0x804Du - 0x8047u];
    if ((sw1 & 0x03u) != 0x02u) {
        /* Patch Module_Switch1[1:0] = 0x02 (low-level hold), Config_Version = 0x00 */
        cfg[0x8047u - 0x8047u] = 0x00u;
        cfg[0x804Du - 0x8047u] = (uint8_t)((sw1 & 0xFCu) | 0x02u);

        uint8_t body_sum = 0u;
        for (size_t i = 0u; i < 184u; ++i) {
            body_sum = (uint8_t)(body_sum + cfg[i]);
        }
        uint8_t new_cksum = (uint8_t)(0u - body_sum);

        int rc;
        if ((rc = bao_gt911_write_reg16(ctx, 0x8047u, &cfg[0], 1u)) != BAO_OK) return rc;
        if ((rc = bao_gt911_write_reg16(ctx, 0x804Du, &cfg[0x804Du - 0x8047u], 1u)) != BAO_OK) return rc;
        /* Write checksum (0x80FF) + Config_Fresh=1 (0x8100) atomically */
        uint8_t tail[2] = { new_cksum, 0x01u };
        if ((rc = bao_gt911_write_reg16(ctx, 0x80FFu, tail, 2u)) != BAO_OK) return rc;

        /* Poll 0x8100 (Config_Fresh) every 10 ms up to 10 tries until cleared to 0 */
        bool applied = false;
        for (uint32_t t = 0u; t < 10u; ++t) {
            bao_delay_ms(10u);
            uint8_t fresh = 0xFFu;
            if (bao_gt911_read_reg16(ctx, 0x8100u, &fresh, 1u) == BAO_OK && fresh == 0x00u) {
                applied = true;
                break;
            }
        }
        if (!applied) {
            return BAO_ERR_TIMEOUT;
        }
        uint8_t verify = 0u;
        if ((rc = bao_gt911_read_reg16(ctx, 0x804Du, &verify, 1u)) != BAO_OK) return rc;
        if ((verify & 0x03u) != 0x02u) {
            return BAO_ERR_IO;
        }
    }

    /* Set PA1 (TOUCH_INT_N) to INPUT_PULLUP + arm INTCR3 active-LOW wake */
    bao_gpio_set_af(PIN_TOUCH_INT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_TOUCH_INT_N, false);
    bao_gpio_set_pullup(PIN_TOUCH_INT_N, true);
    bao_iox_intcr_config(BAO_INTCR_TOUCH_INT_N, PIN_TOUCH_INT_N, BAO_INTCR_MODE_LOW, true, true);
    bao_iox_intfr_clear(BAO_INTCR_TOUCH_INT_N);

    /* Clear 0x814E = 0x00 (up to 3 retries, 2 ms apart) */
    uint8_t zero = 0u;
    int rc = BAO_ERR_IO;
    for (uint32_t r = 0u; r < 3u; ++r) {
        rc = bao_gt911_write_reg16(ctx, 0x814Eu, &zero, 1u);
        if (rc == BAO_OK) {
            break;
        }
        bao_delay_ms(2u);
    }
    ctx->status_fault     = (rc != BAO_OK);
    ctx->int_wake_enabled = (rc == BAO_OK);
    return rc;
}

/* =========================================================================
 * 3. CellWise CW2017 Fuel Gauge (0x63) + PF4 CHG_STAT
 * ========================================================================= */

static int cw2017_read_regs(uint8_t reg, uint8_t *buf, size_t len) {
    return bao_i2c0_write_read(BAO_CW2017_ADDR, &reg, 1u, buf, len);
}

static int cw2017_write_reg(uint8_t reg, uint8_t val) {
    uint8_t pkt[2] = { reg, val };
    return bao_i2c0_write(BAO_CW2017_ADDR, pkt, 2u);
}

static bool cw2017_version_running(uint8_t ver) {
    return CW2017_VERSION_RUNNING(ver);
}

int bao_cw2017_init(bool *out_uploaded_profile) {
    if (out_uploaded_profile) {
        *out_uploaded_profile = false;
    }
    /* Configure Rev I BQ25185 open-drain inputs: PF4 (CHG_STAT1_N), PA5 (CHG_STAT2_N), PF5 (CW_ALRT_N) */
    bao_gpio_set_af(PIN_CHG_STAT1_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CHG_STAT1_N, false);
    bao_gpio_set_pullup(PIN_CHG_STAT1_N, false);

    bao_gpio_set_af(PIN_CHG_STAT2_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CHG_STAT2_N, false);
    bao_gpio_set_pullup(PIN_CHG_STAT2_N, false);

    bao_gpio_set_af(PIN_CW_ALRT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CW_ALRT_N, false);
    bao_gpio_set_pullup(PIN_CW_ALRT_N, false);

    uint8_t ver = 0u, mode = 0u, alert = 0u, soc = 0u;
    int rc;
    if ((rc = cw2017_read_regs(CW2017_REG_VERSION,     &ver,   1u)) != BAO_OK) return rc;
    if ((rc = cw2017_read_regs(CW2017_REG_MODE_CONFIG, &mode,  1u)) != BAO_OK) return rc;
    if ((rc = cw2017_read_regs(CW2017_REG_SOC_ALERT,   &alert, 1u)) != BAO_OK) return rc;
    if ((rc = cw2017_read_regs(CW2017_REG_SOC_INT,     &soc,   1u)) != BAO_OK) return rc;

    uint8_t cur_profile[BAO_CW2017_BATINFO_LEN];
    if ((rc = cw2017_read_regs(CW2017_REG_BATINFO, cur_profile, sizeof(cur_profile))) != BAO_OK) {
        return rc;
    }

    bool restart_req = false;
    if (((alert & CW2017_CONFIG_UPDATE_FLG) == 0u) ||
        (memcmp(cur_profile, BAO_CW2017_OEM_BATINFO, BAO_CW2017_BATINFO_LEN) != 0)) {
        uint8_t upload[1u + BAO_CW2017_BATINFO_LEN];
        upload[0] = CW2017_REG_BATINFO;
        memcpy(&upload[1], BAO_CW2017_OEM_BATINFO, BAO_CW2017_BATINFO_LEN);
        if ((rc = bao_i2c0_write(BAO_CW2017_ADDR, upload, sizeof(upload))) != BAO_OK) {
            return rc;
        }
        if ((rc = cw2017_write_reg(CW2017_REG_SOC_ALERT,
                                   (uint8_t)(alert | CW2017_CONFIG_UPDATE_FLG))) != BAO_OK) {
            return rc;
        }
        bao_delay_ms(20u);
        restart_req = true;
        if (out_uploaded_profile) {
            *out_uploaded_profile = true;
        }
    }

    if (restart_req || mode != CW2017_MODE_NORMAL || !cw2017_version_running(ver) || soc > 100u) {
        /* Unified CW2017 soft-reset (`common_cw2017_regs.h`): 0xF0 -> 20ms -> 0x30 -> 20ms -> 0x00 -> 20ms on 0x08 */
        if ((rc = cw2017_write_reg(CW2017_REG_MODE_CONFIG, CW2017_MODE_DEFAULT)) != BAO_OK) return rc;
        bao_delay_ms(20u);
        if ((rc = cw2017_write_reg(CW2017_REG_MODE_CONFIG, CW2017_MODE_RESTART)) != BAO_OK) return rc;
        bao_delay_ms(20u);
        if ((rc = cw2017_write_reg(CW2017_REG_MODE_CONFIG, CW2017_MODE_NORMAL))  != BAO_OK) return rc;
        bao_delay_ms(20u);

        bool ver_ok = false;
        for (uint32_t i = 0u; i < 50u; ++i) {
            if (cw2017_read_regs(CW2017_REG_VERSION, &ver, 1u) == BAO_OK && cw2017_version_running(ver)) {
                ver_ok = true;
                break;
            }
            bao_delay_ms(20u);
        }
        if (!ver_ok) {
            return BAO_ERR_TIMEOUT;
        }

        bool soc_ok = false;
        for (uint32_t i = 0u; i < 30u; ++i) {
            if (cw2017_read_regs(CW2017_REG_SOC_INT, &soc, 1u) == BAO_OK && soc <= 100u) {
                soc_ok = true;
                break;
            }
            bao_delay_ms(100u);
        }
        if (!soc_ok) {
            return BAO_ERR_TIMEOUT;
        }
    }
    return BAO_OK;
}

bao_chg_state_t bao_charger_read_state(void) {
    bool s1_low = !bao_gpio_read(PIN_CHG_STAT1_N);
    bool s2_low = !bao_gpio_read(PIN_CHG_STAT2_N);
    if (s1_low && !s2_low) {
        return BAO_CHG_STATE_CHARGING;
    }
    if (!s1_low && s2_low) {
        return BAO_CHG_STATE_DONE;
    }
    if (s1_low && s2_low) {
        return BAO_CHG_STATE_FAULT;
    }
    return BAO_CHG_STATE_IDLE;
}

bool bao_charger_is_charging(void) {
    return bao_charger_read_state() == BAO_CHG_STATE_CHARGING;
}

int bao_cw2017_read(bao_battery_status_t *out) {
    if (!out) {
        return BAO_ERR_INVAL;
    }
    uint8_t regs[5] = {0}; /* 0x00..0x04: VERSION, rsvd, VCELL_H, VCELL_L, SOC_INT */
    int rc = cw2017_read_regs(CW2017_REG_VERSION, regs, sizeof(regs));
    if (rc != BAO_OK) {
        return rc;
    }
    uint16_t raw14 = (uint16_t)(((uint16_t)(regs[CW2017_REG_VCELL_H] & 0x3Fu) << 8) |
                                (uint16_t)regs[CW2017_REG_VCELL_L]);
    out->version   = regs[CW2017_REG_VERSION];
    out->raw14     = raw14;
    out->vcell_mv  = bao_cw2017_raw14_to_mv(raw14);
    out->soc_pct   = regs[CW2017_REG_SOC_INT];
    out->chg_state = bao_charger_read_state();
    out->charging  = (out->chg_state == BAO_CHG_STATE_CHARGING);
    return BAO_OK;
}

/* =========================================================================
 * 4. BCD Helpers, Legacy BM8563 (0x51, unpopulated on Rev G) & Internal 32.768 kHz AO-RTC (Y2)
 * ========================================================================= */

uint8_t bao_bcd_to_dec(uint8_t bcd) {
    return (uint8_t)(((bcd >> 4) * 10u) + (bcd & 0x0Fu));
}

uint8_t bao_dec_to_bcd(uint8_t dec) {
    return (uint8_t)(((dec / 10u) << 4) | (dec % 10u));
}

int bao_bm8563_init(void) {
#if !BAO_BOARD_HAS_EXT_PCF8563
    /* Rev G P14: External PCF8563BS (0x51) + Y_RTC + D_WAKE_AO removed on Board 1.
     * Never probe 0x51 on I2C0; use Baochip-1x internal 32.768 kHz AO-RTC on Y2! */
    return BAO_ERR_UNSUPPORTED;
#else
    uint8_t reg0 = 0u, dummy = 0u;
    int rc = BAO_ERR_NACK;
    for (uint32_t attempt = 0u; attempt < 3u; ++attempt) {
        rc = bao_i2c0_write_read(BAO_BM8563_ADDR, &reg0, 1u, &dummy, 1u);
        if (rc == BAO_OK) {
            break;
        }
        bao_delay_ms(10u);
    }
    if (rc != BAO_OK) {
        return rc;
    }
    /* Disable 32.768 kHz CLKOUT pin (0x0D = 0x00) to save standby current */
    uint8_t clkout_off[2] = { 0x0Du, 0x00u };
    return bao_i2c0_write(BAO_BM8563_ADDR, clkout_off, sizeof(clkout_off));
#endif
}

int bao_bm8563_get_time(bao_datetime_t *out, bool *out_vl_invalid) {
#if !BAO_BOARD_HAS_EXT_PCF8563
    (void)out;
    (void)out_vl_invalid;
    return BAO_ERR_UNSUPPORTED;
#else
    if (!out) {
        return BAO_ERR_INVAL;
    }
    uint8_t reg = 0x02u;
    uint8_t raw[7] = {0};
    int rc = bao_i2c0_write_read(BAO_BM8563_ADDR, &reg, 1u, raw, sizeof(raw));
    if (rc != BAO_OK) {
        return rc;
    }
    bool vl = (raw[0] & 0x80u) != 0u;
    if (out_vl_invalid) {
        *out_vl_invalid = vl;
    }
    out->second  = bao_bcd_to_dec((uint8_t)(raw[0] & 0x7Fu));
    out->minute  = bao_bcd_to_dec((uint8_t)(raw[1] & 0x7Fu));
    out->hour    = bao_bcd_to_dec((uint8_t)(raw[2] & 0x3Fu));
    out->day     = bao_bcd_to_dec((uint8_t)(raw[3] & 0x3Fu));
    out->weekday = (uint8_t)(raw[4] & 0x07u);
    out->month   = bao_bcd_to_dec((uint8_t)(raw[5] & 0x1Fu));
    uint16_t base_year = ((raw[5] & 0x80u) != 0u) ? 1900u : 2000u;
    out->year    = (uint16_t)(base_year + bao_bcd_to_dec(raw[6]));
    return vl ? BAO_ERR_IO : BAO_OK;
#endif
}

int bao_bm8563_set_time(const bao_datetime_t *dt) {
#if !BAO_BOARD_HAS_EXT_PCF8563
    (void)dt;
    return BAO_ERR_UNSUPPORTED;
#else
    if (!dt || dt->year < 1900u || dt->year > 2099u || dt->month < 1u || dt->month > 12u ||
        dt->day < 1u || dt->day > 31u || dt->hour > 23u || dt->minute > 59u || dt->second > 59u) {
        return BAO_ERR_INVAL;
    }
    uint8_t century = (dt->year < 2000u) ? 0x80u : 0x00u;
    uint8_t yy      = (uint8_t)((dt->year >= 2000u) ? (dt->year - 2000u) : (dt->year - 1900u));

    /* Writing reg 0x02 with bit 7 = 0 clears VL flag */
    uint8_t pkt[8] = {
        0x02u,
        (uint8_t)(bao_dec_to_bcd(dt->second) & 0x7Fu),
        bao_dec_to_bcd(dt->minute),
        bao_dec_to_bcd(dt->hour),
        bao_dec_to_bcd(dt->day),
        (uint8_t)(dt->weekday & 0x07u),
        (uint8_t)(century | bao_dec_to_bcd(dt->month)),
        bao_dec_to_bcd(yy)
    };
    return bao_i2c0_write(BAO_BM8563_ADDR, pkt, sizeof(pkt));
#endif
}

void bao_int_rtc_init_32k_xtal(void) {
    /* Rev G P14 primary RTC: select external 32.768 kHz XTAL Y2 (balls B3/B4) +
     * 14-bit FD=0x3FFF -> exact 1.0000 Hz tick in AO domain */
    bao_mmio_write32(BAO_AON_CLK32K_SEL, 1u);
    bao_mmio_write32(BAO_AON_CLK1HZ_FD, BAO_RTC_CLK1HZ_FD_32K);
    bao_mmio_write32(BAO_RTC_CR, 1u);
}

void bao_int_rtc_set_epoch(uint32_t epoch_sec) {
    bao_mmio_write32(BAO_RTC_LR, epoch_sec);
}

uint32_t bao_int_rtc_get_epoch(void) {
    return bao_mmio_read32(BAO_RTC_DR);
}

void bao_int_rtc_set_alarm(uint32_t match_epoch_sec) {
    bao_mmio_write32(BAO_RTC_ICR, 1u);
    bao_mmio_write32(BAO_RTC_MR, match_epoch_sec);
    bao_mmio_write32(BAO_RTC_IMSC, 1u);
}

void bao_int_rtc_clear_alarm(void) {
    bao_mmio_write32(BAO_RTC_IMSC, 0u);
    bao_mmio_write32(BAO_RTC_ICR, 1u);
}
