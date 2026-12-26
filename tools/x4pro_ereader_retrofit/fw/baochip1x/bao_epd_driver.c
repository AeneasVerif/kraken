/*
 * bao_epd_driver.c — Baochip-1x EPD Bus, XteinkDetect, SSD1677/UC8179/UC8279 Drivers
 */

#include "bao_epd_driver.h"

#define EPD_DMA_CHUNK_MAX 4096u

/* =========================================================================
 * Built-in Compact Grayscale LUTs (SSD1677 105+5B, UC8179 5x42B, UC8279 5x49B)
 * ========================================================================= */
static const uint8_t k_ssd1677_gray_lut[105] = {
    /* 50B VS + 50B TP/RP + 5B frame rate (factory absolute 4-level profile) */
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x40, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x04, 0x04, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x22, 0x22, 0x22, 0x22, 0x22
};
static const uint8_t k_ssd1677_gray_vgh      = 0x17u;
static const uint8_t k_ssd1677_gray_vsh[3]   = { 0x41u, 0xA8u, 0x32u };
static const uint8_t k_ssd1677_gray_vcom     = 0x30u;

static const uint8_t k_uc8179_gray_lut[5][42] = {
    { 0x00, 0x08, 0x08, 0x00, 0x00, 0x01 }, /* 0x20 LUTC  */
    { 0x00, 0x08, 0x08, 0x00, 0x00, 0x01 }, /* 0x21 LUTWW */
    { 0x40, 0x08, 0x08, 0x00, 0x00, 0x01 }, /* 0x22 LUTKW */
    { 0x80, 0x06, 0x06, 0x00, 0x00, 0x01 }, /* 0x23 LUTWK (shortened dark gray) */
    { 0x00, 0x08, 0x08, 0x00, 0x00, 0x01 }  /* 0x24 LUTKK */
};

static const uint8_t k_uc8279_aa_lut[5][49] = {
    { 0x00, 0x0A, 0x0A, 0x00, 0x00, 0x01 }, /* 0x20 LUTC  (49B) */
    { 0x00, 0x0A, 0x0A, 0x00, 0x00, 0x01 }, /* 0x21 LUTWW (49B) */
    { 0x40, 0x0A, 0x0A, 0x00, 0x00, 0x01 }, /* 0x22 LUTKW (49B) */
    { 0x80, 0x07, 0x07, 0x00, 0x00, 0x01 }, /* 0x23 LUTWK (49B) */
    { 0x00, 0x0A, 0x0A, 0x00, 0x00, 0x01 }  /* 0x24 LUTKK (49B) */
};

/* =========================================================================
 * 1. PF5 (EPD_BUS_SEL_BAO) Bus Arbiter with TTIHP27a UART0 Handshake
 * ========================================================================= */

static void epd_pins_to_spim2(void) {
    /* Disconnect BIO override on PC0..PC3 (BIO16..19) */
    bao_gpio_set_biosel(PIN_BAO_EPD_SCLK, false);
    bao_gpio_set_biosel(PIN_BAO_EPD_MOSI, false);
    bao_gpio_set_biosel(PIN_BAO_EPD_MISO, false);
    bao_gpio_set_biosel(PIN_BAO_EPD_CS_N, false);

    bao_gpio_set_af(PIN_BAO_EPD_SCLK, BAO_IOX_AF2);
    bao_gpio_set_af(PIN_BAO_EPD_MOSI, BAO_IOX_AF2);
    bao_gpio_set_af(PIN_BAO_EPD_MISO, BAO_IOX_AF2);
    bao_gpio_set_af(PIN_BAO_EPD_CS_N, BAO_IOX_AF2);

    bao_gpio_set_af(PIN_BAO_EPD_DC_N,  BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BAO_EPD_DC_N, true);
    bao_gpio_write(PIN_BAO_EPD_DC_N,   true);

    bao_gpio_set_af(PIN_BAO_EPD_RST_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BAO_EPD_RST_N, true);
    bao_gpio_write(PIN_BAO_EPD_RST_N,   true);

    bao_gpio_set_af(PIN_EPD_BUSY, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_EPD_BUSY, false);
    bao_gpio_set_pullup(PIN_EPD_BUSY, false);
}

int bao_epd_arbiter_acquire(bao_epd_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (ctx->bus_owned) {
        return BAO_OK;
    }

    /* Standalone BaoInk-X4P Rev K K5: enable U_PERIPH_SW (PA2 active-HIGH TPS22919DCKR, GPIOPU=0)
     * and take SPIM2 directly. NEVER touches PF5 (CW_ALRT_N), PA5 (CHG_STAT2_N), or PA6 (NC_PA6)! */
    bao_power_set_rail_tps22919(PIN_PERIPH_PWR_EN, true);
    bao_delay_us(10u);

    epd_pins_to_spim2();
    ctx->bus_owned = true;
    return BAO_OK;
}

void bao_epd_park_pins_zero_backfeed(void) {
    /*
     * Closes R1-M01:
     *   Whenever releasing SPIM2 arbiter or powering off `VDD_3V3_PERIPH` (PA2 = 0),
     *   park `EPD_CS_N`, `SCLK`, `MOSI`, `DC_N`, `RST_N` strictly LOW (0 V) with
     *   `GPIOPU = 0`, and float `MISO` / `BUSY` with `GPIOPU = 0` so ZERO current
     *   back-feeds into the unpowered EPD panel controller!
     */
    const bao_pin_t out_low_pins[5] = {
        PIN_BAO_EPD_SCLK, PIN_BAO_EPD_MOSI, PIN_BAO_EPD_CS_N,
        PIN_BAO_EPD_DC_N, PIN_BAO_EPD_RST_N
    };
    for (size_t i = 0u; i < 5u; ++i) {
        bao_gpio_set_biosel(out_low_pins[i], false);
        bao_gpio_set_af(out_low_pins[i], BAO_IOX_AF0);
        bao_gpio_set_pullup(out_low_pins[i], false);
        bao_gpio_write(out_low_pins[i], false);
        bao_gpio_set_dir(out_low_pins[i], true);
    }

    bao_gpio_set_biosel(PIN_BAO_EPD_MISO, false);
    bao_gpio_set_af(PIN_BAO_EPD_MISO, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BAO_EPD_MISO, false);
    bao_gpio_set_pullup(PIN_BAO_EPD_MISO, false);

    bao_gpio_set_af(PIN_EPD_BUSY, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_EPD_BUSY, false);
    bao_gpio_set_pullup(PIN_EPD_BUSY, false);
}

int bao_epd_arbiter_release(bao_epd_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (!ctx->bus_owned) {
        bao_epd_park_pins_zero_backfeed();
        return BAO_OK;
    }
    if (ctx->async_busy) {
        (void)bao_epd_spi_async_wait(ctx);
    }

    /* R1-M01: Park EPD_CS_N & SPIM2 pins LOW (0 V) with GPIOPU=0 (zero back-feed!) */
    bao_epd_park_pins_zero_backfeed();
    bao_delay_us(10u);

    ctx->bus_owned = false;
    return BAO_OK;
}

/* =========================================================================
 * 2. XteinkDetect: 2-Pass ~500 kHz Half-Duplex BIO16/17 (PC0/PC1) Probe
 * ========================================================================= */

static bool bytes_all_equal(const uint8_t *buf, size_t len) {
    for (size_t i = 1u; i < len; ++i) {
        if (buf[i] != buf[0]) {
            return false;
        }
    }
    return true;
}

static bool is_stock_lut_ver(uint8_t v) {
    switch (v) {
        case 0x01u:
        case 0x40u:
        case 0x02u:
        case 0x03u:
        case 0x41u:
        case 0x42u:
        case 0x67u:
        case 0x68u:
        case 0x69u:
            return true;
        default:
            return false;
    }
}

static bao_epd_controller_t dispatch_uc_lut_ver(uint8_t lut_ver) {
    switch (lut_ver) {
        case 0x02u:
        case 0x03u:
        case 0x41u:
        case 0x42u:
        case 0x67u:
        case 0x68u:
        case 0x69u:
            return BAO_EPD_CTRL_UC8279;
        case 0x01u:
        case 0x40u:
        default:
            return BAO_EPD_CTRL_UC8179;
    }
}

static void epd_probe_pins_begin(void) {
    /* Configure PC0 (BIO16 SCLK), PC1 (BIO17 SDA), PC3 (CS#), PC4 (DC#), PC14 (RST#) */
    bao_gpio_set_biosel(PIN_BAO_EPD_SCLK, false);
    bao_gpio_set_biosel(PIN_BAO_EPD_MOSI, false);
    bao_gpio_set_biosel(PIN_BAO_EPD_CS_N, false);

    bao_gpio_set_af(PIN_BAO_EPD_SCLK,  BAO_IOX_AF0);
    bao_gpio_set_af(PIN_BAO_EPD_MOSI,  BAO_IOX_AF0);
    bao_gpio_set_af(PIN_BAO_EPD_CS_N,  BAO_IOX_AF0);
    bao_gpio_set_af(PIN_BAO_EPD_DC_N,  BAO_IOX_AF0);
    bao_gpio_set_af(PIN_BAO_EPD_RST_N, BAO_IOX_AF0);

    bao_gpio_set_dir(PIN_BAO_EPD_SCLK,  true);
    bao_gpio_set_dir(PIN_BAO_EPD_MOSI,  true);
    bao_gpio_set_dir(PIN_BAO_EPD_CS_N,  true);
    bao_gpio_set_dir(PIN_BAO_EPD_DC_N,  true);
    bao_gpio_set_dir(PIN_BAO_EPD_RST_N, true);

    bao_gpio_write(PIN_BAO_EPD_SCLK,  false);
    bao_gpio_write(PIN_BAO_EPD_MOSI,  false);
    bao_gpio_write(PIN_BAO_EPD_CS_N,  true);
    bao_gpio_write(PIN_BAO_EPD_DC_N,  true);
    bao_gpio_write(PIN_BAO_EPD_RST_N, true);
}

static void epd_probe_pins_release(void) {
    /* R1-M01: Never leave GPIOPU=1 on EPD_CS_N; park pins INPUT w/ GPIOPU=0 before SPIM2 handover */
    bao_gpio_set_dir(PIN_BAO_EPD_CS_N,  false);
    bao_gpio_set_pullup(PIN_BAO_EPD_CS_N, false);

    bao_gpio_set_dir(PIN_BAO_EPD_SCLK,  false);
    bao_gpio_set_pullup(PIN_BAO_EPD_SCLK, false);
    bao_gpio_set_dir(PIN_BAO_EPD_MOSI,  false);
    bao_gpio_set_pullup(PIN_BAO_EPD_MOSI, false);
    bao_gpio_set_dir(PIN_BAO_EPD_DC_N,  false);
    bao_gpio_set_pullup(PIN_BAO_EPD_DC_N, false);
    bao_gpio_set_dir(PIN_BAO_EPD_RST_N, false);
    bao_gpio_set_pullup(PIN_BAO_EPD_RST_N, false);
}

/*
 * Half-duplex ~500 kHz (1 us half-period) bit-banged command + SDA readback
 * on PC0 (BIO16 SCLK) / PC1 (BIO17 SDA), verbatim to XteinkDetect.cpp.
 */
static void epd_probe_cmd_read(uint8_t cmd, uint8_t *out, size_t len) {
    bao_gpio_set_dir(PIN_BAO_EPD_MOSI, true);
    bao_gpio_write(PIN_BAO_EPD_SCLK, false);
    bao_gpio_write(PIN_BAO_EPD_DC_N, false);
    bao_gpio_write(PIN_BAO_EPD_CS_N, false);
    bao_delay_us(1u);

    /* Shift 8-bit command MSB-first */
    for (int bit = 7; bit >= 0; --bit) {
        bao_gpio_write(PIN_BAO_EPD_MOSI, ((cmd >> bit) & 1u) != 0u);
        bao_delay_us(1u);
        bao_gpio_write(PIN_BAO_EPD_SCLK, true);
        bao_delay_us(1u);
        bao_gpio_write(PIN_BAO_EPD_SCLK, false);
    }

    /* Switch PC1 (BIO17 SDA) to INPUT_PULLUP with DC=HIGH and sample while SCLK=LOW */
    bao_gpio_write(PIN_BAO_EPD_DC_N, true);
    bao_gpio_set_dir(PIN_BAO_EPD_MOSI, false);
    bao_gpio_set_pullup(PIN_BAO_EPD_MOSI, true);
    bao_delay_us(1u);

    for (size_t i = 0u; i < len; ++i) {
        uint8_t b = 0u;
        for (int bit = 7; bit >= 0; --bit) {
            if (bao_gpio_read(PIN_BAO_EPD_MOSI)) {
                b |= (uint8_t)(1u << bit);
            }
            bao_gpio_write(PIN_BAO_EPD_SCLK, true);
            bao_delay_us(1u);
            bao_gpio_write(PIN_BAO_EPD_SCLK, false);
            bao_delay_us(1u);
        }
        out[i] = b;
    }

    bao_gpio_write(PIN_BAO_EPD_CS_N, true);
    bao_gpio_set_dir(PIN_BAO_EPD_MOSI, true);
}

static void epd_probe_reset(uint32_t low_ms) {
    bao_gpio_write(PIN_BAO_EPD_RST_N, true);
    bao_delay_ms(2u);
    bao_gpio_write(PIN_BAO_EPD_RST_N, false);
    bao_delay_ms(low_ms);
    bao_gpio_write(PIN_BAO_EPD_RST_N, true);
    bao_delay_ms(30u);
}

int bao_epd_detect_controller(bao_epd_detect_info_t *out_info) {
    if (!out_info) {
        return BAO_ERR_INVAL;
    }
    memset(out_info, 0, sizeof(*out_info));
    out_info->controller = BAO_EPD_CTRL_SSD1677;

    epd_probe_pins_begin();

    /* Pass 1: fast 1 ms reset pulse -> FLG (0x71) + 5B VER (0x70) */
    uint8_t flg1 = 0u, flg2 = 0u;
    uint8_t ver1[5] = {0}, ver2[5] = {0};

    epd_probe_reset(1u);
    epd_probe_cmd_read(0x71u, &flg1, 1u);
    epd_probe_cmd_read(0x70u, ver1, 5u);

    bao_delay_ms(2u);

    bool flg1_driven = (flg1 != 0x00u) && (flg1 != 0xFFu) && ((flg1 & 0x01u) == 0x01u);
    bool p1_uc_sig   = flg1_driven && !bytes_all_equal(ver1, 5u);
    bool p1_stock_id = (ver1[0] == 0x00u) && (ver1[1] == 0x00u) && is_stock_lut_ver(ver1[2]);

    /* Pass 2: 50 ms reset if Pass 1 hinted UC81xx/stock ID, else 1 ms */
    epd_probe_reset((p1_uc_sig || p1_stock_id) ? 50u : 1u);
    epd_probe_cmd_read(0x71u, &flg2, 1u);
    epd_probe_cmd_read(0x70u, ver2, 5u);

    out_info->flg_pass1 = flg1;
    out_info->flg_pass2 = flg2;
    memcpy(out_info->ver, ver2, 5u);
    out_info->lut_ver = ver2[2];

    bool flg2_driven = (flg2 != 0x00u) && (flg2 != 0xFFu) && ((flg2 & 0x01u) == 0x01u);
    bool ver_match   = (memcmp(ver1, ver2, 5u) == 0);
    bool ver_nonuni  = !bytes_all_equal(ver2, 5u);
    bool stock_match = ver_match && (ver2[0] == 0x00u) && (ver2[1] == 0x00u) &&
                       is_stock_lut_ver(ver2[2]);

    /* Criterion 1: Standard UC81xx signature */
    if (flg1_driven && flg2_driven && ver_nonuni && ver_match) {
        out_info->confirmed_uc = true;
        out_info->controller   = dispatch_uc_lut_ver(ver2[2]);
    }
    /* Criterion 2: Stock-ID match (no FLG required) */
    else if (stock_match) {
        out_info->confirmed_uc = true;
        out_info->controller   = dispatch_uc_lut_ver(ver2[2]);
    }
    /* Criterion 3: Blank-VER fallback (VER == FF..FF + flgDriven -> 49B RMTP 0xA2) */
    else if (flg1_driven && flg2_driven && ver_match && ver2[0] == 0xFFu && !ver_nonuni) {
        uint8_t rmtp1[49] = {0};
        uint8_t rmtp2[49] = {0};
        epd_probe_cmd_read(0xA2u, rmtp1, 49u);
        const uint8_t *mtp1 = &rmtp1[1]; /* Byte 0 is dummy byte */
        bool confirmed = (mtp1[0] == 0xA5u);
        if (!confirmed && !bytes_all_equal(mtp1, 48u)) {
            epd_probe_cmd_read(0xA2u, rmtp2, 49u);
            if (memcmp(mtp1, &rmtp2[1], 48u) == 0) {
                confirmed = true;
            }
        }
        if (confirmed) {
            out_info->confirmed_uc       = true;
            out_info->used_rmtp_fallback = true;
            out_info->controller         = BAO_EPD_CTRL_UC8279;
        }
    }
    /* Criterion 4: Otherwise keep SSD1677 primary default */

    epd_probe_pins_release();
    return BAO_OK;
}

/* =========================================================================
 * 3. SPIM2 uDMA Driver (<= 25 MHz, EOT(evt=0) Anti-Tamper, IFRAM Bounce)
 * ========================================================================= */

int bao_epd_bus_init(bao_epd_ctx_t *ctx, uint32_t spi_hz) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (spi_hz == 0u) {
        spi_hz = BAO_EPD_DEFAULT_SPI_HZ;
    }
    ctx->spi_clkdiv = bao_spi_calc_clkdiv(spi_hz);
    ctx->active_buf = 0u;
    ctx->async_busy = false;

    /* Enable UDMA SPIM2 clock gate (bit 6) */
    uint32_t cg = bao_mmio_read32(BAO_UDMA_CTRL_CG);
    bao_mmio_write32(BAO_UDMA_CTRL_CG, cg | BAO_UDMA_CG_SPIM2);

    /* Clear any stale SPIM2 channel state */
    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_CMD_CFG, BAO_UDMA_CFG_CLR);
    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_TX_CFG,  BAO_UDMA_CFG_CLR);
    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_RX_CFG,  BAO_UDMA_CFG_CLR);

    epd_pins_to_spim2();
    return BAO_OK;
}

static int spim2_launch_ifram_tx(bao_epd_ctx_t *ctx, uint32_t tx_phys, size_t len, bool cs_keep) {
    if (len == 0u || len > EPD_DMA_CHUNK_MAX) {
        return BAO_ERR_INVAL;
    }
    if (!bao_addr_is_safe_dma(BAO_DMA_EPD_CMD_ADDR, 16u) ||
        !bao_addr_is_safe_dma(tx_phys, (uint32_t)len)) {
        return BAO_ERR_DMA_UNSAFE;
    }

    uint32_t *cmd = (uint32_t *)bao_ifram_ptr(BAO_DMA_EPD_CMD_ADDR);
    cmd[0] = BAO_SPI_CMD_CFG(0u, 0u, ctx->spi_clkdiv); /* Mode 0, <= 25 MHz */
    cmd[1] = BAO_SPI_CMD_SOT(0u);                       /* CSN0 = PC3 */
    cmd[2] = BAO_SPI_CMD_TX_DATA(0u, 0u, 8u, (uint32_t)len);
    cmd[3] = BAO_SPI_CMD_EOT(cs_keep ? 1u : 0u);        /* evt=0 MANDATORY! */

    bao_fence();

    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_TX_SADDR, tx_phys);
    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_TX_SIZE,  (uint32_t)len);
    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_TX_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_8);

    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_CMD_SADDR, BAO_DMA_EPD_CMD_ADDR);
    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_CMD_SIZE,  16u);
    bao_mmio_write32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_CMD_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_32);

    ctx->async_busy = true;
    return BAO_OK;
}

__attribute__((noinline))
bool bao_epd_spi_async_done(bao_epd_ctx_t *ctx) {
    if (!ctx || !ctx->async_busy) {
        return true;
    }
    uint32_t cmd_rem = bao_mmio_read32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_CMD_SIZE);
    uint32_t tx_rem  = bao_mmio_read32(BAO_UDMA_SPIM2_BASE + BAO_UDMA_TX_SIZE);
    if (cmd_rem == 0u && tx_rem == 0u) {
        bao_fence();
        ctx->async_busy = false;
        return true;
    }
    return false;
}

__attribute__((noinline))
int bao_epd_spi_async_wait(bao_epd_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    uint32_t guard = 1000000u;
    while (!bao_epd_spi_async_done(ctx)) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
    }
    return BAO_OK;
}

int bao_epd_spi_write_async(bao_epd_ctx_t *ctx, const uint8_t *data, size_t len, bool cs_keep) {
    if (!ctx || !data || len == 0u || len > EPD_DMA_CHUNK_MAX) {
        return BAO_ERR_INVAL;
    }
    /* Double-buffer into IFRAM0 so caller can stage next chunk while DMA runs */
    uint32_t dst_phys = (ctx->active_buf == 0u) ? BAO_DMA_EPD_TX_BUF0 : BAO_DMA_EPD_TX_BUF1;
    memcpy(bao_ifram_ptr(dst_phys), data, len);

    int rc = bao_epd_spi_async_wait(ctx);
    if (rc != BAO_OK) {
        return rc;
    }
    ctx->active_buf ^= 1u;
    return spim2_launch_ifram_tx(ctx, dst_phys, len, cs_keep);
}

int bao_epd_spi_write_sync(bao_epd_ctx_t *ctx, const uint8_t *data, size_t len, bool cs_keep) {
    if (!ctx || !data || len == 0u) {
        return BAO_ERR_INVAL;
    }
    size_t off = 0u;
    while (off < len) {
        size_t chunk = len - off;
        if (chunk > EPD_DMA_CHUNK_MAX) {
            chunk = EPD_DMA_CHUNK_MAX;
        }
        bool keep = cs_keep || ((off + chunk) < len);
        int rc = bao_epd_spi_write_async(ctx, data + off, chunk, keep);
        if (rc != BAO_OK) {
            return rc;
        }
        off += chunk;
    }
    return bao_epd_spi_async_wait(ctx);
}

int bao_epd_send_cmd(bao_epd_ctx_t *ctx, uint8_t cmd) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    int rc = bao_epd_spi_async_wait(ctx);
    if (rc != BAO_OK) {
        return rc;
    }
    bao_gpio_write(PIN_BAO_EPD_DC_N, false);
    rc = bao_epd_spi_write_sync(ctx, &cmd, 1u, false);
    bao_gpio_write(PIN_BAO_EPD_DC_N, true);
    return rc;
}

int bao_epd_send_cmd_data(bao_epd_ctx_t *ctx, uint8_t cmd, const uint8_t *data, size_t len) {
    int rc = bao_epd_send_cmd(ctx, cmd);
    if (rc != BAO_OK || !data || len == 0u) {
        return rc;
    }
    bao_gpio_write(PIN_BAO_EPD_DC_N, true);
    return bao_epd_spi_write_sync(ctx, data, len, false);
}

void bao_epd_hw_reset(uint32_t extra_settle_ms) {
    bao_gpio_write(PIN_BAO_EPD_RST_N, true);
    bao_delay_ms(10u);
    bao_gpio_write(PIN_BAO_EPD_RST_N, false);
    bao_delay_ms(10u);
    bao_gpio_write(PIN_BAO_EPD_RST_N, true);
    bao_delay_ms(10u);
    if (extra_settle_ms > 0u) {
        bao_delay_ms(extra_settle_ms);
    }
}

/* =========================================================================
 * 4. INTCR0 (PC15) Dual-Polarity EPD_BUSY Wait (SsdIdleLow & UcIdleHigh)
 * ========================================================================= */

static bool epd_busy_is_idle(bao_epd_busy_polarity_t pol) {
    bool level = bao_gpio_read(PIN_EPD_BUSY);
    return (pol == BAO_EPD_BUSY_SSD_IDLE_LOW) ? (!level) : level;
}

int bao_epd_wait_busy(bao_epd_ctx_t *ctx, uint32_t timeout_ms) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    /* R3-HIGH-02: NEVER permit infinite wait (timeout_ms == 0 clamped to 5000 ms!) */
    if (timeout_ms == 0u) {
        timeout_ms = BAO_EPD_DEFAULT_BUSY_TMO_MS;
    }

    /* Arm INTCR0 on PC15 for the idle edge (FALLING for SSD1677, RISING for UC81xx) */
    uint32_t mode = (ctx->busy_pol == BAO_EPD_BUSY_SSD_IDLE_LOW)
                        ? BAO_INTCR_MODE_FALL
                        : BAO_INTCR_MODE_RISE;
    bao_iox_intcr_config(BAO_INTCR_EPD_BUSY, PIN_EPD_BUSY, mode, true, false);
    bao_iox_intfr_clear(BAO_INTCR_EPD_BUSY);

    /* UC8179/UC8279 require 1 ms settle before sampling BUSY_N */
    if (ctx->busy_pol == BAO_EPD_BUSY_UC_IDLE_HIGH) {
        bao_delay_ms(1u);
    }

    uint32_t start = bao_millis();
    uint32_t polls = 0u;
    while (!epd_busy_is_idle(ctx->busy_pol)) {
        if (bao_iox_intfr_pending(BAO_INTCR_EPD_BUSY)) {
            bao_iox_intfr_clear(BAO_INTCR_EPD_BUSY);
            if (epd_busy_is_idle(ctx->busy_pol)) {
                break;
            }
        }
        bao_delay_ms(1u);
        polls++;
        if ((polls % BAO_EPD_WDT_PET_INTERVAL_MS) == 0u) {
            /* Pet CMSDK WDT during legitimate multi-second waveforms while bounded timeout holds */
            bao_wdt_pet();
        }
        if ((uint32_t)(bao_millis() - start) >= timeout_ms || polls >= timeout_ms) {
            return BAO_ERR_TIMEOUT;
        }
    }
    bao_iox_intfr_clear(BAO_INTCR_EPD_BUSY);
    return BAO_OK;
}

/* =========================================================================
 * 5. Plane Streaming Helpers (SSD1677 48KB, UC8179 60KB flip+pad, UC8279 +120)
 * ========================================================================= */

static int epd_stream_uc_plane(bao_epd_ctx_t *ctx, uint8_t cmd,
                               const uint8_t *fb, bool invert_bits,
                               bool fill_white_only) {
    /* Hold CS low across command? FreeInk sends cmd separately then streams plane in 1 burst */
    int rc = bao_epd_send_cmd(ctx, cmd);
    if (rc != BAO_OK) {
        return rc;
    }
    bao_gpio_write(PIN_BAO_EPD_DC_N, true);

    uint8_t row_buf[BAO_EPD_ROW_BYTES];
    uint8_t pad_chunk[BAO_EPD_ROW_BYTES * 10u]; /* 10 rows = 1000 B */
    memset(pad_chunk, 0xFFu, sizeof(pad_chunk));

    if (fill_white_only) {
        for (uint32_t blk = 0u; blk < 60u; ++blk) {
            bool keep = (blk + 1u) < 60u;
            rc = bao_epd_spi_write_async(ctx, pad_chunk, sizeof(pad_chunk), keep);
            if (rc != BAO_OK) {
                return rc;
            }
        }
        return bao_epd_spi_async_wait(ctx);
    }

    if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        /* UC8179: 480 visible rows bottom-up (y=479..0), then 120 rows of 0xFF */
        for (int y = (int)BAO_EPD_HEIGHT - 1; y >= 0; --y) {
            const uint8_t *src = fb + ((size_t)y * BAO_EPD_ROW_BYTES);
            if (invert_bits) {
                for (size_t i = 0u; i < BAO_EPD_ROW_BYTES; ++i) {
                    row_buf[i] = (uint8_t)(~src[i]);
                }
                rc = bao_epd_spi_write_async(ctx, row_buf, BAO_EPD_ROW_BYTES, true);
            } else {
                rc = bao_epd_spi_write_async(ctx, src, BAO_EPD_ROW_BYTES, true);
            }
            if (rc != BAO_OK) {
                return rc;
            }
        }
        for (uint32_t blk = 0u; blk < 12u; ++blk) { /* 12 * 10 rows = 120 pad rows */
            bool keep = (blk + 1u) < 12u;
            rc = bao_epd_spi_write_async(ctx, pad_chunk, sizeof(pad_chunk), keep);
            if (rc != BAO_OK) {
                return rc;
            }
        }
        return bao_epd_spi_async_wait(ctx);
    }

    /* UC8279: 120 leading 0xFF pad rows (+120 gate offset!), then 480 forward rows y=0..479 */
    for (uint32_t blk = 0u; blk < 12u; ++blk) {
        rc = bao_epd_spi_write_async(ctx, pad_chunk, sizeof(pad_chunk), true);
        if (rc != BAO_OK) {
            return rc;
        }
    }
    for (uint32_t y = 0u; y < BAO_EPD_HEIGHT; ++y) {
        bool keep = (y + 1u) < BAO_EPD_HEIGHT;
        const uint8_t *src = fb + ((size_t)y * BAO_EPD_ROW_BYTES);
        if (invert_bits) {
            for (size_t i = 0u; i < BAO_EPD_ROW_BYTES; ++i) {
                row_buf[i] = (uint8_t)(~src[i]);
            }
            rc = bao_epd_spi_write_async(ctx, row_buf, BAO_EPD_ROW_BYTES, keep);
        } else {
            rc = bao_epd_spi_write_async(ctx, src, BAO_EPD_ROW_BYTES, keep);
        }
        if (rc != BAO_OK) {
            return rc;
        }
    }
    return bao_epd_spi_async_wait(ctx);
}

static int epd_send_ptl_window(bao_epd_ctx_t *ctx, uint16_t x, uint16_t y,
                               uint16_t w, uint16_t h, uint16_t y_gate_offset) {
    if (w == 0u || h == 0u) {
        x = 0u; y = 0u; w = BAO_EPD_WIDTH; h = BAO_EPD_HEIGHT;
    }
    if ((uint32_t)x + (uint32_t)w > BAO_EPD_WIDTH ||
        (uint32_t)y + (uint32_t)h > BAO_EPD_HEIGHT) {
        return BAO_ERR_INVAL;
    }
    uint16_t x_start = (uint16_t)(x & 0xFFF8u);
    uint16_t x_end   = (uint16_t)(((x + w - 1u) | 7u));
    if (x_end >= BAO_EPD_WIDTH) {
        x_end = BAO_EPD_WIDTH - 1u;
    }
    /* R1-M12: UC8179 streams visible rows bottom-up (RAM row r = 479 - y), so flip Y range! */
    uint16_t y_eff = (ctx->controller == BAO_EPD_CTRL_UC8179)
                         ? (uint16_t)(BAO_EPD_HEIGHT - (y + h))
                         : y;
    uint16_t y_start = (uint16_t)(y_eff + y_gate_offset);
    uint16_t y_end   = (uint16_t)(y_eff + h - 1u + y_gate_offset);
    uint8_t ptl[9] = {
        (uint8_t)(x_start >> 8), (uint8_t)(x_start & 0xFFu),
        (uint8_t)(x_end >> 8),   (uint8_t)(x_end & 0xFFu),
        (uint8_t)(y_start >> 8), (uint8_t)(y_start & 0xFFu),
        (uint8_t)(y_end >> 8),   (uint8_t)(y_end & 0xFFu),
        0x01u
    };
    return bao_epd_send_cmd_data(ctx, 0x90u, ptl, sizeof(ptl));
}

/* =========================================================================
 * 6. Controller-Specific Init / Full / Fast / Grayscale / Deep Sleep
 * ========================================================================= */

static int ssd1677_set_ram_area(bao_epd_ctx_t *ctx, uint16_t x, uint16_t y,
                                uint16_t w, uint16_t h) {
    /* R3-HIGH-02: strict unsigned bounds check prevents uint16_t wraparound! */
    if (w == 0u || h == 0u ||
        (uint32_t)x + (uint32_t)w > BAO_EPD_WIDTH ||
        (uint32_t)y + (uint32_t)h > BAO_EPD_HEIGHT) {
        return BAO_ERR_INVAL;
    }
    uint16_t x_end = (uint16_t)(x + w - 1u);
    uint16_t y_inv = (uint16_t)(BAO_EPD_HEIGHT - y - h);
    uint16_t y_hi  = (uint16_t)(y_inv + h - 1u);
    uint16_t y_lo  = y_inv;

    uint8_t entry = 0x01u; /* X-inc, Y-dec */
    uint8_t xr[4] = { (uint8_t)(x & 0xFFu), (uint8_t)(x >> 8),
                      (uint8_t)(x_end & 0xFFu), (uint8_t)(x_end >> 8) };
    uint8_t yr[4] = { (uint8_t)(y_hi & 0xFFu), (uint8_t)(y_hi >> 8),
                      (uint8_t)(y_lo & 0xFFu), (uint8_t)(y_lo >> 8) };
    uint8_t xc[2] = { (uint8_t)(x & 0xFFu), (uint8_t)(x >> 8) };
    uint8_t yc[2] = { (uint8_t)(y_hi & 0xFFu), (uint8_t)(y_hi >> 8) };

    int rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x11u, &entry, 1u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x44u, xr, 4u)) != BAO_OK)     return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x45u, yr, 4u)) != BAO_OK)     return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x4Eu, xc, 2u)) != BAO_OK)     return rc;
    return bao_epd_send_cmd_data(ctx, 0x4Fu, yc, 2u);
}

static int ssd1677_init(bao_epd_ctx_t *ctx) {
    static const uint8_t btst[5] = { 0xAEu, 0xC7u, 0xC3u, 0xC0u, 0x80u };
    static const uint8_t drv[3]  = { 0xDFu, 0x01u, 0x02u };
    uint8_t v;
    int rc;

    bao_epd_hw_reset(0u);
    if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc;
    bao_delay_ms(10u); /* Mandatory fixed wait after SSD1677 SOFT_RESET */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS)) != BAO_OK) return rc;

    v = 0x80u; if ((rc = bao_epd_send_cmd_data(ctx, 0x18u, &v, 1u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x0Cu, btst, 5u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x01u, drv, 3u)) != BAO_OK)  return rc;
    v = 0x80u; if ((rc = bao_epd_send_cmd_data(ctx, 0x3Cu, &v, 1u)) != BAO_OK) return rc;
    if ((rc = ssd1677_set_ram_area(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT)) != BAO_OK) return rc;

    v = 0xF7u;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x46u, &v, 1u)) != BAO_OK) return rc;
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x47u, &v, 1u)) != BAO_OK) return rc;
    return bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS);
}

static int uc8179_init(bao_epd_ctx_t *ctx) {
    static const uint8_t psr[2]  = { 0x3Fu, 0x48u };
    static const uint8_t tres[4] = { 0x03u, 0x20u, 0x02u, 0x58u }; /* 800x600 */
    static const uint8_t gsst[4] = { 0x00u, 0x00u, 0x00u, 0x00u };
    static const uint8_t btst[4] = { 0x25u, 0x25u, 0x3Cu, 0x25u };
    uint8_t v;
    int rc;

    bao_epd_hw_reset(50u);
    if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr, 2u)) != BAO_OK)  return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x61u, tres, 4u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x65u, gsst, 4u)) != BAO_OK) return rc;
    v = 0x00u; if ((rc = bao_epd_send_cmd_data(ctx, 0x03u, &v, 1u)) != BAO_OK) return rc;
    v = 0x06u; if ((rc = bao_epd_send_cmd_data(ctx, 0x30u, &v, 1u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x06u, btst, 4u)) != BAO_OK) return rc;
    v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE1u, &v, 1u)) != BAO_OK) return rc;
    v = 0x22u; return bao_epd_send_cmd_data(ctx, 0xE3u, &v, 1u);
}

static int uc8279_init(bao_epd_ctx_t *ctx) {
    static const uint8_t psr[2]  = { 0x37u, 0x48u };
    static const uint8_t tres[4] = { 0x03u, 0x20u, 0x02u, 0x58u }; /* 800x600 */
    static const uint8_t gsst[4] = { 0x00u, 0x00u, 0x00u, 0x00u };
    uint8_t v;
    int rc;

    /* Note: UC8279 leaves PWR/BTST panel-MTP programmed (not overwritten at init) */
    bao_epd_hw_reset(50u);
    if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr, 2u)) != BAO_OK)  return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x61u, tres, 4u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x65u, gsst, 4u)) != BAO_OK) return rc;
    v = 0x00u; if ((rc = bao_epd_send_cmd_data(ctx, 0x03u, &v, 1u)) != BAO_OK) return rc;
    v = 0x09u; if ((rc = bao_epd_send_cmd_data(ctx, 0x30u, &v, 1u)) != BAO_OK) return rc;
    v = 0x02u; return bao_epd_send_cmd_data(ctx, 0xE1u, &v, 1u);
}

int bao_epd_init(bao_epd_ctx_t *ctx, uint32_t spi_hz) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    memset(ctx, 0, sizeof(*ctx));
    ctx->vcom_dc               = 0x14u;
    ctx->ambient_temp_c        = BAO_EPD_TEMP_DEFAULT_C;
    ctx->last_scrub_temp_c     = BAO_EPD_TEMP_DEFAULT_C;
    ctx->max_fast_before_scrub = BAO_EPD_DEFAULT_FAST_SCRUB;
    ctx->max_pages_before_full = BAO_EPD_DEFAULT_FULL_PERIOD;

    int rc = bao_epd_arbiter_acquire(ctx);
    if (rc != BAO_OK) {
        return rc;
    }

    /* Run 2-pass XteinkDetect probe before configuring SPIM2 */
    rc = bao_epd_detect_controller(&ctx->detect);
    if (rc != BAO_OK) {
        return rc;
    }
    ctx->controller = ctx->detect.controller;
    ctx->busy_pol   = (ctx->controller == BAO_EPD_CTRL_SSD1677)
                          ? BAO_EPD_BUSY_SSD_IDLE_LOW
                          : BAO_EPD_BUSY_UC_IDLE_HIGH;

    rc = bao_epd_bus_init(ctx, spi_hz);
    if (rc != BAO_OK) {
        return rc;
    }

    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        rc = ssd1677_init(ctx);
    } else if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        rc = uc8179_init(ctx);
    } else {
        rc = uc8279_init(ctx);
    }

    if (rc == BAO_OK) {
        ctx->initialized = true;
    }
    return rc;
}

static int epd_align_window(uint16_t x, uint16_t y, uint16_t w, uint16_t h,
                            bool allow_zero_as_full,
                            uint16_t *out_rx, uint16_t *out_ry,
                            uint16_t *out_rw, uint16_t *out_rh,
                            uint16_t *out_col_off, uint16_t *out_row_bytes,
                            uint32_t *out_total_bytes) {
    if (allow_zero_as_full && w == 0u && h == 0u) {
        x = 0u;
        y = 0u;
        w = BAO_EPD_WIDTH;
        h = BAO_EPD_HEIGHT;
    }
    if (w == 0u || h == 0u ||
        (uint32_t)x + (uint32_t)w > BAO_EPD_WIDTH ||
        (uint32_t)y + (uint32_t)h > BAO_EPD_HEIGHT) {
        return BAO_ERR_INVAL;
    }
    uint16_t xa = (uint16_t)(x & 0xFFF8u);
    uint16_t xe = (uint16_t)(((x + w - 1u) | 7u));
    if (xe >= BAO_EPD_WIDTH) {
        xe = BAO_EPD_WIDTH - 1u;
    }
    uint16_t wa = (uint16_t)(xe - xa + 1u);
    uint16_t rb = (uint16_t)(wa / 8u);
    if (out_rx)          *out_rx          = xa;
    if (out_ry)          *out_ry          = y;
    if (out_rw)          *out_rw          = wa;
    if (out_rh)          *out_rh          = h;
    if (out_col_off)     *out_col_off     = (uint16_t)(xa / 8u);
    if (out_row_bytes)   *out_row_bytes   = rb;
    if (out_total_bytes) *out_total_bytes = (uint32_t)rb * (uint32_t)h;
    return BAO_OK;
}

static int ssd1677_stream_subwindow_from_full_fb(bao_epd_ctx_t *ctx, uint8_t cmd,
                                                 const uint8_t *full_fb,
                                                 uint16_t col_off, uint16_t ry,
                                                 uint16_t win_row_bytes, uint16_t rh) {
    if (col_off == 0u && win_row_bytes == BAO_EPD_ROW_BYTES && rh == BAO_EPD_HEIGHT) {
        return bao_epd_send_cmd_data(ctx, cmd, full_fb, BAO_EPD_PLANE_BYTES);
    }
    int rc = bao_epd_send_cmd(ctx, cmd);
    if (rc != BAO_OK) {
        return rc;
    }
    bao_gpio_write(PIN_BAO_EPD_DC_N, true);

    uint8_t stage[512];
    size_t  used = 0u;
    for (uint16_t r = 0u; r < rh; ++r) {
        const uint8_t *src = full_fb + ((size_t)(ry + r) * BAO_EPD_ROW_BYTES) + col_off;
        size_t rem_row = win_row_bytes;
        size_t off_row = 0u;
        while (rem_row > 0u) {
            size_t space = sizeof(stage) - used;
            size_t take  = (rem_row < space) ? rem_row : space;
            memcpy(stage + used, src + off_row, take);
            used    += take;
            off_row += take;
            rem_row -= take;
            bool more = (rem_row > 0u) || ((r + 1u) < rh);
            if (used == sizeof(stage) || !more) {
                rc = bao_epd_spi_write_async(ctx, stage, used, more);
                if (rc != BAO_OK) {
                    return rc;
                }
                used = 0u;
            }
        }
    }
    return bao_epd_spi_async_wait(ctx);
}

static int ssd1677_stream_plane_inverted(bao_epd_ctx_t *ctx, uint8_t cmd, const uint8_t *fb) {
    int rc = bao_epd_send_cmd(ctx, cmd);
    if (rc != BAO_OK) {
        return rc;
    }
    bao_gpio_write(PIN_BAO_EPD_DC_N, true);

    uint8_t inv_buf[500];
    size_t off = 0u;
    while (off < BAO_EPD_PLANE_BYTES) {
        size_t chunk = BAO_EPD_PLANE_BYTES - off;
        if (chunk > sizeof(inv_buf)) {
            chunk = sizeof(inv_buf);
        }
        for (size_t i = 0u; i < chunk; ++i) {
            inv_buf[i] = (uint8_t)(~fb[off + i]);
        }
        bool keep = (off + chunk) < BAO_EPD_PLANE_BYTES;
        rc = bao_epd_spi_write_async(ctx, inv_buf, chunk, keep);
        if (rc != BAO_OK) {
            return rc;
        }
        off += chunk;
    }
    return bao_epd_spi_async_wait(ctx);
}

static int epd_stream_uc_subrect_plane(bao_epd_ctx_t *ctx, uint8_t cmd,
                                       const uint8_t *sub_fb,
                                       uint16_t col_off, uint16_t ry,
                                       uint16_t win_row_bytes, uint16_t rh) {
    int rc = bao_epd_send_cmd(ctx, cmd);
    if (rc != BAO_OK) {
        return rc;
    }
    bao_gpio_write(PIN_BAO_EPD_DC_N, true);

    uint8_t row_buf[BAO_EPD_ROW_BYTES];
    uint8_t pad_chunk[BAO_EPD_ROW_BYTES * 10u];
    memset(pad_chunk, 0xFFu, sizeof(pad_chunk));

    if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        for (int y = (int)BAO_EPD_HEIGHT - 1; y >= 0; --y) {
            memset(row_buf, 0xFFu, sizeof(row_buf));
            if (sub_fb && (uint16_t)y >= ry && (uint16_t)y < (uint16_t)(ry + rh)) {
                const uint8_t *srow = sub_fb + ((size_t)((uint16_t)y - ry) * win_row_bytes);
                memcpy(row_buf + col_off, srow, win_row_bytes);
            }
            rc = bao_epd_spi_write_async(ctx, row_buf, BAO_EPD_ROW_BYTES, true);
            if (rc != BAO_OK) {
                return rc;
            }
        }
        for (uint32_t blk = 0u; blk < 12u; ++blk) {
            bool keep = (blk + 1u) < 12u;
            rc = bao_epd_spi_write_async(ctx, pad_chunk, sizeof(pad_chunk), keep);
            if (rc != BAO_OK) {
                return rc;
            }
        }
        return bao_epd_spi_async_wait(ctx);
    }

    for (uint32_t blk = 0u; blk < 12u; ++blk) {
        rc = bao_epd_spi_write_async(ctx, pad_chunk, sizeof(pad_chunk), true);
        if (rc != BAO_OK) {
            return rc;
        }
    }
    for (uint16_t y = 0u; y < BAO_EPD_HEIGHT; ++y) {
        bool keep = (y + 1u) < BAO_EPD_HEIGHT;
        memset(row_buf, 0xFFu, sizeof(row_buf));
        if (sub_fb && y >= ry && y < (uint16_t)(ry + rh)) {
            const uint8_t *srow = sub_fb + ((size_t)(y - ry) * win_row_bytes);
            memcpy(row_buf + col_off, srow, win_row_bytes);
        }
        rc = bao_epd_spi_write_async(ctx, row_buf, BAO_EPD_ROW_BYTES, keep);
        if (rc != BAO_OK) {
            return rc;
        }
    }
    return bao_epd_spi_async_wait(ctx);
}

int bao_epd_refresh_full(bao_epd_ctx_t *ctx, const uint8_t *fb_new, bool power_off_after) {
    if (!ctx || !ctx->initialized || !fb_new) {
        return BAO_ERR_INVAL;
    }
    int rc;
    uint8_t v;

    ctx->fast_streak_count = 0u;
    ctx->pages_since_full  = 0u;
    ctx->last_scrub_temp_c = ctx->ambient_temp_c;
    ctx->last_window_bytes = BAO_EPD_PLANE_BYTES;

    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        if ((rc = ssd1677_set_ram_area(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT)) != BAO_OK) return rc;
        v = 0xC0u; if ((rc = bao_epd_send_cmd_data(ctx, 0x3Cu, &v, 1u)) != BAO_OK) return rc;
        v = 0x40u; if ((rc = bao_epd_send_cmd_data(ctx, 0x21u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x24u, fb_new, BAO_EPD_PLANE_BYTES)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x26u, fb_new, BAO_EPD_PLANE_BYTES)) != BAO_OK) return rc;
        /* R1-M11: When TSSET override (0x18=0x48, 0x1A) is active, use 0xD7 (omits bit 0x20 temp reload!) */
        v = ctx->temp_override_active ? 0xD7u : 0xF7u;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        ctx->screen_on = false; /* 0xF7 self-powers off */
        return bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS);
    }

    if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        static const uint8_t cdi_act[2]  = { 0x29u, 0x07u };
        static const uint8_t cdi_idle[2] = { 0xA9u, 0x07u };
        static const uint8_t psr_otp[2]  = { 0x1Fu, 0x48u };
        if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, false, false)) != BAO_OK) return rc;
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, NULL,   false, true))  != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_act, 2u)) != BAO_OK) return rc;
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE0u, &v, 1u)) != BAO_OK) return rc;
        v = ctx->temp_override_active ? (uint8_t)ctx->ambient_temp_c : 0x1Eu;
        if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp, 2u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc; /* PON */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x82u, &ctx->vcom_dc, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_idle, 2u)) != BAO_OK) return rc;
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, false, false)) != BAO_OK) return rc;
        ctx->screen_on = !power_off_after;
        if (power_off_after) {
            if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc; /* POF */
            return bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS);
        }
        return BAO_OK;
    }

    /* UC8279: 1-byte CDI (0x97), +120 gate offset, MANDATORY post-PON PSR rewrite! */
    static const uint8_t psr_otp_8279[2] = { 0x17u, 0x48u };
    if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, false, false)) != BAO_OK) return rc;
    if ((rc = epd_stream_uc_plane(ctx, 0x10u, NULL,   false, true))  != BAO_OK) return rc;
    v = 0x97u; if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, &v, 1u)) != BAO_OK) return rc;
    if (ctx->temp_override_active) {
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE0u, &v, 1u)) != BAO_OK) return rc;
        v = (uint8_t)ctx->ambient_temp_c;
        if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &v, 1u)) != BAO_OK) return rc;
    }
    if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc; /* PON */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    /* CRITICAL UC8279 RULE: Rewrite PSR AFTER PON (PON reloads MTP defaults!) */
    if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp_8279, 2u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, false, false)) != BAO_OK) return rc;
    ctx->screen_on = !power_off_after;
    if (power_off_after) {
        if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc;
        return bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS);
    }
    return BAO_OK;
}

int bao_epd_refresh_half(bao_epd_ctx_t *ctx, const uint8_t *fb_new, bool power_off_after) {
    if (!ctx || !ctx->initialized || !fb_new) {
        return BAO_ERR_INVAL;
    }
    int rc;
    uint8_t v;

    ctx->fast_streak_count = 0u;
    ctx->last_scrub_temp_c = ctx->ambient_temp_c;
    ctx->last_window_bytes = BAO_EPD_PLANE_BYTES;

    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        /* Pass 1: Anti-ghosting charge-scrub invert pass (~fb_new) */
        if ((rc = ssd1677_set_ram_area(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT)) != BAO_OK) return rc;
        v = 0xC0u; if ((rc = bao_epd_send_cmd_data(ctx, 0x3Cu, &v, 1u)) != BAO_OK) return rc;
        v = 0x00u; if ((rc = bao_epd_send_cmd_data(ctx, 0x21u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = ssd1677_stream_plane_inverted(ctx, 0x24u, fb_new)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x26u, fb_new, BAO_EPD_PLANE_BYTES)) != BAO_OK) return rc;
        /* R1-M11: Use Mode-2 0xDF (omits bit 0x20 internal temp reload) when TSSET override is active! */
        v = ctx->temp_override_active ? 0xDFu : 0xFCu;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS)) != BAO_OK) return rc;

        /* Pass 2: Target frame settle pass (~fb_new -> fb_new) without triple flash */
        if ((rc = ssd1677_set_ram_area(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x24u, fb_new, BAO_EPD_PLANE_BYTES)) != BAO_OK) return rc;
        if ((rc = ssd1677_stream_plane_inverted(ctx, 0x26u, fb_new)) != BAO_OK) return rc;
        v = ctx->temp_override_active ? 0xDFu : (power_off_after ? 0xFFu : 0xFCu);
        if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS)) != BAO_OK) return rc;

        /* Synchronize 0x26 old-plane RAM with displayed fb_new */
        if ((rc = ssd1677_set_ram_area(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x26u, fb_new, BAO_EPD_PLANE_BYTES)) != BAO_OK) return rc;
        ctx->screen_on = !power_off_after;
        return BAO_OK;
    }

    if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        static const uint8_t cdi_act[2]  = { 0x29u, 0x07u };
        static const uint8_t cdi_idle[2] = { 0xA9u, 0x07u };
        static const uint8_t psr_otp[2]  = { 0x1Fu, 0x48u };
        /* Pass 1: Scrub/invert pass */
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, NULL,   false, true))  != BAO_OK) return rc;
        if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, true,  false)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_act, 2u)) != BAO_OK) return rc;
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE0u, &v, 1u)) != BAO_OK) return rc;
        v = ctx->temp_override_active ? (uint8_t)ctx->ambient_temp_c : 0x5Au;
        if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp, 2u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc; /* PON */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x82u, &ctx->vcom_dc, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc; /* PTIN */
        if ((rc = epd_send_ptl_window(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT, 0u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF scrub */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;

        /* Pass 2: Target frame (~fb_new -> fb_new) */
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, true,  false)) != BAO_OK) return rc;
        if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, false, false)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF target */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc; /* PTOUT */
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_idle, 2u)) != BAO_OK) return rc;
        /* Keep 0x10 DTM1 strictly synchronized with displayed fb_new! */
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, false, false)) != BAO_OK) return rc;
        ctx->screen_on = !power_off_after;
        if (power_off_after) {
            if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc;
            return bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS);
        }
        return BAO_OK;
    }

    /* UC8279 Half: 1-byte CDI=0xD7, post-PON PSR, PTIN+PTL(+120), 2-pass scrub+target, DTM1 sync! */
    static const uint8_t psr_otp_8279[2] = { 0x17u, 0x48u };
    if ((rc = epd_stream_uc_plane(ctx, 0x10u, NULL,   false, true))  != BAO_OK) return rc;
    if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, true,  false)) != BAO_OK) return rc;
    v = 0xD7u; if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, &v, 1u)) != BAO_OK) return rc;
    if (ctx->temp_override_active) {
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE0u, &v, 1u)) != BAO_OK) return rc;
        v = (uint8_t)ctx->ambient_temp_c;
        if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &v, 1u)) != BAO_OK) return rc;
    }
    if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc; /* PON */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp_8279, 2u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc; /* PTIN */
    if ((rc = epd_send_ptl_window(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT, BAO_EPD_UC_GATE_OFFSET)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF scrub */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;

    /* Pass 2: Target frame (~fb_new -> fb_new) */
    if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, true,  false)) != BAO_OK) return rc;
    if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, false, false)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF target */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc; /* PTOUT */
    /* Keep 0x10 DTM1 strictly synchronized with displayed fb_new! */
    if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, false, false)) != BAO_OK) return rc;
    ctx->screen_on = !power_off_after;
    if (power_off_after) {
        if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc;
        return bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS);
    }
    return BAO_OK;
}

int bao_epd_refresh_fast(bao_epd_ctx_t *ctx, const uint8_t *fb_new, const uint8_t *fb_old,
                         uint16_t x, uint16_t y, uint16_t w, uint16_t h) {
    if (!ctx || !ctx->initialized || !fb_new) {
        return BAO_ERR_INVAL;
    }
    uint16_t rx = 0u, ry = 0u, rw = 0u, rh = 0u, col_off = 0u, win_rb = 0u;
    uint32_t win_bytes = 0u;
    int rc = epd_align_window(x, y, w, h, true, &rx, &ry, &rw, &rh, &col_off, &win_rb, &win_bytes);
    if (rc != BAO_OK) {
        return rc;
    }
    uint8_t v;
    ctx->last_window_bytes = win_bytes;

    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        if ((rc = ssd1677_set_ram_area(ctx, rx, ry, rw, rh)) != BAO_OK) return rc;
        v = 0xC0u; if ((rc = bao_epd_send_cmd_data(ctx, 0x3Cu, &v, 1u)) != BAO_OK) return rc;
        v = 0x00u; if ((rc = bao_epd_send_cmd_data(ctx, 0x21u, &v, 1u)) != BAO_OK) return rc;
        /* BUGFIX: Stream ONLY the exact byte-aligned sub-window rows (win_rb * rh bytes)! */
        if ((rc = ssd1677_stream_subwindow_from_full_fb(ctx, 0x24u, fb_new, col_off, ry, win_rb, rh)) != BAO_OK) {
            return rc;
        }
        if (fb_old) {
            if ((rc = ssd1677_stream_subwindow_from_full_fb(ctx, 0x26u, fb_old, col_off, ry, win_rb, rh)) != BAO_OK) {
                return rc;
            }
        }
        /* R1-M11: Mode-2 fast LUT 0xDC (omits bit 0x20 temp reload, keeps analog power ON) */
        v = ctx->temp_override_active ? 0xDCu : 0xFCu;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        ctx->screen_on = true;
        return bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS);
    }

    if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        static const uint8_t cdi_act[2]  = { 0x29u, 0x07u };
        static const uint8_t cdi_idle[2] = { 0xA9u, 0x07u };
        static const uint8_t psr_otp[2]  = { 0x1Fu, 0x48u };
        if (fb_old) {
            if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_old, false, false)) != BAO_OK) return rc;
        }
        if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, false, false)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_act, 2u)) != BAO_OK) return rc;
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE0u, &v, 1u)) != BAO_OK) return rc;
        v = ctx->temp_override_active ? (uint8_t)ctx->ambient_temp_c : 0x5Au;
        if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp, 2u)) != BAO_OK) return rc;
        v = 0x00u; if ((rc = bao_epd_send_cmd_data(ctx, 0x03u, &v, 1u)) != BAO_OK) return rc;
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE1u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc; /* PON */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x82u, &ctx->vcom_dc, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc; /* PTIN */
        if (w > 0u && h > 0u) {
            if ((rc = epd_send_ptl_window(ctx, x, y, w, h, 0u)) != BAO_OK) return rc;
        }
        if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc; /* PTOUT */
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_idle, 2u)) != BAO_OK) return rc;
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, false, false)) != BAO_OK) return rc;
        ctx->screen_on = true;
        return BAO_OK;
    }

    /* UC8279 Fast: 1-byte CDI=0xD7, post-PON PSR, MANDATORY PTIN + PTL(+120 offset)! */
    static const uint8_t psr_otp_8279[2] = { 0x17u, 0x48u };
    if (fb_old) {
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_old, false, false)) != BAO_OK) return rc;
    }
    if ((rc = epd_stream_uc_plane(ctx, 0x13u, fb_new, false, false)) != BAO_OK) return rc;
    v = 0xD7u; if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, &v, 1u)) != BAO_OK) return rc;
    if (ctx->temp_override_active) {
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE0u, &v, 1u)) != BAO_OK) return rc;
        v = (uint8_t)ctx->ambient_temp_c;
        if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &v, 1u)) != BAO_OK) return rc;
    }
    if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc; /* PON */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp_8279, 2u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc; /* PTIN */
    /* CRITICAL UC8279 RULE: Mandatory PTL (0x90) with +120 gate offset */
    if ((rc = epd_send_ptl_window(ctx, x, y, w, h, BAO_EPD_UC_GATE_OFFSET)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc; /* DRF */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc; /* PTOUT */
    if ((rc = epd_stream_uc_plane(ctx, 0x10u, fb_new, false, false)) != BAO_OK) return rc;
    ctx->screen_on = true;
    return BAO_OK;
}

int bao_epd_refresh_window_subrect(bao_epd_ctx_t *ctx, const uint8_t *sub_new,
                                   const uint8_t *sub_old, uint16_t x, uint16_t y,
                                   uint16_t w, uint16_t h) {
    if (!ctx || !ctx->initialized || !sub_new) {
        return BAO_ERR_INVAL;
    }
    uint16_t rx = 0u, ry = 0u, rw = 0u, rh = 0u, col_off = 0u, win_rb = 0u;
    uint32_t win_bytes = 0u;
    int rc = epd_align_window(x, y, w, h, false, &rx, &ry, &rw, &rh, &col_off, &win_rb, &win_bytes);
    if (rc != BAO_OK) {
        return rc;
    }
    uint8_t v;
    ctx->last_window_bytes = win_bytes;

    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        if ((rc = ssd1677_set_ram_area(ctx, rx, ry, rw, rh)) != BAO_OK) return rc;
        v = 0xC0u; if ((rc = bao_epd_send_cmd_data(ctx, 0x3Cu, &v, 1u)) != BAO_OK) return rc;
        v = 0x00u; if ((rc = bao_epd_send_cmd_data(ctx, 0x21u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x24u, sub_new, (size_t)win_bytes)) != BAO_OK) return rc;
        if (sub_old) {
            if ((rc = bao_epd_send_cmd_data(ctx, 0x26u, sub_old, (size_t)win_bytes)) != BAO_OK) return rc;
        }
        /* R1-M11: Mode-2 subrect fast LUT 0xDC when TSSET override is active */
        v = ctx->temp_override_active ? 0xDCu : 0xFCu;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        ctx->screen_on = true;
        return bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS);
    }

    if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        static const uint8_t cdi_act[2]  = { 0x29u, 0x07u };
        static const uint8_t cdi_idle[2] = { 0xA9u, 0x07u };
        static const uint8_t psr_otp[2]  = { 0x1Fu, 0x48u };
        if (sub_old) {
            if ((rc = epd_stream_uc_subrect_plane(ctx, 0x10u, sub_old, col_off, ry, win_rb, rh)) != BAO_OK) return rc;
        }
        if ((rc = epd_stream_uc_subrect_plane(ctx, 0x13u, sub_new, col_off, ry, win_rb, rh)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_act, 2u)) != BAO_OK) return rc;
        v = 0x02u; if ((rc = bao_epd_send_cmd_data(ctx, 0xE0u, &v, 1u)) != BAO_OK) return rc;
        v = ctx->temp_override_active ? (uint8_t)ctx->ambient_temp_c : 0x5Au;
        if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp, 2u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc;
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x82u, &ctx->vcom_dc, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc;
        if ((rc = epd_send_ptl_window(ctx, rx, ry, rw, rh, 0u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc;
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_idle, 2u)) != BAO_OK) return rc;
        if ((rc = epd_stream_uc_subrect_plane(ctx, 0x10u, sub_new, col_off, ry, win_rb, rh)) != BAO_OK) return rc;
        ctx->screen_on = true;
        return BAO_OK;
    }

    static const uint8_t psr_otp_8279[2] = { 0x17u, 0x48u };
    if (sub_old) {
        if ((rc = epd_stream_uc_subrect_plane(ctx, 0x10u, sub_old, col_off, ry, win_rb, rh)) != BAO_OK) return rc;
    }
    if ((rc = epd_stream_uc_subrect_plane(ctx, 0x13u, sub_new, col_off, ry, win_rb, rh)) != BAO_OK) return rc;
    v = 0xD7u; if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, &v, 1u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc;
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_otp_8279, 2u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc;
    if ((rc = epd_send_ptl_window(ctx, rx, ry, rw, rh, BAO_EPD_UC_GATE_OFFSET)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc;
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc;
    if ((rc = epd_stream_uc_subrect_plane(ctx, 0x10u, sub_new, col_off, ry, win_rb, rh)) != BAO_OK) return rc;
    ctx->screen_on = true;
    return BAO_OK;
}

int bao_epd_refresh_grayscale(bao_epd_ctx_t *ctx, const uint8_t *plane_lsb,
                              const uint8_t *plane_msb, bool turn_off) {
    if (!ctx || !ctx->initialized || !plane_lsb || !plane_msb) {
        return BAO_ERR_INVAL;
    }
    int rc;
    uint8_t v;

    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        if ((rc = ssd1677_set_ram_area(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x32u, k_ssd1677_gray_lut, sizeof(k_ssd1677_gray_lut))) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x03u, &k_ssd1677_gray_vgh, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x04u, k_ssd1677_gray_vsh, 3u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x2Cu, &k_ssd1677_gray_vcom, 1u)) != BAO_OK) return rc;
        v = 0xC0u; if ((rc = bao_epd_send_cmd_data(ctx, 0x3Cu, &v, 1u)) != BAO_OK) return rc;
        v = 0x00u; if ((rc = bao_epd_send_cmd_data(ctx, 0x21u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x24u, plane_lsb, BAO_EPD_PLANE_BYTES)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x26u, plane_msb, BAO_EPD_PLANE_BYTES)) != BAO_OK) return rc;
        v = ctx->temp_override_active ? 0xC7u : (turn_off ? 0xCFu : 0xCCu);
        if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        ctx->screen_on = !turn_off;
        return bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS);
    }

    if (ctx->controller == BAO_EPD_CTRL_UC8179) {
        static const uint8_t psr_reg[2] = { 0x3Fu, 0x48u };
        static const uint8_t cdi_act[2] = { 0x29u, 0x07u };
        for (uint8_t r = 0u; r < 5u; ++r) {
            if ((rc = bao_epd_send_cmd_data(ctx, (uint8_t)(0x20u + r), k_uc8179_gray_lut[r], 42u)) != BAO_OK) return rc;
        }
        if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_reg, 2u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, cdi_act, 2u)) != BAO_OK) return rc;
        if ((rc = epd_stream_uc_plane(ctx, 0x10u, plane_lsb, false, false)) != BAO_OK) return rc;
        if ((rc = epd_stream_uc_plane(ctx, 0x13u, plane_msb, false, false)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc;
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc;
        if ((rc = epd_send_ptl_window(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT, 0u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc;
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc;
        ctx->screen_on = !turn_off;
        if (turn_off) {
            if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc;
            return bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS);
        }
        return BAO_OK;
    }

    /* UC8279 Grayscale / AA: 5x49B LUTs, bitwise-inverted planes + 0x11 DSP, post-PON PSR=0x37 */
    static const uint8_t psr_reg_8279[2] = { 0x37u, 0x48u };
    for (uint8_t r = 0u; r < 5u; ++r) {
        if ((rc = bao_epd_send_cmd_data(ctx, (uint8_t)(0x20u + r), k_uc8279_aa_lut[r], 49u)) != BAO_OK) return rc;
    }
    if ((rc = epd_stream_uc_plane(ctx, 0x10u, plane_lsb, true, false)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x11u)) != BAO_OK) return rc; /* DSP Data Stop */
    if ((rc = epd_stream_uc_plane(ctx, 0x13u, plane_msb, true, false)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x11u)) != BAO_OK) return rc; /* DSP Data Stop */
    v = 0x97u; if ((rc = bao_epd_send_cmd_data(ctx, 0x50u, &v, 1u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x04u)) != BAO_OK) return rc; /* PON */
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd_data(ctx, 0x00u, psr_reg_8279, 2u)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x91u)) != BAO_OK) return rc;
    if ((rc = epd_send_ptl_window(ctx, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT, BAO_EPD_UC_GATE_OFFSET)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x12u)) != BAO_OK) return rc;
    if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
    if ((rc = bao_epd_send_cmd(ctx, 0x92u)) != BAO_OK) return rc;
    ctx->screen_on = !turn_off;
    if (turn_off) {
        if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc;
        return bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS);
    }
    return BAO_OK;
}

int bao_epd_power_off(bao_epd_ctx_t *ctx) {
    if (!ctx || !ctx->initialized) {
        return BAO_ERR_INVAL;
    }
    if (!ctx->screen_on) {
        return BAO_OK;
    }
    int rc;
    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        uint8_t v = 0x03u; /* Disable analog + clock without entering Deep Sleep */
        if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        rc = bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS);
    } else {
        if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc; /* POF */
        rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS);
    }
    if (rc == BAO_OK) {
        ctx->screen_on = false;
    }
    return rc;
}

int bao_epd_deep_sleep(bao_epd_ctx_t *ctx) {
    if (!ctx || !ctx->initialized) {
        return BAO_ERR_INVAL;
    }
    int rc;
    uint8_t v;
    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        v = 0x80u; if ((rc = bao_epd_send_cmd_data(ctx, 0x3Cu, &v, 1u)) != BAO_OK) return rc;
        v = 0x03u; if ((rc = bao_epd_send_cmd_data(ctx, 0x22u, &v, 1u)) != BAO_OK) return rc;
        if ((rc = bao_epd_send_cmd(ctx, 0x20u)) != BAO_OK) return rc;
        bao_delay_ms(200u);
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_SSD_BUSY_TMO_MS)) != BAO_OK) return rc;
        v = 0x03u; /* Deep Sleep Mode 2 */
        rc = bao_epd_send_cmd_data(ctx, 0x10u, &v, 1u);
    } else {
        if ((rc = bao_epd_send_cmd(ctx, 0x02u)) != BAO_OK) return rc; /* POF */
        if ((rc = bao_epd_wait_busy(ctx, BAO_EPD_DEFAULT_BUSY_TMO_MS)) != BAO_OK) return rc;
        v = 0xA5u; /* DSLP check code */
        rc = bao_epd_send_cmd_data(ctx, 0x07u, &v, 1u);
    }
    ctx->screen_on = false;
    return rc;
}

/* =========================================================================
 * 7. Temperature Compensation & Automatic Anti-Ghosting Refresh Policy
 * ========================================================================= */

int8_t bao_epd_clamp_temp_c(int16_t raw_temp_c) {
    if (raw_temp_c < BAO_EPD_TEMP_MIN_C) {
        return (int8_t)BAO_EPD_TEMP_MIN_C;
    }
    if (raw_temp_c > BAO_EPD_TEMP_MAX_C) {
        return (int8_t)BAO_EPD_TEMP_MAX_C;
    }
    return (int8_t)raw_temp_c;
}

int bao_epd_set_temp_c(bao_epd_ctx_t *ctx, int8_t temp_c) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    int8_t clamped = bao_epd_clamp_temp_c((int16_t)temp_c);
    ctx->ambient_temp_c       = clamped;
    ctx->temp_override_active = true;

    if (!ctx->initialized) {
        return BAO_OK;
    }

    int rc;
    if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
        /* 0x18=0x48 selects host-written temperature register 0x1A ([D11:D4]=signed C, [D3:D0]=0) */
        uint8_t sel = 0x48u;
        uint8_t treg[2] = { (uint8_t)clamped, 0x00u };
        if ((rc = bao_epd_send_cmd_data(ctx, 0x18u, &sel, 1u)) != BAO_OK) return rc;
        return bao_epd_send_cmd_data(ctx, 0x1Au, treg, 2u);
    }

    /* UC8179 / UC8279: 0xE5 TSSET signed temperature + 0xE0=0x02 active temperature override */
    uint8_t tsset = (uint8_t)clamped;
    uint8_t tsact = 0x02u;
    if ((rc = bao_epd_send_cmd_data(ctx, 0xE5u, &tsset, 1u)) != BAO_OK) return rc;
    return bao_epd_send_cmd_data(ctx, 0xE0u, &tsact, 1u);
}

int bao_epd_read_temp_c(bao_epd_ctx_t *ctx, int8_t *out_temp_c) {
    if (!ctx || !out_temp_c) {
        return BAO_ERR_INVAL;
    }
    if (!ctx->temp_override_active && ctx->initialized && ctx->bus_owned) {
        int rc = bao_epd_spi_async_wait(ctx);
        if (rc != BAO_OK) {
            return rc;
        }
        uint8_t raw[2] = { 0xFFu, 0xFFu };
        epd_probe_pins_begin();
        if (ctx->controller == BAO_EPD_CTRL_SSD1677) {
            epd_probe_cmd_read(0x1Bu, raw, 2u);
            if (!(raw[0] == 0xFFu && raw[1] == 0xFFu) && (raw[1] & 0x0Fu) == 0u) {
                ctx->ambient_temp_c = bao_epd_clamp_temp_c((int16_t)(int8_t)raw[0]);
            }
        } else {
            epd_probe_cmd_read(0x40u, raw, 2u); /* UC8179/UC8279 TSC */
            if (!(raw[0] == 0xFFu && raw[1] == 0xFFu) && (raw[1] & 0x3Fu) == 0u) {
                ctx->ambient_temp_c = bao_epd_clamp_temp_c((int16_t)(int8_t)raw[0]);
            }
        }
        epd_pins_to_spim2();
    }
    ctx->ambient_temp_c = bao_epd_clamp_temp_c((int16_t)ctx->ambient_temp_c);
    *out_temp_c = ctx->ambient_temp_c;
    return BAO_OK;
}

int bao_epd_smart_page_refresh(bao_epd_ctx_t *ctx, const uint8_t *fb_new,
                               const uint8_t *fb_old, int8_t current_temp_c,
                               bao_epd_refresh_mode_t *out_mode_used) {
    if (!ctx || !ctx->initialized || !fb_new) {
        return BAO_ERR_INVAL;
    }

    int8_t clamped = bao_epd_clamp_temp_c((int16_t)current_temp_c);
    int rc = bao_epd_set_temp_c(ctx, clamped);
    if (rc != BAO_OK) {
        return rc;
    }

    uint16_t max_fast = (ctx->max_fast_before_scrub > 0u)
                            ? (uint16_t)ctx->max_fast_before_scrub
                            : BAO_EPD_DEFAULT_FAST_SCRUB;
    uint16_t max_full = (ctx->max_pages_before_full > 0u)
                            ? (uint16_t)ctx->max_pages_before_full
                            : BAO_EPD_DEFAULT_FULL_PERIOD;

    int16_t dt = (int16_t)clamped - (int16_t)ctx->last_scrub_temp_c;
    if (dt < 0) {
        dt = (int16_t)(-dt);
    }

    bao_epd_refresh_mode_t mode = BAO_EPD_MODE_FAST;
    if ((uint16_t)(ctx->pages_since_full + 1u) >= max_full) {
        mode = BAO_EPD_MODE_FULL;
        rc = bao_epd_refresh_full(ctx, fb_new, false);
    } else if (dt >= BAO_EPD_TEMP_SCRUB_DELTA_C || ctx->fast_streak_count >= max_fast) {
        mode = BAO_EPD_MODE_HALF;
        rc = bao_epd_refresh_half(ctx, fb_new, false);
        if (rc == BAO_OK) {
            ctx->pages_since_full++;
        }
    } else {
        mode = BAO_EPD_MODE_FAST;
        rc = bao_epd_refresh_fast(ctx, fb_new, fb_old, 0u, 0u, BAO_EPD_WIDTH, BAO_EPD_HEIGHT);
        if (rc == BAO_OK) {
            ctx->fast_streak_count++;
            ctx->pages_since_full++;
        }
    }

    if (out_mode_used) {
        *out_mode_used = mode;
    }
    return rc;
}

/* =========================================================================
 * 8. 4-Orientation 1-bpp Blitter & Allocation-Free Atkinson Dithering
 * ========================================================================= */

int bao_epd_blit_rotate_1bpp(uint8_t *dst, const uint8_t *src,
                             uint16_t src_w, uint16_t src_h, bao_epd_rot_t rot) {
    if (!dst || !src || dst == src || src_w == 0u || src_h == 0u || (src_w & 7u) != 0u) {
        return BAO_ERR_INVAL;
    }
    uint16_t dst_w = (rot == BAO_EPD_ROT_90 || rot == BAO_EPD_ROT_270) ? src_h : src_w;
    uint16_t dst_h = (rot == BAO_EPD_ROT_90 || rot == BAO_EPD_ROT_270) ? src_w : src_h;
    if ((dst_w & 7u) != 0u) {
        return BAO_ERR_INVAL;
    }
    if ((uint32_t)src_w * (uint32_t)src_h > (BAO_EPD_WIDTH * BAO_EPD_HEIGHT)) {
        return BAO_ERR_INVAL;
    }

    uint16_t src_rb = (uint16_t)(src_w >> 3);
    uint16_t dst_rb = (uint16_t)(dst_w >> 3);
    size_t total_bytes = (size_t)dst_rb * (size_t)dst_h;

    if (rot == BAO_EPD_ROT_0) {
        memcpy(dst, src, total_bytes);
        return BAO_OK;
    }

    memset(dst, 0u, total_bytes);
    for (uint16_t sy = 0u; sy < src_h; ++sy) {
        const uint8_t *srow = src + ((size_t)sy * src_rb);
        for (uint16_t sx = 0u; sx < src_w; ++sx) {
            uint8_t bit = (uint8_t)((srow[sx >> 3] >> (7u - (sx & 7u))) & 1u);
            if (!bit) {
                continue;
            }
            uint16_t dx, dy;
            if (rot == BAO_EPD_ROT_90) {
                dx = (uint16_t)(src_h - 1u - sy);
                dy = sx;
            } else if (rot == BAO_EPD_ROT_180) {
                dx = (uint16_t)(src_w - 1u - sx);
                dy = (uint16_t)(src_h - 1u - sy);
            } else if (rot == BAO_EPD_ROT_270) {
                dx = sy;
                dy = (uint16_t)(src_w - 1u - sx);
            } else {
                return BAO_ERR_INVAL;
            }
            dst[(size_t)dy * dst_rb + (dx >> 3)] |= (uint8_t)(1u << (7u - (dx & 7u)));
        }
    }
    return BAO_OK;
}

int bao_epd_encode_gray4_planes(const uint8_t *gray2_packed, uint16_t width, uint16_t height,
                                uint8_t *out_plane_lsb, uint8_t *out_plane_msb) {
    if (!gray2_packed || !out_plane_lsb || !out_plane_msb ||
        width == 0u || height == 0u || (width & 7u) != 0u ||
        (uint32_t)width * (uint32_t)height > (BAO_EPD_WIDTH * BAO_EPD_HEIGHT)) {
        return BAO_ERR_INVAL;
    }

    size_t plane_bytes = ((size_t)width >> 3) * (size_t)height;
    memset(out_plane_lsb, 0u, plane_bytes);
    memset(out_plane_msb, 0u, plane_bytes);

    size_t npix = (size_t)width * (size_t)height;
    for (size_t i = 0u; i < npix; ++i) {
        /* 4 pixels/byte MSB-first: bits [7:6], [5:4], [3:2], [1:0], level 0..3 */
        uint8_t shift2 = (uint8_t)(6u - ((i & 3u) * 2u));
        uint8_t lvl    = (uint8_t)((gray2_packed[i >> 2] >> shift2) & 0x03u);
        uint8_t bitpos = (uint8_t)(7u - (i & 7u));
        if ((lvl & 0x01u) != 0u) {
            out_plane_lsb[i >> 3] |= (uint8_t)(1u << bitpos);
        }
        if ((lvl & 0x02u) != 0u) {
            out_plane_msb[i >> 3] |= (uint8_t)(1u << bitpos);
        }
    }
    return BAO_OK;
}

static inline int16_t clamp_atkinson_i16(int32_t v) {
    if (v < -255) {
        return -255;
    }
    if (v > 510) {
        return 510;
    }
    return (int16_t)v;
}

int bao_epd_dither_atkinson_gray4(const uint8_t *gray8, uint16_t width, uint16_t height,
                                  uint8_t *out_gray2_packed_opt,
                                  uint8_t *out_plane_lsb, uint8_t *out_plane_msb) {
    if (!gray8 || !out_plane_lsb || !out_plane_msb ||
        width == 0u || height == 0u || width > BAO_EPD_WIDTH || (width & 7u) != 0u ||
        (uint32_t)width * (uint32_t)height > (BAO_EPD_WIDTH * BAO_EPD_HEIGHT)) {
        return BAO_ERR_INVAL;
    }

    size_t plane_bytes = ((size_t)width >> 3) * (size_t)height;
    memset(out_plane_lsb, 0u, plane_bytes);
    memset(out_plane_msb, 0u, plane_bytes);
    if (out_gray2_packed_opt) {
        memset(out_gray2_packed_opt, 0u, ((size_t)width * (size_t)height) >> 2);
    }

    /* 3-scanline ring buffer with 1px left + 2px right guard padding: zero heap allocation! */
    int16_t err_ring[3][BAO_EPD_WIDTH + 4u];
    memset(err_ring, 0, sizeof(err_ring));

    for (uint16_t y = 0u; y < height; ++y) {
        uint16_t r0 = (uint16_t)(y % 3u);
        uint16_t r1 = (uint16_t)((y + 1u) % 3u);
        uint16_t r2 = (uint16_t)((y + 2u) % 3u);
        size_t row_off = (size_t)y * (size_t)width;

        for (uint16_t x = 0u; x < width; ++x) {
            uint16_t xi = (uint16_t)(x + 1u);
            int16_t val = clamp_atkinson_i16((int32_t)gray8[row_off + x] + (int32_t)err_ring[r0][xi]);
            err_ring[r0][xi] = 0;

            int16_t cpx   = (val < 0) ? 0 : ((val > 255) ? 255 : val);
            uint8_t lvl2  = (uint8_t)(((int32_t)cpx * 3 + 127) / 255); /* 0..3 */
            int16_t quant = (int16_t)((int16_t)lvl2 * 85);             /* 0, 85, 170, 255 */
            int16_t err   = clamp_atkinson_i16((int32_t)val - (int32_t)quant);
            int16_t share = (int16_t)(err / 8);

            /* Bill Atkinson 1/8 x {right, right+2, down-left, down, down-right, down+2} */
            err_ring[r0][xi + 1u] = clamp_atkinson_i16((int32_t)err_ring[r0][xi + 1u] + share);
            err_ring[r0][xi + 2u] = clamp_atkinson_i16((int32_t)err_ring[r0][xi + 2u] + share);
            err_ring[r1][xi - 1u] = clamp_atkinson_i16((int32_t)err_ring[r1][xi - 1u] + share);
            err_ring[r1][xi]      = clamp_atkinson_i16((int32_t)err_ring[r1][xi]      + share);
            err_ring[r1][xi + 1u] = clamp_atkinson_i16((int32_t)err_ring[r1][xi + 1u] + share);
            err_ring[r2][xi]      = clamp_atkinson_i16((int32_t)err_ring[r2][xi]      + share);

            size_t p_idx   = row_off + x;
            uint8_t bitpos = (uint8_t)(7u - (p_idx & 7u));
            if ((lvl2 & 0x01u) != 0u) {
                out_plane_lsb[p_idx >> 3] |= (uint8_t)(1u << bitpos);
            }
            if ((lvl2 & 0x02u) != 0u) {
                out_plane_msb[p_idx >> 3] |= (uint8_t)(1u << bitpos);
            }
            if (out_gray2_packed_opt) {
                uint8_t shift2 = (uint8_t)(6u - ((p_idx & 3u) * 2u));
                out_gray2_packed_opt[p_idx >> 2] |= (uint8_t)((lvl2 & 0x03u) << shift2);
            }
        }
        memset(err_ring[r0], 0, sizeof(err_ring[r0]));
    }
    return BAO_OK;
}

int bao_epd_dither_atkinson_1bpp(const uint8_t *gray8, uint16_t width, uint16_t height,
                                 uint8_t *out_1bpp) {
    if (!gray8 || !out_1bpp ||
        width == 0u || height == 0u || width > BAO_EPD_WIDTH || (width & 7u) != 0u ||
        (uint32_t)width * (uint32_t)height > (BAO_EPD_WIDTH * BAO_EPD_HEIGHT)) {
        return BAO_ERR_INVAL;
    }

    size_t plane_bytes = ((size_t)width >> 3) * (size_t)height;
    memset(out_1bpp, 0u, plane_bytes);

    int16_t err_ring[3][BAO_EPD_WIDTH + 4u];
    memset(err_ring, 0, sizeof(err_ring));

    for (uint16_t y = 0u; y < height; ++y) {
        uint16_t r0 = (uint16_t)(y % 3u);
        uint16_t r1 = (uint16_t)((y + 1u) % 3u);
        uint16_t r2 = (uint16_t)((y + 2u) % 3u);
        size_t row_off = (size_t)y * (size_t)width;

        for (uint16_t x = 0u; x < width; ++x) {
            uint16_t xi = (uint16_t)(x + 1u);
            int16_t val = clamp_atkinson_i16((int32_t)gray8[row_off + x] + (int32_t)err_ring[r0][xi]);
            err_ring[r0][xi] = 0;

            bool white    = (val >= 128);
            int16_t quant = white ? 255 : 0;
            int16_t err   = clamp_atkinson_i16((int32_t)val - (int32_t)quant);
            int16_t share = (int16_t)(err / 8);

            err_ring[r0][xi + 1u] = clamp_atkinson_i16((int32_t)err_ring[r0][xi + 1u] + share);
            err_ring[r0][xi + 2u] = clamp_atkinson_i16((int32_t)err_ring[r0][xi + 2u] + share);
            err_ring[r1][xi - 1u] = clamp_atkinson_i16((int32_t)err_ring[r1][xi - 1u] + share);
            err_ring[r1][xi]      = clamp_atkinson_i16((int32_t)err_ring[r1][xi]      + share);
            err_ring[r1][xi + 1u] = clamp_atkinson_i16((int32_t)err_ring[r1][xi + 1u] + share);
            err_ring[r2][xi]      = clamp_atkinson_i16((int32_t)err_ring[r2][xi]      + share);

            if (white) {
                size_t p_idx = row_off + x;
                out_1bpp[p_idx >> 3] |= (uint8_t)(1u << (7u - (p_idx & 7u)));
            }
        }
        memset(err_ring[r0], 0, sizeof(err_ring[r0]));
    }
    return BAO_OK;
}
