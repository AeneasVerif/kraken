/*
 * bao_frontlight_wifi_companion.c — BaoInk-X4P Rev K Standalone Frontlight PWM1,
 *                                   ESP32-C5HF4 BIO SPI, `SN74AXC4T774` `I_off` & `iTWT` Power-Down
 */

#include "bao_frontlight_wifi_companion.h"
#include "bao_boot_stage.h"
#include "bao_i2c_sensors.h"
#include "bao_verified_kernels.h"

/* =========================================================================
 * 1. Dual Warm/Cool Frontlight (PWM1[1:2] PB1/PB2, 25 kHz 10-bit)
 * ========================================================================= */

/* Verbatim gamma 1.6554 LUT: round(65535 * (p / 100)^1.6554) */
const uint16_t BAO_FL_GAMMA_LUT[101] = {
        0u,    32u,   101u,   197u,   318u,   460u,   622u,   803u,  1001u,  1217u,
     1449u,  1697u,  1960u,  2237u,  2529u,  2835u,  3155u,  3488u,  3834u,  4193u,
     4565u,  4949u,  5345u,  5753u,  6173u,  6604u,  7047u,  7502u,  7967u,  8444u,
     8931u,  9429u,  9938u, 10457u, 10987u, 11527u, 12077u, 12638u, 13208u, 13789u,
    14379u, 14979u, 15588u, 16208u, 16836u, 17474u, 18122u, 18779u, 19445u, 20120u,
    20804u, 21497u, 22200u, 22911u, 23631u, 24360u, 25097u, 25843u, 26598u, 27362u,
    28134u, 28914u, 29703u, 30500u, 31306u, 32120u, 32942u, 33772u, 34611u, 35457u,
    36312u, 37175u, 38045u, 38924u, 39811u, 40705u, 41608u, 42518u, 43436u, 44361u,
    45295u, 46236u, 47185u, 48141u, 49105u, 50076u, 51055u, 52042u, 53036u, 54037u,
    55046u, 56062u, 57086u, 58117u, 59155u, 60200u, 61253u, 62313u, 63380u, 64454u,
    65535u
};

static void pwm1_set_channel_10b(uint32_t ch, uint16_t duty10) {
    if (duty10 > BAO_FL_PWM_FULL_10B) {
        duty10 = BAO_FL_PWM_FULL_10B;
    }
    uint32_t reg_addr = BAO_PWM1_BASE + BAO_PWM_TH_CH(ch);
    uint32_t period   = BAO_FL_PWM_PERIOD_TICKS; /* 1750 @ 43.75 MHz / 25 kHz */

    /* Baochip-1x glitch-free 0..100% PWM recipe (pwm.c) */
    if (duty10 == 0u) {
        bao_mmio_write32(reg_addr, BAO_PWM_TH_MODE_CLEAR | 0u);
    } else if (duty10 >= BAO_FL_PWM_FULL_10B) {
        bao_mmio_write32(reg_addr, BAO_PWM_TH_MODE_SET | 0u);
    } else {
        uint32_t ticks = ((uint32_t)duty10 * period + (BAO_FL_PWM_FULL_10B / 2u)) / BAO_FL_PWM_FULL_10B;
        if (ticks == 0u) {
            ticks = 1u;
        }
        if (ticks >= period) {
            bao_mmio_write32(reg_addr, BAO_PWM_TH_MODE_SET | 0u);
        } else {
            bao_mmio_write32(reg_addr, BAO_PWM_TH_MODE_CLR_SET | (ticks - 1u));
        }
    }
}

void bao_fl_init(bao_frontlight_ctx_t *ctx, uint16_t min_hold_permille, uint16_t min_start_permille) {
    if (!ctx) {
        return;
    }
    memset(ctx, 0, sizeof(*ctx));
    ctx->min_hold_permille  = min_hold_permille;
    ctx->min_start_permille = min_start_permille;

    /* PB3 FL_BOOST_EN active-HIGH (start OFF; external 3.3k PD beats GPIOPU at POR) */
    bao_gpio_set_biosel(PIN_FL_BOOST_EN, false);
    bao_gpio_set_af(PIN_FL_BOOST_EN, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_FL_BOOST_EN, true);
    bao_gpio_set_pullup(PIN_FL_BOOST_EN, false);
    bao_gpio_write(PIN_FL_BOOST_EN, false);

    /* Route PB1 -> AF3 PWM1[1] (Cool), PB2 -> AF3 PWM1[2] (Warm) */
    bao_gpio_set_biosel(PIN_BAO_FL_COOL_PWM, false);
    bao_gpio_set_biosel(PIN_BAO_FL_WARM_PWM, false);
    bao_gpio_set_af(PIN_BAO_FL_COOL_PWM, BAO_IOX_AF3);
    bao_gpio_set_af(PIN_BAO_FL_WARM_PWM, BAO_IOX_AF3);
    bao_gpio_set_pullup(PIN_BAO_FL_COOL_PWM, false);
    bao_gpio_set_pullup(PIN_BAO_FL_WARM_PWM, false);

    /* Enable PWM1 clock gate, configure 25 kHz sawtooth counter (0..1749) */
    uint32_t cg = bao_mmio_read32(BAO_PWM_CG);
    bao_mmio_write32(BAO_PWM_CG, cg | (1u << BAO_FL_PWM_SLICE));
    bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_CMD, BAO_PWM_CMD_STOP | BAO_PWM_CMD_RESET);
    bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_CONFIG,
                     BAO_PWM_CFG_CLKSEL_PCLK | BAO_PWM_CFG_SAWTOOTH | BAO_PWM_CFG_PRESC(0u));
    bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_THRESHOLD,
                     ((BAO_FL_PWM_PERIOD_TICKS - 1u) << 16) | 0u);

    pwm1_set_channel_10b(BAO_FL_PWM_CH_COOL, 0u);
    pwm1_set_channel_10b(BAO_FL_PWM_CH_WARM, 0u);
    bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_CMD, BAO_PWM_CMD_UPDATE | BAO_PWM_CMD_START);
    ctx->enabled = true;
}

void bao_fl_compute_duties(const bao_frontlight_ctx_t *ctx, uint8_t brightness_pct,
                           uint8_t warm_pct, uint16_t *out_total10,
                           uint16_t *out_cool10, uint16_t *out_warm10) {
    if (brightness_pct > 100u) brightness_pct = 100u;
    if (warm_pct > 100u)       warm_pct = 100u;

    uint32_t total = 0u;
    if (brightness_pct > 0u) {
        total = ((uint32_t)BAO_FL_PWM_FULL_10B * BAO_FL_GAMMA_LUT[brightness_pct] + 32767u) / 65535u;
        if (total == 0u) {
            total = 1u; /* Guarantee 1% yields >= 1 LSB */
        }
        if (ctx && ctx->min_hold_permille > 0u) {
            uint32_t hold_floor = ((uint32_t)BAO_FL_PWM_FULL_10B * ctx->min_hold_permille + 500u) / 1000u;
            if (hold_floor > BAO_FL_PWM_FULL_10B) hold_floor = BAO_FL_PWM_FULL_10B;
            total = hold_floor + ((total * (BAO_FL_PWM_FULL_10B - hold_floor)) / BAO_FL_PWM_FULL_10B);
        }
    }

    /* M1 Kernel 2 (`flWarmCoolSplitKernel`): silicon-verified warm/cool 10-bit split */
    uint32_t packed = bao_verified_fl_warm_cool_split(total, (uint32_t)warm_pct);
    uint32_t warm   = packed & 0xFFFFu;
    uint32_t cool   = (packed >> 16) & 0xFFFFu;

    if (out_total10) *out_total10 = (uint16_t)total;
    if (out_cool10)  *out_cool10  = (uint16_t)cool;
    if (out_warm10)  *out_warm10  = (uint16_t)warm;
}

int bao_fl_set(bao_frontlight_ctx_t *ctx, uint8_t brightness_pct, uint8_t warm_pct) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (!ctx->enabled) {
        bao_fl_init(ctx, ctx->min_hold_permille, ctx->min_start_permille);
    }
    if (brightness_pct > 100u) brightness_pct = 100u;
    if (warm_pct > 100u)       warm_pct = 100u;

    uint16_t total10 = 0u, cool10 = 0u, warm10 = 0u;
    bao_fl_compute_duties(ctx, brightness_pct, warm_pct, &total10, &cool10, &warm10);

    ctx->kickstart_fired = false;
    if (total10 == 0u) {
        pwm1_set_channel_10b(BAO_FL_PWM_CH_COOL, 0u);
        pwm1_set_channel_10b(BAO_FL_PWM_CH_WARM, 0u);
        bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_CMD, BAO_PWM_CMD_UPDATE);
        bao_gpio_write(PIN_FL_BOOST_EN, false);
        ctx->boost_on = false;
    } else {
        /* Enable dual TPS61165DRVR frontlight boost power gate (PB3 = HIGH) */
        bao_gpio_write(PIN_FL_BOOST_EN, true);
        ctx->boost_on = true;

        /* Optional kick-start pulse when waking from 0 below startFloor */
        uint32_t start_floor = ((uint32_t)BAO_FL_PWM_FULL_10B * ctx->min_start_permille + 500u) / 1000u;
        if (ctx->last_total_duty10 == 0u && start_floor > 0u && total10 < start_floor) {
            uint16_t kw = (uint16_t)((start_floor * warm_pct + 50u) / 100u);
            uint16_t kc = (uint16_t)(start_floor - kw);
            pwm1_set_channel_10b(BAO_FL_PWM_CH_COOL, kc);
            pwm1_set_channel_10b(BAO_FL_PWM_CH_WARM, kw);
            bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_CMD, BAO_PWM_CMD_UPDATE);
            bao_delay_ms(BAO_FL_KICKSTART_MS);
            ctx->kickstart_fired = true;
        }

        pwm1_set_channel_10b(BAO_FL_PWM_CH_COOL, cool10);
        pwm1_set_channel_10b(BAO_FL_PWM_CH_WARM, warm10);
        bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_CMD, BAO_PWM_CMD_UPDATE);
    }

    ctx->brightness_pct    = brightness_pct;
    ctx->warm_pct          = warm_pct;
    ctx->last_total_duty10 = total10;
    ctx->last_cool_duty10  = cool10;
    ctx->last_warm_duty10  = warm10;
    return BAO_OK;
}

void bao_fl_prepare_deep_sleep(bao_frontlight_ctx_t *ctx) {
    /* Stop PWM1 and park PB1/PB2 strictly LOW (active-HIGH) + disable boost PB3 */
    bao_mmio_write32(BAO_PWM1_BASE + BAO_PWM_CMD, BAO_PWM_CMD_STOP);

    bao_gpio_set_af(PIN_BAO_FL_COOL_PWM, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_BAO_FL_COOL_PWM, false);
    bao_gpio_set_dir(PIN_BAO_FL_COOL_PWM, true);
    bao_gpio_write(PIN_BAO_FL_COOL_PWM, false);

    bao_gpio_set_af(PIN_BAO_FL_WARM_PWM, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_BAO_FL_WARM_PWM, false);
    bao_gpio_set_dir(PIN_BAO_FL_WARM_PWM, true);
    bao_gpio_write(PIN_BAO_FL_WARM_PWM, false);

    bao_gpio_set_af(PIN_FL_BOOST_EN, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_FL_BOOST_EN, false);
    bao_gpio_set_dir(PIN_FL_BOOST_EN, true);
    bao_gpio_write(PIN_FL_BOOST_EN, false);

    if (ctx) {
        ctx->enabled           = false;
        ctx->boost_on          = false;
        ctx->last_total_duty10 = 0u;
        ctx->last_cool_duty10  = 0u;
        ctx->last_warm_duty10  = 0u;
    }
}

/* =========================================================================
 * 2. ESP32-C5HF4 ESP-Hosted SPI Transport on 700 MHz BIO Core 0 (BIO4..BIO7)
 *
 * Verified errata-free RV32I BIO Core 0 SPI Mode 0 master machine code
 * (checkBioWords == true, checkBioRefinableWords == true):
 *   BIO4 (bit4) = SCLK out (-> C5 GPIO6 Pin 15),
 *   BIO5 (bit5) = MOSI out (-> C5 GPIO7 Pin 16),
 *   BIO6 (bit6) = MISO in  (<- C5 GPIO8 Pin 17),
 *   BIO7 (bit7) = CS# out  (-> C5 GPIO10 Pin 19).
 * ========================================================================= */
const uint32_t BAO_BIO_CORE0_SPI_IMEM[BAO_BIO_WIFI_IMEM_WORDS] = {
    0x0F000513u, 0x00050D13u, 0x0B000593u, 0x00058C13u,
    0x04000593u, 0x00058C93u, 0x08000593u, 0x00058A93u,
    0x00080513u, 0x01055593u, 0x01051613u, 0x01065613u,
    0x0015F693u, 0x00068863u, 0x07000713u, 0x00070B93u,
    0x00000A13u, 0x04060E63u, 0x00080693u, 0x00000713u,
    0x00800793u, 0x0806F293u, 0x0022D293u, 0x00028A93u,
    0x00000A13u, 0x0102E293u, 0x00028A93u, 0x000A8313u,
    0x00635313u, 0x00137313u, 0x00171713u, 0x00676733u,
    0x00000A13u, 0x00169693u, 0xFFF78793u, 0xFC0794E3u,
    0x00000A93u, 0x00070893u, 0xFFF60613u, 0xFA0616E3u,
    0x0025F693u, 0xF6068EE3u, 0x00000A13u, 0x08000713u,
    0x00070A93u, 0xF6DFF06Fu
};

static uint16_t esp_hosted_checksum(const uint8_t *buf, size_t len) {
    uint32_t sum = 0u;
    for (size_t i = 0u; i < len; ++i) {
        sum += buf[i];
    }
    return (uint16_t)(sum & 0xFFFFu);
}

int bao_wifi_power_on(bao_wifi_ctx_t *ctx, uint32_t spi_hz) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (spi_hz == 0u || spi_hz > 25000000u) {
        spi_hz = 20000000u;
    }

    /* Rev K K5: Enable U_WIFI_SW TPS22919DCKR load switch (PB15 active-HIGH: 1=ON, 0=OFF, GPIOPU=0;
     * external 1.0 kOhm PD R_WIFI_EN_PD holds <= 0.198 V < 0.35 V V_IL_max during POR!) */
    bao_power_set_rail_tps22919(PIN_WIFI_PWR_EN, true);
    bao_delay_ms(5u);

    /* Release ESP32-C5HF4 CHIP_PU (PB10 HIGH -> Q_WIFI_ISO1 Ch1 -> Pin 7, GPIOPU=0) */
    bao_gpio_set_biosel(PIN_BAO_WIFI_CHIP_PU, false);
    bao_gpio_set_af(PIN_BAO_WIFI_CHIP_PU, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_BAO_WIFI_CHIP_PU, false);
    bao_gpio_write(PIN_BAO_WIFI_CHIP_PU, true);
    bao_gpio_set_dir(PIN_BAO_WIFI_CHIP_PU, true);
    bao_delay_ms(20u);

    /* Configure HANDSHAKE (PB8 <- U_WIFI_LVL2 Ch3) & DATA_READY (PB9 <- U_WIFI_LVL2 Ch4 + PF1 wake!) */
    bao_gpio_set_af(PIN_BAO_WIFI_HANDSHAKE,  BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BAO_WIFI_HANDSHAKE, false);
    bao_gpio_set_pullup(PIN_BAO_WIFI_HANDSHAKE, false);
    bao_iox_intcr_config(BAO_INTCR_WIFI_HANDSHAKE, PIN_BAO_WIFI_HANDSHAKE, BAO_INTCR_MODE_RISE, true, false);
    bao_iox_intfr_clear(BAO_INTCR_WIFI_HANDSHAKE);

    bao_gpio_set_af(PIN_BAO_WIFI_DATA_READY,  BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BAO_WIFI_DATA_READY, false);
    bao_gpio_set_pullup(PIN_BAO_WIFI_DATA_READY, false);
    bao_iox_intcr_config(BAO_INTCR_WIFI_DATA_READY, PIN_BAO_WIFI_DATA_READY, BAO_INTCR_MODE_RISE, true, true);
    bao_iox_intfr_clear(BAO_INTCR_WIFI_DATA_READY);

    /* Rev K K6: Ensure PF0 & PF1 (open-drain WIFI_DATA_READY via Q_WIFI_ISO1 Ch2) are AON inputs */
    bao_aon_configure_wake_inputs();

    /* Stop BIO Core 0 cleanly via E15 ebreak park sentinel without disturbing Core 3 DMA */
    bao_bio_park_and_stop_core(BAO_BIO_WIFI_CORE_ID);
    bao_mmio_write32(BAO_BIO_FIFO_CLR, (1u << 0) | (1u << 1));

    /* Load BIO Core 0 IMEM with double-read verification */
    uint32_t imem_base = BAO_BIO_IMEM_BASE(BAO_BIO_WIFI_CORE_ID);
    for (uint32_t i = 0u; i < BAO_BIO_WIFI_IMEM_WORDS; ++i) {
        uint32_t addr = imem_base + (i * 4u);
        bao_mmio_write32(addr, BAO_BIO_CORE0_SPI_IMEM[i]);
        (void)bao_mmio_read32(addr);
        if (bao_mmio_read32(addr) != BAO_BIO_CORE0_SPI_IMEM[i]) {
            return BAO_ERR_IO;
        }
    }

    /* Program QDIV0 for 2*spi_hz quantum ticks from 700 MHz FCLK */
    uint32_t qdiv_int = BAO_FCLK_BIO_HZ / (2u * spi_hz);
    if (qdiv_int < 1u) {
        qdiv_int = 1u;
    }
    bao_mmio_write32(BAO_BIO_QDIV(BAO_BIO_WIFI_CORE_ID), (qdiv_int & 0xFFFFu) << 16);

    /* Hand PB4..PB7 (BIO4..BIO7) to BIO Core 0 via IOX_BIOSEL */
    bao_gpio_set_biosel(PIN_WIFI_SPI_CLK,  true);
    bao_gpio_set_biosel(PIN_WIFI_SPI_MOSI, true);
    bao_gpio_set_biosel(PIN_WIFI_SPI_MISO, true);
    bao_gpio_set_biosel(PIN_WIFI_SPI_CS_N, true);

    /* Start + restart BIO Core 0 */
    uint32_t ctrl = bao_mmio_read32(BAO_BIO_CTRL) & 0x0Fu;
    ctrl |= BAO_BIO_CTRL_EN(BAO_BIO_WIFI_CORE_ID);
    bao_mmio_write32(BAO_BIO_CTRL, ctrl | BAO_BIO_CTRL_RESTART(BAO_BIO_WIFI_CORE_ID) |
                                   BAO_BIO_CTRL_CLKDIV_RST(BAO_BIO_WIFI_CORE_ID));

    ctx->powered    = true;
    ctx->bio_loaded = true;
    ctx->spi_hz     = spi_hz;
    return BAO_OK;
}

int bao_wifi_power_off(bao_wifi_ctx_t *ctx) {
    /* Stop BIO Core 0 cleanly via E15 ebreak park while preserving other cores */
    bao_bio_park_and_stop_core(BAO_BIO_WIFI_CORE_ID);

    /* Rev K K4: Park ALL 9 U1 <-> ESP32-C5HF4 lines (PA3/PA4 + PB4..PB10) with BIOSEL=0, AF0,
     * OUT=0, OE=0, GPIOPU=0 BEFORE cutting PB15; 2x SN74AXC4T774RSVR enter 0.1 uA I_off Hi-Z! */
    bao_wifi_park_isolated_pins_off();

    /* Rev K K5: Cut U_WIFI_SW TPS22919DCKR load switch (PB15 active-HIGH: 0 = OFF, GPIOPU = 0
     * so 0.00 uA leaks into external 1.0 kOhm R_WIFI_EN_PD!) */
    bao_power_set_rail_tps22919(PIN_WIFI_PWR_EN, false);

    if (ctx) {
        ctx->powered            = false;
        ctx->itwt_standby_armed = false;
    }
    return BAO_OK;
}

int bao_wifi_bio_spi_xfer(bao_wifi_ctx_t *ctx, const uint8_t *tx, uint8_t *rx,
                          uint16_t len, bool assert_cs, bool deassert_cs) {
    if (!ctx || !ctx->powered || !ctx->bio_loaded) {
        return BAO_ERR_INVAL;
    }
    uint32_t flags = (assert_cs ? BAO_WIFI_SPI_FLAG_CS_LO : 0u) |
                     (deassert_cs ? BAO_WIFI_SPI_FLAG_CS_HI : 0u);
    uint32_t hdr = (flags << 16) | (uint32_t)len;

    /* Push header word into FIFO0 */
    bao_mmio_write32(BAO_BIO_TXF(0u), hdr);

    /* Stream bytes respecting 9-word BIO FIFO depth (E8) */
    for (uint16_t i = 0u; i < len; ++i) {
        uint32_t guard = 100000u;
        while (((bao_mmio_read32(BAO_BIO_FLEVEL) >> 0) & 0xFu) >= 8u) {
            if (--guard == 0u) {
                return BAO_ERR_TIMEOUT;
            }
        }
        bao_mmio_write32(BAO_BIO_TXF(0u), tx ? (uint32_t)tx[i] : 0x00u);

        guard = 100000u;
        while (((bao_mmio_read32(BAO_BIO_FLEVEL) >> 4) & 0xFu) == 0u) {
            if (--guard == 0u) {
                return BAO_ERR_TIMEOUT;
            }
        }
        uint8_t b = (uint8_t)(bao_mmio_read32(BAO_BIO_RXF(1u)) & 0xFFu);
        if (rx) {
            rx[i] = b;
        }
    }
    return BAO_OK;
}

int bao_wifi_esp_hosted_txrx(bao_wifi_ctx_t *ctx, uint8_t if_type,
                             const uint8_t *tx_payload, uint16_t tx_len,
                             uint8_t *rx_payload, uint16_t rx_max, uint16_t *out_rx_len) {
    if (!ctx || !ctx->powered || tx_len > 256u || rx_max > 256u) {
        return BAO_ERR_INVAL;
    }

    /*
     * NEW-7: Physically Realizable 2-Phase Split-Transaction ESP-Hosted SPI Protocol:
     *   - Phase 1: Host waits for HANDSHAKE (PB8) HIGH, clocks out `12 B hdr + tx_len REQ`
     *              on MOSI (ignoring simultaneous MISO idle bytes), and deasserts CS#.
     *   - C5 Slave RX callback parses REQ asynchronously, executes RPC, stages `12 B hdr + RSP`
     *              into SPI2-slave TX DMA buffer, and asserts DATA_READY (PB9) HIGH.
     *   - Phase 2: Host waits (bounded timeout + WDT pet) for DATA_READY (PB9) HIGH, asserts CS#,
     *              clocks out staged RSP frame from MISO, and deasserts CS#!
     */
    uint32_t guard = 10000u;
    while (!bao_gpio_read(PIN_WIFI_HANDSHAKE)) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
        if ((guard & 255u) == 0u) {
            bao_wdt_pet();
        }
        bao_delay_us(10u);
    }
    bao_iox_intfr_clear(BAO_INTCR_WIFI_HANDSHAKE);
    bao_iox_intfr_clear(BAO_INTCR_WIFI_DATA_READY);

    uint8_t tx_frame[BAO_ESP_HOSTED_HDR_SIZE + 256u];
    uint16_t req_frame_len = (uint16_t)(BAO_ESP_HOSTED_HDR_SIZE + tx_len);
    memset(tx_frame, 0, req_frame_len);

    tx_frame[0] = (uint8_t)(if_type & 0x0Fu);
    tx_frame[1] = 0x00u;
    tx_frame[2] = (uint8_t)(tx_len & 0xFFu);
    tx_frame[3] = (uint8_t)(tx_len >> 8);
    tx_frame[4] = (uint8_t)(BAO_ESP_HOSTED_HDR_SIZE & 0xFFu);
    tx_frame[5] = 0u;
    tx_frame[8] = (uint8_t)(ctx->tx_seq & 0xFFu);
    tx_frame[9] = (uint8_t)(ctx->tx_seq >> 8);
    ctx->tx_seq++;
    if (tx_payload && tx_len > 0u) {
        memcpy(&tx_frame[BAO_ESP_HOSTED_HDR_SIZE], tx_payload, tx_len);
    }
    uint16_t cksum = esp_hosted_checksum(tx_frame, req_frame_len);
    tx_frame[6] = (uint8_t)(cksum & 0xFFu);
    tx_frame[7] = (uint8_t)(cksum >> 8);

    /* Phase 1: Clock out REQ frame on MOSI (ignoring simultaneous MISO idle bytes) & release CS# */
    int rc = bao_wifi_bio_spi_xfer(ctx, tx_frame, NULL, req_frame_len, true, true);
    if (rc != BAO_OK) {
        return rc;
    }

    /* Phase 2: Wait for C5 slave to stage RSP into SPI2 TX DMA & assert DATA_READY (PB9) HIGH */
    guard = 20000u;
    while (!bao_gpio_read(PIN_WIFI_DATA_READY)) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
        if ((guard & 255u) == 0u) {
            bao_wdt_pet();
        }
        bao_delay_us(10u);
    }

    uint8_t rx_frame[BAO_ESP_HOSTED_HDR_SIZE + 256u];
    uint16_t rsp_frame_len = (uint16_t)(BAO_ESP_HOSTED_HDR_SIZE + rx_max);
    memset(rx_frame, 0, rsp_frame_len);

    rc = bao_wifi_bio_spi_xfer(ctx, NULL, rx_frame, rsp_frame_len, true, true);
    bao_iox_intfr_clear(BAO_INTCR_WIFI_DATA_READY);
    if (rc != BAO_OK) {
        return rc;
    }

    uint16_t rx_len = (uint16_t)((uint16_t)rx_frame[2] | ((uint16_t)rx_frame[3] << 8));
    uint16_t rx_off = (uint16_t)((uint16_t)rx_frame[4] | ((uint16_t)rx_frame[5] << 8));
    uint16_t rx_chk = (uint16_t)((uint16_t)rx_frame[6] | ((uint16_t)rx_frame[7] << 8));

    if (rx_len > 0u && rx_off >= BAO_ESP_HOSTED_HDR_SIZE &&
        (uint32_t)rx_off + rx_len <= rsp_frame_len) {
        rx_frame[6] = 0u;
        rx_frame[7] = 0u;
        uint16_t calc = esp_hosted_checksum(rx_frame, (size_t)rx_off + (size_t)rx_len);
        if (calc != rx_chk) {
            return BAO_ERR_CRC;
        }
        uint16_t copy_n = (rx_len <= rx_max) ? rx_len : rx_max;
        if (rx_payload && copy_n > 0u) {
            memcpy(rx_payload, &rx_frame[rx_off], copy_n);
        }
        if (out_rx_len) {
            *out_rx_len = copy_n;
        }
    } else if (out_rx_len) {
        *out_rx_len = 0u;
    }

    return BAO_OK;
}

static size_t wifi_cstr_bounded_len(const char *s, size_t cap) {
    size_t n = 0u;
    while (n < cap && s[n] != '\0') {
        n++;
    }
    return n;
}

int bao_wifi_rpc_connect_ap(bao_wifi_ctx_t *ctx, const char *ssid, const char *pass,
                            uint8_t out_ipv4_opt[4]) {
    if (!ctx || !ctx->powered || !ssid || !pass) {
        return BAO_ERR_INVAL;
    }
    size_t ssid_len = wifi_cstr_bounded_len(ssid, 65u);
    size_t pass_len = wifi_cstr_bounded_len(pass, 65u);
    if (ssid_len == 0u || ssid_len > 64u || pass_len > 64u) {
        return BAO_ERR_INVAL;
    }

    uint8_t req[3u + 128u];
    uint8_t resp[32u];
    uint16_t rx_len = 0u;

    req[0] = BAO_WIFI_RPC_OP_CONNECT_AP;
    req[1] = (uint8_t)ssid_len;
    req[2] = (uint8_t)pass_len;
    memcpy(&req[3], ssid, ssid_len);
    if (pass_len > 0u) {
        memcpy(&req[3u + ssid_len], pass, pass_len);
    }

    int rc = bao_wifi_esp_hosted_txrx(ctx, BAO_ESP_HOSTED_IF_PRIV,
                                      req, (uint16_t)(3u + ssid_len + pass_len),
                                      resp, sizeof(resp), &rx_len);
    if (rc != BAO_OK) {
        return rc;
    }
    if (rx_len < 6u || resp[0] != BAO_WIFI_RPC_STATUS_OK) {
        return BAO_ERR_IO;
    }
    if (out_ipv4_opt) {
        memcpy(out_ipv4_opt, &resp[2], 4u);
    }
    return BAO_OK;
}

int bao_wifi_rpc_fetch_book_chunk(bao_wifi_ctx_t *ctx, uint32_t book_id, uint32_t offset,
                                  uint8_t *dst, uint16_t max_len, uint16_t *out_chunk_len,
                                  uint32_t *out_total_size, bool *out_eof) {
    if (out_chunk_len)  *out_chunk_len  = 0u;
    if (out_total_size) *out_total_size = 0u;
    if (out_eof)        *out_eof        = false;

    if (!ctx || !ctx->powered || !dst || max_len == 0u || !out_chunk_len) {
        return BAO_ERR_INVAL;
    }
    uint16_t req_len = (max_len > BAO_WIFI_RPC_MAX_CHUNK_BYTES)
                           ? BAO_WIFI_RPC_MAX_CHUNK_BYTES
                           : max_len;

    uint8_t req[11];
    req[0]  = BAO_WIFI_RPC_OP_FETCH_BOOK_CHUNK;
    req[1]  = (uint8_t)(book_id & 0xFFu);
    req[2]  = (uint8_t)((book_id >> 8) & 0xFFu);
    req[3]  = (uint8_t)((book_id >> 16) & 0xFFu);
    req[4]  = (uint8_t)((book_id >> 24) & 0xFFu);
    req[5]  = (uint8_t)(offset & 0xFFu);
    req[6]  = (uint8_t)((offset >> 8) & 0xFFu);
    req[7]  = (uint8_t)((offset >> 16) & 0xFFu);
    req[8]  = (uint8_t)((offset >> 24) & 0xFFu);
    req[9]  = (uint8_t)(req_len & 0xFFu);
    req[10] = (uint8_t)((req_len >> 8) & 0xFFu);

    uint8_t resp[8u + BAO_WIFI_RPC_MAX_CHUNK_BYTES];
    uint16_t rx_len = 0u;
    int rc = bao_wifi_esp_hosted_txrx(ctx, BAO_ESP_HOSTED_IF_PRIV,
                                      req, sizeof(req),
                                      resp, (uint16_t)(8u + req_len), &rx_len);
    if (rc != BAO_OK) {
        return rc;
    }
    if (rx_len < 8u || resp[0] != BAO_WIFI_RPC_STATUS_OK) {
        return BAO_ERR_IO;
    }

    uint8_t  eof_flag   = resp[1];
    uint16_t chunk_len  = (uint16_t)((uint16_t)resp[2] | ((uint16_t)resp[3] << 8));
    uint32_t total_size = (uint32_t)resp[4] | ((uint32_t)resp[5] << 8) |
                          ((uint32_t)resp[6] << 16) | ((uint32_t)resp[7] << 24);
    if (chunk_len > req_len || ((uint32_t)8u + (uint32_t)chunk_len) > (uint32_t)rx_len) {
        return BAO_ERR_CORRUPT;
    }
    if (chunk_len > 0u) {
        memcpy(dst, &resp[8], chunk_len);
    }

    *out_chunk_len = chunk_len;
    if (out_total_size) {
        *out_total_size = total_size;
    }
    if (out_eof) {
        *out_eof = (eof_flag != 0u) || (chunk_len == 0u) ||
                   ((uint64_t)offset + (uint64_t)chunk_len >= (uint64_t)total_size);
    }
    return BAO_OK;
}

int bao_wifi_sync_book_to_fat32(bao_wifi_ctx_t *ctx, bao_fat32_vol_t *vol,
                                const char *ssid, const char *pass,
                                uint32_t book_id, const char *dst_path,
                                uint8_t *scratch_buf, uint32_t scratch_cap,
                                uint32_t *out_bytes_synced) {
    if (out_bytes_synced) {
        *out_bytes_synced = 0u;
    }
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (!vol || !ssid || !pass || !dst_path || !scratch_buf || scratch_cap == 0u) {
        (void)bao_wifi_power_off(ctx);
        return BAO_ERR_INVAL;
    }
    if (bao_storage_is_usb_msc_attached(vol)) {
        (void)bao_wifi_power_off(ctx);
        return BAO_ERR_LOCKED;
    }

    int rc = bao_wifi_power_on(ctx, 20000000u);
    if (rc != BAO_OK) {
        goto cleanup;
    }
    rc = bao_wifi_rpc_connect_ap(ctx, ssid, pass, NULL);
    if (rc != BAO_OK) {
        goto cleanup;
    }

    {
        uint32_t offset     = 0u;
        uint32_t max_rounds = (scratch_cap / BAO_WIFI_RPC_MAX_CHUNK_BYTES) + 4u;
        uint32_t rounds     = 0u;

        for (;;) {
            if (++rounds > max_rounds) {
                rc = BAO_ERR_TIMEOUT;
                goto cleanup;
            }
            if (offset >= scratch_cap) {
                rc = BAO_ERR_NOSPC;
                goto cleanup;
            }
            uint32_t rem = scratch_cap - offset;
            uint16_t ask = (rem > BAO_WIFI_RPC_MAX_CHUNK_BYTES)
                               ? BAO_WIFI_RPC_MAX_CHUNK_BYTES
                               : (uint16_t)rem;

            uint16_t got      = 0u;
            uint32_t total_sz = 0u;
            bool     eof      = false;
            rc = bao_wifi_rpc_fetch_book_chunk(ctx, book_id, offset,
                                               scratch_buf + offset, ask,
                                               &got, &total_sz, &eof);
            if (rc != BAO_OK) {
                goto cleanup;
            }
            if (total_sz > scratch_cap || (offset + got) > scratch_cap) {
                rc = BAO_ERR_NOSPC;
                goto cleanup;
            }
            offset += got;
            if (eof) {
                break;
            }
            if (got == 0u) {
                rc = BAO_ERR_IO;
                goto cleanup;
            }
        }

        rc = bao_fat32_write_file(vol, dst_path, scratch_buf, offset);
        if (rc == BAO_OK && out_bytes_synced) {
            *out_bytes_synced = offset;
        }
    }

cleanup:
    /* Guaranteed 0.1 uA TPS22919DCKR auto-power-off (PB15=0 + 9 Wi-Fi pins floated) on exit/error! */
    (void)bao_wifi_power_off(ctx);
    return rc;
}

/* =========================================================================
 * 3. Standalone BaoInk-X4P Rev E Power-Down & Optional ESP32-C5 UART0
 * ========================================================================= */

uint16_t bao_crc16_hdlc(const uint8_t *data, size_t len) {
    uint16_t crc = 0xFFFFu;
    if (!data && len > 0u) {
        return 0u;
    }
    for (size_t i = 0u; i < len; ++i) {
        crc ^= (uint16_t)data[i];
        for (uint32_t b = 0u; b < 8u; ++b) {
            if ((crc & 1u) != 0u) {
                crc = (uint16_t)((crc >> 1) ^ 0x8408u);
            } else {
                crc = (uint16_t)(crc >> 1);
            }
        }
    }
    return (uint16_t)(~crc);
}

int bao_esp_uart0_init(uint32_t baud) {
    if (baud == 0u) {
        baud = BAO_ESP_UART_DEFAULT_BAUD;
    }
    bao_gpio_set_af(PIN_ESP_UART_RX, BAO_IOX_AF1); /* PA3 = UART0_RX_A */
    bao_gpio_set_af(PIN_ESP_UART_TX, BAO_IOX_AF1); /* PA4 = UART0_TX_A */
    bao_gpio_set_pullup(PIN_ESP_UART_RX, true);

    uint32_t cg = bao_mmio_read32(BAO_UDMA_CTRL_CG);
    bao_mmio_write32(BAO_UDMA_CTRL_CG, cg | BAO_UDMA_CG_UART0);

    uint32_t div = BAO_PERCLK_UDMA_HZ / baud;
    if (div < 2u) {
        div = 2u;
    }
    bao_mmio_write32(BAO_UDMA_UART0_BASE + BAO_UART_SETUP,
                     BAO_UART_SETUP_BITS_8 | BAO_UART_SETUP_TX_EN |
                     BAO_UART_SETUP_RX_EN  | BAO_UART_SETUP_DIV(div));
    return BAO_OK;
}

int bao_esp_uart0_tx(const uint8_t *data, size_t len) {
    if (!data || len == 0u || len > 4096u) {
        return BAO_ERR_INVAL;
    }
    if (!bao_addr_is_safe_dma(BAO_DMA_UART0_TX_ADDR, (uint32_t)len)) {
        return BAO_ERR_DMA_UNSAFE;
    }
    memcpy(bao_ifram_ptr(BAO_DMA_UART0_TX_ADDR), data, len);
    bao_fence();

    bao_mmio_write32(BAO_UDMA_UART0_BASE + BAO_UDMA_TX_SADDR, BAO_DMA_UART0_TX_ADDR);
    bao_mmio_write32(BAO_UDMA_UART0_BASE + BAO_UDMA_TX_SIZE,  (uint32_t)len);
    bao_mmio_write32(BAO_UDMA_UART0_BASE + BAO_UDMA_TX_CFG,   BAO_UDMA_CFG_EN | BAO_UDMA_CFG_SIZE_8);

    uint32_t guard = 200000u;
    while (bao_mmio_read32(BAO_UDMA_UART0_BASE + BAO_UDMA_TX_SIZE) != 0u ||
           (bao_mmio_read32(BAO_UDMA_UART0_BASE + BAO_UART_STATUS) & BAO_UART_STATUS_TX_BUSY) != 0u) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
    }
    return BAO_OK;
}

int bao_enter_deep_sleep_power_down(bao_frontlight_ctx_t *fl_ctx,
                                    bao_wifi_ctx_t *wifi_ctx,
                                    bool enable_rtc_wake,
                                    uint32_t sleep_cookie) {
    /* 1. Park frontlight LOW */
    bao_fl_prepare_deep_sleep(fl_ctx);

    /*
     * 2. Rev K K4 + K5 + K6 + K3 Wi-Fi Rail & Bus Handling:
     *    - Default (`!keep_wifi_itwt`): cut `U_WIFI_SW` (`PB15 = 0`, `GPIOPU = 0`) and park all 9
     *      `BAO_WIFI_SPI_*` / `BAO_ESP_UART_*` pins (`OUT=0, OE=0, PU=0`; `2x SN74AXC4T774RSVR`
     *      `VCCB=0 V` `I_off` `0.1 uA` zero back-feed!).
     *    - Companion `iTWT` Standby (`wifi_ctx->powered && wifi_ctx->itwt_standby_armed`): keep
     *      `ESP32-C5` powered (`PB15 = 1, PU = 0`, `PB10 CHIP_PU = 1, PU = 0`) on its `32.768 kHz`
     *      `Y_C5_32K` slow clock (`~350 uA` Wi-Fi 6 `iTWT`), park BIO Core 0 & `A->B` outputs idle
     *      (`CLK=0, MOSI=0, CS_N=1, UART_TX=1`, `PU=0`), and let `WIFI_DATA_READY` (`U_WIFI_LVL2`
     *      Ch4 -> `Q_WIFI_ISO1` Ch2 open-drain inverter -> `PF1`) wake sleeping `Baochip-1x`!
     */
    const bool keep_wifi_itwt =
        (wifi_ctx != NULL && wifi_ctx->powered && wifi_ctx->itwt_standby_armed);
    if (keep_wifi_itwt) {
        bao_bio_park_and_stop_core(BAO_BIO_WIFI_CORE_ID);
        const bao_pin_t b_to_a_pins[4] = {
            PIN_BAO_WIFI_SPI_MISO, PIN_BAO_ESP_UART_RX,
            PIN_BAO_WIFI_HANDSHAKE, PIN_BAO_WIFI_DATA_READY
        };
        for (size_t i = 0u; i < 4u; ++i) {
            bao_gpio_set_biosel(b_to_a_pins[i], false);
            bao_gpio_set_af(b_to_a_pins[i], BAO_IOX_AF0);
            bao_gpio_set_dir(b_to_a_pins[i], false);
            bao_gpio_set_pullup(b_to_a_pins[i], false);
        }
        const bao_pin_t a_to_b_low[2] = { PIN_BAO_WIFI_SPI_CLK, PIN_BAO_WIFI_SPI_MOSI };
        for (size_t i = 0u; i < 2u; ++i) {
            bao_gpio_set_biosel(a_to_b_low[i], false);
            bao_gpio_set_af(a_to_b_low[i], BAO_IOX_AF0);
            bao_gpio_set_pullup(a_to_b_low[i], false);
            bao_gpio_write(a_to_b_low[i], false);
            bao_gpio_set_dir(a_to_b_low[i], true);
        }
        const bao_pin_t a_to_b_high[3] = {
            PIN_BAO_WIFI_CS_N, PIN_BAO_ESP_UART_TX, PIN_BAO_WIFI_CHIP_PU
        };
        for (size_t i = 0u; i < 3u; ++i) {
            bao_gpio_set_biosel(a_to_b_high[i], false);
            bao_gpio_set_af(a_to_b_high[i], BAO_IOX_AF0);
            bao_gpio_set_pullup(a_to_b_high[i], false);
            bao_gpio_write(a_to_b_high[i], true);
            bao_gpio_set_dir(a_to_b_high[i], true);
        }
        bao_iox_intcr_config(BAO_INTCR_WIFI_DATA_READY, PIN_BAO_WIFI_DATA_READY,
                             BAO_INTCR_MODE_RISE, true, true);
        bao_power_set_rail_tps22919(PIN_WIFI_PWR_EN, true);
    } else {
        (void)bao_wifi_power_off(wifi_ctx);
    }

    /* 3. Rev K K5: Park Touch/SD/EPD buses zero-backfeed & cut U_TOUCH_SW (PB0=0), U_SD_SW (PC9=0),
     *    VBAT_SENSE (PC5=1), and U_PERIPH_SW (PA2=0) with GPIOPU=0 (0.00 uA into 1.0k POR PDs!) */
    bao_gpio_set_af(PIN_TOUCH_RST_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_TOUCH_RST_N, false);
    bao_gpio_write(PIN_TOUCH_RST_N, false);
    bao_gpio_set_dir(PIN_TOUCH_RST_N, true);

    bao_gpio_set_af(PIN_TOUCH_INT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_TOUCH_INT_N, false);
    bao_gpio_set_pullup(PIN_TOUCH_INT_N, false);
    bao_power_set_rail_tps22919(PIN_TOUCH_PWR_EN, false);

    const bao_pin_t sd_pins[4] = { PIN_SD_MOSI, PIN_SD_MISO, PIN_SD_CLK, PIN_SD_CS_N };
    for (size_t i = 0u; i < 4u; ++i) {
        bao_gpio_set_biosel(sd_pins[i], false);
        bao_gpio_set_af(sd_pins[i], BAO_IOX_AF0);
        bao_gpio_set_dir(sd_pins[i], false);
        bao_gpio_write(sd_pins[i], false);
        bao_gpio_set_pullup(sd_pins[i], false);
    }
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN, false);

    bao_gpio_set_af(PIN_VBAT_SENSE_EN_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_VBAT_SENSE_EN_N, false);
    bao_gpio_write(PIN_VBAT_SENSE_EN_N, true);
    bao_gpio_set_dir(PIN_VBAT_SENSE_EN_N, true);

    bao_epd_park_pins_zero_backfeed();
    bao_power_set_rail_tps22919(PIN_PERIPH_PWR_EN, false);

    /* 4. Guarantee open-drain alert & spare pins (PA5/PA6/PF4/PF5/PC6) stay INPUT/PU=0 & PC13 Hi-Z */
    bao_gpio_set_dir(PIN_CHG_STAT2_N,  false);
    bao_gpio_set_pullup(PIN_CHG_STAT2_N, false);
    bao_gpio_set_dir(PIN_PA6_SPARE_NC, false);
    bao_gpio_set_pullup(PIN_PA6_SPARE_NC, false);
    bao_gpio_set_dir(PIN_CHG_STAT1_N,  false);
    bao_gpio_set_pullup(PIN_CHG_STAT1_N, false);
    bao_gpio_set_dir(PIN_CW_ALRT_N,    false);
    bao_gpio_set_pullup(PIN_CW_ALRT_N, false);

    bao_gpio_set_af(PIN_PC6_SPARE_NC, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_PC6_SPARE_NC, false);
    bao_gpio_set_pullup(PIN_PC6_SPARE_NC, false);

    bao_gpio_set_af(PIN_USB_SE0_PROG_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_USB_SE0_PROG_N, false);
    bao_gpio_write(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_pullup(PIN_USB_SE0_PROG_N, false);

    /* 5. Persist wake cookie in AORAM (skip erratum words 0x5030_0000 & 0x5030_2000!) */
    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, sleep_cookie);

    /* 6. Rev K K6 + P14: Configure PF0 (direct BTN_PWR_SENSE_N) & PF1 (wired-OR VBUS / open-drain
     *    WIFI_DATA_READY via U_WIFI_LVL2 Ch4 -> Q_WIFI_ISO1 Ch2!) as active-LOW AON wake inputs! */
    bao_aon_configure_wake_inputs();

    /*
     * Program PMU_WKUPMASK = ((0x3FF & ~wake_sources) << 8)
     *   0 = unmasked wake source, 1 = masked
     *   Arm PF0 (bit 8 -> mask bit 16, direct BTN_PWR_SENSE_N) & PF1 (bit 9 -> mask bit 17)
     *   [+ internal 32.768 kHz AO-RTC bit 1 -> mask bit 9 when enable_rtc_wake=true]
     */
    uint32_t wake_src = BAO_PMU_WAKE_PF0 | BAO_PMU_WAKE_PF1;
    if (enable_rtc_wake) {
        bao_int_rtc_init_32k_xtal();
        wake_src |= BAO_PMU_WAKE_RTC;
    }
    uint32_t wkupmask = ((0x3FFu & ~wake_src) << 8);
    bao_wdt_disable();
    bao_mmio_write32(BAO_PMU_WKUPMASK, wkupmask);
    bao_mmio_write32(BAO_PMU_CRPD, BAO_PMU_CRPD_DEFAULT);
    bao_fence();
    /* Enter Baochip-1x 0.5 mA Power-Down state */
    bao_mmio_write32(BAO_PMU_PDAR, BAO_PMU_PDAR_ENTER);
    return BAO_OK;
}
