/*
 * c5_app_main.c — Deterministic Per-Board Freestanding RV32IMAC ESP32-C5HF4 Rev K Companion Firmware
 *
 * Round-8b Closures (R1R8-H2 / R2K8-H1, R1R8-H3, R3-M2, R1R8-L3, R2K8-L6):
 *   1. ZERO runtime GPIO0 FOUT board-identity guessing (`detect_board2_ext_32k_fout_on_gpio0()`
 *      is completely eliminated!). Explicit deterministic per-board `0xE9` (`chip_id = 0x0017`)
 *      images are compiled via `-DC5_TARGET_BOARD=2` (Board 2 `TTInk-X4P`) and
 *      `-DC5_TARGET_BOARD=1` (Board 1 `BaoInk-X4P`).
 *   2. Board 2 (`C5_TARGET_BOARD == 2`):
 *        - Immediately at `t = 0`, keeps `LP_CLKRST` safely on internal `RC_SLOW (0u)`, initializes
 *          `SYSTIMER` (`16 ticks/us` from `48 MHz` XTAL) + `UART0` (`1.000 Mbps` w/ `UART_REG_UPDATE`),
 *          and unconditionally executes `c5_tt_cold_boot_select_tile()` (with up to 3 clean `S4-VULN-1`
 *          attempts so a transient bench-attach miss never permanently locks `TT` in reset!) even while
 *          Epson `RX8130CE` `FOUT` (`t_str = 0.19 s typ / 1.0 s max`) is still completely static `0`!
 *        - Inside the main service loop, non-blockingly monitors `SYSTIMER` uptime and `GPIO0` edges,
 *          and promotes `LP_CLKRST` to `OSC_SLOW (3u)` (`PCR_32K_SEL = 2u`) ONLY after `uptime >= 1.20 s`
 *          AND `>= 8` clean `32.768 kHz` edges have been observed (reverting to `RC_SLOW (0u)` on
 *          `C5_CMD_PREPARE_C5_OFF` / power-off!).
 *   3. Board 1 (`C5_TARGET_BOARD == 1`):
 *        - Unconditionally runs the Board-1 2-phase `ESP-Hosted` `SPI2` slave loop, powers on `Y_C5_32K`
 *          (`LP_CLKRST_XTAL32K` `DRES/DGM/DBUF=1/DAC` + `PMU_HP_SLEEP_XPD_XTAL32K`) while keeping
 *          `LP_CLKRST` on `RC_SLOW (0u)`, and switches to `XTAL32K (1u)` non-blockingly only after
 *          `SYSTIMER` uptime `>= 500 ms`!
 */

#include "c5_tt_boot_mux.h"

#ifndef C5_TARGET_BOARD
#define C5_TARGET_BOARD 2
#endif

#if (C5_TARGET_BOARD != 1) && (C5_TARGET_BOARD != 2)
#error "C5_TARGET_BOARD must be explicitly 1 (BaoInk-X4P) or 2 (TTInk-X4P)"
#endif

#if defined(__riscv)
void *memcpy(void *dst, const void *src, size_t n);
void *memset(void *dst, int c, size_t n);

void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t       *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = s[i];
    }
    return dst;
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    uint8_t  v = (uint8_t)c;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = v;
    }
    return dst;
}
#endif

#define C5_DEFAULT_TTIHP27A_TILE_ID 17u

static c5_boot_ctx_t g_c5_ctx;
static uint8_t       g_spi2_rx_buf[C5_ESP_HOSTED_HDR_SIZE + C5_ESP_HOSTED_MAX_PAYLOAD];
static uint8_t       g_spi2_tx_buf[C5_ESP_HOSTED_HDR_SIZE + C5_ESP_HOSTED_MAX_PAYLOAD];
static uint8_t       g_host_frame_buf[C5_BRIDGE_MAX_FRAME_BYTES];
static char          g_console_line[96];
static char          g_console_reply[160];

static inline uint32_t app_mmio_rd32(uint32_t addr) {
    return c5_bm_mmio_read32(addr);
}

static inline void app_mmio_wr32(uint32_t addr, uint32_t val) {
    c5_bm_mmio_write32(addr, val);
}

uint32_t c5_trap_dispatch(uint32_t mcause, uint32_t mepc, uint32_t mtval) {
    (void)mepc;
    (void)mtval;
    if ((mcause & 0x80000000u) != 0u) {
        return 0u;
    }
    return 1u;
}

static void spi2_slave_read_fifo_words(uint8_t *dst, uint16_t nbytes) {
    uint16_t words = (uint16_t)((nbytes + 3u) / 4u);
    if (words > 16u) {
        words = 16u;
    }
    for (uint16_t w = 0u; w < words; ++w) {
        uint32_t v = app_mmio_rd32(C5_SPI2_W0_REG + ((uint32_t)w * 4u));
        uint16_t off = (uint16_t)(w * 4u);
        if (off < nbytes)          dst[off]      = (uint8_t)(v & 0xFFu);
        if ((off + 1u) < nbytes)   dst[off + 1u] = (uint8_t)((v >> 8) & 0xFFu);
        if ((off + 2u) < nbytes)   dst[off + 2u] = (uint8_t)((v >> 16) & 0xFFu);
        if ((off + 3u) < nbytes)   dst[off + 3u] = (uint8_t)((v >> 24) & 0xFFu);
    }
}

static void spi2_slave_write_fifo_words(const uint8_t *src, uint16_t nbytes) {
    uint16_t words = (uint16_t)((nbytes + 3u) / 4u);
    if (words > 16u) {
        words = 16u;
    }
    for (uint16_t w = 0u; w < words; ++w) {
        uint16_t off = (uint16_t)(w * 4u);
        uint32_t b0 = (off < nbytes)        ? (uint32_t)src[off]        : 0u;
        uint32_t b1 = ((off + 1u) < nbytes) ? (uint32_t)src[off + 1u]   : 0u;
        uint32_t b2 = ((off + 2u) < nbytes) ? (uint32_t)src[off + 2u]   : 0u;
        uint32_t b3 = ((off + 3u) < nbytes) ? (uint32_t)src[off + 3u]   : 0u;
        app_mmio_wr32(C5_SPI2_W0_REG + ((uint32_t)w * 4u),
                      b0 | (b1 << 8) | (b2 << 16) | (b3 << 24));
    }
}

static void usb_jtag_emit_ack(uint8_t rsp_code, uint8_t cmd, uint8_t seq) {
    const uint8_t rsp[5] = { C5_BRIDGE_MAGIC_0, C5_BRIDGE_MAGIC_1, rsp_code, cmd, seq };
    for (size_t i = 0u; i < sizeof(rsp); ++i) {
        app_mmio_wr32(C5_USB_JTAG_EP1_REG, (uint32_t)rsp[i]);
    }
    app_mmio_wr32(C5_USB_JTAG_EP1_CONF_REG, C5_USB_JTAG_WR_DONE);
}

static bool poll_host_binary_frame_byte(c5_boot_ctx_t *ctx, uint8_t rx_b, size_t *io_frame_pos) {
    size_t pos = *io_frame_pos;
    if (pos == 0u && rx_b != C5_BRIDGE_MAGIC_0) {
        return false;
    }
    if (pos == 1u && rx_b != C5_BRIDGE_MAGIC_1) {
        *io_frame_pos = 0u;
        return false;
    }
    if (pos >= sizeof(g_host_frame_buf)) {
        *io_frame_pos = 0u;
        return true;
    }
    g_host_frame_buf[pos++] = rx_b;
    *io_frame_pos = pos;

    if (pos >= C5_BRIDGE_HDR_LEN) {
        uint16_t plen = (uint16_t)((uint16_t)g_host_frame_buf[4] |
                                   ((uint16_t)g_host_frame_buf[5] << 8));
        if (plen > C5_BRIDGE_MAX_PAYLOAD) {
            *io_frame_pos = 0u;
            return true;
        }
        size_t need = (size_t)C5_BRIDGE_HDR_LEN + (size_t)plen + (size_t)C5_BRIDGE_CRC_LEN;
        if (pos == need) {
            uint8_t  cmd = g_host_frame_buf[2];
            uint8_t  seq = g_host_frame_buf[3];
            uint16_t got_crc = (uint16_t)((uint16_t)g_host_frame_buf[C5_BRIDGE_HDR_LEN + plen] |
                                          ((uint16_t)g_host_frame_buf[C5_BRIDGE_HDR_LEN + plen + 1u] << 8));
            uint16_t exp_crc = c5_crc16_hdlc(g_host_frame_buf, (size_t)C5_BRIDGE_HDR_LEN + plen);
            *io_frame_pos = 0u;
            if (got_crc != exp_crc) {
                usb_jtag_emit_ack(C5_RSP_NAK, cmd, seq);
            } else {
                if (cmd == C5_CMD_PREPARE_C5_OFF) {
                    /* Revert LP_CLKRST slow clock to internal RC_SLOW (0) before TTIHP27a cuts FOUT/WIFI! */
                    (void)c5_lp_clk_revert_to_rc_slow(ctx);
                }
                /* Wake sleeping TTIHP27a via C5_WAKE_TT_N (GPIO15) before forwarding frame! */
                (void)c5_wake_tt_pulse(ctx, C5_WAKE_TT_DEFAULT_PULSE_US);
                int frc = c5_bridge_send_frame_seq(
                    ctx, cmd, seq,
                    (plen > 0u) ? &g_host_frame_buf[C5_BRIDGE_HDR_LEN] : NULL, plen);
                if (cmd == C5_CMD_PREPARE_C5_OFF && frc == C5_OK) {
                    ctx->self_powered_off = true;
                }
                usb_jtag_emit_ack((frc == C5_OK) ? C5_RSP_ACK : C5_RSP_NAK, cmd, seq);
            }
        }
    }
    return true;
}

int c5_app_board1_cold_boot_init(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    c5_systimer_init();
    /* Zero ctx while preserving optional caller-supplied HAL in host tests if already populated */
    const bool has_custom_hal = (ctx->hal.gpio_config != NULL && ctx->hal.user != NULL);
    c5_hal_t saved_hal = ctx->hal;
    for (size_t i = 0u; i < sizeof(*ctx); ++i) {
        ((uint8_t *)ctx)[i] = 0u;
    }
    if (has_custom_hal) {
        ctx->hal = saved_hal;
    } else {
        c5_hal_init_baremetal(&ctx->hal);
        (void)c5_hal_bind_espidf_radio(&ctx->hal);
    }
    ctx->transport = C5_XPORT_SPI;

    /* Power on Y_C5_32K + PMU XPD_XTAL32K while keeping LP_CLKRST on RC_SLOW (0) during startup! */
    (void)c5_b1_xtal32k_start_nonblocking(ctx);

    (void)c5_esp_hosted_slave_init(ctx);
    app_mmio_wr32(C5_SPI2_DMA_INT_CLR_REG, C5_SPI2_TRANS_DONE_BIT);
    app_mmio_wr32(C5_SPI2_SLAVE_REG, C5_SPI2_SLAVE_MODE_BIT);
    return C5_OK;
}

void c5_app_board1_service_step(c5_boot_ctx_t *ctx, uint64_t now_us) {
    if (!ctx) {
        return;
    }
    c5_wdt_feed();
    /* Non-blockingly promote LP_CLKRST from RC_SLOW (0) -> XTAL32K (1) once uptime >= 500 ms! */
    (void)c5_b1_xtal32k_poll_promote(ctx, now_us);

    uint32_t int_raw = app_mmio_rd32(C5_SPI2_DMA_INT_RAW_REG);
    if ((int_raw & C5_SPI2_TRANS_DONE_BIT) != 0u) {
        app_mmio_wr32(C5_SPI2_DMA_INT_CLR_REG, C5_SPI2_TRANS_DONE_BIT);
        if (!ctx->hosted_data_ready_high) {
            spi2_slave_read_fifo_words(g_spi2_rx_buf, sizeof(g_spi2_rx_buf));
            if (c5_esp_hosted_slave_rx_req(ctx, g_spi2_rx_buf,
                                           (uint16_t)sizeof(g_spi2_rx_buf)) == C5_OK) {
                spi2_slave_write_fifo_words(ctx->hosted_tx_dma_buf,
                                            ctx->hosted_tx_dma_len);
            }
        } else {
            uint16_t sent = 0u;
            (void)c5_esp_hosted_slave_tx_rsp(ctx, g_spi2_tx_buf,
                                             (uint16_t)sizeof(g_spi2_tx_buf), &sent);
            if (sent == 0xFFFFu) {
                (void)c5_esp_hosted_handle_spi_frame(ctx, g_spi2_rx_buf,
                                                     g_spi2_tx_buf,
                                                     (uint16_t)sizeof(g_spi2_tx_buf));
            }
        }
    }
}

static uint32_t us_to_ms_u32(uint64_t us) {
    /* Exact (uint32_t)(us / 1000ULL) = (uint32_t)((us >> 3) / 125ULL) via RV32M 32-bit divu (0 __udivdi3!) */
    uint64_t x    = us >> 3;
    uint32_t x_hi = (uint32_t)(x >> 32);
    uint32_t x_lo = (uint32_t)(x & 0xFFFFFFFFULL);
    uint32_t r0   = x_hi % 125u;
    uint32_t m1   = (r0 << 16) | (x_lo >> 16);
    uint32_t q1   = m1 / 125u;
    uint32_t r1   = m1 % 125u;
    uint32_t m0   = (r1 << 16) | (x_lo & 0xFFFFu);
    uint32_t q0   = m0 / 125u;
    return (q1 << 16) | q0;
}

int c5_app_board2_cold_boot_init(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    c5_systimer_init();

    const bool has_custom_hal = (ctx->hal.gpio_config != NULL && ctx->hal.user != NULL);
    c5_hal_t saved_hal = ctx->hal;

    int init_rc = c5_boot_init(ctx, has_custom_hal ? &saved_hal : NULL, C5_XPORT_UART1);
    if (init_rc != C5_OK) {
        return init_rc;
    }
    if (!has_custom_hal) {
        (void)c5_hal_bind_espidf_radio(&ctx->hal);
    }

    /* 1. Keep LP_CLKRST safely on RC_SLOW (0) at t=0 (zero cold-boot dependency on RX8130CE FOUT!) */
    (void)c5_b2_lp_clk_arm_rc_slow_and_gpio0_input(ctx);

    /* 2. Cold-boot TTIHP27a tile immediately at t=0 with up to 3 clean S4-VULN-1 attempts! */
    int rc = C5_ERR_BOOT_TIMEOUT;
    ctx->tt_boot_attempts = 0u;
    for (uint32_t attempt = 0u; attempt < C5_TT_BOOT_MAX_ATTEMPTS; ++attempt) {
        ctx->tt_boot_attempts = attempt + 1u;
        c5_wdt_feed();
        rc = c5_tt_cold_boot_select_tile(ctx, C5_DEFAULT_TTIHP27A_TILE_ID,
                                         C5_TT_S4_DEFAULT_48M_CYC, C5_TT_BOOT_TIMEOUT_MS);
        if (rc == C5_OK) {
            break;
        }
        (void)c5_tt_safe_deselect_tile(ctx);
        if ((attempt + 1u) < C5_TT_BOOT_MAX_ATTEMPTS && ctx->hal.delay_ms != NULL) {
            ctx->hal.delay_ms(ctx->hal.user, 2u);
        }
    }
    if (rc != C5_OK) {
        (void)c5_sd_bus_acquire_c5(ctx);
        uint8_t dummy_rx = 0u;
        (void)c5_sd_bus_xfer_byte(ctx, 0xFFu, &dummy_rx);
        (void)c5_sd_bus_release_to_tt(ctx);
        return rc;
    }

    /* 3. Apply default frontlight over zero-I2C-contention UART0 RPC & verify 0x8408 CRC-16 */
    uint16_t crc_chk = c5_crc16_ccitt((const uint8_t *)"123456789", 9u);
    if (crc_chk == 0x906Eu) {
        (void)c5_bridge_set_frontlight_dual(ctx, 25u, 20u);
    }

    /* 4. R2K8b-M1: Arm autonomous 5,000 ms idle power-down timer (measured via SYSTIMER bm_millis()) */
    uint32_t init_ms = 0u;
    if (ctx->hal.millis != NULL) {
        init_ms = ctx->hal.millis(ctx->hal.user);
    } else {
        init_ms = us_to_ms_u32(c5_systimer_us());
    }
    ctx->b2_last_activity_ms      = init_ms;
    ctx->b2_last_frames_sent      = ctx->frames_sent;
    ctx->b2_idle_timer_armed      = true;
    ctx->b2_auto_idle_powered_off = false;
    return C5_OK;
}

int c5_app_board2_cold_boot_retry_loop(c5_boot_ctx_t *ctx, uint32_t max_rounds) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    uint32_t round = 0u;
    for (;;) {
        int rc = c5_app_board2_cold_boot_init(ctx);
        if (rc == C5_OK) {
            return C5_OK;
        }
        round++;
        if (max_rounds != 0u && round >= max_rounds) {
            return rc;
        }
        /* R1R8b-L5: Wait 500 ms (feeding WDT) and retry with backoff rather than permanently halting in wfi! */
        if (ctx->hal.delay_ms != NULL) {
            for (uint32_t ms = 0u; ms < C5_TT_BOOT_RETRY_BACKOFF_MS; ++ms) {
                c5_wdt_feed();
                ctx->hal.delay_ms(ctx->hal.user, 1u);
            }
        } else {
            for (uint32_t ms = 0u; ms < C5_TT_BOOT_RETRY_BACKOFF_MS; ++ms) {
                c5_wdt_feed();
                c5_delay_us(1000u);
            }
        }
    }
}

static uint32_t board2_current_ms(const c5_boot_ctx_t *ctx, uint64_t now_us) {
    uint32_t from_us = us_to_ms_u32(now_us);
    if (ctx != NULL && ctx->hal.millis != NULL) {
        uint32_t from_hal = ctx->hal.millis(ctx->hal.user);
        if (from_hal > from_us) {
            return from_hal;
        }
    }
    return from_us;
}

void c5_app_board2_service_step(c5_boot_ctx_t *ctx, uint64_t now_us,
                                size_t *io_line_len, size_t *io_frame_pos) {
    if (!ctx || !io_line_len || !io_frame_pos) {
        return;
    }
    c5_wdt_feed();
    /* Non-blockingly promote LP_CLKRST to OSC_SLOW (3) ONLY after >= 1.20 s AND >= 8 GPIO0 edges! */
    (void)c5_b2_lp_clk_poll_promote_osc_slow(ctx, now_us);

    uint32_t now_ms = board2_current_ms(ctx, now_us);
    bool activity = false;

    uint32_t jtag_st = app_mmio_rd32(C5_USB_JTAG_EP1_CONF_REG);
    if ((jtag_st & C5_USB_JTAG_OUT_EP_DATA_AVAIL) != 0u) {
        activity = true;
        uint8_t rx_b = (uint8_t)(app_mmio_rd32(C5_USB_JTAG_EP1_REG) & 0xFFu);
        if (*io_line_len == 0u && poll_host_binary_frame_byte(ctx, rx_b, io_frame_pos)) {
            ctx->b2_last_activity_ms = now_ms;
            ctx->b2_last_frames_sent = ctx->frames_sent;
            return;
        }
        char ch = (char)rx_b;
        if (ch == '\r' || ch == '\n') {
            if (*io_line_len > 0u) {
                g_console_line[*io_line_len] = '\0';
                (void)c5_console_handle_line(ctx, g_console_line,
                                             g_console_reply, sizeof(g_console_reply));
                *io_line_len = 0u;
            }
        } else if ((*io_line_len + 1u) < sizeof(g_console_line)) {
            g_console_line[(*io_line_len)++] = ch;
        }
    }

    if (ctx->frames_sent != ctx->b2_last_frames_sent) {
        ctx->b2_last_frames_sent = ctx->frames_sent;
        activity = true;
    }
    if (activity ||
        ctx->sync_state != C5_SYNC_IDLE ||
        ctx->wifi_connected ||
        ctx->sd_bus_owned_by_c5 ||
        *io_line_len > 0u ||
        *io_frame_pos > 0u) {
        ctx->b2_last_activity_ms = now_ms;
        return;
    }

    /* R2K8b-M1: Autonomous Board-2 idle power-down after C5_B2_IDLE_AUTO_OFF_MS (5,000 ms)
     * with ZERO USB console command required! */
    if (!ctx->self_powered_off && ctx->b2_idle_timer_armed && ctx->tt_boot_ready) {
        if ((uint32_t)(now_ms - ctx->b2_last_activity_ms) >= C5_B2_IDLE_AUTO_OFF_MS) {
            int prc = c5_power_down_zero_ua(ctx);
            if (prc == C5_OK) {
                ctx->b2_auto_idle_powered_off = true;
            }
        }
    }
}

#if C5_TARGET_BOARD == 1
static void run_board1_esp_hosted_spi2_slave_loop(void) {
    for (size_t i = 0u; i < sizeof(g_c5_ctx); ++i) {
        ((uint8_t *)&g_c5_ctx)[i] = 0u;
    }
    (void)c5_app_board1_cold_boot_init(&g_c5_ctx);
    for (;;) {
        c5_app_board1_service_step(&g_c5_ctx, c5_systimer_us());
    }
}
#else
static void run_board2_ttihp27a_companion_loop(void) {
    for (size_t i = 0u; i < sizeof(g_c5_ctx); ++i) {
        ((uint8_t *)&g_c5_ctx)[i] = 0u;
    }
    /* R1R8b-L5: Unbounded 500 ms WDT-fed retry with backoff if 3 consecutive 0xAA handshakes miss! */
    (void)c5_app_board2_cold_boot_retry_loop(&g_c5_ctx, 0u);
    size_t line_len  = 0u;
    size_t frame_pos = 0u;
    for (;;) {
        c5_app_board2_service_step(&g_c5_ctx, c5_systimer_us(), &line_len, &frame_pos);
        c5_delay_us(50u);
    }
}
#endif

int c5_app_main(void) {
    /* Disarm ROM flashboot watchdogs & enable Super-WDT auto-feed immediately upon entry */
    c5_wdt_early_init();
#if C5_TARGET_BOARD == 1
    run_board1_esp_hosted_spi2_slave_loop();
#else
    run_board2_ttihp27a_companion_loop();
#endif
    return 0;
}
