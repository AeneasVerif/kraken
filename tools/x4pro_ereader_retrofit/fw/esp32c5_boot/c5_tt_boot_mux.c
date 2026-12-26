/*
 * c5_tt_boot_mux.c — ESP32-C5HF4 Rev K Cold-Boot TTIHP27a Tile-Mux Selector, LP_CLKRST 32.768 kHz
 *                    iTWT Slow-Clock, Hardware UART0 CTS Flow Control, Host Wake, LEDC Frontlight,
 *                    Hardware Watchdog & Fail-Closed Wi-Fi 6 / ESP-Hosted Bridge
 *
 * Freestanding RV32IMAC + ESP-IDF-portable implementation for TTInk-X4P & BaoInk-X4P Rev K:
 *   - Official ESP32-C5 peripheral register bases & bit offsets (docs/datasheets/esp32c5_soc_reg_reference.md)
 *   - Official LP_CLKRST (0x600B0400) 32.768 kHz slow-clock init: external RX8130CE.FOUT on GPIO0
 *     (OSC_SLOW_CLK=3 on Board 2) or 2012 crystal Y_C5_32K on GPIO0/GPIO1 (XTAL32K_CLK=1 on Board 1)
 *   - Hardware UART0 CTS# flow control on GPIO7 (<- U_WIFI_LVL Ch3 <- TTIHP27a uo_out[6] TT_UART_RTS_N)
 *     eliminating 1.000 Mbps BOOK_BURST256 FIFO overruns
 *   - Active-LOW C5_WAKE_TT_N (GPIO15 -> U_WIFI_LVL Ch4 -> PCAL6416A P1_7 -> INT# -> SN74LVC1G74 CLR#)
 *   - Strict non-overlapping GPIO25/26 U_TTLATCH (SD_BUS_SEL_C5==0) vs SD SPI (SD_BUS_SEL_C5==1) protocol
 *   - Single-master I2C0 on Board 2 (TTIHP27a sole master; zero ESP32-C5 I2C0 contention!)
 *   - Dedicated 1.75 MiB PSRAM book arena bounds (0x001C0000, ceiling 0x0060_0000)
 *   - Hardware watchdog early disarm & deterministic periodic feed (TIMG0/1 MWDT, LP_WDT RWDT, SWD)
 *   - Fail-closed C5_ERR_NO_RADIO (-19) & ESP_HOSTED_STATUS_NO_RADIO (0x13) standalone.
 */

#include "c5_tt_boot_mux.h"

/* =========================================================================
 * 1. Minimal Freestanding Helpers (Zero libc dependency for -nostdlib RV32)
 * ========================================================================= */

static void c5_memzero(void *dst, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    for (size_t i = 0u; i < n; ++i) {
        p[i] = 0u;
    }
}

static void c5_memcpy(void *dst, const void *src, size_t n) {
    uint8_t       *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) {
        d[i] = s[i];
    }
}

static bool c5_streq(const char *a, const char *b) {
    if (!a || !b) {
        return false;
    }
    while (*a && *b) {
        if (*a != *b) {
            return false;
        }
        a++;
        b++;
    }
    return (*a == '\0') && (*b == '\0');
}

static bool c5_starts_with(const char *s, const char *prefix) {
    if (!s || !prefix) {
        return false;
    }
    while (*prefix) {
        if (*s != *prefix) {
            return false;
        }
        s++;
        prefix++;
    }
    return true;
}

static bool c5_parse_u32(const char *s, uint32_t *out, const char **end_opt) {
    if (!s || !out) {
        return false;
    }
    while (*s == ' ' || *s == '\t') {
        s++;
    }
    if (*s < '0' || *s > '9') {
        return false;
    }
    uint32_t v = 0u;
    while (*s >= '0' && *s <= '9') {
        uint32_t d = (uint32_t)(*s - '0');
        if (v > (0xFFFFFFFFu - d) / 10u) {
            return false;
        }
        v = v * 10u + d;
        s++;
    }
    *out = v;
    if (end_opt) {
        *end_opt = s;
    }
    return true;
}

static void c5_buf_append(char *buf, size_t cap, size_t *pos, const char *text) {
    if (!buf || !pos || !text || cap == 0u) {
        return;
    }
    while (*text && (*pos + 1u) < cap) {
        buf[(*pos)++] = *text++;
    }
    buf[*pos] = '\0';
}

static void c5_buf_append_u32(char *buf, size_t cap, size_t *pos, uint32_t v) {
    char tmp[12];
    size_t n = 0u;
    if (v == 0u) {
        tmp[n++] = '0';
    } else {
        while (v > 0u && n < sizeof(tmp)) {
            tmp[n++] = (char)('0' + (v % 10u));
            v /= 10u;
        }
    }
    while (n > 0u && (*pos + 1u) < cap) {
        buf[(*pos)++] = tmp[--n];
    }
    if (cap > 0u) {
        buf[*pos] = '\0';
    }
}

/* =========================================================================
 * 2. Bare-Metal ESP32-C5HF4 RV32IMAC Hardware WDT, LP_CLKRST & Default HAL
 * ========================================================================= */

#if !defined(__riscv)
static c5_bm_host_mmio_read_fn_t  s_bm_host_rd_fn   = NULL;
static c5_bm_host_mmio_write_fn_t s_bm_host_wr_fn   = NULL;
static void                      *s_bm_host_mmio_ud = NULL;

void c5_bm_set_host_mmio_hooks(c5_bm_host_mmio_read_fn_t rd_fn,
                               c5_bm_host_mmio_write_fn_t wr_fn,
                               void *user) {
    s_bm_host_rd_fn   = rd_fn;
    s_bm_host_wr_fn   = wr_fn;
    s_bm_host_mmio_ud = user;
}
#endif

static inline void bm_mmio_write32(uint32_t addr, uint32_t val) {
#if !defined(__riscv)
    if (s_bm_host_wr_fn != NULL) {
        s_bm_host_wr_fn(s_bm_host_mmio_ud, addr, val);
    }
    return;
#else
    *(volatile uint32_t *)(uintptr_t)addr = val;
#endif
}

static inline uint32_t bm_mmio_read32(uint32_t addr) {
#if !defined(__riscv)
    if (s_bm_host_rd_fn != NULL) {
        return s_bm_host_rd_fn(s_bm_host_mmio_ud, addr);
    }
    return 0u;
#else
    return *(volatile uint32_t *)(uintptr_t)addr;
#endif
}

uint32_t c5_bm_mmio_read32(uint32_t addr) {
    return bm_mmio_read32(addr);
}

void c5_bm_mmio_write32(uint32_t addr, uint32_t val) {
    bm_mmio_write32(addr, val);
}

/*
 * R1-H14 / R2J-M1: Disarm ROM-enabled flashboot watchdogs & enable Super-WDT hardware auto-feed
 * across TIMG0 MWDT (0x60008000), TIMG1 MWDT (0x60009000), LP_WDT RWDT (0x600B1C00), and
 * LP_WDT SWD (0x600B1C1C), using exact upstream ESP32-C5 WKEY 0x50D83AA1.
 */
void c5_wdt_early_init(void) {
    /* 1. TIMG0 MWDT: unlock -> clear FLASHBOOT_MOD_EN & WDT_EN + CONF_UPDATE_EN -> feed -> lock */
    bm_mmio_write32(C5_TIMG0_WDTWPROTECT_REG, C5_WDT_WKEY_VALUE);
    uint32_t tg0_cfg = bm_mmio_read32(C5_TIMG0_WDTCONFIG0_REG);
    tg0_cfg &= ~(C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN);
    tg0_cfg |= C5_TIMG_WDT_CONF_UPDATE_EN;
    bm_mmio_write32(C5_TIMG0_WDTCONFIG0_REG, tg0_cfg);
    bm_mmio_write32(C5_TIMG0_WDTFEED_REG, 1u);
    bm_mmio_write32(C5_TIMG0_WDTWPROTECT_REG, 0u);

    /* 2. TIMG1 MWDT: unlock -> clear FLASHBOOT_MOD_EN & WDT_EN + CONF_UPDATE_EN -> feed -> lock */
    bm_mmio_write32(C5_TIMG1_WDTWPROTECT_REG, C5_WDT_WKEY_VALUE);
    uint32_t tg1_cfg = bm_mmio_read32(C5_TIMG1_WDTCONFIG0_REG);
    tg1_cfg &= ~(C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN);
    tg1_cfg |= C5_TIMG_WDT_CONF_UPDATE_EN;
    bm_mmio_write32(C5_TIMG1_WDTCONFIG0_REG, tg1_cfg);
    bm_mmio_write32(C5_TIMG1_WDTFEED_REG, 1u);
    bm_mmio_write32(C5_TIMG1_WDTWPROTECT_REG, 0u);

    /* 3. LP_WDT RWDT: unlock -> clear FLASHBOOT_MOD_EN & WDT_EN -> feed -> lock */
    bm_mmio_write32(C5_LP_WDT_WPROTECT_REG, C5_WDT_WKEY_VALUE);
    uint32_t lpw_cfg = bm_mmio_read32(C5_LP_WDT_CONFIG0_REG);
    lpw_cfg &= ~(C5_LP_WDT_FLASHBOOT_MOD_EN | C5_LP_WDT_EN);
    bm_mmio_write32(C5_LP_WDT_CONFIG0_REG, lpw_cfg);
    bm_mmio_write32(C5_LP_WDT_FEED_REG, C5_LP_WDT_RTC_FEED_BIT);
    bm_mmio_write32(C5_LP_WDT_WPROTECT_REG, 0u);

    /* 4. LP_WDT Super Watchdog (SWD): unlock -> set SWD_AUTO_FEED_EN (BIT(18)) | SWD_FEED -> lock */
    bm_mmio_write32(C5_LP_WDT_SWD_WPROTECT_REG, C5_LP_WDT_SWD_WKEY_VALUE);
    uint32_t swd_cfg = bm_mmio_read32(C5_LP_WDT_SWD_CONFIG_REG);
    swd_cfg |= (C5_LP_WDT_SWD_AUTO_FEED_EN | C5_LP_WDT_SWD_FEED_BIT);
    bm_mmio_write32(C5_LP_WDT_SWD_CONFIG_REG, swd_cfg);
    bm_mmio_write32(C5_LP_WDT_SWD_WPROTECT_REG, 0u);
}

void c5_wdt_feed(void) {
    bm_mmio_write32(C5_TIMG0_WDTWPROTECT_REG, C5_WDT_WKEY_VALUE);
    bm_mmio_write32(C5_TIMG0_WDTFEED_REG, 1u);
    bm_mmio_write32(C5_TIMG0_WDTWPROTECT_REG, 0u);

    bm_mmio_write32(C5_TIMG1_WDTWPROTECT_REG, C5_WDT_WKEY_VALUE);
    bm_mmio_write32(C5_TIMG1_WDTFEED_REG, 1u);
    bm_mmio_write32(C5_TIMG1_WDTWPROTECT_REG, 0u);

    bm_mmio_write32(C5_LP_WDT_WPROTECT_REG, C5_WDT_WKEY_VALUE);
    bm_mmio_write32(C5_LP_WDT_FEED_REG, C5_LP_WDT_RTC_FEED_BIT);
    bm_mmio_write32(C5_LP_WDT_WPROTECT_REG, 0u);

    bm_mmio_write32(C5_LP_WDT_SWD_WPROTECT_REG, C5_LP_WDT_SWD_WKEY_VALUE);
    uint32_t swd_cfg = bm_mmio_read32(C5_LP_WDT_SWD_CONFIG_REG);
    bm_mmio_write32(C5_LP_WDT_SWD_CONFIG_REG,
                    swd_cfg | C5_LP_WDT_SWD_AUTO_FEED_EN | C5_LP_WDT_SWD_FEED_BIT);
    bm_mmio_write32(C5_LP_WDT_SWD_WPROTECT_REG, 0u);
}

/*
 * Official ESP32-C5 SYSTIMER UNIT0 (0x6000A000) @ Fixed 16.000 MHz (16 ticks/us from 48 MHz XTAL)
 * (Closes R1R8-H3 & R2K8-L6: exact microsecond timing whether CPU runs @ 48 MHz XTAL or 240 MHz PLL!).
 */
void c5_systimer_init(void) {
    uint32_t pcr_st = bm_mmio_read32(C5_PCR_SYSTIMER_CONF_REG);
    pcr_st = (pcr_st | C5_PCR_SYSTIMER_CLK_EN) & ~C5_PCR_SYSTIMER_RST_EN;
    bm_mmio_write32(C5_PCR_SYSTIMER_CONF_REG, pcr_st);

    uint32_t pcr_fclk = bm_mmio_read32(C5_PCR_SYSTIMER_FUNC_CLK_CONF_REG);
    pcr_fclk = (pcr_fclk & ~C5_PCR_SYSTIMER_FUNC_CLK_SEL_MASK) | C5_PCR_SYSTIMER_FUNC_CLK_EN;
    bm_mmio_write32(C5_PCR_SYSTIMER_FUNC_CLK_CONF_REG, pcr_fclk);

    uint32_t st_conf = bm_mmio_read32(C5_SYSTIMER_CONF_REG);
    bm_mmio_write32(C5_SYSTIMER_CONF_REG,
                    st_conf | C5_SYSTIMER_CLK_EN | C5_SYSTIMER_UNIT0_WORK_EN);
}

bool c5_systimer_read_ticks_16m(uint64_t *out_ticks) {
    if (!out_ticks) {
        return false;
    }
    bm_mmio_write32(C5_SYSTIMER_UNIT0_OP_REG, C5_SYSTIMER_UNIT0_UPDATE);
    uint32_t guard = 64u;
    while ((bm_mmio_read32(C5_SYSTIMER_UNIT0_OP_REG) & C5_SYSTIMER_UNIT0_VALUE_VALID) == 0u) {
        if (--guard == 0u) {
            *out_ticks = 0ULL;
            return false;
        }
    }
    /* Race-free LO/HI/LO double-read matching upstream systimer_hal_get_counter_value() */
    uint32_t lo_start = bm_mmio_read32(C5_SYSTIMER_UNIT0_VALUE_LO_REG);
    uint32_t lo = lo_start;
    uint32_t hi = 0u;
    for (uint32_t r = 0u; r < 4u; ++r) {
        lo_start = lo;
        hi = bm_mmio_read32(C5_SYSTIMER_UNIT0_VALUE_HI_REG) & 0x000FFFFFu;
        lo = bm_mmio_read32(C5_SYSTIMER_UNIT0_VALUE_LO_REG);
        if (lo == lo_start) {
            break;
        }
    }
    *out_ticks = ((uint64_t)hi << 32) | (uint64_t)lo;
    return true;
}

uint64_t c5_systimer_us(void) {
    uint64_t ticks = 0ULL;
    if (c5_systimer_read_ticks_16m(&ticks)) {
        return ticks >> 4; /* Exact 16 ticks/us (C5_SYSTIMER_TICKS_PER_US == 16) without __udivdi3 */
    }
    return 0ULL;
}

static uint32_t bm_ticks_16m_to_ms_u32(uint64_t ticks) {
    /* Exact (uint32_t)(ticks / 16000ULL) = (uint32_t)((ticks >> 7) / 125ULL) using RV32M 32-bit divu */
    uint64_t x    = ticks >> 7;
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

/*
 * Rev K K3 + R3-M2 + R1R8-L3 + R1R8-H2/R2K8-H1:
 * Official ESP32-C5 LP_CLKRST (0x600B0400), PMU (0x600B00AC), LP_AON (0x600B102C) & PCR_32K (0x60096130)
 * 32.768 kHz Slow-Clock / Wi-Fi 6 iTWT Setup (1:1 against pinned esp-idf be3962c13405c525d8c5c5875ab1c0ef4b37b984
 * clk_tree_defs.h, lp_clkrst_reg.h, pmu_reg.h, clk_tree_ll.h & rtc_clk.c):
 *   - Board 2 (`is_ext_32k_fout == true`):
 *       rtc_clk_32k_enable_external(): enables GPIO0 FUN_IE, sets LP_AON_GPIO_HOLD0_REG |= BIT(0),
 *       sets PCR_CTRL_32K_CONF_REG.PCR_32K_SEL = 2 (OSC_SLOW_CLK), and selects
 *       LP_CLKRST_LP_CLK_CONF_REG.SLOW_CLK_SEL = 3 (SOC_RTC_SLOW_CLK_SRC_OSC_SLOW = 3).
 *   - Board 1 (`is_ext_32k_fout == false`):
 *       clk_ll_xtal32k_enable(CRYSTAL): programs LP_CLKRST_XTAL32K_REG (+0x2C: DRES=3/DGM=3/DBUF=1/DAC=3),
 *       sets PMU_HP_SLEEP_LP_CK_POWER_REG (+0xAC) |= PMU_HP_SLEEP_XPD_XTAL32K (BIT(28)), enables
 *       ICG_HP_XTAL32K (+0x20), sets PCR_CTRL_32K_CONF_REG.PCR_32K_SEL = 1 (XTAL32K_CLK), and selects
 *       LP_CLKRST_LP_CLK_CONF_REG.SLOW_CLK_SEL = 1 (SOC_RTC_SLOW_CLK_SRC_XTAL32K = 1).
 */
static void bm_lp_clk_set_slow_src(uint32_t src_sel, uint32_t pcr_32k_sel) {
    uint32_t pcr_32k = bm_mmio_read32(C5_PCR_CTRL_32K_CONF_REG);
    pcr_32k = (pcr_32k & ~C5_PCR_32K_SEL_MASK) | (pcr_32k_sel & C5_PCR_32K_SEL_MASK);
    bm_mmio_write32(C5_PCR_CTRL_32K_CONF_REG, pcr_32k);

    uint32_t clk_conf = bm_mmio_read32(C5_LP_CLKRST_LP_CLK_CONF_REG);
    clk_conf = (clk_conf & ~C5_LP_CLKRST_SLOW_CLK_SEL_M) |
               ((src_sel << C5_LP_CLKRST_SLOW_CLK_SEL_S) & C5_LP_CLKRST_SLOW_CLK_SEL_M);
    bm_mmio_write32(C5_LP_CLKRST_LP_CLK_CONF_REG, clk_conf);
}

int c5_lp_clk_init_32k_ext_or_xtal(bool is_ext_32k_fout) {
    if (is_ext_32k_fout) {
        /* Board 2: rtc_clk_32k_enable_external() on GPIO0 + OSC_SLOW_CLK */
        uint32_t mux0 = bm_mmio_read32(C5_IO_MUX_GPIO_REG(C5_GPIO_XTAL_32K_P));
        mux0 = (mux0 & ~C5_IO_MUX_MCU_SEL_MASK) |
               (C5_IO_MUX_PIN_FUNC_GPIO << C5_IO_MUX_MCU_SEL_S) |
               C5_IO_MUX_FUN_IE;
        bm_mmio_write32(C5_IO_MUX_GPIO_REG(C5_GPIO_XTAL_32K_P), mux0);
        bm_mmio_write32(C5_GPIO_ENABLE_W1TC_REG, (1u << C5_GPIO_XTAL_32K_P));

        uint32_t hold0 = bm_mmio_read32(C5_LP_AON_GPIO_HOLD0_REG);
        bm_mmio_write32(C5_LP_AON_GPIO_HOLD0_REG, hold0 | (1u << C5_GPIO_XTAL_32K_P));

        bm_lp_clk_set_slow_src(C5_LP_SLOW_CLK_SRC_OSC_SLOW, C5_PCR_32K_SEL_OSC_SLOW);
    } else {
        /* Board 1: clk_ll_xtal32k_enable(CRYSTAL) + PMU_HP_SLEEP_XPD_XTAL32K + XTAL32K_CLK */
        uint32_t xtal_cfg = bm_mmio_read32(C5_LP_CLKRST_XTAL32K_REG);
        xtal_cfg &= ~((0x7u << C5_LP_CLKRST_DRES_XTAL32K_S) |
                      (0x7u << C5_LP_CLKRST_DGM_XTAL32K_S)  |
                      C5_LP_CLKRST_DBUF_XTAL32K             |
                      (0x7u << C5_LP_CLKRST_DAC_XTAL32K_S));
        xtal_cfg |= C5_LP_CLKRST_XTAL32K_DEFAULT;
        bm_mmio_write32(C5_LP_CLKRST_XTAL32K_REG, xtal_cfg);

        uint32_t pmu_ck = bm_mmio_read32(C5_PMU_HP_SLEEP_LP_CK_POWER_REG);
        bm_mmio_write32(C5_PMU_HP_SLEEP_LP_CK_POWER_REG, pmu_ck | C5_PMU_HP_SLEEP_XPD_XTAL32K);

        uint32_t to_hp = bm_mmio_read32(C5_LP_CLKRST_CLK_TO_HP_REG);
        bm_mmio_write32(C5_LP_CLKRST_CLK_TO_HP_REG, to_hp | C5_LP_CLKRST_ICG_HP_XTAL32K);

        bm_lp_clk_set_slow_src(C5_LP_SLOW_CLK_SRC_XTAL32K, C5_PCR_32K_SEL_XTAL32K);
    }

    c5_delay_us(60u);
    return C5_OK;
}

int c5_lp_clk_revert_to_rc_slow(c5_boot_ctx_t *ctx) {
    uint32_t hold0 = bm_mmio_read32(C5_LP_AON_GPIO_HOLD0_REG);
    bm_mmio_write32(C5_LP_AON_GPIO_HOLD0_REG, hold0 & ~(1u << C5_GPIO_XTAL_32K_P));
    bm_lp_clk_set_slow_src(C5_LP_SLOW_CLK_SRC_RC_SLOW, C5_PCR_32K_SEL_RC_SLOW);
    c5_delay_us(60u);
    if (ctx) {
        ctx->lp_slow_clk_src      = C5_LP_SLOW_CLK_SRC_RC_SLOW;
        ctx->lp_slow_clk_promoted = false;
        ctx->fout_32k_edges_seen  = 0u;
        ctx->fout_32k_prev_valid  = false;
    }
    return C5_OK;
}

int c5_b2_lp_clk_arm_rc_slow_and_gpio0_input(c5_boot_ctx_t *ctx) {
    /* Keep LP_CLKRST safely on internal RC_SLOW (0) during cold boot while configuring GPIO0 input */
    uint32_t mux0 = bm_mmio_read32(C5_IO_MUX_GPIO_REG(C5_GPIO_XTAL_32K_P));
    mux0 = (mux0 & ~C5_IO_MUX_MCU_SEL_MASK) |
           (C5_IO_MUX_PIN_FUNC_GPIO << C5_IO_MUX_MCU_SEL_S) |
           C5_IO_MUX_FUN_IE;
    bm_mmio_write32(C5_IO_MUX_GPIO_REG(C5_GPIO_XTAL_32K_P), mux0);
    bm_mmio_write32(C5_GPIO_ENABLE_W1TC_REG, (1u << C5_GPIO_XTAL_32K_P));

    bm_lp_clk_set_slow_src(C5_LP_SLOW_CLK_SRC_RC_SLOW, C5_PCR_32K_SEL_RC_SLOW);
    if (ctx) {
        ctx->lp_slow_clk_src      = C5_LP_SLOW_CLK_SRC_RC_SLOW;
        ctx->lp_slow_clk_promoted = false;
        ctx->fout_32k_edges_seen  = 0u;
        ctx->fout_32k_prev_high   = (((bm_mmio_read32(C5_GPIO_IN_REG) >> C5_GPIO_XTAL_32K_P) & 1u) != 0u);
        ctx->fout_32k_prev_valid  = true;
    }
    return C5_OK;
}

bool c5_b2_lp_clk_poll_promote_osc_slow(c5_boot_ctx_t *ctx, uint64_t now_us) {
    if (!ctx || ctx->self_powered_off) {
        return false;
    }
    if (ctx->lp_slow_clk_promoted) {
        return true;
    }
    bool cur_hi = (ctx->hal.gpio_read != NULL)
        ? ctx->hal.gpio_read(ctx->hal.user, C5_GPIO_XTAL_32K_P)
        : (((bm_mmio_read32(C5_GPIO_IN_REG) >> C5_GPIO_XTAL_32K_P) & 1u) != 0u);
    if (!ctx->fout_32k_prev_valid) {
        ctx->fout_32k_prev_high  = cur_hi;
        ctx->fout_32k_prev_valid = true;
    } else if (cur_hi != ctx->fout_32k_prev_high) {
        ctx->fout_32k_prev_high = cur_hi;
        ctx->fout_32k_edges_seen++;
    }
    /* Promote ONLY after SYSTIMER uptime >= 1.20 s (> RX8130CE t_str max 1.0 s) AND >= 8 clean edges! */
    if (now_us >= C5_B2_FOUT_MIN_UPTIME_US && ctx->fout_32k_edges_seen >= C5_B2_FOUT_MIN_CLEAN_EDGES) {
        (void)c5_lp_clk_init_32k_ext_or_xtal(true);
        ctx->lp_slow_clk_src      = C5_LP_SLOW_CLK_SRC_OSC_SLOW;
        ctx->lp_slow_clk_promoted = true;
        return true;
    }
    return false;
}

int c5_b1_xtal32k_start_nonblocking(c5_boot_ctx_t *ctx) {
    /* Keep LP_CLKRST on RC_SLOW (0) while powering up Board-1 32.768 kHz crystal amplifier + PMU XPD! */
    bm_lp_clk_set_slow_src(C5_LP_SLOW_CLK_SRC_RC_SLOW, C5_PCR_32K_SEL_RC_SLOW);

    uint32_t xtal_cfg = bm_mmio_read32(C5_LP_CLKRST_XTAL32K_REG);
    xtal_cfg &= ~((0x7u << C5_LP_CLKRST_DRES_XTAL32K_S) |
                  (0x7u << C5_LP_CLKRST_DGM_XTAL32K_S)  |
                  C5_LP_CLKRST_DBUF_XTAL32K             |
                  (0x7u << C5_LP_CLKRST_DAC_XTAL32K_S));
    xtal_cfg |= C5_LP_CLKRST_XTAL32K_DEFAULT;
    bm_mmio_write32(C5_LP_CLKRST_XTAL32K_REG, xtal_cfg);

    uint32_t pmu_ck = bm_mmio_read32(C5_PMU_HP_SLEEP_LP_CK_POWER_REG);
    bm_mmio_write32(C5_PMU_HP_SLEEP_LP_CK_POWER_REG, pmu_ck | C5_PMU_HP_SLEEP_XPD_XTAL32K);

    uint32_t to_hp = bm_mmio_read32(C5_LP_CLKRST_CLK_TO_HP_REG);
    bm_mmio_write32(C5_LP_CLKRST_CLK_TO_HP_REG, to_hp | C5_LP_CLKRST_ICG_HP_XTAL32K);

    if (ctx) {
        ctx->lp_slow_clk_src      = C5_LP_SLOW_CLK_SRC_RC_SLOW;
        ctx->lp_slow_clk_promoted = false;
    }
    return C5_OK;
}

bool c5_b1_xtal32k_poll_promote(c5_boot_ctx_t *ctx, uint64_t now_us) {
    if (!ctx) {
        return false;
    }
    if (ctx->lp_slow_clk_promoted) {
        return true;
    }
    if (now_us >= C5_B1_XTAL32K_MIN_UPTIME_US) {
        bm_lp_clk_set_slow_src(C5_LP_SLOW_CLK_SRC_XTAL32K, C5_PCR_32K_SEL_XTAL32K);
        c5_delay_us(60u);
        ctx->lp_slow_clk_src      = C5_LP_SLOW_CLK_SRC_XTAL32K;
        ctx->lp_slow_clk_promoted = true;
        return true;
    }
    return false;
}

static bool c5_pin_is_reserved_jtag_or_flash(uint8_t pin) {
    /* GPIO2..5 = Dedicated JTAG ONLY; GPIO16..22 = NC (ESP32-C5HF4 internal flash) */
    return (pin >= 2u && pin <= 5u) || (pin >= 16u && pin <= 22u);
}

static void bm_iomux_select_gpio(uint8_t pin, bool input_enable) {
    if (pin > 28u) {
        return;
    }
    uint32_t mux_reg = C5_IO_MUX_GPIO_REG(pin);
    uint32_t mux_val = bm_mmio_read32(mux_reg);
    mux_val = (mux_val & ~C5_IO_MUX_MCU_SEL_MASK) |
              (C5_IO_MUX_PIN_FUNC_GPIO << C5_IO_MUX_MCU_SEL_S);
    if (input_enable) {
        mux_val |= C5_IO_MUX_FUN_IE;
    }
    bm_mmio_write32(mux_reg, mux_val);
}

static void bm_gpio_config(void *user, uint8_t pin, bool is_output, bool open_drain) {
    (void)user;
    if (pin >= 32u || c5_pin_is_reserved_jtag_or_flash(pin)) {
        return;
    }
    bm_iomux_select_gpio(pin, !is_output || open_drain);

    uint32_t pin_reg = C5_GPIO_PIN_REG(pin);
    uint32_t pin_cfg = bm_mmio_read32(pin_reg);
    if (open_drain) {
        pin_cfg |= C5_GPIO_PIN_PAD_DRIVER_OD;
    } else {
        pin_cfg &= ~C5_GPIO_PIN_PAD_DRIVER_OD;
    }
    bm_mmio_write32(pin_reg, pin_cfg);

    uint32_t bit = 1u << pin;
    if (is_output) {
        bm_mmio_write32(C5_GPIO_FUNC_OUT_SEL_CFG_REG(pin), C5_GPIO_FUNC_SIMPLE_GPIO_OUT);
        bm_mmio_write32(C5_GPIO_ENABLE_W1TS_REG, bit);
    } else {
        bm_mmio_write32(C5_GPIO_ENABLE_W1TC_REG, bit);
    }
}

static void bm_gpio_write(void *user, uint8_t pin, bool high) {
    (void)user;
    if (pin >= 32u || c5_pin_is_reserved_jtag_or_flash(pin)) {
        return;
    }
    uint32_t bit = 1u << pin;
    bm_mmio_write32(high ? C5_GPIO_OUT_W1TS_REG : C5_GPIO_OUT_W1TC_REG, bit);
}

static bool bm_gpio_read(void *user, uint8_t pin) {
    (void)user;
    if (pin >= 32u) {
        return false;
    }
    return ((bm_mmio_read32(C5_GPIO_IN_REG) >> pin) & 1u) != 0u;
}

static inline uint32_t bm_read_cpu_cycles(void) {
#if defined(__riscv)
    uint32_t cyc;
    __asm__ volatile("csrr %0, 0xB00" : "=r"(cyc)); /* mcycle @ 240 MHz */
    return cyc;
#else
    return 0u;
#endif
}

static void bm_delay_cpu_cycles_u64(uint64_t total_cycles) {
    while (total_cycles > 0ULL) {
        uint32_t chunk = (total_cycles > 0x7FFFFFFFULL) ? 0x7FFFFFFFu : (uint32_t)total_cycles;
        uint32_t start = bm_read_cpu_cycles();
        while ((uint32_t)(bm_read_cpu_cycles() - start) < chunk) {
#if defined(__riscv)
            __asm__ volatile("nop");
#else
            break;
#endif
        }
        total_cycles -= (uint64_t)chunk;
    }
}

void c5_delay_us(uint32_t us) {
    if (us == 0u) {
        return;
    }
    /*
     * SYSTIMER UNIT0 deterministic 16 MHz (16 ticks/us) XTAL-derived delay:
     * Exact microsecond duration whether CPU runs @ 48 MHz XTAL or 240 MHz PLL (R1R8-H3 / R2K8-L6),
     * with bounded cycle fallback when SYSTIMER is unclocked in host MMIO mocks.
     */
    uint64_t t0 = 0ULL;
    if (c5_systimer_read_ticks_16m(&t0)) {
        const uint64_t target_ticks = (uint64_t)us * (uint64_t)C5_SYSTIMER_TICKS_PER_US;
        uint64_t prev = t0;
        uint32_t stagnant_reads = 0u;
        for (;;) {
            uint64_t now = 0ULL;
            if (!c5_systimer_read_ticks_16m(&now)) {
                break;
            }
            if ((now - t0) >= target_ticks) {
                return;
            }
            if (now == prev) {
                if (++stagnant_reads >= 8u) {
                    break;
                }
            } else {
                prev = now;
                stagnant_reads = 0u;
            }
        }
    }
    bm_delay_cpu_cycles_u64((uint64_t)us * (uint64_t)C5_CPU_CYC_PER_US);
}

static void bm_delay_48m_cycles(void *user, uint32_t cycles_48m) {
    (void)user;
    /* Guarantee >= cycles_48m @ 48 MHz across both 48 MHz XTAL and 240 MHz PLL CPU clocks */
    uint32_t min_us = (cycles_48m + 47u) / 48u;
    if (min_us > 0u) {
        c5_delay_us(min_us);
    }
    bm_delay_cpu_cycles_u64((uint64_t)cycles_48m * (uint64_t)C5_CPU_CYC_PER_TT_CYC);
}

static void bm_delay_us(void *user, uint32_t us) {
    (void)user;
    c5_delay_us(us);
}

static void bm_delay_ms(void *user, uint32_t ms) {
    (void)user;
    for (uint32_t i = 0u; i < ms; ++i) {
        c5_wdt_feed();
        c5_delay_us(1000u);
    }
}

static uint32_t bm_millis(void *user) {
    (void)user;
    uint64_t ticks = 0ULL;
    if (c5_systimer_read_ticks_16m(&ticks)) {
        return bm_ticks_16m_to_ms_u32(ticks);
    }
    return bm_read_cpu_cycles() / (C5_CPU_HZ / 1000u);
}

static void bm_uart0_reg_update(void) {
    /* Official ESP-IDF uart_ll_update() (uart_ll.h:104): write UART_REG_UPDATE=1, poll until cleared */
    bm_mmio_write32(C5_UART0_REG_UPDATE_REG, C5_UART_REG_UPDATE_BIT);
    uint32_t guard = 256u;
    while ((bm_mmio_read32(C5_UART0_REG_UPDATE_REG) & C5_UART_REG_UPDATE_BIT) != 0u) {
        if (--guard == 0u) {
            break;
        }
    }
}

/*
 * ESP32-C5 UART0 (GPIO11 TX / GPIO12 RX / GPIO7 CTS#) @ 1.000 Mbps from 48.000 MHz XTAL (Closes R1R8-H3!):
 *   1. Enables PCR_UART0_CONF_REG (CLK_EN=1, RST_EN=0), PCR_UART0_PD_CTRL_REG (MEM_FORCE_PU=1),
 *      and PCR_UART0_SCLK_CONF_REG (SCLK_SEL = 0 = 48.000 MHz XTAL, SCLK_DIV_NUM = 0, SCLK_EN = 1).
 *   2. Programs UART_CLKDIV_SYNC_REG = 48 (48 MHz / 48 = 1.000 Mbps) and commits UART_REG_UPDATE_REG!
 *   3. Routes GPIO7 -> U0CTS_IN_IDX (7) via GPIO_FUNC7_IN_SEL_CFG_REG (0x600912F0).
 *   4. Configures 8N1 + UART_TX_FLOW_EN in UART_CONF0_SYNC_REG (0x60000020) and commits UART_REG_UPDATE_REG!
 */
static int bm_uart0_init(void *user, uint32_t baud) {
    (void)user;
    if (baud == 0u) {
        baud = C5_TT_UART_DEFAULT_BAUD;
    }

    uint32_t pcr_u0 = bm_mmio_read32(C5_PCR_UART0_CONF_REG);
    pcr_u0 = (pcr_u0 | C5_PCR_UART0_CLK_EN) & ~C5_PCR_UART0_RST_EN;
    bm_mmio_write32(C5_PCR_UART0_CONF_REG, pcr_u0);

    uint32_t pcr_pd = bm_mmio_read32(C5_PCR_UART0_PD_CTRL_REG);
    pcr_pd = (pcr_pd | C5_PCR_UART0_MEM_FORCE_PU) & ~C5_PCR_UART0_MEM_FORCE_PD;
    bm_mmio_write32(C5_PCR_UART0_PD_CTRL_REG, pcr_pd);

    uint32_t pcr_sclk = bm_mmio_read32(C5_PCR_UART0_SCLK_CONF_REG);
    pcr_sclk &= ~(C5_PCR_UART0_SCLK_DIV_MASK | C5_PCR_UART0_SCLK_SEL_MASK);
    pcr_sclk |= (C5_PCR_UART0_SCLK_SEL_XTAL | C5_PCR_UART0_SCLK_EN);
    bm_mmio_write32(C5_PCR_UART0_SCLK_CONF_REG, pcr_sclk);

    uint32_t div = C5_XTAL_HZ / baud;
    if (div < 1u) {
        div = 1u;
    }
    bm_mmio_write32(C5_UART0_CLKDIV_SYNC_REG, div & 0xFFFu);
    bm_uart0_reg_update();

    /* Configure GPIO7 as input and route to UART0 hardware CTS# (U0CTS_IN_IDX = 7) */
    bm_iomux_select_gpio(C5_GPIO_UART0_CTS, true);
    bm_mmio_write32(C5_GPIO_ENABLE_W1TC_REG, (1u << C5_GPIO_UART0_CTS));
    bm_mmio_write32(C5_GPIO_FUNC_IN_SEL_CFG_REG(C5_U0CTS_IN_IDX),
                    C5_GPIO_SIG_IN_SEL_BIT | (uint32_t)C5_GPIO_UART0_CTS);

    uint32_t conf0 = bm_mmio_read32(C5_UART0_CONF0_SYNC_REG);
    conf0 = (conf0 & ~C5_UART_CONF0_FRAME_MASK) |
            C5_UART_CONF0_8N1_BITS |
            C5_UART_CONF0_TX_FLOW_EN;
    bm_mmio_write32(C5_UART0_CONF0_SYNC_REG, conf0);
    bm_uart0_reg_update();
    return C5_OK;
}

static int bm_uart0_write(void *user, const uint8_t *buf, size_t len) {
    (void)user;
    if (!buf && len > 0u) {
        return C5_ERR_INVAL;
    }
    for (size_t i = 0u; i < len; ++i) {
        uint32_t guard = 250000u;
        for (;;) {
            uint32_t st = bm_mmio_read32(C5_UART0_STATUS_REG);
            bool fifo_full = (((st >> 16) & 0xFFu) >= 120u);
            bool cts_high  = ((st & C5_UART_STATUS_CTSN) != 0u) ||
                             (((bm_mmio_read32(C5_GPIO_IN_REG) >> C5_GPIO_UART0_CTS) & 1u) != 0u);
            if (!fifo_full && !cts_high) {
                break;
            }
            if ((guard & 0xFFFu) == 0u) {
                c5_wdt_feed();
            }
            if (--guard == 0u) {
                return C5_ERR_TIMEOUT;
            }
            c5_delay_us(1u);
        }
        bm_mmio_write32(C5_UART0_FIFO_REG, (uint32_t)buf[i]);
    }
    return C5_OK;
}

static int bm_uart0_read_byte(void *user, uint8_t *out_byte, uint32_t timeout_ms) {
    if (!out_byte) {
        return C5_ERR_INVAL;
    }
    uint32_t start = bm_millis(user);
    uint32_t poll_cnt = 0u;
    for (;;) {
        if ((bm_mmio_read32(C5_UART0_STATUS_REG) & 0xFFu) > 0u) {
            *out_byte = (uint8_t)(bm_mmio_read32(C5_UART0_FIFO_REG) & 0xFFu);
            return C5_OK;
        }
        if (((++poll_cnt) & 0xFFFu) == 0u) {
            c5_wdt_feed();
        }
        if ((uint32_t)(bm_millis(user) - start) >= timeout_ms) {
            return C5_ERR_TIMEOUT;
        }
    }
}

static void bm_uart0_flush(void *user) {
    (void)user;
    uint32_t guard = 100000u;
    while (((bm_mmio_read32(C5_UART0_STATUS_REG) >> 16) & 0xFFu) != 0u) {
        if (--guard == 0u) {
            break;
        }
    }
}

static int bm_spi_xfer(void *user, const uint8_t *tx, uint8_t *rx, size_t len) {
    (void)user;
    if (len == 0u) {
        return C5_OK;
    }
    for (size_t i = 0u; i < len; ++i) {
        uint8_t out_b = tx ? tx[i] : 0xFFu;
        bm_mmio_write32(C5_SPI2_W0_REG, (uint32_t)out_b);
        bm_mmio_write32(C5_SPI2_CMD_REG, C5_SPI2_CMD_USR_BIT);
        uint32_t guard = 50000u;
        while ((bm_mmio_read32(C5_SPI2_CMD_REG) & C5_SPI2_CMD_USR_BIT) != 0u) {
            if (--guard == 0u) {
                return C5_ERR_TIMEOUT;
            }
        }
        if (rx) {
            rx[i] = (uint8_t)(bm_mmio_read32(C5_SPI2_W0_REG) & 0xFFu);
        }
    }
    return C5_OK;
}

static void bm_console_write(void *user, const char *str, size_t len) {
    (void)user;
    if (!str) {
        return;
    }
    for (size_t i = 0u; i < len; ++i) {
        bm_mmio_write32(C5_USB_JTAG_EP1_REG, (uint32_t)(uint8_t)str[i]);
    }
    bm_mmio_write32(C5_USB_JTAG_EP1_CONF_REG, C5_USB_JTAG_WR_DONE);
}

/*
 * Official ESP32-C5 Bare-Metal LEDC Low-Speed Timer 0 + Channel 0/1 25 kHz 10-Bit PWM
 * (1:1 against esp-idf/components/soc/esp32c5/register/soc/{pcr_reg.h,ledc_reg.h,gpio_reg.h}).
 */
static void bm_ledc_set_channel_duty(void *user, uint8_t ch, uint8_t gpio_pin,
                                     uint16_t duty10, uint32_t freq_hz) {
    (void)user;
    if (ch > 1u || gpio_pin >= 32u || c5_pin_is_reserved_jtag_or_flash(gpio_pin)) {
        return;
    }
    if (duty10 > C5_FL_PWM_MAX_DUTY10) {
        duty10 = C5_FL_PWM_MAX_DUTY10;
    }
    if (freq_hz == 0u) {
        freq_hz = C5_FL_PWM_HZ;
    }

    uint32_t pcr_cfg = bm_mmio_read32(C5_PCR_LEDC_CONF_REG);
    pcr_cfg = (pcr_cfg | C5_PCR_LEDC_CLK_EN) & ~C5_PCR_LEDC_RST_EN;
    bm_mmio_write32(C5_PCR_LEDC_CONF_REG, pcr_cfg);

    uint32_t sclk_cfg = bm_mmio_read32(C5_PCR_LEDC_SCLK_CONF_REG);
    sclk_cfg = (sclk_cfg & ~C5_PCR_LEDC_SCLK_SEL_MASK) |
               C5_PCR_LEDC_SCLK_SEL_XTAL |
               C5_PCR_LEDC_SCLK_EN;
    bm_mmio_write32(C5_PCR_LEDC_SCLK_CONF_REG, sclk_cfg);

    bm_iomux_select_gpio(gpio_pin, false);
    uint32_t sig_idx = (ch == 0u) ? C5_LEDC_LS_SIG_OUT0_IDX : C5_LEDC_LS_SIG_OUT1_IDX;
    bm_mmio_write32(C5_GPIO_FUNC_OUT_SEL_CFG_REG(gpio_pin),
                    (duty10 > 0u) ? sig_idx : C5_GPIO_FUNC_SIMPLE_GPIO_OUT);
    if (duty10 == 0u) {
        bm_mmio_write32(C5_GPIO_OUT_W1TC_REG, (1u << gpio_pin));
    }
    bm_mmio_write32(C5_GPIO_ENABLE_W1TS_REG, (1u << gpio_pin));

    uint32_t glb_cfg = bm_mmio_read32(C5_LEDC_CONF_REG);
    glb_cfg |= (ch == 0u) ? C5_LEDC_CONF_GAMMA_RAM_CLK_CH0 : C5_LEDC_CONF_GAMMA_RAM_CLK_CH1;
    bm_mmio_write32(C5_LEDC_CONF_REG, glb_cfg);

    uint32_t div_q8 = (C5_XTAL_HZ >> (C5_FL_PWM_BITS - 8u)) / freq_hz;
    if (div_q8 < 0x100u) {
        div_q8 = 0x100u;
    }
    uint32_t timer_cfg = ((uint32_t)C5_FL_PWM_BITS << C5_LEDC_TIMER0_DUTY_RES_S) |
                         ((div_q8 & 0x3FFFFu) << C5_LEDC_TIMER0_CLK_DIV_S) |
                         C5_LEDC_TIMER_PARA_UP;
    bm_mmio_write32(C5_LEDC_TIMER0_CONF_REG, timer_cfg);

    uint32_t conf0_reg  = (ch == 0u) ? C5_LEDC_CH0_CONF0_REG       : C5_LEDC_CH1_CONF0_REG;
    uint32_t hpoint_reg = (ch == 0u) ? C5_LEDC_CH0_HPOINT_REG      : C5_LEDC_CH1_HPOINT_REG;
    uint32_t duty_reg   = (ch == 0u) ? C5_LEDC_CH0_DUTY_REG        : C5_LEDC_CH1_DUTY_REG;
    uint32_t conf1_reg  = (ch == 0u) ? C5_LEDC_CH0_CONF1_REG       : C5_LEDC_CH1_CONF1_REG;
    uint32_t gconf_reg  = (ch == 0u) ? C5_LEDC_CH0_GAMMA_CONF_REG  : C5_LEDC_CH1_GAMMA_CONF_REG;
    uint32_t grng0_reg  = (ch == 0u) ? C5_LEDC_CH0_GAMMA_RANGE0_REG : C5_LEDC_CH1_GAMMA_RANGE0_REG;

    bm_mmio_write32(hpoint_reg, 0u);
    bm_mmio_write32(duty_reg, ((uint32_t)duty10 << 4));
    bm_mmio_write32(grng0_reg, (1u << 21) | (1u << 1) | 1u);
    for (uint32_t r = 1u; r < 16u; ++r) {
        bm_mmio_write32(grng0_reg + (r * 4u), 0u);
    }
    bm_mmio_write32(gconf_reg, 1u);

    uint32_t conf0 = ((duty10 > 0u) ? C5_LEDC_CH_CONF0_SIG_OUT_EN : 0u) | C5_LEDC_CH_CONF0_PARA_UP;
    bm_mmio_write32(conf0_reg, conf0);
    uint32_t conf1 = bm_mmio_read32(conf1_reg) | C5_LEDC_CH_CONF1_DUTY_START;
    bm_mmio_write32(conf1_reg, conf1);
}

void c5_hal_init_baremetal(c5_hal_t *hal) {
    if (!hal) {
        return;
    }
    /* Radio callbacks (wifi_connect, wifi_disconnect, wifi_get_ipv4, ble_adv_start, ble_adv_stop)
     * and I2C hooks (single-master I2C0 owned exclusively by TTIHP27a on Rev K!) stay NULL! */
    c5_memzero(hal, sizeof(*hal));
    hal->gpio_config      = bm_gpio_config;
    hal->gpio_write       = bm_gpio_write;
    hal->gpio_read        = bm_gpio_read;
    hal->delay_48m_cycles = bm_delay_48m_cycles;
    hal->delay_us         = bm_delay_us;
    hal->delay_ms         = bm_delay_ms;
    hal->millis           = bm_millis;
    hal->uart1_init       = bm_uart0_init;
    hal->uart1_write      = bm_uart0_write;
    hal->uart1_read_byte  = bm_uart0_read_byte;
    hal->uart1_flush      = bm_uart0_flush;
    hal->spi_xfer         = bm_spi_xfer;
    hal->console_write    = bm_console_write;
    hal->ledc_set_duty10  = bm_ledc_set_channel_duty;
}

/* =========================================================================
 * 3. Unified HDLC / X-25 Reflected 0x8408 CRC-16
 *    Bit-identical to TTIHP27a Zbkc CLMUL tv_crc16_ccitt_clmul() ("123456789" == 0x906E)
 * ========================================================================= */

uint16_t c5_crc16_hdlc(const uint8_t *data, size_t len) {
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

uint16_t c5_crc16_ccitt(const uint8_t *data, size_t len) {
    return c5_crc16_hdlc(data, len);
}

/* =========================================================================
 * 4. Initialization, Non-Overlapping SD_BUS_SEL_C5 vs U_TTLATCH, & Host Wake
 * ========================================================================= */

static int tt_latch_clock_pulse(c5_boot_ctx_t *ctx) {
    /*
     * Rev K U_TTLATCH (SN74LVC74ABQAR dual D-FF, 1CLR#/2CLR# = SYS_RST_N):
     *   FF1 (ENA): 1D = C5_SD_CLK_ENA_D (GPIO25), 1Q = TT_CTRL_ENA
     *   FF2 (RST): 2D = C5_SD_MOSI_RST_D (GPIO26), 2Q = TT_RST_N
     *   Shared 1CLK/2CLK = C5_TT_LATCH_CLK (GPIO24, 100k PD, dedicated non-JTAG!)
     *
     * STRICT NON-OVERLAP INVARIANT: U_TTLATCH may ONLY be clocked while SD_BUS_SEL_C5 (GPIO1) == 0!
     */
    if (ctx->sd_bus_owned_by_c5) {
        return C5_ERR_SD_MUX_CONFLICT;
    }
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false);
    ctx->hal.delay_us(ctx->hal.user, 1u);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, true);
    ctx->hal.delay_us(ctx->hal.user, 1u);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false);
    ctx->hal.delay_us(ctx->hal.user, 1u);

    ctx->latched_rst_n_high    = ctx->pin_rst_n_high;
    ctx->latched_ctrl_ena_high = ctx->pin_ctrl_ena_high;
    ctx->latch_clock_edges++;
    return C5_OK;
}

int c5_boot_init(c5_boot_ctx_t *ctx, const c5_hal_t *hal_opt, c5_bridge_transport_t xport) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    c5_memzero(ctx, sizeof(*ctx));
    if (hal_opt) {
        ctx->hal = *hal_opt;
    } else {
        c5_hal_init_baremetal(&ctx->hal);
    }
    if (!ctx->hal.gpio_config || !ctx->hal.gpio_write || !ctx->hal.delay_48m_cycles ||
        !ctx->hal.delay_us || !ctx->hal.uart1_init) {
        return C5_ERR_INVAL;
    }

    ctx->transport             = xport;
    ctx->sync_state            = C5_SYNC_IDLE;
    ctx->wifi_connected        = false;
    ctx->wifi_band_ghz         = 0u;
    ctx->hosted_book_populated = false;
    ctx->sd_bus_owned_by_c5    = false;
    ctx->wake_tt_n_high        = true;

    /* 1. SD_BUS_SEL_C5 (GPIO1) = 0 (TTIHP27a owns U_SD_MUX default!) & SD_CS_N (GPIO10) = 1 */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_BUS_SEL, true, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CS_N, true);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_CS_N, true, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_MISO, false, false);

    /* 2. C5_UART0_CTS (GPIO7) input <- U_WIFI_LVL Ch3 <- TTIHP27a uo_out[6] TT_UART_RTS_N */
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_UART0_CTS, false, false);

    /* 3. C5_WAKE_TT_N (GPIO15, WPU=1 + 4.7k PU): pre-load HIGH (1) before output enable! */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_WAKE_TT_N, true);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_WAKE_TT_N, true, false);

    /* 4. Rev K tile-mux & SN74LVC74ABQAR dual D-FF pins (NEVER touches GPIO2..5 JTAG!) */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, true, false);

    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_MOSI_RST_D, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_MOSI_RST_D, true, false);

    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, true, false);

    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_INC, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_TT_SEL_INC, true, false);

    /* Q_SEL_RST on GPIO23 (NO WPU at reset!): active-HIGH NFET inverter -> GPIO23=0 releases TT_SEL_RST_N=1 */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_RST, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_TT_SEL_RST, true, false);

    ctx->pin_rst_n_high    = false;
    ctx->pin_ctrl_ena_high = false;

    return ctx->hal.uart1_init(ctx->hal.user, C5_TT_UART_DEFAULT_BAUD);
}

int c5_sd_bus_acquire_c5(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    /* Ensure GPIO24 (C5_TT_LATCH_CLK) is parked LOW before switching GPIO25/26 to SD_CLK/SD_MOSI! */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CS_N, true);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_MOSI_RST_D, true);
    ctx->hal.delay_us(ctx->hal.user, 1u);

    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, true);
    ctx->sd_bus_owned_by_c5 = true;
    ctx->hal.delay_us(ctx->hal.user, 1u);
    return C5_OK;
}

int c5_sd_bus_release_to_tt(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CS_N, true);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false);
    ctx->sd_bus_owned_by_c5 = false;

    /* Restore GPIO25/26 D inputs to match currently latched U_TTLATCH Q outputs */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, ctx->latched_ctrl_ena_high);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_MOSI_RST_D, ctx->latched_rst_n_high);
    ctx->pin_ctrl_ena_high = ctx->latched_ctrl_ena_high;
    ctx->pin_rst_n_high    = ctx->latched_rst_n_high;
    ctx->hal.delay_us(ctx->hal.user, 1u);
    return C5_OK;
}

int c5_sd_bus_xfer_byte(c5_boot_ctx_t *ctx, uint8_t tx_byte, uint8_t *out_rx_byte) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    if (!ctx->sd_bus_owned_by_c5) {
        return C5_ERR_SD_MUX_CONFLICT;
    }
    /* Keep C5_TT_LATCH_CLK (GPIO24) strictly LOW throughout SD_CLK/SD_MOSI toggling on GPIO25/26! */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CS_N, false);

    uint8_t rx = 0u;
    for (uint32_t b = 0u; b < 8u; ++b) {
        bool mosi = ((tx_byte & (0x80u >> b)) != 0u);
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_MOSI_RST_D, mosi);
        ctx->hal.delay_us(ctx->hal.user, 1u);
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, true);
        bool miso = ctx->hal.gpio_read ? ctx->hal.gpio_read(ctx->hal.user, C5_GPIO_SD_MISO) : true;
        rx = (uint8_t)(((uint32_t)rx << 1) | (miso ? 1u : 0u));
        ctx->hal.delay_us(ctx->hal.user, 1u);
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, false);
    }
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_CS_N, true);
    if (out_rx_byte) {
        *out_rx_byte = rx;
    }
    return C5_OK;
}

int c5_wake_tt_pulse(c5_boot_ctx_t *ctx, uint32_t low_pulse_us) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    if (low_pulse_us == 0u) {
        low_pulse_us = C5_WAKE_TT_DEFAULT_PULSE_US;
    } else if (low_pulse_us < C5_WAKE_TT_MIN_PULSE_US) {
        return C5_ERR_INVAL;
    }
    /* Active-LOW wake pulse on GPIO15 (C5_WAKE_TT_N): 1 -> 0 -> 1 -> PCAL6416A P1_7 latched IRQ! */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_WAKE_TT_N, true);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_WAKE_TT_N, true, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_WAKE_TT_N, false);
    ctx->wake_tt_n_high = false;
    ctx->hal.delay_us(ctx->hal.user, low_pulse_us);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_WAKE_TT_N, true);
    ctx->wake_tt_n_high = true;
    ctx->hal.delay_us(ctx->hal.user, 2u);
    ctx->tt_wake_pulses_sent++;
    return C5_OK;
}

/* =========================================================================
 * 5. Cold-Boot Tiny Tapeout QFN-64 Tile-Mux Selection FSM (Strict S4-VULN-1)
 * ========================================================================= */

int c5_tt_cold_boot_select_tile(c5_boot_ctx_t *ctx,
                                uint16_t tile_index,
                                uint32_t post_ena_rst_hold_48m,
                                uint32_t boot_ready_timeout_ms) {
    if (!ctx || tile_index > C5_TT_MAX_TILE_INDEX) {
        return C5_ERR_INVAL;
    }
    if (ctx->sd_bus_owned_by_c5) {
        return C5_ERR_SD_MUX_CONFLICT;
    }

    if (post_ena_rst_hold_48m == 0u) {
        post_ena_rst_hold_48m = C5_TT_S4_DEFAULT_48M_CYC;
    } else if (post_ena_rst_hold_48m < C5_TT_S4_HARD_MIN_48M_CYC) {
        return C5_ERR_S4_VULN_1;
    }

    if (boot_ready_timeout_ms == 0u) {
        boot_ready_timeout_ms = C5_TT_BOOT_TIMEOUT_MS;
    }

    ctx->tt_boot_ready         = false;
    ctx->last_inc_pulses       = 0u;
    ctx->pre_ena_rst_hold_48m  = 0u;
    ctx->post_ena_rst_hold_48m = 0u;

    /* Ensure SD_BUS_SEL_C5 (GPIO1) == 0 before driving GPIO25/26 into U_TTLATCH 1D/2D */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false);

    /*
     * Step 1: Strict S4-VULN-1 safe teardown if previously enabled:
     *   (1,1) -> latch (ENA=1, RST_N=0) -> hold >= 8 cyc @ 48 MHz -> latch (ENA=0, RST_N=0)
     */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_RST_D, false);
    ctx->pin_rst_n_high = false;
    if (ctx->latched_ctrl_ena_high) {
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_ENA_D, true);
        ctx->pin_ctrl_ena_high = true;
        int lrc = tt_latch_clock_pulse(ctx);
        if (lrc != C5_OK) {
            return lrc;
        }
        ctx->hal.delay_48m_cycles(ctx->hal.user, C5_TT_S4_DEFAULT_48M_CYC);
        ctx->pre_ena_rst_hold_48m = C5_TT_S4_DEFAULT_48M_CYC;
    }

    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_ENA_D, false);
    ctx->pin_ctrl_ena_high = false;
    {
        int lrc = tt_latch_clock_pulse(ctx);
        if (lrc != C5_OK) {
            return lrc;
        }
    }
    ctx->hal.delay_48m_cycles(ctx->hal.user, C5_TT_S4_DEFAULT_48M_CYC);
    ctx->pre_ena_rst_hold_48m += C5_TT_S4_DEFAULT_48M_CYC;

    /*
     * Step 2: Pulse C5_TT_SEL_RST (GPIO23, NO WPU!) active-HIGH -> Q_SEL_RST NFET pulls
     *         TT_SEL_RST_N (U_TT.3) LOW to zero shuttle mux counter, then release HIGH!
     */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_INC, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_RST, true);  /* Q_SEL_RST ON -> TT_SEL_RST_N=0 */
    ctx->hal.delay_us(ctx->hal.user, C5_TT_MUX_PULSE_US);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_RST, false); /* Q_SEL_RST OFF -> TT_SEL_RST_N=1 */
    ctx->hal.delay_us(ctx->hal.user, C5_TT_SEL_RST_RISE_US);

    /* Step 3: Clock exact tile_index (N) rising edges on C5_TT_SEL_INC (GPIO6 -> U_TT.2) */
    for (uint16_t i = 0u; i < tile_index; ++i) {
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_INC, true);
        ctx->hal.delay_us(ctx->hal.user, C5_TT_MUX_PULSE_US);
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_INC, false);
        ctx->hal.delay_us(ctx->hal.user, C5_TT_MUX_PULSE_US);
        ctx->last_inc_pulses++;
    }

    /* Step 4: Latch (ENA=1, RST_N=0) into SN74LVC74ABQAR dual D-FF (U_TTLATCH) */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_RST_D, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_ENA_D, true);
    ctx->pin_rst_n_high    = false;
    ctx->pin_ctrl_ena_high = true;
    {
        int lrc = tt_latch_clock_pulse(ctx);
        if (lrc != C5_OK) {
            return lrc;
        }
    }

    /* Step 5: Mandatory S4-VULN-1 post-ENA reset hold (>= 4 hard min, 8 default @ 48 MHz) */
    ctx->hal.delay_48m_cycles(ctx->hal.user, post_ena_rst_hold_48m);
    ctx->post_ena_rst_hold_48m = post_ena_rst_hold_48m;

    /* Step 6: Release TT_RST_N=1 & latch permanent run state (ENA=1, RST_N=1) */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_RST_D, true);
    ctx->pin_rst_n_high = true;
    {
        int lrc = tt_latch_clock_pulse(ctx);
        if (lrc != C5_OK) {
            return lrc;
        }
    }
    ctx->selected_tile = tile_index;

    /* Step 7: Wait for TTIHP27a 0xAA boot-ready byte over 1.000 Mbps UART0 */
    if (!ctx->hal.uart1_read_byte) {
        return C5_ERR_INVAL;
    }
    uint32_t start_ms = ctx->hal.millis ? ctx->hal.millis(ctx->hal.user) : 0u;
    uint32_t attempts = 0u;
    for (;;) {
        uint8_t rx_byte = 0u;
        uint32_t elapsed = ctx->hal.millis ? (uint32_t)(ctx->hal.millis(ctx->hal.user) - start_ms) : attempts;
        if (elapsed >= boot_ready_timeout_ms) {
            return C5_ERR_BOOT_TIMEOUT;
        }
        uint32_t rem = boot_ready_timeout_ms - elapsed;
        int rc = ctx->hal.uart1_read_byte(ctx->hal.user, &rx_byte, rem);
        if (rc == C5_OK && rx_byte == C5_TT_BOOT_READY_BYTE) {
            ctx->tt_boot_ready = true;
            return C5_OK;
        }
        if (rc == C5_ERR_TIMEOUT) {
            return C5_ERR_BOOT_TIMEOUT;
        }
        attempts++;
        if (attempts > 64u) {
            return C5_ERR_BOOT_TIMEOUT;
        }
    }
}

int c5_tt_safe_deselect_tile(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    if (ctx->sd_bus_owned_by_c5) {
        return C5_ERR_SD_MUX_CONFLICT;
    }
    /* Strict S4-VULN-1 order: (1,1) -> latch (1,0) -> hold >= 8 cyc -> latch (0,0) */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_ENA_D, ctx->latched_ctrl_ena_high);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_RST_D, false);
    ctx->pin_rst_n_high = false;
    int lrc = tt_latch_clock_pulse(ctx);
    if (lrc != C5_OK) {
        return lrc;
    }
    ctx->hal.delay_48m_cycles(ctx->hal.user, C5_TT_S4_DEFAULT_48M_CYC);

    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_ENA_D, false);
    ctx->pin_ctrl_ena_high = false;
    lrc = tt_latch_clock_pulse(ctx);
    if (lrc != C5_OK) {
        return lrc;
    }
    ctx->tt_boot_ready = false;
    return C5_OK;
}

/* =========================================================================
 * 6. Rev K Zero-I2C-Contention 0.1 uA Shutdown (Single-Master I2C0 on TTIHP27a!)
 * ========================================================================= */

int c5_power_down_zero_ua(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    if (!ctx->latched_rst_n_high || !ctx->latched_ctrl_ena_high || !ctx->tt_boot_ready) {
        return C5_ERR_NOT_LATCHED;
    }

    ctx->sync_state     = C5_SYNC_POWERING_OFF;
    ctx->wifi_connected = false;

    /* 1. Release SD_BUS_SEL_C5 = 0 (GPIO1 = 0) cleanly to TTIHP27a before power-off */
    if (ctx->sd_bus_owned_by_c5) {
        (void)c5_sd_bus_release_to_tt(ctx);
    } else {
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false);
    }

    /* 2. Park LEDC PWM channels (0/1023 duty) on GPIO8/GPIO9 */
    if (ctx->hal.ledc_set_duty10) {
        ctx->hal.ledc_set_duty10(ctx->hal.user, 0u, C5_GPIO_FL_COOL_PWM, 0u, C5_FL_PWM_HZ);
        ctx->hal.ledc_set_duty10(ctx->hal.user, 1u, C5_GPIO_FL_WARM_PWM, 0u, C5_FL_PWM_HZ);
    }
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_FL_COOL_PWM, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_FL_COOL_PWM, false, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_FL_WARM_PWM, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_FL_WARM_PWM, false, false);
    ctx->fl_cool_duty10   = 0u;
    ctx->fl_warm_duty10   = 0u;
    ctx->fl_c5_mux_active = false;

    /* 3. Revert LP_CLKRST slow clock cleanly to internal RC_SLOW (0) BEFORE TTIHP27a turns off FOUT/WIFI! */
    (void)c5_lp_clk_revert_to_rc_slow(ctx);

    /* 4. Request TTIHP27a (sole I2C0 master!) to reclaim FL_MUX_SEL=0 & cut PCAL6416A P0_3 WIFI_PWR_EN=0 */
    int rc = c5_bridge_send_frame(ctx, C5_CMD_PREPARE_C5_OFF, NULL, 0u);
    if (ctx->hal.uart1_flush) {
        ctx->hal.uart1_flush(ctx->hal.user);
    }

    /* 5. Park all cross-domain GPIOs in Hi-Z (U_TTLATCH & pull-downs/SN74AXC4T774 I_off hold clean DC!) */
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_TT_LATCH_CLK, false, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_CLK_ENA_D, false, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_MOSI_RST_D, false, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_TT_SEL_INC, false, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_TT_SEL_RST, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_TT_SEL_RST, false, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_BUS_SEL, false, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_SD_CS_N, false, false);
    ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_WAKE_TT_N, true);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_WAKE_TT_N, false, false);
    ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_UART0_TX, false, false);

    if (rc == C5_OK) {
        ctx->self_powered_off = true;
    }
    return rc;
}

/* =========================================================================
 * 7. Framed 1.000 Mbps UART0 (Hardware CTS# Gated!) / SPI Bridge Protocol
 * ========================================================================= */

/*
 * Rev K K6: Gate every outgoing UART0 byte on C5_UART0_CTS (GPIO7 <- U_WIFI_LVL Ch3 <-
 * TTIHP27a uo_out[6] TT_UART_RTS_N)!
 *   - Active-LOW CTS#: 0 = TTIHP27a ready for bytes; 1 = TTIHP27a busy (e.g. writing 256B PSRAM burst).
 *   - Pauses byte emission immediately whenever C5_UART0_CTS != 0 so zero 1.000 Mbps UART FIFO
 *     overruns can ever occur, and fails closed with C5_ERR_TIMEOUT if stalled >= 250 ms.
 */
static int bridge_uart_write_cts_gated(c5_boot_ctx_t *ctx, const uint8_t *frame, size_t frame_len) {
    if (!ctx->hal.uart1_write) {
        return C5_ERR_INVAL;
    }
    const uint32_t max_wait_us = C5_UART_CTS_TIMEOUT_MS * 1000u;

    for (size_t i = 0u; i < frame_len; ++i) {
        if (ctx->hal.gpio_read && ctx->hal.gpio_read(ctx->hal.user, C5_GPIO_UART0_CTS)) {
            ctx->uart_cts_stall_events++;
            uint32_t waited_us = 0u;
            while (ctx->hal.gpio_read(ctx->hal.user, C5_GPIO_UART0_CTS)) {
                if (waited_us >= max_wait_us) {
                    return C5_ERR_TIMEOUT;
                }
                if ((waited_us & 0x3FFu) == 0u) {
                    c5_wdt_feed();
                }
                ctx->hal.delay_us(ctx->hal.user, 1u);
                waited_us++;
                ctx->uart_cts_stall_us++;
            }
        }
        int rc = ctx->hal.uart1_write(ctx->hal.user, &frame[i], 1u);
        if (rc != C5_OK) {
            return rc;
        }
    }
    return C5_OK;
}

static int bridge_send_once(c5_boot_ctx_t *ctx, const uint8_t *frame, size_t frame_len,
                            uint8_t expect_cmd, uint8_t expect_seq) {
    uint8_t rsp[5] = {0}; /* [54, 54, RSP_ACK/NAK, cmd, seq] */

    if (ctx->transport == C5_XPORT_SPI) {
        if (!ctx->hal.spi_xfer) {
            return C5_ERR_INVAL;
        }
        int rc = ctx->hal.spi_xfer(ctx->hal.user, frame, NULL, frame_len);
        if (rc != C5_OK) {
            return rc;
        }
        uint8_t dummy[5] = { 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu };
        rc = ctx->hal.spi_xfer(ctx->hal.user, dummy, rsp, sizeof(rsp));
        if (rc != C5_OK) {
            return rc;
        }
    } else {
        if (!ctx->hal.uart1_write || !ctx->hal.uart1_read_byte) {
            return C5_ERR_INVAL;
        }
        int rc = bridge_uart_write_cts_gated(ctx, frame, frame_len);
        if (rc != C5_OK) {
            return rc;
        }
        for (size_t i = 0u; i < sizeof(rsp); ++i) {
            rc = ctx->hal.uart1_read_byte(ctx->hal.user, &rsp[i], 50u);
            if (rc != C5_OK) {
                return rc;
            }
        }
    }

    if (rsp[0] != C5_BRIDGE_MAGIC_0 || rsp[1] != C5_BRIDGE_MAGIC_1 ||
        rsp[3] != expect_cmd || rsp[4] != expect_seq) {
        return C5_ERR_IO;
    }
    if (rsp[2] == C5_RSP_ACK) {
        return C5_OK;
    }
    if (rsp[2] == C5_RSP_BUSY) {
        return C5_ERR_ARB_BUSY;
    }
    return C5_ERR_CRC;
}

int c5_bridge_send_frame_seq(c5_boot_ctx_t *ctx, uint8_t cmd, uint8_t seq,
                             const uint8_t *payload, uint16_t payload_len) {
    if (!ctx || payload_len > C5_BRIDGE_MAX_PAYLOAD || (payload_len > 0u && !payload)) {
        return C5_ERR_INVAL;
    }

    uint8_t frame[C5_BRIDGE_MAX_FRAME_BYTES];

    frame[0] = C5_BRIDGE_MAGIC_0;
    frame[1] = C5_BRIDGE_MAGIC_1;
    frame[2] = cmd;
    frame[3] = seq;
    frame[4] = (uint8_t)(payload_len & 0xFFu);
    frame[5] = (uint8_t)(payload_len >> 8);
    if (payload_len > 0u) {
        c5_memcpy(&frame[C5_BRIDGE_HDR_LEN], payload, payload_len);
    }

    size_t body_len = C5_BRIDGE_HDR_LEN + (size_t)payload_len;
    uint16_t crc = c5_crc16_hdlc(frame, body_len);
    frame[body_len]      = (uint8_t)(crc & 0xFFu);
    frame[body_len + 1u] = (uint8_t)(crc >> 8);
    size_t total_len = body_len + C5_BRIDGE_CRC_LEN;

    int last_rc = C5_ERR_IO;
    for (uint32_t attempt = 0u; attempt < C5_BRIDGE_MAX_RETRIES; ++attempt) {
        ctx->frames_sent++;
        if (attempt > 0u) {
            ctx->frames_retried++;
        }
        last_rc = bridge_send_once(ctx, frame, total_len, cmd, seq);
        if (last_rc == C5_OK) {
            ctx->frames_acked++;
            return C5_OK;
        }
        if (last_rc == C5_ERR_ARB_BUSY) {
            return last_rc;
        }
    }
    return last_rc;
}

int c5_bridge_send_frame(c5_boot_ctx_t *ctx, uint8_t cmd,
                         const uint8_t *payload, uint16_t payload_len) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    uint8_t seq = ctx->tx_seq++;
    return c5_bridge_send_frame_seq(ctx, cmd, seq, payload, payload_len);
}

int c5_bridge_push_book_stream_chunked(c5_boot_ctx_t *ctx, uint32_t book_id,
                                       const uint8_t *book_data, uint32_t total_len,
                                       uint16_t max_chunk_data_bytes) {
    if (!ctx || !book_data || total_len == 0u || total_len > C5_BOOK_ARENA_MAX_BYTES ||
        max_chunk_data_bytes == 0u || max_chunk_data_bytes > C5_BRIDGE_MAX_CHUNK_BYTES) {
        return C5_ERR_INVAL;
    }
    uint32_t total_chunks = (total_len + (uint32_t)max_chunk_data_bytes - 1u) / (uint32_t)max_chunk_data_bytes;

    uint8_t begin_body[10] = {
        (uint8_t)(book_id & 0xFFu), (uint8_t)((book_id >> 8) & 0xFFu),
        (uint8_t)((book_id >> 16) & 0xFFu), (uint8_t)((book_id >> 24) & 0xFFu),
        (uint8_t)(total_len & 0xFFu), (uint8_t)((total_len >> 8) & 0xFFu),
        (uint8_t)((total_len >> 16) & 0xFFu), (uint8_t)((total_len >> 24) & 0xFFu),
        (uint8_t)(total_chunks & 0xFFu), (uint8_t)((total_chunks >> 8) & 0xFFu)
    };
    int rc = c5_bridge_send_frame(ctx, C5_CMD_BOOK_BEGIN, begin_body, sizeof(begin_body));
    if (rc != C5_OK) {
        return rc;
    }

    uint8_t chunk_buf[6u + C5_BRIDGE_MAX_CHUNK_BYTES];
    uint32_t offset = 0u;
    uint16_t chunk_idx = 0u;
    while (offset < total_len) {
        uint32_t rem = total_len - offset;
        uint16_t n   = (rem > (uint32_t)max_chunk_data_bytes) ? max_chunk_data_bytes : (uint16_t)rem;

        chunk_buf[0] = (uint8_t)(chunk_idx & 0xFFu);
        chunk_buf[1] = (uint8_t)(chunk_idx >> 8);
        chunk_buf[2] = (uint8_t)(offset & 0xFFu);
        chunk_buf[3] = (uint8_t)((offset >> 8) & 0xFFu);
        chunk_buf[4] = (uint8_t)((offset >> 16) & 0xFFu);
        chunk_buf[5] = (uint8_t)((offset >> 24) & 0xFFu);
        c5_memcpy(&chunk_buf[6], &book_data[offset], n);

        rc = c5_bridge_send_frame(ctx, C5_CMD_BOOK_BURST256, chunk_buf, (uint16_t)(6u + n));
        if (rc != C5_OK) {
            return rc;
        }
        ctx->chunks_pushed++;
        if (n > C5_BRIDGE_LEGACY_CHUNK_DATA) {
            ctx->burst256_chunks_pushed++;
        }
        ctx->bytes_pushed += n;
        offset += n;
        chunk_idx++;
    }

    uint16_t stream_crc = c5_crc16_hdlc(book_data, total_len);
    uint8_t commit_body[8] = {
        (uint8_t)(book_id & 0xFFu), (uint8_t)((book_id >> 8) & 0xFFu),
        (uint8_t)((book_id >> 16) & 0xFFu), (uint8_t)((book_id >> 24) & 0xFFu),
        (uint8_t)(total_chunks & 0xFFu), (uint8_t)((total_chunks >> 8) & 0xFFu),
        (uint8_t)(stream_crc & 0xFFu), (uint8_t)(stream_crc >> 8)
    };
    return c5_bridge_send_frame(ctx, C5_CMD_BOOK_COMMIT, commit_body, sizeof(commit_body));
}

int c5_bridge_push_book_stream(c5_boot_ctx_t *ctx, uint32_t book_id,
                               const uint8_t *book_data, uint32_t total_len) {
    return c5_bridge_push_book_stream_chunked(ctx, book_id, book_data, total_len,
                                              C5_BRIDGE_MAX_CHUNK_BYTES);
}

int c5_bridge_push_book_legacy56(c5_boot_ctx_t *ctx, uint32_t book_id,
                                 const uint8_t *book_data, uint32_t total_len) {
    return c5_bridge_push_book_stream_chunked(ctx, book_id, book_data, total_len,
                                              C5_BRIDGE_LEGACY_CHUNK_DATA);
}

int c5_bridge_push_book_burst256(c5_boot_ctx_t *ctx, uint32_t book_id,
                                 const uint8_t *book_data, uint32_t total_len) {
    return c5_bridge_push_book_stream_chunked(ctx, book_id, book_data, total_len,
                                              C5_BRIDGE_BURST256_BYTES);
}

/* Verbatim perceptual gamma 1.6554 LUT: round(65535 * (pct / 100)^1.6554) (matches Baochip-1x 1:1!) */
const uint16_t C5_FL_GAMMA_LUT[101] = {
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

uint16_t c5_fl_pct_to_duty10(uint8_t pct) {
    if (pct == 0u) {
        return 0u;
    }
    if (pct >= 100u) {
        return C5_FL_PWM_MAX_DUTY10;
    }
    uint32_t g16 = C5_FL_GAMMA_LUT[pct];
    uint32_t d10 = (g16 * C5_FL_PWM_MAX_DUTY10 + 32767u) / 65535u;
    if (d10 == 0u) {
        d10 = 1u;
    }
    return (uint16_t)d10;
}

/*
 * Rev K K6 Single-Master I2C0 Dual Frontlight Coordinator:
 *   ESP32-C5 programs its local LEDC 25 kHz 10-bit PWM on GPIO8 (Cool) & GPIO9 (Warm)
 *   and sends C5_CMD_SET_FL_DUAL (0x12) [cool_pct, warm_pct, use_c5_mux] over 1.000 Mbps
 *   UART0 to TTIHP27a, which drives PCAL6416A (0x20) P0_6 (FL_MUX_SEL) & P0_7 (FL_BOOST_EN)
 *   with zero I2C0 bus contention!
 */
int c5_bridge_set_frontlight_dual(c5_boot_ctx_t *ctx, uint8_t cool_pct, uint8_t warm_pct) {
    if (!ctx || cool_pct > 100u || warm_pct > 100u) {
        return C5_ERR_INVAL;
    }

    bool use_c5_mux   = (warm_pct > 0u);
    uint16_t cool_d10 = c5_fl_pct_to_duty10(cool_pct);
    uint16_t warm_d10 = c5_fl_pct_to_duty10(warm_pct);

    if (use_c5_mux) {
        ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_FL_COOL_PWM, true, false);
        ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_FL_WARM_PWM, true, false);
        if (ctx->hal.ledc_set_duty10) {
            ctx->hal.ledc_set_duty10(ctx->hal.user, 0u, C5_GPIO_FL_COOL_PWM, cool_d10, C5_FL_PWM_HZ);
            ctx->hal.ledc_set_duty10(ctx->hal.user, 1u, C5_GPIO_FL_WARM_PWM, warm_d10, C5_FL_PWM_HZ);
        }
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_FL_COOL_PWM, cool_d10 > 0u);
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_FL_WARM_PWM, warm_d10 > 0u);
    } else {
        if (ctx->hal.ledc_set_duty10) {
            ctx->hal.ledc_set_duty10(ctx->hal.user, 0u, C5_GPIO_FL_COOL_PWM, 0u, C5_FL_PWM_HZ);
            ctx->hal.ledc_set_duty10(ctx->hal.user, 1u, C5_GPIO_FL_WARM_PWM, 0u, C5_FL_PWM_HZ);
        }
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_FL_COOL_PWM, false);
        ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_FL_COOL_PWM, false, false);
        ctx->hal.gpio_write(ctx->hal.user, C5_GPIO_FL_WARM_PWM, false);
        ctx->hal.gpio_config(ctx->hal.user, C5_GPIO_FL_WARM_PWM, false, false);
    }

    uint8_t fl_pl[3] = { cool_pct, warm_pct, use_c5_mux ? 1u : 0u };
    if (ctx->tt_boot_ready) {
        int rc = c5_bridge_send_frame(ctx, C5_CMD_SET_FL_DUAL, fl_pl, sizeof(fl_pl));
        if (rc != C5_OK) {
            return rc;
        }
    }

    ctx->fl_cool_pct      = cool_pct;
    ctx->fl_warm_pct      = warm_pct;
    ctx->fl_cool_duty10   = use_c5_mux ? cool_d10 : 0u;
    ctx->fl_warm_duty10   = use_c5_mux ? warm_d10 : 0u;
    ctx->fl_c5_mux_active = use_c5_mux;
    return C5_OK;
}

/* =========================================================================
 * 7b. ESP-Hosted 12-Byte SPI2 Slave & Fail-Closed IF_PRIV RPC Responder
 * ========================================================================= */

uint16_t c5_esp_hosted_checksum(const uint8_t *buf, size_t len) {
    uint32_t sum = 0u;
    if (!buf) {
        return 0u;
    }
    for (size_t i = 0u; i < len; ++i) {
        sum += buf[i];
    }
    return (uint16_t)(sum & 0xFFFFu);
}

int c5_esp_hosted_set_sta_ipv4(c5_boot_ctx_t *ctx, const uint8_t ipv4[4]) {
    if (!ctx || !ipv4) {
        return C5_ERR_INVAL;
    }
    c5_memcpy(ctx->hosted_sta_ipv4, ipv4, 4u);
    return C5_OK;
}

int c5_esp_hosted_register_book(c5_boot_ctx_t *ctx, uint32_t book_id,
                                const uint8_t *book_data, uint32_t book_len) {
    if (!ctx || book_len > C5_BOOK_ARENA_MAX_BYTES) {
        return C5_ERR_INVAL;
    }
    if (!book_data || book_len == 0u) {
        if (book_len > 0u) {
            return C5_ERR_INVAL;
        }
        ctx->hosted_book_populated = false;
        ctx->hosted_book_id        = 0u;
        ctx->hosted_book_data      = NULL;
        ctx->hosted_book_len       = 0u;
        return C5_OK;
    }
    ctx->hosted_book_id        = book_id;
    ctx->hosted_book_data      = book_data;
    ctx->hosted_book_len       = book_len;
    ctx->hosted_book_populated = true;
    return C5_OK;
}

static void hosted_set_handshake_pins(c5_boot_ctx_t *ctx, bool handshake_hi, bool data_ready_hi) {
    ctx->hosted_handshake_high  = handshake_hi;
    ctx->hosted_data_ready_high = data_ready_hi;
    if (ctx->hal.gpio_config && ctx->hal.gpio_write) {
        ctx->hal.gpio_config(ctx->hal.user, C5_B1_GPIO_HANDSHAKE, true, false);
        ctx->hal.gpio_config(ctx->hal.user, C5_B1_GPIO_DATA_READY, true, false);
        ctx->hal.gpio_write(ctx->hal.user, C5_B1_GPIO_HANDSHAKE, handshake_hi);
        ctx->hal.gpio_write(ctx->hal.user, C5_B1_GPIO_DATA_READY, data_ready_hi);
    }
}

int c5_esp_hosted_slave_init(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    ctx->hosted_tx_dma_len = 0u;
    c5_memzero(ctx->hosted_tx_dma_buf, sizeof(ctx->hosted_tx_dma_buf));
    hosted_set_handshake_pins(ctx, true, false);
    return C5_OK;
}

int c5_esp_hosted_slave_rx_req(c5_boot_ctx_t *ctx,
                               const uint8_t *mosi_req,
                               uint16_t req_frame_len) {
    if (!ctx || !mosi_req || req_frame_len < C5_ESP_HOSTED_HDR_SIZE) {
        return C5_ERR_INVAL;
    }

    hosted_set_handshake_pins(ctx, false, false);
    ctx->hosted_tx_dma_len = 0u;
    c5_memzero(ctx->hosted_tx_dma_buf, sizeof(ctx->hosted_tx_dma_buf));

    uint8_t  if_type = (uint8_t)(mosi_req[0] & 0x0Fu);
    uint16_t req_len = (uint16_t)((uint16_t)mosi_req[2] | ((uint16_t)mosi_req[3] << 8));
    uint16_t req_off = (uint16_t)((uint16_t)mosi_req[4] | ((uint16_t)mosi_req[5] << 8));
    uint16_t req_chk = (uint16_t)((uint16_t)mosi_req[6] | ((uint16_t)mosi_req[7] << 8));

    if (req_off < C5_ESP_HOSTED_HDR_SIZE ||
        req_len > C5_ESP_HOSTED_MAX_PAYLOAD ||
        ((uint32_t)req_off + (uint32_t)req_len) > (uint32_t)req_frame_len) {
        hosted_set_handshake_pins(ctx, true, false);
        return C5_ERR_INVAL;
    }

    uint32_t sum = 0u;
    uint16_t total_in = (uint16_t)(req_off + req_len);
    for (uint16_t i = 0u; i < total_in; ++i) {
        if (i != 6u && i != 7u) {
            sum += mosi_req[i];
        }
    }
    if ((uint16_t)(sum & 0xFFFFu) != req_chk) {
        hosted_set_handshake_pins(ctx, true, false);
        return C5_ERR_CRC;
    }
    if (if_type != C5_ESP_HOSTED_IF_PRIV || req_len == 0u) {
        hosted_set_handshake_pins(ctx, true, false);
        return C5_ERR_INVAL;
    }

    const uint8_t *req = &mosi_req[req_off];
    uint8_t       *rsp = &ctx->hosted_tx_dma_buf[C5_ESP_HOSTED_HDR_SIZE];
    uint16_t       rsp_cap = C5_ESP_HOSTED_MAX_PAYLOAD;
    uint16_t       rsp_len = 0u;

    if (req[0] == ESP_HOSTED_CMD_CONNECT_AP) {
        if (req_len < 3u || rsp_cap < 6u) {
            hosted_set_handshake_pins(ctx, true, false);
            return C5_ERR_INVAL;
        }
        uint8_t ssid_len = req[1];
        uint8_t pass_len = req[2];
        if (ssid_len == 0u || ssid_len > 64u || pass_len > 64u ||
            (uint16_t)(3u + (uint16_t)ssid_len + (uint16_t)pass_len) > req_len) {
            rsp[0]  = ESP_HOSTED_STATUS_ERR;
            rsp_len = 6u;
        } else if (ctx->hal.wifi_connect == NULL) {
            ctx->wifi_connected = false;
            ctx->wifi_band_ghz  = 0u;
            c5_memzero(ctx->hosted_sta_ipv4, 4u);
            ctx->sync_state     = C5_SYNC_IDLE;
            rsp[0]              = ESP_HOSTED_STATUS_NO_RADIO;
            rsp[1]              = 0u;
            c5_memzero(&rsp[2], 4u);
            rsp_len             = 6u;
        } else {
            char ssid_buf[65];
            char pass_buf[65];
            c5_memcpy(ssid_buf, &req[3], ssid_len);
            ssid_buf[ssid_len] = '\0';
            if (pass_len > 0u) {
                c5_memcpy(pass_buf, &req[3u + ssid_len], pass_len);
            }
            pass_buf[pass_len] = '\0';

            int wrc = ctx->hal.wifi_connect(ctx->hal.user, ssid_buf, pass_buf, 5u);
            if (wrc == C5_OK) {
                ctx->wifi_connected = true;
                ctx->sync_state     = C5_SYNC_WIFI_CONNECTED;
                ctx->wifi_band_ghz  = 5u;
                if (ctx->hal.wifi_get_ipv4) {
                    (void)ctx->hal.wifi_get_ipv4(ctx->hal.user, ctx->hosted_sta_ipv4);
                }
                ctx->hosted_rpc_connects++;
                rsp[0] = ESP_HOSTED_STATUS_OK;
                rsp[1] = 5u;
                c5_memcpy(&rsp[2], ctx->hosted_sta_ipv4, 4u);
            } else {
                ctx->wifi_connected = false;
                ctx->wifi_band_ghz  = 0u;
                c5_memzero(ctx->hosted_sta_ipv4, 4u);
                ctx->sync_state = (wrc == C5_ERR_NO_RADIO) ? C5_SYNC_IDLE : C5_SYNC_ERROR;
                rsp[0] = (wrc == C5_ERR_NO_RADIO) ? ESP_HOSTED_STATUS_NO_RADIO : ESP_HOSTED_STATUS_ERR;
                rsp[1] = 0u;
                c5_memzero(&rsp[2], 4u);
            }
            rsp_len = 6u;
        }
    } else if (req[0] == ESP_HOSTED_CMD_FETCH_BOOK_CHUNK) {
        if (req_len < 11u || rsp_cap < 8u) {
            hosted_set_handshake_pins(ctx, true, false);
            return C5_ERR_INVAL;
        }
        uint32_t book_id = (uint32_t)req[1] | ((uint32_t)req[2] << 8) |
                           ((uint32_t)req[3] << 16) | ((uint32_t)req[4] << 24);
        uint32_t offset  = (uint32_t)req[5] | ((uint32_t)req[6] << 8) |
                           ((uint32_t)req[7] << 16) | ((uint32_t)req[8] << 24);
        uint16_t max_chunk = (uint16_t)((uint16_t)req[9] | ((uint16_t)req[10] << 8));

        if (max_chunk > C5_WIFI_RPC_MAX_CHUNK_BYTES) {
            max_chunk = C5_WIFI_RPC_MAX_CHUNK_BYTES;
        }
        if ((uint16_t)(8u + max_chunk) > rsp_cap) {
            max_chunk = (uint16_t)(rsp_cap - 8u);
        }

        if (ctx->hal.wifi_connect == NULL || !ctx->wifi_connected || !ctx->hosted_book_populated) {
            rsp[0]  = ESP_HOSTED_STATUS_NO_RADIO;
            c5_memzero(&rsp[1], 7u);
            rsp_len = 8u;
        } else if (!ctx->hosted_book_data || book_id != ctx->hosted_book_id ||
                   offset > ctx->hosted_book_len) {
            rsp[0]  = ESP_HOSTED_STATUS_ERR;
            c5_memzero(&rsp[1], 7u);
            rsp_len = 8u;
        } else {
            uint32_t avail     = ctx->hosted_book_len - offset;
            uint16_t chunk_len = (avail > (uint32_t)max_chunk) ? max_chunk : (uint16_t)avail;
            uint8_t  eof_flag  = ((offset + (uint32_t)chunk_len) >= ctx->hosted_book_len) ? 1u : 0u;

            rsp[0] = ESP_HOSTED_STATUS_OK;
            rsp[1] = eof_flag;
            rsp[2] = (uint8_t)(chunk_len & 0xFFu);
            rsp[3] = (uint8_t)(chunk_len >> 8);
            rsp[4] = (uint8_t)(ctx->hosted_book_len & 0xFFu);
            rsp[5] = (uint8_t)((ctx->hosted_book_len >> 8) & 0xFFu);
            rsp[6] = (uint8_t)((ctx->hosted_book_len >> 16) & 0xFFu);
            rsp[7] = (uint8_t)((ctx->hosted_book_len >> 24) & 0xFFu);
            if (chunk_len > 0u) {
                c5_memcpy(&rsp[8], &ctx->hosted_book_data[offset], chunk_len);
            }
            ctx->hosted_rpc_chunks_served++;
            rsp_len = (uint16_t)(8u + chunk_len);
        }
    } else {
        hosted_set_handshake_pins(ctx, true, false);
        return C5_ERR_INVAL;
    }

    uint8_t *hdr_out = ctx->hosted_tx_dma_buf;
    hdr_out[0] = C5_ESP_HOSTED_IF_PRIV;
    hdr_out[1] = 0x00u;
    hdr_out[2] = (uint8_t)(rsp_len & 0xFFu);
    hdr_out[3] = (uint8_t)(rsp_len >> 8);
    hdr_out[4] = C5_ESP_HOSTED_HDR_SIZE;
    hdr_out[5] = 0x00u;
    hdr_out[8] = (uint8_t)(ctx->hosted_tx_seq & 0xFFu);
    hdr_out[9] = (uint8_t)(ctx->hosted_tx_seq >> 8);
    ctx->hosted_tx_seq++;

    uint16_t total_out = (uint16_t)(C5_ESP_HOSTED_HDR_SIZE + rsp_len);
    uint16_t out_chk   = c5_esp_hosted_checksum(hdr_out, total_out);
    hdr_out[6] = (uint8_t)(out_chk & 0xFFu);
    hdr_out[7] = (uint8_t)(out_chk >> 8);

    ctx->hosted_tx_dma_len = total_out;
    /* Assert DATA_READY (GPIO24 -> PB9 + Q_WIFI_ISO1 Ch2 -> PF1 AON wake!) HIGH for Phase-2 */
    hosted_set_handshake_pins(ctx, false, true);
    return C5_OK;
}

int c5_esp_hosted_slave_tx_rsp(c5_boot_ctx_t *ctx,
                               uint8_t *miso_out,
                               uint16_t max_len,
                               uint16_t *out_tx_len) {
    if (out_tx_len) {
        *out_tx_len = 0u;
    }
    if (!ctx || !miso_out || !ctx->hosted_data_ready_high || ctx->hosted_tx_dma_len == 0u) {
        return C5_ERR_SYNC_STATE;
    }
    if (max_len < ctx->hosted_tx_dma_len) {
        return C5_ERR_INVAL;
    }
    c5_memzero(miso_out, max_len);
    c5_memcpy(miso_out, ctx->hosted_tx_dma_buf, ctx->hosted_tx_dma_len);
    if (out_tx_len) {
        *out_tx_len = ctx->hosted_tx_dma_len;
    }
    ctx->hosted_tx_dma_len = 0u;
    hosted_set_handshake_pins(ctx, true, false);
    return C5_OK;
}

int c5_esp_hosted_handle_spi_frame(c5_boot_ctx_t *ctx,
                                   const uint8_t *mosi_frame,
                                   uint8_t *miso_frame,
                                   uint16_t frame_len) {
    if (!ctx || !mosi_frame || !miso_frame || frame_len < C5_ESP_HOSTED_HDR_SIZE) {
        return C5_ERR_INVAL;
    }
    c5_memzero(miso_frame, frame_len);
    int rc = c5_esp_hosted_slave_rx_req(ctx, mosi_frame, frame_len);
    if (rc != C5_OK) {
        return rc;
    }
    return c5_esp_hosted_slave_tx_rsp(ctx, miso_frame, frame_len, NULL);
}

/* =========================================================================
 * 8. ESP-Hosted Wi-Fi 6 STA (2.4 / 5 GHz) & BLE 5 Sync State Machine
 *    (Fail-Closed C5_ERR_NO_RADIO when no radio driver is bound!)
 * ========================================================================= */

int c5_sync_start_wifi(c5_boot_ctx_t *ctx, const char *ssid, const char *pass, uint8_t band_ghz) {
    if (!ctx || !ssid || ssid[0] == '\0' || (band_ghz != 2u && band_ghz != 5u)) {
        return C5_ERR_INVAL;
    }
    if (ctx->sync_state != C5_SYNC_IDLE && ctx->sync_state != C5_SYNC_COMPLETE &&
        ctx->sync_state != C5_SYNC_ERROR) {
        return C5_ERR_SYNC_STATE;
    }
    if (ctx->hal.wifi_connect == NULL) {
        ctx->wifi_connected = false;
        ctx->wifi_band_ghz  = 0u;
        ctx->sync_state     = C5_SYNC_IDLE;
        return C5_ERR_NO_RADIO;
    }

    ctx->sync_state    = C5_SYNC_WIFI_CONNECTING;
    ctx->wifi_band_ghz = band_ghz;

    int rc = ctx->hal.wifi_connect(ctx->hal.user, ssid, pass ? pass : "", band_ghz);
    if (rc != C5_OK) {
        ctx->wifi_connected = false;
        ctx->wifi_band_ghz  = 0u;
        ctx->sync_state     = (rc == C5_ERR_NO_RADIO) ? C5_SYNC_IDLE : C5_SYNC_ERROR;
        return rc;
    }
    if (ctx->hal.wifi_get_ipv4) {
        (void)ctx->hal.wifi_get_ipv4(ctx->hal.user, ctx->hosted_sta_ipv4);
    }
    ctx->wifi_connected = true;
    ctx->sync_state     = C5_SYNC_WIFI_CONNECTED;
    return C5_OK;
}

int c5_sync_start_ble(c5_boot_ctx_t *ctx, const char *device_name) {
    if (!ctx || !device_name || device_name[0] == '\0') {
        return C5_ERR_INVAL;
    }
    if (ctx->sync_state != C5_SYNC_IDLE && ctx->sync_state != C5_SYNC_COMPLETE &&
        ctx->sync_state != C5_SYNC_ERROR) {
        return C5_ERR_SYNC_STATE;
    }
    if (ctx->hal.ble_adv_start == NULL) {
        ctx->sync_state = C5_SYNC_IDLE;
        return C5_ERR_NO_RADIO;
    }
    int rc = ctx->hal.ble_adv_start(ctx->hal.user, device_name);
    if (rc != C5_OK) {
        ctx->sync_state = (rc == C5_ERR_NO_RADIO) ? C5_SYNC_IDLE : C5_SYNC_ERROR;
        return rc;
    }
    ctx->sync_state = C5_SYNC_BLE_ADVERTISING;
    return C5_OK;
}

int c5_sync_push_book_and_finish(c5_boot_ctx_t *ctx, uint32_t book_id,
                                 const uint8_t *book_data, uint32_t total_len,
                                 bool power_off_after) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    if (ctx->sync_state != C5_SYNC_WIFI_CONNECTED &&
        ctx->sync_state != C5_SYNC_BLE_ADVERTISING) {
        return C5_ERR_SYNC_STATE;
    }

    ctx->sync_state = C5_SYNC_TRANSFERRING;
    int rc = c5_bridge_push_book_burst256(ctx, book_id, book_data, total_len);
    if (rc != C5_OK) {
        ctx->sync_state = C5_SYNC_ERROR;
        return rc;
    }
    ctx->sync_books_done++;
    ctx->sync_state = C5_SYNC_COMPLETE;

    if (ctx->hal.wifi_disconnect) {
        (void)ctx->hal.wifi_disconnect(ctx->hal.user);
    }
    ctx->wifi_connected = false;
    if (ctx->hal.ble_adv_stop) {
        (void)ctx->hal.ble_adv_stop(ctx->hal.user);
    }
    if (power_off_after) {
        return c5_power_down_zero_ua(ctx);
    }
    return C5_OK;
}

int c5_sync_abort(c5_boot_ctx_t *ctx) {
    if (!ctx) {
        return C5_ERR_INVAL;
    }
    if (ctx->hal.wifi_disconnect) {
        (void)ctx->hal.wifi_disconnect(ctx->hal.user);
    }
    if (ctx->hal.ble_adv_stop) {
        (void)ctx->hal.ble_adv_stop(ctx->hal.user);
    }
    ctx->wifi_connected = false;
    ctx->wifi_band_ghz  = 0u;
    ctx->sync_state     = C5_SYNC_IDLE;
    return C5_OK;
}

/* =========================================================================
 * 9. USB-Serial/JTAG Interactive Console Command Handler
 * ========================================================================= */

static void console_emit(c5_boot_ctx_t *ctx, const char *reply, size_t len) {
    if (ctx->hal.console_write && reply && len > 0u) {
        ctx->hal.console_write(ctx->hal.user, reply, len);
    }
}

int c5_console_handle_line(c5_boot_ctx_t *ctx, const char *line,
                           char *reply_buf, size_t reply_cap) {
    if (!ctx || !line || !reply_buf || reply_cap < 16u) {
        return C5_ERR_INVAL;
    }
    size_t pos = 0u;
    reply_buf[0] = '\0';

    while (*line == ' ' || *line == '\t') {
        line++;
    }

    if (c5_streq(line, "help")) {
        c5_buf_append(reply_buf, reply_cap, &pos,
                      "OK cmds: help | status | boot <N> | ping | wake | fl <c> <w> | sync wifi|ble|abort | sleep\n");
        console_emit(ctx, reply_buf, pos);
        return C5_OK;
    }

    if (c5_streq(line, "status")) {
        c5_buf_append(reply_buf, reply_cap, &pos, "OK tile=");
        c5_buf_append_u32(reply_buf, reply_cap, &pos, ctx->selected_tile);
        c5_buf_append(reply_buf, reply_cap, &pos, " latch=");
        c5_buf_append_u32(reply_buf, reply_cap, &pos, (ctx->latched_rst_n_high && ctx->latched_ctrl_ena_high) ? 1u : 0u);
        c5_buf_append(reply_buf, reply_cap, &pos, " ready=");
        c5_buf_append_u32(reply_buf, reply_cap, &pos, ctx->tt_boot_ready ? 1u : 0u);
        c5_buf_append(reply_buf, reply_cap, &pos, " hold48m=");
        c5_buf_append_u32(reply_buf, reply_cap, &pos, ctx->post_ena_rst_hold_48m);
        c5_buf_append(reply_buf, reply_cap, &pos, " chunks=");
        c5_buf_append_u32(reply_buf, reply_cap, &pos, ctx->chunks_pushed);
        c5_buf_append(reply_buf, reply_cap, &pos, " cts_stalls=");
        c5_buf_append_u32(reply_buf, reply_cap, &pos, ctx->uart_cts_stall_events);
        c5_buf_append(reply_buf, reply_cap, &pos, " sync=");
        c5_buf_append_u32(reply_buf, reply_cap, &pos, (uint32_t)ctx->sync_state);
        c5_buf_append(reply_buf, reply_cap, &pos, "\n");
        console_emit(ctx, reply_buf, pos);
        return C5_OK;
    }

    if (c5_starts_with(line, "boot ")) {
        uint32_t tile = 0u;
        if (!c5_parse_u32(line + 5u, &tile, NULL) || tile > C5_TT_MAX_TILE_INDEX) {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR invalid tile index\n");
            console_emit(ctx, reply_buf, pos);
            return C5_ERR_INVAL;
        }
        int rc = c5_tt_cold_boot_select_tile(ctx, (uint16_t)tile, C5_TT_S4_DEFAULT_48M_CYC,
                                             C5_TT_BOOT_TIMEOUT_MS);
        if (rc == C5_OK) {
            c5_buf_append(reply_buf, reply_cap, &pos, "OK booted tile=");
            c5_buf_append_u32(reply_buf, reply_cap, &pos, tile);
            c5_buf_append(reply_buf, reply_cap, &pos, "\n");
        } else {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR boot failed\n");
        }
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    if (c5_streq(line, "ping")) {
        int rc = c5_bridge_send_frame(ctx, C5_CMD_PING, NULL, 0u);
        c5_buf_append(reply_buf, reply_cap, &pos, (rc == C5_OK) ? "OK pong\n" : "ERR ping\n");
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    if (c5_streq(line, "wake")) {
        int rc = c5_wake_tt_pulse(ctx, C5_WAKE_TT_DEFAULT_PULSE_US);
        c5_buf_append(reply_buf, reply_cap, &pos, (rc == C5_OK) ? "OK wake_tt#\n" : "ERR wake\n");
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    if (c5_streq(line, "sync wifi")) {
        int rc = c5_sync_start_wifi(ctx, "TTInk-Sync-5G", "wifi6-pass", 5u);
        if (rc == C5_OK) {
            c5_buf_append(reply_buf, reply_cap, &pos, "OK wifi6 connected\n");
        } else if (rc == C5_ERR_NO_RADIO) {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR no_radio\n");
        } else {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR wifi6\n");
        }
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    if (c5_streq(line, "sync ble")) {
        int rc = c5_sync_start_ble(ctx, "TTInk-X4P");
        if (rc == C5_OK) {
            c5_buf_append(reply_buf, reply_cap, &pos, "OK ble5 adv\n");
        } else if (rc == C5_ERR_NO_RADIO) {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR no_radio\n");
        } else {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR ble5\n");
        }
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    if (c5_streq(line, "sync abort")) {
        int rc = c5_sync_abort(ctx);
        c5_buf_append(reply_buf, reply_cap, &pos, "OK sync idle\n");
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    if (c5_starts_with(line, "fl ")) {
        uint32_t cool = 0u, warm = 0u;
        const char *next = NULL;
        if (!c5_parse_u32(line + 3u, &cool, &next) || !c5_parse_u32(next, &warm, NULL) ||
            cool > 100u || warm > 100u) {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR invalid fl pct\n");
            console_emit(ctx, reply_buf, pos);
            return C5_ERR_INVAL;
        }
        int rc = c5_bridge_set_frontlight_dual(ctx, (uint8_t)cool, (uint8_t)warm);
        if (rc == C5_OK) {
            c5_buf_append(reply_buf, reply_cap, &pos, "OK fl cool=");
            c5_buf_append_u32(reply_buf, reply_cap, &pos, cool);
            c5_buf_append(reply_buf, reply_cap, &pos, " warm=");
            c5_buf_append_u32(reply_buf, reply_cap, &pos, warm);
            c5_buf_append(reply_buf, reply_cap, &pos, " mux=");
            c5_buf_append_u32(reply_buf, reply_cap, &pos, ctx->fl_c5_mux_active ? 1u : 0u);
            c5_buf_append(reply_buf, reply_cap, &pos, "\n");
        } else {
            c5_buf_append(reply_buf, reply_cap, &pos, "ERR fl failed\n");
        }
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    if (c5_streq(line, "sleep")) {
        int rc = c5_power_down_zero_ua(ctx);
        c5_buf_append(reply_buf, reply_cap, &pos,
                      (rc == C5_OK) ? "OK wifi_pwr_en=0 (0.1 uA)\n" : "ERR not latched\n");
        console_emit(ctx, reply_buf, pos);
        return rc;
    }

    c5_buf_append(reply_buf, reply_cap, &pos, "ERR unknown cmd\n");
    console_emit(ctx, reply_buf, pos);
    return C5_ERR_INVAL;
}
