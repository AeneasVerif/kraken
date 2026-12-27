/*
 * bao_epd_driver.h — Baochip-1x Rev K Standalone E-Paper Display Bus, XteinkDetect & Panel Drivers
 *
 * Ports CrossPoint Reader / FreeInk SDK XTEink X4 Pro display stack to standalone BaoInk-X4P Rev K:
 *   - Direct standalone SPIM2 ownership (ZERO Rev C PF5 / TTIHP27a mux contention!)
 *   - XteinkDetect 2-pass ~500 kHz half-duplex BIO16/17 (PC0/PC1) probe
 *     (FLG 0x71, 5B VER 0x70, fallback 48B RMTP 0xA2)
 *   - SPIM2 uDMA (<= 25 MHz @ perclk=99 MHz, EOT(evt=0) anti-tamper, IFRAM bounce)
 *   - INTCR0 (PC15) EPD_BUSY bounded 5000 ms wait + periodic WDT pet (SsdIdleLow & UcIdleHigh)
 *   - SSD1677, UC8179, and UC8279 (X4 Pro 800x480) init/full/fast/grayscale/sleep
 */

#ifndef BAO_EPD_DRIVER_H
#define BAO_EPD_DRIVER_H

#include "bao_x4p_board.h"

#ifdef __cplusplus
extern "C" {
#endif

#define BAO_EPD_WIDTH             800u
#define BAO_EPD_HEIGHT            480u
#define BAO_EPD_ROW_BYTES         (BAO_EPD_WIDTH / 8u)          /* 100 B/row */
#define BAO_EPD_PLANE_BYTES       (BAO_EPD_ROW_BYTES * BAO_EPD_HEIGHT) /* 48,000 B */
#define BAO_EPD_UC_TRES_HEIGHT    600u
#define BAO_EPD_UC_GATE_OFFSET    120u
#define BAO_EPD_UC_PLANE_BYTES    (BAO_EPD_ROW_BYTES * BAO_EPD_UC_TRES_HEIGHT) /* 60,000 B */
#define BAO_EPD_DEFAULT_SPI_HZ    16000000u
#define BAO_EPD_DEFAULT_BUSY_TMO_MS 5000u /* Bounded 5000 ms timeout (R3-HIGH-02: never 0/infinite!) */
#define BAO_EPD_SSD_BUSY_TMO_MS   5000u
#define BAO_EPD_WDT_PET_INTERVAL_MS 500u

#define BAO_EPD_TEMP_MIN_C          (-10)
#define BAO_EPD_TEMP_MAX_C          50
#define BAO_EPD_TEMP_DEFAULT_C      25
#define BAO_EPD_DEFAULT_FAST_SCRUB  8u
#define BAO_EPD_DEFAULT_FULL_PERIOD 32u
#define BAO_EPD_TEMP_SCRUB_DELTA_C  5

typedef enum {
    BAO_EPD_CTRL_SSD1677 = 0, /* Default (GDEQ0426T82 / GDEY0426T82) */
    BAO_EPD_CTRL_UC8179  = 1, /* VER[2] in {0x01, 0x40} or unlisted UC81xx */
    BAO_EPD_CTRL_UC8279  = 2  /* VER[2] in {0x02, 0x03, 0x41, 0x42, 0x67, 0x68, 0x69} or RMTP */
} bao_epd_controller_t;

typedef enum {
    BAO_EPD_BUSY_SSD_IDLE_LOW = 0, /* SSD1677: BUSY=1 busy, BUSY=0 idle */
    BAO_EPD_BUSY_UC_IDLE_HIGH = 1  /* UC8179/UC8279: BUSY_N=0 busy, BUSY_N=1 idle */
} bao_epd_busy_polarity_t;

typedef enum {
    BAO_EPD_MODE_FAST = 0,
    BAO_EPD_MODE_HALF = 1,
    BAO_EPD_MODE_FULL = 2
} bao_epd_refresh_mode_t;

typedef enum {
    BAO_EPD_ROT_0   = 0, /* 0 deg landscape (800x480 -> 800x480) */
    BAO_EPD_ROT_90  = 1, /* 90 deg CW       (W x H   -> H x W)   */
    BAO_EPD_ROT_180 = 2, /* 180 deg         (800x480 -> 800x480) */
    BAO_EPD_ROT_270 = 3  /* 270 deg CW      (W x H   -> H x W)   */
} bao_epd_rot_t;

typedef struct {
    bao_epd_controller_t controller;
    uint8_t              flg_pass1;
    uint8_t              flg_pass2;
    uint8_t              ver[5];
    uint8_t              lut_ver;        /* VER[2] */
    bool                 used_rmtp_fallback;
    bool                 confirmed_uc;
} bao_epd_detect_info_t;

typedef struct {
    bao_epd_controller_t    controller;
    bao_epd_busy_polarity_t busy_pol;
    bao_epd_detect_info_t   detect;
    uint8_t                 spi_clkdiv;
    uint8_t                 vcom_dc;     /* UC8179 VDCS (default 0x14) */
    uint8_t                 active_buf;  /* Double-buffer index 0/1 in IFRAM0 */
    bool                    bus_owned;
    bool                    async_busy;
    bool                    screen_on;
    bool                    initialized;
    int8_t                  ambient_temp_c;
    int8_t                  last_scrub_temp_c;
    bool                    temp_override_active;
    uint16_t                fast_streak_count;
    uint16_t                pages_since_full;
    uint8_t                 max_fast_before_scrub;
    uint8_t                 max_pages_before_full;
    uint32_t                last_window_bytes;
} bao_epd_ctx_t;

/* Watchdog pet hook implemented in bao_boot_stage.c */
void bao_wdt_pet(void);

/* --- Standalone Rev I EPD Bus Ownership & Zero-Backfeed Isolation (R1-M01) --- */
void bao_epd_park_pins_zero_backfeed(void);
int  bao_epd_arbiter_acquire(bao_epd_ctx_t *ctx);
int  bao_epd_arbiter_release(bao_epd_ctx_t *ctx);

/* --- XteinkDetect 2-pass ~500 kHz half-duplex BIO16/17 probe --- */
int  bao_epd_detect_controller(bao_epd_detect_info_t *out_info);

/* --- Low-Level SPIM2 uDMA & INTCR0 BUSY wait --- */
int  bao_epd_bus_init(bao_epd_ctx_t *ctx, uint32_t spi_hz);
int  bao_epd_spi_write_sync(bao_epd_ctx_t *ctx, const uint8_t *data, size_t len, bool cs_keep);
int  bao_epd_spi_write_async(bao_epd_ctx_t *ctx, const uint8_t *data, size_t len, bool cs_keep);
bool bao_epd_spi_async_done(bao_epd_ctx_t *ctx);
int  bao_epd_spi_async_wait(bao_epd_ctx_t *ctx);
int  bao_epd_send_cmd(bao_epd_ctx_t *ctx, uint8_t cmd);
int  bao_epd_send_cmd_data(bao_epd_ctx_t *ctx, uint8_t cmd, const uint8_t *data, size_t len);
int  bao_epd_wait_busy(bao_epd_ctx_t *ctx, uint32_t timeout_ms);
void bao_epd_hw_reset(uint32_t extra_settle_ms);

/* --- High-Level Multi-Controller Operations (SSD1677 / UC8179 / UC8279) --- */
int  bao_epd_init(bao_epd_ctx_t *ctx, uint32_t spi_hz);
int  bao_epd_refresh_full(bao_epd_ctx_t *ctx, const uint8_t *fb_new, bool power_off_after);
int  bao_epd_refresh_half(bao_epd_ctx_t *ctx, const uint8_t *fb_new, bool power_off_after);
int  bao_epd_refresh_fast(bao_epd_ctx_t *ctx, const uint8_t *fb_new, const uint8_t *fb_old,
                          uint16_t x, uint16_t y, uint16_t w, uint16_t h);
int  bao_epd_refresh_window_subrect(bao_epd_ctx_t *ctx, const uint8_t *sub_new,
                                    const uint8_t *sub_old, uint16_t x, uint16_t y,
                                    uint16_t w, uint16_t h);
int  bao_epd_refresh_grayscale(bao_epd_ctx_t *ctx, const uint8_t *plane_lsb,
                               const uint8_t *plane_msb, bool turn_off);
int  bao_epd_power_off(bao_epd_ctx_t *ctx);
int  bao_epd_deep_sleep(bao_epd_ctx_t *ctx);

/* --- Temperature Compensation & Automatic Anti-Ghosting Refresh Policy --- */
int8_t bao_epd_clamp_temp_c(int16_t raw_temp_c);
int  bao_epd_set_temp_c(bao_epd_ctx_t *ctx, int8_t temp_c);
int  bao_epd_read_temp_c(bao_epd_ctx_t *ctx, int8_t *out_temp_c);
int  bao_epd_smart_page_refresh(bao_epd_ctx_t *ctx, const uint8_t *fb_new,
                                const uint8_t *fb_old, int8_t current_temp_c,
                                bao_epd_refresh_mode_t *out_mode_used);

/* --- 4-Orientation 1-bpp Blitter & Allocation-Free Atkinson Error-Diffusion Dithering --- */
int  bao_epd_blit_rotate_1bpp(uint8_t *dst, const uint8_t *src,
                              uint16_t src_w, uint16_t src_h, bao_epd_rot_t rot);
int  bao_epd_encode_gray4_planes(const uint8_t *gray2_packed, uint16_t width, uint16_t height,
                                 uint8_t *out_plane_lsb, uint8_t *out_plane_msb);
int  bao_epd_dither_atkinson_gray4(const uint8_t *gray8, uint16_t width, uint16_t height,
                                   uint8_t *out_gray2_packed_opt,
                                   uint8_t *out_plane_lsb, uint8_t *out_plane_msb);
int  bao_epd_dither_atkinson_1bpp(const uint8_t *gray8, uint16_t width, uint16_t height,
                                  uint8_t *out_1bpp);

#ifdef __cplusplus
}
#endif

#endif /* BAO_EPD_DRIVER_H */
