/*
 * bao_ereader_policy.h — Baochip-1x E-Reader Button Debouncer, GT911 Gesture Classifier
 *                        & 3-Tier Low-Power Sleep / Low-Battery Guard Policy
 *
 * Implements:
 *   1. Physical button debouncer (SW_PWR PF6, SW_UP_LEFT PF2, SW_DN_RIGHT PF3):
 *      - 25 ms hysteresis, short-click vs >= 700 ms long-press (no post-long short-click!)
 *   2. GT911 capacitive touch & Home key gesture classifier:
 *      - Palm rejection (contacts > 4 -> BAO_GESTURE_NONE until full release)
 *      - Horizontal page swipe left/right (|dx| >= 48 px & |dx| > 2*|dy|)
 *      - Vertical frontlight-brightness drag along left margin (x < 64, |dy| >= 32 px)
 *      - Reading tap zones (< 200 px prev, 200..599 px chrome/menu, >= 600 px next)
 *      - Capacitive Home tap vs >= 700 ms long-press
 *   3. 3-tier e-reader power/sleep state machine & < 3100 mV low-battery rail guard:
 *      - ACTIVE_READING -> 5 s LIGHT_IDLE (EPD POF + SD float/shutdown) -> 300 s or SW_PWR
 *        DEEP_STANDBY (renders sleep banner, bao_epd_deep_sleep(), saves FAT32 bookmark +
 *        fast_streak_count in erratum-safe AORAM, cuts GT911/TPS22919 Wi-Fi/Frontlight,
 *        enters ~520 uA Dabao Power-Down)
 */

#ifndef BAO_EREADER_POLICY_H
#define BAO_EREADER_POLICY_H

#include "bao_x4p_board.h"
#include "bao_boot_stage.h"
#include "bao_epd_driver.h"
#include "bao_i2c_sensors.h"
#include "bao_sd_spi_bio_dma.h"
#include "bao_fat32.h"
#include "bao_frontlight_wifi_companion.h"

#ifdef __cplusplus
extern "C" {
#endif

/* --- Button Debounce & Long-Press Timing --- */
#define BAO_BTN_DEBOUNCE_MS           25u
#define BAO_BTN_LONG_PRESS_MS         700u

/* --- GT911 Gesture Thresholds (800x480 Landscape) --- */
#define BAO_GESTURE_SWIPE_MIN_DX      48
#define BAO_GESTURE_FL_MARGIN_MAX_X   64u
#define BAO_GESTURE_FL_MIN_DY         32
#define BAO_GESTURE_ZONE_LEFT_MAX     200u
#define BAO_GESTURE_ZONE_RIGHT_MIN    600u
#define BAO_GT911_PALM_MAX_SIZE       120u    /* R1-L15: Reject large single-blob palm contacts (> 120) */

/* --- 3-Tier Power / Sleep Timeouts & Low-Battery Guard --- */
#define BAO_EREADER_LIGHT_IDLE_MS     5000u   /* 5 s -> LIGHT_IDLE */
#define BAO_EREADER_DEEP_STANDBY_MS   300000u /* 300 s -> DEEP_STANDBY */
#define BAO_EREADER_LOW_BATT_GUARD_MV BAO_BOOT_BROWNOUT_MV /* 3100 mV */

/* Safe AORAM reading persistence offsets (disjoint from 0x5030_0020 'BHND' & 0x5030_0060 trap!) */
#define BAO_AORAM_EREADER_MAGIC_ADDR  (BAO_AORAM_SAFE_CTX_BASE + 0x30u)
#define BAO_AORAM_EREADER_OFFSET_ADDR (BAO_AORAM_SAFE_CTX_BASE + 0x34u)
#define BAO_AORAM_EREADER_PAGE_ADDR   (BAO_AORAM_SAFE_CTX_BASE + 0x38u)
#define BAO_AORAM_EREADER_STREAK_ADDR (BAO_AORAM_SAFE_CTX_BASE + 0x3Cu)
#define BAO_EREADER_SLEEP_COOKIE      0xBA0151EEu

typedef enum {
    BAO_BTN_ID_PWR      = 0, /* PF6: PIN_BTN_PWR_SENSE_N */
    BAO_BTN_ID_UP_LEFT  = 1, /* PF2: PIN_BTN_UP_LEFT_N   */
    BAO_BTN_ID_DN_RIGHT = 2, /* PF3: PIN_BTN_DN_RIGHT_N  */
    BAO_BTN_COUNT       = 3
} bao_btn_id_t;

typedef enum {
    BAO_BTN_EVT_NONE        = 0,
    BAO_BTN_EVT_SHORT_CLICK = 1,
    BAO_BTN_EVT_LONG_PRESS  = 2
} bao_btn_event_t;

typedef struct {
    bool     raw_last;
    bool     stable_down;
    bool     long_fired;
    uint32_t raw_changed_ms;
    uint32_t stable_down_ms;
} bao_btn_state_t;

typedef struct {
    bao_btn_event_t ev[BAO_BTN_COUNT];
} bao_btn_events_t;

typedef enum {
    BAO_GESTURE_NONE               = 0,
    BAO_GESTURE_TAP_LEFT_PREV      = 1, /* x < 200 px */
    BAO_GESTURE_TAP_CENTER_MENU    = 2, /* 200..599 px */
    BAO_GESTURE_TAP_RIGHT_NEXT     = 3, /* x >= 600 px */
    BAO_GESTURE_SWIPE_LEFT         = 4, /* dx <= -48 & |dx| > 2*|dy| */
    BAO_GESTURE_SWIPE_RIGHT        = 5, /* dx >= +48 & |dx| > 2*|dy| */
    BAO_GESTURE_FL_BRIGHTNESS_DRAG = 6, /* start_x < 64 & |dy| >= 32 */
    BAO_GESTURE_HOME_TAP           = 7, /* Capacitive Home < 700 ms */
    BAO_GESTURE_HOME_LONG_PRESS    = 8  /* Capacitive Home >= 700 ms */
} bao_gesture_type_t;

typedef struct {
    bool     tracking;
    bool     palm_suppress;
    uint16_t start_x;
    uint16_t start_y;
    uint16_t last_x;
    uint16_t last_y;
    uint32_t down_ms;
} bao_gesture_tracker_t;

typedef struct {
    bao_gesture_type_t type;
    int16_t            dx;
    int16_t            dy;
    int8_t             fl_brightness_delta_pct;
    bool               palm_rejected;
    bool               no_new_frame;
} bao_gesture_event_t;

typedef enum {
    BAO_PWR_ACTIVE_READING = 0,
    BAO_PWR_LIGHT_IDLE     = 1,
    BAO_PWR_DEEP_STANDBY   = 2
} bao_ereader_power_state_t;

typedef struct {
    bao_ereader_power_state_t power_state;
    uint32_t                  last_activity_ms;
    bool                      in_deep_standby;
    bool                      gray4_mode;
    bool                      sleep_banner_rendered;
    bool                      menu_chrome_visible;

    bao_btn_state_t           buttons[BAO_BTN_COUNT];
    bao_gesture_tracker_t     gesture;
    bao_fat32_bookmark_t      bookmark;

    /* Attached hardware driver contexts */
    bao_epd_ctx_t            *epd;
    bao_sd_ctx_t             *sd;
    bao_fat32_vol_t          *vol;
    bao_gt911_ctx_t          *touch;
    bao_frontlight_ctx_t     *fl;
    bao_wifi_ctx_t           *wifi;
    uint8_t                  *fb_48k;
    uint8_t                  *fb_old_48k;
    uint32_t                  page_turns_rendered;
} bao_ereader_ctx_t;

/* --- Initialization & Input Classification --- */
void            bao_ereader_policy_init(bao_ereader_ctx_t *ctx,
                                        bao_epd_ctx_t *epd,
                                        bao_sd_ctx_t *sd,
                                        bao_fat32_vol_t *vol,
                                        bao_gt911_ctx_t *touch,
                                        bao_frontlight_ctx_t *fl,
                                        bao_wifi_ctx_t *wifi,
                                        uint8_t *fb_48k,
                                        uint32_t now_ms);

bao_btn_event_t bao_btn_debounce_step(bao_btn_state_t *st, bool raw_down, uint32_t now_ms);
void            bao_ereader_poll_buttons(bao_ereader_ctx_t *ctx, uint32_t now_ms,
                                         bao_btn_events_t *out_events);

bao_gesture_type_t bao_touch_classify_gesture(bao_gesture_tracker_t *tracker,
                                              const bao_touch_snapshot_t *snap,
                                              uint32_t now_ms,
                                              bao_gesture_event_t *out_ev);

/* --- < 3100 mV Low-Battery Rail Guards (GT911 / TPS22919 Wi-Fi / Frontlight) --- */
int  bao_ereader_guard_power_touch(bao_gt911_ctx_t *touch, uint16_t vbat_mv);
int  bao_ereader_guard_power_wifi(bao_wifi_ctx_t *wifi, uint16_t vbat_mv, uint32_t spi_hz);
int  bao_ereader_guard_power_frontlight(bao_frontlight_ctx_t *fl, uint16_t vbat_mv,
                                        uint8_t brightness_pct, uint8_t warm_pct);

/* --- 3-Tier E-Reader Power / Sleep State Machine & Page Turn Engine (NEW-3) --- */
void bao_ereader_render_sleep_banner(uint8_t *fb_48k);
void bao_ereader_note_activity(bao_ereader_ctx_t *ctx, uint32_t now_ms);
int  bao_ereader_ensure_storage_mounted(bao_ereader_ctx_t *ctx);
int  bao_ereader_turn_page(bao_ereader_ctx_t *ctx, int32_t delta);
int  bao_ereader_enter_light_idle(bao_ereader_ctx_t *ctx);
int  bao_ereader_enter_deep_standby(bao_ereader_ctx_t *ctx);
int  bao_ereader_policy_tick(bao_ereader_ctx_t *ctx, uint32_t now_ms, bool pwr_button_triggered);

/* --- Stage-B Top-Level Interactive E-Reader App Entry Points (`bao_x4p_main.c`) --- */
#if defined(BAO_HOST_MOCK)
void                     bao_x4p_set_max_loop_iters(uint32_t max_iters);
const bao_ereader_ctx_t *bao_x4p_get_reader_ctx(void);
#endif
int                      bao_x4p_app_init(void);
int                      bao_x4p_app_step(uint32_t now_ms);
int                      bao_x4p_main(void);

#ifdef __cplusplus
}
#endif

#endif /* BAO_EREADER_POLICY_H */
