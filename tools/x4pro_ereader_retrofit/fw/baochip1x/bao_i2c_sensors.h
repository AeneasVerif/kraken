/*
 * bao_i2c_sensors.h — Baochip-1x I2C0 uDMA + GT911 + CW2017 + Internal 32.768 kHz AO-RTC
 *                     (plus legacy BM8563/PCF8563 BCD & protocol helpers for Rev C-F parity)
 *
 * Shared 400 kHz I2C0 bus on PB11 (SCL) / PB12 (SDA) AF1 (BaoInk-X4P Rev K):
 *   - 0x5D / 0x14: Goodix GT911 capacitive touch + Home key (gated by PB0 active-HIGH TPS22919DCKR + 1.0k PD)
 *   - 0x63: CellWise CW2017 1S LiPo fuel gauge (verbatim 80B OEM BATINFO)
 *   - Rev K (BAO_BOARD_HAS_EXT_PCF8563 == 0): External PCF8563BS (0x51), Y_RTC, and
 *     D_WAKE_AO removed; Board 1 uses Baochip-1x internal 32.768 kHz AO-RTC on Y2
 *     (AO_CLK32K_SEL=1, CLK1HZ_FD=0x3FFF) + direct PF0 (BTN_PWR_SENSE_N) & PF1 AON wake!
 */

#ifndef BAO_I2C_SENSORS_H
#define BAO_I2C_SENSORS_H

#include "bao_x4p_board.h"
#include "bao_verified_kernels.h"
#include "../common_cw2017_regs.h"

#ifdef __cplusplus
extern "C" {
#endif

#define BAO_I2C0_SPEED_HZ          400000u
#define BAO_GT911_ADDR_DEFAULT     0x5Du
#define BAO_GT911_ADDR_ALT         0x14u
#define BAO_CW2017_ADDR            CW2017_I2C_ADDR7
#define BAO_BM8563_ADDR            0x51u

#define BAO_GT911_MAX_CONTACTS     4u
#define BAO_GT911_HOME_LONG_MS     700u
#define BAO_CW2017_BATINFO_LEN     CW2017_SIZE_BATINFO

/* R1-M16: Returned by bao_gt911_poll() when 0x814E buffer_ready (bit 7) == 0 */
#define BAO_TOUCH_NO_NEW_FRAME     1

/* --- Low-Level I2C0 uDMA (PB11/PB12, IRQ_ARRAY12 NACK + BUSY_RISE) --- */
int  bao_i2c0_init(uint32_t speed_hz);
int  bao_i2c0_write(uint8_t addr7, const uint8_t *tx, size_t len);
int  bao_i2c0_read(uint8_t addr7, uint8_t *rx, size_t len);
int  bao_i2c0_write_read(uint8_t addr7, const uint8_t *tx, size_t tx_len,
                         uint8_t *rx, size_t rx_len);
bool bao_i2c0_probe(uint8_t addr7);

/* --- Goodix GT911 Capacitive Touch + Capacitive Home Key --- */
typedef struct {
    uint16_t x;     /* 0..799 landscape after swapXY=true, flipY=true */
    uint16_t y;     /* 0..479 landscape after swapXY=true, flipY=true */
    uint16_t size;
} bao_touch_point_t;

typedef struct {
    uint8_t           count;
    uint8_t           raw_count; /* Unclamped GT911 0x814E[3:0] contact count (>4 => palm rejection!) */
    bao_touch_point_t points[BAO_GT911_MAX_CONTACTS];
    bool              home_down;
    bool              home_tap_event;
    bool              home_long_press_event;
    bool              buffer_ready;
} bao_touch_snapshot_t;

typedef struct {
    uint8_t  addr7;
    char     product_id[5];
    uint16_t fw_version;
    bool     initialized;
    bool     int_wake_enabled;
    bool     status_fault;
    bool     home_was_down;
    bool     home_long_fired;
    uint32_t home_down_at_ms;
} bao_gt911_ctx_t;

int  bao_gt911_init(bao_gt911_ctx_t *ctx);
int  bao_gt911_power_off(bao_gt911_ctx_t *ctx);
int  bao_gt911_read_reg16(const bao_gt911_ctx_t *ctx, uint16_t reg, uint8_t *buf, size_t len);
int  bao_gt911_write_reg16(const bao_gt911_ctx_t *ctx, uint16_t reg, const uint8_t *buf, size_t len);
int  bao_gt911_poll(bao_gt911_ctx_t *ctx, bao_touch_snapshot_t *out);
int  bao_gt911_configure_int_wake(bao_gt911_ctx_t *ctx);

/* --- CellWise CW2017 Fuel Gauge + BQ25185DLHR STAT1# (PF4) / STAT2# (PA5) --- */
typedef enum {
    BAO_CHG_STATE_IDLE     = 0, /* STAT1#=1, STAT2#=1 (no input / charge disabled) */
    BAO_CHG_STATE_CHARGING = 1, /* STAT1#=0, STAT2#=1 (active charging) */
    BAO_CHG_STATE_DONE     = 2, /* STAT1#=1, STAT2#=0 (charge complete) */
    BAO_CHG_STATE_FAULT    = 3  /* STAT1#=0, STAT2#=0 (fault / NTC / timer) */
} bao_chg_state_t;

typedef struct {
    uint16_t        vcell_mv;
    uint16_t        raw14;
    uint8_t         soc_pct;
    uint8_t         version;
    bool            charging;
    bao_chg_state_t chg_state;
} bao_battery_status_t;

extern const uint8_t BAO_CW2017_OEM_BATINFO[BAO_CW2017_BATINFO_LEN];

static inline uint16_t bao_cw2017_raw14_to_mv(uint16_t raw14) {
#if !defined(BAO_HOST_MOCK)
    return (uint16_t)bao_verified_cw2017_mv((uint32_t)(raw14 & 0x3FFFu));
#else
    return (uint16_t)(((uint32_t)(raw14 & 0x3FFFu) * 5u + 8u) >> 4);
#endif
}

int             bao_cw2017_init(bool *out_uploaded_profile);
int             bao_cw2017_read(bao_battery_status_t *out);
bao_chg_state_t bao_charger_read_state(void);
bool            bao_charger_is_charging(void);

/* --- BCD Helpers, Legacy BM8563 (0x51, unpopulated on Rev G) & Baochip-1x Internal 32.768 kHz AO-RTC (Y2) --- */
typedef struct {
    uint16_t year;    /* Full year, e.g. 2026 */
    uint8_t  month;   /* 1..12 */
    uint8_t  day;     /* 1..31 */
    uint8_t  weekday; /* 0..6 */
    uint8_t  hour;    /* 0..23 */
    uint8_t  minute;  /* 0..59 */
    uint8_t  second;  /* 0..59 */
} bao_datetime_t;

uint8_t  bao_bcd_to_dec(uint8_t bcd);
uint8_t  bao_dec_to_bcd(uint8_t dec);

/* Legacy external PCF8563BS/BM8563 API: returns BAO_ERR_UNSUPPORTED on Rev G (BAO_BOARD_HAS_EXT_PCF8563=0) without probing I2C0! */
int      bao_bm8563_init(void);
int      bao_bm8563_get_time(bao_datetime_t *out, bool *out_vl_invalid);
int      bao_bm8563_set_time(const bao_datetime_t *dt);

/* Primary Board 1 Rev G RTC: Baochip-1x internal 32.768 kHz AO-RTC on Y2 (balls B3/B4) */
void     bao_int_rtc_init_32k_xtal(void);
void     bao_int_rtc_set_epoch(uint32_t epoch_sec);
uint32_t bao_int_rtc_get_epoch(void);
void     bao_int_rtc_set_alarm(uint32_t match_epoch_sec);
void     bao_int_rtc_clear_alarm(void);

#ifdef __cplusplus
}
#endif

#endif /* BAO_I2C_SENSORS_H */
