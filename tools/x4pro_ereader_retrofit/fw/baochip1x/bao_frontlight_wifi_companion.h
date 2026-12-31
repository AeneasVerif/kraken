/*
 * bao_frontlight_wifi_companion.h — BaoInk-X4P Rev K Standalone Frontlight PWM1,
 *                                   ESP32-C5HF4 BIO SPI, `SN74AXC4T774` `I_off` & `iTWT` Power-Down
 *
 * Implements:
 *   1. Dual Warm/Cool Frontlight on PWM1[1:2] (PB1/PB2, 25 kHz 10-bit, 2.2k PD):
 *      - Exact perceptual gamma LUT round(65535 * (pct/100)^1.6554)
 *      - Constant-brightness warm/cool split, PB3 FL_BOOST_EN (high-side gate for dual
 *        TPS61165DRVR 20 mA CC boost), 30 ms kick-start, and deep-sleep LOW parking
 *   2. ESP32-C5HF4 ESP-Hosted SPI Master on 700 MHz BIO Core 0 (BIO4..BIO7 = PB4..PB7):
 *      - Real errata-free RV32I BIO PicoRV32 SPI-master machine-code kernel (46 words)
 *      - BIO Erratum E15 ebreak park before stop/reload
 *      - Rev K K4: 2x TI SN74AXC4T774RSVR true I_off (0.1 uA) SPI + UART/ctrl bus isolation
 *      - Rev K K5: Unified 4x TI TPS22919DCKR active-HIGH load switches (PA2/PC9/PB0/PB15:
 *        1=ON, 0=OFF, 1.0 kOhm POR pulldowns -> GPIOPU=0 & OUT=0 when OFF = 0.00 uA pull-up leak!)
 *   3. Standalone BaoInk-X4P Rev K Power-Down, `PF1` Wi-Fi 6 `iTWT` Companion Wake (`K6`+`K3`) & UART0:
 *      - Supports both ~520 uA full Wi-Fi-OFF Power-Down (PB15=0, SN74AXC4T774 VCCB=0 V I_off) AND
 *        32.768 kHz Y_C5_32K Wi-Fi 6 iTWT companion standby where open-drain WIFI_DATA_READY
 *        (U_WIFI_LVL2 Ch4 -> Q_WIFI_ISO1 Ch2 -> PF1) wakes sleeping Baochip-1x on push events!
 */

#ifndef BAO_FRONTLIGHT_WIFI_COMPANION_H
#define BAO_FRONTLIGHT_WIFI_COMPANION_H

#include "bao_x4p_board.h"
#include "bao_sd_spi_bio_dma.h"
#include "bao_fat32.h"

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Dual Warm/Cool Frontlight (PWM1[1:2] PB1/PB2, 25 kHz 10-bit)
 * ========================================================================= */
#define BAO_FL_PWM_SLICE          1u
#define BAO_FL_PWM_CH_COOL        1u /* PB1 = PWM1[1] */
#define BAO_FL_PWM_CH_WARM        2u /* PB2 = PWM1[2] */
#define BAO_FL_PWM_HZ             25000u
#define BAO_FL_PWM_BITS           10u
#define BAO_FL_PWM_FULL_10B       1023u
#define BAO_FL_PWM_PERIOD_TICKS   (BAO_PCLK_APB_HZ / BAO_FL_PWM_HZ) /* 1750 exact */
#define BAO_FL_KICKSTART_MS       30u

extern const uint16_t BAO_FL_GAMMA_LUT[101];

typedef struct {
    uint16_t min_hold_permille;  /* 0 for X4 Pro linear/high-speed PWM; >0 for EN-gated boost */
    uint16_t min_start_permille; /* Kick-start threshold when turning on from 0 */
    uint16_t last_total_duty10;
    uint16_t last_cool_duty10;
    uint16_t last_warm_duty10;
    uint8_t  brightness_pct;
    uint8_t  warm_pct;
    bool     enabled;
    bool     boost_on;
    bool     kickstart_fired;
} bao_frontlight_ctx_t;

void bao_fl_init(bao_frontlight_ctx_t *ctx, uint16_t min_hold_permille, uint16_t min_start_permille);
void bao_fl_compute_duties(const bao_frontlight_ctx_t *ctx, uint8_t brightness_pct,
                           uint8_t warm_pct, uint16_t *out_total10,
                           uint16_t *out_cool10, uint16_t *out_warm10);
int  bao_fl_set(bao_frontlight_ctx_t *ctx, uint8_t brightness_pct, uint8_t warm_pct);
void bao_fl_prepare_deep_sleep(bao_frontlight_ctx_t *ctx);

/* =========================================================================
 * 2. ESP32-C5HF4 ESP-Hosted SPI on 700 MHz BIO Core 0 (BIO4..BIO7)
 * ========================================================================= */
#define BAO_BIO_WIFI_CORE_ID      0u
#define BAO_BIO_WIFI_IMEM_WORDS   46u
#define BAO_BIO_WIFI_PIN_MASK     0xF0u /* BIO4..BIO7 = PB4..PB7 */
#define BAO_WIFI_SPI_FLAG_CS_LO   (1u << 0)
#define BAO_WIFI_SPI_FLAG_CS_HI   (1u << 1)

#define BAO_ESP_HOSTED_IF_STA     0u
#define BAO_ESP_HOSTED_IF_PRIV    2u
#define BAO_ESP_HOSTED_HDR_SIZE   12u

extern const uint32_t BAO_BIO_CORE0_SPI_IMEM[BAO_BIO_WIFI_IMEM_WORDS];

typedef struct {
    uint8_t  if_type_and_num; /* [3:0]=if_type, [7:4]=if_num */
    uint8_t  flags;
    uint16_t len;
    uint16_t offset;
    uint16_t checksum;
    uint16_t seq_num;
    uint8_t  throttle_cmd;
    uint8_t  reserved;
} bao_esp_hosted_hdr_t;

typedef struct {
    bool     powered;
    bool     bio_loaded;
    bool     itwt_standby_armed; /* Rev K K6+K3: keep C5 on 32.768 kHz Y_C5_32K iTWT & wake U1 via PF1! */
    uint16_t tx_seq;
    uint32_t spi_hz;
} bao_wifi_ctx_t;

int  bao_wifi_power_on(bao_wifi_ctx_t *ctx, uint32_t spi_hz);
int  bao_wifi_power_off(bao_wifi_ctx_t *ctx);
int  bao_wifi_bio_spi_xfer(bao_wifi_ctx_t *ctx, const uint8_t *tx, uint8_t *rx,
                           uint16_t len, bool assert_cs, bool deassert_cs);
int  bao_wifi_esp_hosted_txrx(bao_wifi_ctx_t *ctx, uint8_t if_type,
                              const uint8_t *tx_payload, uint16_t tx_len,
                              uint8_t *rx_payload, uint16_t rx_max, uint16_t *out_rx_len);

/* --- ESP-Hosted Book-Sync RPC Helpers (With Guaranteed 0.1 uA PB15=0 Auto-Power-Off!) --- */
#define BAO_WIFI_RPC_OP_CONNECT_AP       0x10u
#define BAO_WIFI_RPC_OP_FETCH_BOOK_CHUNK 0x20u
#define BAO_WIFI_RPC_STATUS_OK           0x00u
#define BAO_WIFI_RPC_MAX_CHUNK_BYTES     240u

int  bao_wifi_rpc_connect_ap(bao_wifi_ctx_t *ctx, const char *ssid, const char *pass,
                             uint8_t out_ipv4_opt[4]);
int  bao_wifi_rpc_fetch_book_chunk(bao_wifi_ctx_t *ctx, uint32_t book_id, uint32_t offset,
                                   uint8_t *dst, uint16_t max_len, uint16_t *out_chunk_len,
                                   uint32_t *out_total_size, bool *out_eof);
int  bao_wifi_sync_book_to_fat32(bao_wifi_ctx_t *ctx, bao_fat32_vol_t *vol,
                                 const char *ssid, const char *pass,
                                 uint32_t book_id, const char *dst_path,
                                 uint8_t *scratch_buf, uint32_t scratch_cap,
                                 uint32_t *out_bytes_synced);

/* =========================================================================
 * 3. Standalone BaoInk-X4P Rev K Power-Down & Optional ESP32-C5 UART0
 * ========================================================================= */
#define BAO_ESP_UART_DEFAULT_BAUD 1000000u

/* Unified HDLC/X-25 CRC-16 (poly 0x8408 reflected, init 0xFFFF, xorout 0xFFFF) */
uint16_t bao_crc16_hdlc(const uint8_t *data, size_t len);
int      bao_esp_uart0_init(uint32_t baud);
int      bao_esp_uart0_tx(const uint8_t *data, size_t len);

/*
 * Standalone BaoInk-X4P Rev K Power-Down:
 *   - Parks frontlight LOW, cuts Touch (`PB0=0, GPIOPU=0`), SD (`PC9=0, GPIOPU=0`), Periph (`PA2=0, GPIOPU=0`)
 *   - When `wifi_ctx == NULL || !wifi_ctx->itwt_standby_armed`: cuts Wi-Fi (`PB15=0, GPIOPU=0`,
 *     `2x SN74AXC4T774RSVR` `VCCB=0 V` `0.1 uA` `I_off` isolation, `0.00 uA` in all 4x `1.0 kOhm` PDs)
 *   - When `wifi_ctx->powered && wifi_ctx->itwt_standby_armed`: parks BIO SPI/UART idle while keeping
 *     ESP32-C5 on `32.768 kHz` `Y_C5_32K` Wi-Fi 6 `iTWT` sleep to wake U1 via `WIFI_DATA_READY -> PF1`!
 *   - Configures `PF0` (`BTN_PWR_SENSE_N`) & `PF1` (`USB_VBUS_WAKE_N` / `WIFI_DATA_READY` wired-OR)
 *     as active-LOW AON wake inputs (`GPIOPU=0, SCHMITT=1`) + optional internal 32.768 kHz AO-RTC (`Y2`)!
 */
int bao_enter_deep_sleep_power_down(bao_frontlight_ctx_t *fl_ctx,
                                    bao_wifi_ctx_t *wifi_ctx,
                                    bool enable_rtc_wake,
                                    uint32_t sleep_cookie);

static inline void bao_wifi_set_itwt_companion_wake(bao_wifi_ctx_t *ctx, bool enable_itwt) {
    if (ctx) {
        ctx->itwt_standby_armed = enable_itwt;
    }
}

#ifdef __cplusplus
}
#endif

#endif /* BAO_FRONTLIGHT_WIFI_COMPANION_H */
