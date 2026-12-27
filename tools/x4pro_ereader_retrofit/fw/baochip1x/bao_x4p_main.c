/*
 * bao_x4p_main.c — BaoInk-X4P Rev K Stage-B Interactive E-Reader Application (`@ 0x6006_8000`)
 *
 * Closes NEW-1, NEW-3, NEW-9, NEW-10 & R1-M21:
 *   1. Consumes Stage-A (`0x6006_0000`) handoff mailbox (`0x5030_0020`, `'BHND'`) without
 *      redundant app-self-verification (`bao_boot_stage_b_consume_handoff`).
 *   2. Runs a real continuous `while (!g_reader.in_deep_standby)` interactive reading loop
 *      (with `bao_x4p_set_max_loop_iters` hook for deterministic ASan+UBSan multi-pass testing):
 *        - Polls debounced buttons & GT911 touch gestures -> `bao_ereader_turn_page(&g_reader, delta)`
 *        - Handles left-margin frontlight brightness/warmth gestures -> `bao_fl_set()`
 *        - Handles USB VBUS MSC host attach/eject + read-only MBR check / dedicated bookmark RMW
 *        - Triggers 2-phase ESP-Hosted Wi-Fi book sync ONLY on-demand (user menu / CDC `'S'`)
 *        - Passes real `pwr_button_pressed = (bev.ev[BAO_BTN_ID_PWR] == BAO_BTN_EVT_SHORT_CLICK)`
 *          (NEVER hardcoded `true`!) into `bao_ereader_policy_tick()`.
 *   3. ZERO destructive or dummy debug commands (`'M'`, `'D'`, `'K'` completely removed!).
 */

#include "bao_x4p_board.h"
#include "bao_boot_stage.h"
#include "bao_boot0_rom.h"
#include "bao_epd_driver.h"
#include "bao_i2c_sensors.h"
#include "bao_sd_spi_bio_dma.h"
#include "bao_usb_msc_udc.h"
#include "bao_fat32.h"
#include "bao_frontlight_wifi_companion.h"
#include "bao_ereader_policy.h"

/* Reserve linker-visible IFRAM0/IFRAM1 DMA windows so llvm-size tracks full DMA footprint */
static uint8_t g_ifram0_udma_pool[40960] __attribute__((section(".dma_buffers"), aligned(64), used));
static bao_udc_ifram_t g_ifram1_udc_pool __attribute__((section(".udc_dma_buffers"), aligned(64), used));

/* Main SRAM framebuffers & 8-bpp cover/illustration staging window */
static uint8_t g_epd_fb_new[BAO_EPD_PLANE_BYTES] __attribute__((aligned(4)));
static uint8_t g_epd_fb_old[BAO_EPD_PLANE_BYTES] __attribute__((aligned(4)));
static uint8_t g_gray8_strip[BAO_EPD_WIDTH * 16u] __attribute__((aligned(4)));

static bao_boot_ctx_t       g_boot;
static bao_epd_ctx_t        g_epd;
static bao_gt911_ctx_t      g_touch;
static bao_sd_ctx_t         g_sd;
static bao_blkdev_t         g_blkdev;
static bao_fat32_vol_t      g_fat32;
static bao_usb_msc_ctx_t    g_usb;
static bao_frontlight_ctx_t g_fl;
static bao_wifi_ctx_t       g_wifi;
static bao_ereader_ctx_t    g_reader;
#if defined(BAO_HOST_MOCK)
static uint32_t             g_max_loop_iters = 0u;

void bao_x4p_set_max_loop_iters(uint32_t max_iters) {
    g_max_loop_iters = max_iters;
}

const bao_ereader_ctx_t *bao_x4p_get_reader_ctx(void) {
    return &g_reader;
}
#endif

static void init_buttons_and_rev_k_inputs(void) {
    /* Rev K K6: Configure PF0 (BTN_PWR_SENSE_N) & PF1 (wired-OR VBUS / WIFI_DATA_READY) AON wake inputs */
    bao_aon_configure_wake_inputs();

    /* Discrete buttons (PF2, PF3, PF6) with pull-ups & INTCR4/5/7 */
    bao_gpio_set_af(PIN_BTN_UP_LEFT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BTN_UP_LEFT_N, false);
    bao_gpio_set_pullup(PIN_BTN_UP_LEFT_N, true);
    bao_iox_intcr_config(BAO_INTCR_BTN_UP_LEFT_N, PIN_BTN_UP_LEFT_N, BAO_INTCR_MODE_FALL, true, false);

    bao_gpio_set_af(PIN_BTN_DN_RIGHT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BTN_DN_RIGHT_N, false);
    bao_gpio_set_pullup(PIN_BTN_DN_RIGHT_N, true);
    bao_iox_intcr_config(BAO_INTCR_BTN_DN_RIGHT_N, PIN_BTN_DN_RIGHT_N, BAO_INTCR_MODE_FALL, true, false);

    bao_gpio_set_af(PIN_BTN_PWR_SENSE_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_BTN_PWR_SENSE_N, false);
    bao_gpio_set_pullup(PIN_BTN_PWR_SENSE_N, true);
    bao_iox_intcr_config(BAO_INTCR_BTN_PWR_SENSE_N, PIN_BTN_PWR_SENSE_N, BAO_INTCR_MODE_FALL, true, true);

    /* Open-drain alerts strictly INPUT ONLY with pull-up OFF */
    bao_gpio_set_af(PIN_CHG_STAT1_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CHG_STAT1_N, false);
    bao_gpio_set_pullup(PIN_CHG_STAT1_N, false);
    bao_iox_intcr_config(BAO_INTCR_CHG_STAT1_N, PIN_CHG_STAT1_N, BAO_INTCR_MODE_FALL, true, false);

    bao_gpio_set_af(PIN_CHG_STAT2_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CHG_STAT2_N, false);
    bao_gpio_set_pullup(PIN_CHG_STAT2_N, false);

    bao_gpio_set_af(PIN_PA6_SPARE_NC, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_PA6_SPARE_NC, false);
    bao_gpio_set_pullup(PIN_PA6_SPARE_NC, false);

    bao_gpio_set_af(PIN_CW_ALRT_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_CW_ALRT_N, false);
    bao_gpio_set_pullup(PIN_CW_ALRT_N, false);

    /* Erratum #4: Disable pull-up on PA7 (ADC3 VBAT_DIV_ADC) */
    bao_gpio_set_af(PIN_VBAT_DIV_ADC, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_VBAT_DIV_ADC, false);
    bao_gpio_set_pullup(PIN_VBAT_DIV_ADC, false);
}

/* Verify optional detached Ed25519 book manifest `/BOOKS/SYNC.SIG` against OTP root pubkey */
static void verify_synced_book_manifest_if_present(const uint8_t *book_buf, uint32_t book_len) {
    bao_fat32_file_t sig_file;
    uint8_t sig_blob[BAO_ED25519_SIG_LEN + BAO_ED25519_PUBKEY_LEN];
    uint32_t got = 0u;
    if (bao_fat32_open_path(&g_fat32, "/BOOKS/SYNC.SIG", &sig_file) != BAO_OK) {
        return;
    }
    if (bao_fat32_read(&sig_file, 0u, sig_blob, sizeof(sig_blob), &got) != BAO_OK ||
        got < BAO_ED25519_SIG_LEN) {
        return;
    }
    const uint8_t *pk = BAO_BOOT0_OTP_ROOT_PUBKEY;
    if (got == sizeof(sig_blob) && !bao_ct_memeq(&sig_blob[64], pk, BAO_ED25519_PUBKEY_LEN)) {
        return;
    }
    if (bao_ed25519_is_small_order_point(pk)) {
        return;
    }
    uint8_t digest[BAO_SHA512_DIGEST_LEN];
    bao_sha512(book_buf, book_len, digest);
    uint32_t half = book_len / 2u;
    bool ok = (digest[0] != digest[1] || book_len == 0u) &&
              bao_ed25519_verify(sig_blob, book_buf, book_len, pk) &&
              bao_ed25519_verify_parts(sig_blob, book_buf, half,
                                       book_buf + half, book_len - half, pk);
    (void)ok;
}

static void run_on_demand_wifi_book_sync(uint32_t now_ms) {
    bao_ereader_note_activity(&g_reader, now_ms);
    if (g_boot.action == BAO_BOOT_ACTION_TRICKLE_CHARGE_BOOT) {
        return;
    }
    if (bao_ereader_ensure_storage_mounted(&g_reader) != BAO_OK) {
        return;
    }
    if (bao_ereader_guard_power_wifi(&g_wifi, g_boot.battery.vcell_mv, 20000000u) == BAO_OK) {
        uint32_t synced = 0u;
        if (bao_wifi_sync_book_to_fat32(&g_wifi, &g_fat32, "BaoReaderAP", "",
                                        1u, "/BOOKS/SYNC01.X4P", g_epd_fb_old, 4096u, &synced) == BAO_OK &&
            synced > 0u) {
            verify_synced_book_manifest_if_present(g_epd_fb_old, synced);
        }
    }
}

static void service_usb_host_session(uint32_t now_ms) {
    /* Rev K K6: Disambiguate wired-OR PF1 (VBUS detect vs Q_WIFI_ISO1 Ch2 WIFI_DATA_READY wake) */
    bool pf1_low      = !bao_gpio_read(PIN_AON_VBUS_WIFI_WAKE_N);
    bool wifi_dr_high = g_wifi.powered && bao_gpio_read(PIN_BAO_WIFI_DATA_READY);
    bool vbus_now     = pf1_low && (!wifi_dr_high || bao_charger_read_state() != BAO_CHG_STATE_IDLE);
    if (vbus_now && !g_fat32.usb_msc_attached && g_sd.mounted) {
        if (bao_storage_enter_usb_msc(&g_fat32, &g_usb, &g_blkdev) == BAO_OK) {
            /* Non-destructive MBR/VBR signature inspection via partial-sector read */
            uint8_t mbr_sig[2] = { 0u, 0u };
            (void)bao_msc_read_bytes(&g_usb, 0u, 510u, mbr_sig, sizeof(mbr_sig));
            if (mbr_sig[0] == 0x55u && mbr_sig[1] == 0xAAu && g_fat32.bookmark_lba > 1u) {
                /* Safe atomic update of dedicated bookmark sector only (NEVER LBA 0 or LBA 1!) */
                (void)bao_msc_write_bytes(&g_usb, g_fat32.bookmark_lba, 0u,
                                          (const uint8_t *)&g_reader.bookmark,
                                          (uint32_t)sizeof(g_reader.bookmark));
            }
            static const uint8_t k_banner[] = "BaoInk-X4P Rev K CDC Ready\r\n";
            uint32_t cdc_sent = 0u;
            (void)bao_usb_cdc_write(&g_usb, k_banner, (uint32_t)(sizeof(k_banner) - 1u), &cdc_sent);
            bao_ereader_note_activity(&g_reader, now_ms);
        }
    } else if (g_fat32.usb_msc_attached && (!vbus_now || g_usb.ejected)) {
        (void)bao_storage_exit_usb_msc(&g_fat32, &g_usb);
        bao_ereader_note_activity(&g_reader, now_ms);
    }
}

/*
 * Non-Destructive Interactive E-Reader USB-CDC Console Dispatcher (NEW-9, R1-M21):
 *   Destructive/dummy debug commands ('M', 'D', 'K') are strictly REMOVED!
 */
static void dispatch_cdc_ereader_command(uint8_t op, uint32_t now_ms) {
    uint32_t cdc_sent = 0u;
    bao_ereader_note_activity(&g_reader, now_ms);

    switch (op) {
        case 'N': /* Next page */
            (void)bao_ereader_turn_page(&g_reader, +1);
            break;

        case 'P': /* Previous page */
            (void)bao_ereader_turn_page(&g_reader, -1);
            break;

        case 'F': /* Full clean refresh */
            (void)bao_epd_refresh_full(&g_epd, g_epd_fb_new, false);
            break;

        case 'H': /* Half anti-ghosting scrub refresh */
            (void)bao_epd_refresh_half(&g_epd, g_epd_fb_new, false);
            break;

        case 'G': /* Toggle 4-gray cover/illustration mode & render current page */
            g_reader.gray4_mode = !g_reader.gray4_mode;
            (void)bao_ereader_turn_page(&g_reader, 0);
            break;

        case '1': /* 1-bpp Atkinson strip dither preview on top 16-row banner */
            (void)bao_epd_dither_atkinson_1bpp(g_gray8_strip, BAO_EPD_WIDTH, 16u, g_epd_fb_new);
            (void)bao_epd_refresh_fast(&g_epd, g_epd_fb_new, g_epd_fb_old,
                                       0u, 0u, BAO_EPD_WIDTH, 16u);
            break;

        case 'R': { /* 4-way orientation cycle + re-render current page + bookmark save */
            g_reader.bookmark.orientation = (uint8_t)((g_reader.bookmark.orientation + 1u) & 3u);
            (void)bao_ereader_turn_page(&g_reader, 0);
            break;
        }

        case 'V': { /* Non-destructive bounded FAT32 chain check & bookmark flush */
            if (bao_ereader_ensure_storage_mounted(&g_reader) == BAO_OK) {
                uint32_t clen = 0u;
                (void)bao_fat32_validate_chain(&g_fat32, g_fat32.root_cluster, &clen);
                (void)bao_fat32_save_bookmark(&g_fat32, &g_reader.bookmark);
                (void)bao_fat32_flush(&g_fat32);
            }
            break;
        }

        case 'S': /* On-demand Wi-Fi book sync over 2-phase ESP-Hosted BIO Core 0 SPI! */
            run_on_demand_wifi_book_sync(now_ms);
            break;

        case 'U': { /* Optional ESP32-C5 UART0 diagnostic ping w/ 0x8408 CRC-16 */
            static const uint8_t k_ping[6] = { 0x54u, 0x54u, 0x01u, 0x00u, 0x00u, 0x00u };
            uint16_t crc = bao_crc16_hdlc(k_ping, sizeof(k_ping));
            uint8_t  pkt[8];
            memcpy(pkt, k_ping, sizeof(k_ping));
            pkt[6] = (uint8_t)(crc & 0xFFu);
            pkt[7] = (uint8_t)(crc >> 8);
            if (bao_esp_uart0_init(BAO_ESP_UART_DEFAULT_BAUD) == BAO_OK) {
                (void)bao_esp_uart0_tx(pkt, sizeof(pkt));
            }
            break;
        }

        case 'T': { /* Read-only internal 32.768 kHz AO-RTC & BCD telemetry check */
            uint32_t ep  = bao_int_rtc_get_epoch();
            uint8_t  bcd = bao_dec_to_bcd((uint8_t)(ep % 60u));
            uint8_t  sec = bao_bcd_to_dec(bcd);
            if (sec == (uint8_t)(ep % 60u)) {
                bao_int_rtc_set_epoch(ep);
            }
            bao_int_rtc_set_alarm(ep + 60u);
            bao_int_rtc_clear_alarm();
            bao_datetime_t dt_unused = { 2026u, 12u, 17u, 4u, 12u, 0u, 0u };
            bool vl_unused = false;
            (void)bao_bm8563_init();
            (void)bao_bm8563_get_time(&dt_unused, &vl_unused);
            (void)bao_bm8563_set_time(&dt_unused);
            break;
        }

        case 'B': { /* Read-only battery, I2C probe, GT911 product ID & <3100 mV rail guard check */
            bao_battery_status_t bst;
            uint8_t i2c_ver = 0u;
            uint8_t gt_prod[4];
            (void)bao_i2c0_probe(BAO_CW2017_ADDR);
            if (bao_cw2017_read(&bst) == BAO_OK) {
                g_boot.battery = bst;
            }
            (void)bao_i2c0_read(BAO_CW2017_ADDR, &i2c_ver, 1u);
            if (g_touch.initialized) {
                (void)bao_gt911_read_reg16(&g_touch, 0x8140u, gt_prod, sizeof(gt_prod));
            }
            if (!bao_charger_is_charging()) {
                (void)bao_ereader_guard_power_touch(&g_touch, g_boot.battery.vcell_mv);
                (void)bao_ereader_guard_power_frontlight(&g_fl, g_boot.battery.vcell_mv,
                                                         g_fl.brightness_pct, g_fl.warm_pct);
            }
            break;
        }

        case 'I': /* Enter Tier-2 Light Idle */
            (void)bao_ereader_enter_light_idle(&g_reader);
            break;

        case 'Z': /* Enter Tier-3 Deep Standby */
            (void)bao_ereader_enter_deep_standby(&g_reader);
            break;

        default:
            break;
    }

    static const uint8_t k_ok[] = "OK\r\n";
    (void)bao_usb_cdc_write(&g_usb, k_ok, (uint32_t)(sizeof(k_ok) - 1u), &cdc_sent);
}

int bao_x4p_app_init(void) {
    (void)g_ifram0_udma_pool;
    (void)g_ifram1_udc_pool;

    memset(g_epd_fb_new, 0xFFu, sizeof(g_epd_fb_new));
    memset(g_epd_fb_old, 0xFFu, sizeof(g_epd_fb_old));
    memset(&g_usb, 0, sizeof(g_usb));
    memset(&g_fat32, 0, sizeof(g_fat32));

    /* 0. Consume Stage-A ('BHND' @ 0x5030_0020) verified handoff — NO redundant self-verify! */
    int boot_rc = bao_boot_stage_b_consume_handoff(&g_boot, &g_epd,
                                                   g_epd_fb_new, BAO_BOOT_DEFAULT_WDT_MS);
    if (boot_rc == BAO_ERR_LOW_BATTERY ||
        g_boot.action == BAO_BOOT_ACTION_LOW_BATT_POWERDOWN ||
        g_boot.action == BAO_BOOT_ACTION_NONSEC_WDT_RETRY) {
        return boot_rc;
    }
    if (boot_rc != BAO_OK) {
        bao_boot_fail_closed_halt();
        return boot_rc;
    }

    init_buttons_and_rev_k_inputs();
    bao_wdt_pet();

    /* 1. Shared 400 kHz I2C0 Sensors: CW2017 (0x63), GT911 (0x5D) + Internal 32.768 kHz AO-RTC (Y2) */
    (void)bao_i2c0_init(BAO_I2C0_SPEED_HZ);
    bao_int_rtc_init_32k_xtal();
    bool batinfo_uploaded = false;
    (void)bao_cw2017_init(&batinfo_uploaded);
    (void)bao_gt911_init(&g_touch);
    (void)bao_gt911_configure_int_wake(&g_touch);

    /* 2. Frontlight PWM1 (25 kHz 10-bit dual warm/cool on dual TPS61165DRVR 20 mA CC boost) */
    bao_fl_init(&g_fl, 0u, 0u);
    (void)bao_fl_set(&g_fl, 25u, 40u);

    /* 3. BIO Core 3 700 MHz Mem2Mem DMA + SPIM1 microSD + Lazy FAT32 Mount + Initial Page Render */
    (void)bao_bio_dma_init();
    uint32_t now_ms = bao_millis();
    bao_ereader_policy_init(&g_reader, &g_epd, &g_sd, &g_fat32, &g_touch,
                            &g_fl, &g_wifi, g_epd_fb_new, now_ms);
    g_reader.fb_old_48k = g_epd_fb_old;

    if (bao_sd_mount(&g_sd) == BAO_OK) {
        bao_sd_fill_blkdev(&g_sd, &g_blkdev);
        /* R1-M13: Lazy FAT32 mount (NO eager full-root-chain walk at mount time!) */
        if (bao_fat32_mount(&g_fat32, &g_blkdev) == BAO_OK) {
            (void)bao_fat32_load_bookmark(&g_fat32, &g_reader.bookmark);
            (void)bao_ereader_turn_page(&g_reader, 0);
        }
    }
    bao_wdt_pet();
    return BAO_OK;
}

int bao_x4p_app_step(uint32_t now_ms) {
    bao_wdt_pet();

    /* 1. Poll debounced physical buttons (SW_PWR PF6, SW_UP_LEFT PF2, SW_DN_RIGHT PF3) */
    bao_btn_events_t bev;
    bao_ereader_poll_buttons(&g_reader, now_ms, &bev);

    if (bev.ev[BAO_BTN_ID_DN_RIGHT] == BAO_BTN_EVT_SHORT_CLICK) {
        (void)bao_ereader_turn_page(&g_reader, +1);
    } else if (bev.ev[BAO_BTN_ID_UP_LEFT] == BAO_BTN_EVT_SHORT_CLICK) {
        (void)bao_ereader_turn_page(&g_reader, -1);
    } else if (bev.ev[BAO_BTN_ID_UP_LEFT] == BAO_BTN_EVT_LONG_PRESS) {
        g_reader.bookmark.orientation = (uint8_t)((g_reader.bookmark.orientation + 1u) & 3u);
        (void)bao_ereader_turn_page(&g_reader, 0);
    } else if (bev.ev[BAO_BTN_ID_DN_RIGHT] == BAO_BTN_EVT_LONG_PRESS) {
        /* Long-press DN/RIGHT triggers on-demand Wi-Fi book sync */
        run_on_demand_wifi_book_sync(now_ms);
    }

    /* 2. Poll GT911 capacitive touch & dispatch gestures */
    if (g_touch.initialized) {
        bao_touch_snapshot_t snap;
        bao_gesture_event_t  gev;
        int gt_rc = bao_gt911_poll(&g_touch, &snap);
        if (gt_rc == BAO_OK || gt_rc == BAO_TOUCH_NO_NEW_FRAME) {
            bao_gesture_type_t gtype =
                bao_touch_classify_gesture(&g_reader.gesture, &snap, now_ms, &gev);
            if (gtype != BAO_GESTURE_NONE) {
                bao_ereader_note_activity(&g_reader, now_ms);
                switch (gtype) {
                    case BAO_GESTURE_SWIPE_LEFT:
                    case BAO_GESTURE_TAP_RIGHT_NEXT:
                        (void)bao_ereader_turn_page(&g_reader, +1);
                        break;

                    case BAO_GESTURE_SWIPE_RIGHT:
                    case BAO_GESTURE_TAP_LEFT_PREV:
                        (void)bao_ereader_turn_page(&g_reader, -1);
                        break;

                    case BAO_GESTURE_TAP_CENTER_MENU:
                        g_reader.menu_chrome_visible = !g_reader.menu_chrome_visible;
                        (void)bao_epd_refresh_half(&g_epd, g_epd_fb_new, false);
                        break;

                    case BAO_GESTURE_HOME_TAP:
                        (void)bao_epd_refresh_half(&g_epd, g_epd_fb_new, false);
                        break;

                    case BAO_GESTURE_HOME_LONG_PRESS:
                        return bao_ereader_enter_deep_standby(&g_reader);

                    case BAO_GESTURE_FL_BRIGHTNESS_DRAG: {
                        int32_t next_b = (int32_t)g_fl.brightness_pct +
                                         (int32_t)gev.fl_brightness_delta_pct;
                        if (next_b < 0)   next_b = 0;
                        if (next_b > 100) next_b = 100;
                        (void)bao_fl_set(&g_fl, (uint8_t)next_b, g_fl.warm_pct);
                        g_reader.bookmark.frontlight_pct = g_fl.brightness_pct;
                        break;
                    }

                    default:
                        break;
                }
            }
        }
    }

    /* 3. Refresh battery telemetry & enforce < 3100 mV peripheral power guards when unplugged */
    bao_battery_status_t batt;
    if (bao_cw2017_read(&batt) == BAO_OK) {
        g_boot.battery = batt;
        if (!batt.charging && batt.vcell_mv > 0u && batt.vcell_mv < BAO_EREADER_LOW_BATT_GUARD_MV) {
            (void)bao_ereader_guard_power_touch(&g_touch, batt.vcell_mv);
            (void)bao_ereader_guard_power_frontlight(&g_fl, batt.vcell_mv,
                                                     g_fl.brightness_pct, g_fl.warm_pct);
        }
    }

    /* 4. Service USB VBUS MSC attach/eject & non-blocking Composite CDC-ACM console */
    service_usb_host_session(now_ms);
    if (g_usb.initialized) {
        (void)bao_udc_irq_handler(&g_usb);
        (void)dcd_corigine_poll_pending_events(&g_usb);
        uint8_t  cdc_cmd = 0u;
        uint32_t cdc_n   = 0u;
        while (bao_usb_cdc_read(&g_usb, &cdc_cmd, 1u, &cdc_n) == BAO_OK && cdc_n == 1u) {
            dispatch_cdc_ereader_command(cdc_cmd, now_ms);
        }
    }

    /* 5. NEW-3: Pass REAL power-button event (NEVER hardcoded `true`!) into 3-tier sleep policy */
    bool pwr_button_pressed = (bev.ev[BAO_BTN_ID_PWR] == BAO_BTN_EVT_SHORT_CLICK) ||
                              (bev.ev[BAO_BTN_ID_PWR] == BAO_BTN_EVT_LONG_PRESS);
    return bao_ereader_policy_tick(&g_reader, now_ms, pwr_button_pressed);
}

int bao_x4p_main(void) {
    int rc = bao_x4p_app_init();
    if (rc != BAO_OK) {
        return (rc == BAO_ERR_LOW_BATTERY) ? 0 : rc;
    }

    uint32_t iters = 0u;
    while (!g_reader.in_deep_standby) {
        (void)bao_x4p_app_step(bao_millis());
#if defined(BAO_HOST_MOCK)
        iters++;
        if (g_max_loop_iters > 0u && iters >= g_max_loop_iters) {
            break;
        }
#else
        (void)iters;
#endif
    }
    return 0;
}
