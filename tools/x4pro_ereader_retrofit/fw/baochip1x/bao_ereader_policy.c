/*
 * bao_ereader_policy.c — Baochip-1x E-Reader Button Debouncer, GT911 Gesture Classifier
 *                        & 3-Tier Low-Power Sleep / Low-Battery Guard Policy
 */

#include "bao_ereader_policy.h"

void bao_ereader_policy_init(bao_ereader_ctx_t *ctx,
                             bao_epd_ctx_t *epd,
                             bao_sd_ctx_t *sd,
                             bao_fat32_vol_t *vol,
                             bao_gt911_ctx_t *touch,
                             bao_frontlight_ctx_t *fl,
                             bao_wifi_ctx_t *wifi,
                             uint8_t *fb_48k,
                             uint32_t now_ms) {
    if (!ctx) {
        return;
    }
    memset(ctx, 0, sizeof(*ctx));
    ctx->power_state      = BAO_PWR_ACTIVE_READING;
    ctx->last_activity_ms = now_ms;
    ctx->epd              = epd;
    ctx->sd               = sd;
    ctx->vol              = vol;
    ctx->touch            = touch;
    ctx->fl               = fl;
    ctx->wifi             = wifi;
    ctx->fb_48k           = fb_48k;

    for (uint32_t i = 0u; i < BAO_BTN_COUNT; ++i) {
        ctx->buttons[i].raw_changed_ms = now_ms;
    }

    ctx->bookmark.magic   = BAO_FAT32_BOOKMARK_MAGIC;
    ctx->bookmark.version = BAO_FAT32_BOOKMARK_VERSION;
}

/* =========================================================================
 * 1. Physical Button Debouncer (25 ms Hysteresis, Short-Click vs >= 700 ms)
 * ========================================================================= */

bao_btn_event_t bao_btn_debounce_step(bao_btn_state_t *st, bool raw_down, uint32_t now_ms) {
    if (!st) {
        return BAO_BTN_EVT_NONE;
    }
    if (raw_down != st->raw_last) {
        st->raw_last       = raw_down;
        st->raw_changed_ms = now_ms;
    }

    if (raw_down != st->stable_down &&
        (uint32_t)(now_ms - st->raw_changed_ms) >= BAO_BTN_DEBOUNCE_MS) {
        st->stable_down = raw_down;
        if (raw_down) {
            st->stable_down_ms = now_ms;
            st->long_fired     = false;
        } else {
            bool was_long  = st->long_fired;
            st->long_fired = false;
            return was_long ? BAO_BTN_EVT_NONE : BAO_BTN_EVT_SHORT_CLICK;
        }
    }

    if (st->stable_down && !st->long_fired &&
        (uint32_t)(now_ms - st->stable_down_ms) >= BAO_BTN_LONG_PRESS_MS) {
        st->long_fired = true;
        return BAO_BTN_EVT_LONG_PRESS;
    }
    return BAO_BTN_EVT_NONE;
}

void bao_ereader_poll_buttons(bao_ereader_ctx_t *ctx, uint32_t now_ms,
                              bao_btn_events_t *out_events) {
    if (out_events) {
        memset(out_events, 0, sizeof(*out_events));
    }
    if (!ctx) {
        return;
    }

    /* Active-LOW physical switches on PF6 (SW_PWR), PF2 (SW_UP_LEFT), PF3 (SW_DN_RIGHT) */
    const bool raw_down[BAO_BTN_COUNT] = {
        !bao_gpio_read(PIN_BTN_PWR_SENSE_N),
        !bao_gpio_read(PIN_BTN_UP_LEFT_N),
        !bao_gpio_read(PIN_BTN_DN_RIGHT_N)
    };

    for (uint32_t i = 0u; i < BAO_BTN_COUNT; ++i) {
        bao_btn_event_t ev = bao_btn_debounce_step(&ctx->buttons[i], raw_down[i], now_ms);
        if (out_events) {
            out_events->ev[i] = ev;
        }
        if (ev != BAO_BTN_EVT_NONE && i != BAO_BTN_ID_PWR) {
            bao_ereader_note_activity(ctx, now_ms);
        }
    }
}

/* =========================================================================
 * 2. GT911 Capacitive Touch & Home Key Gesture Classifier
 * ========================================================================= */

bao_gesture_type_t bao_touch_classify_gesture(bao_gesture_tracker_t *tracker,
                                              const bao_touch_snapshot_t *snap,
                                              uint32_t now_ms,
                                              bao_gesture_event_t *out_ev) {
    bao_gesture_event_t local_ev;
    memset(&local_ev, 0, sizeof(local_ev));
    if (!tracker || !snap) {
        if (out_ev) {
            *out_ev = local_ev;
        }
        return BAO_GESTURE_NONE;
    }

    /* 0. R1-M16: Motionless capacitive Home long-press fires even before new frame ready;
     *    otherwise buffer_ready == false MUST preserve active finger tracking (NEVER fake a lift!) */
    if (!snap->buffer_ready) {
        if (snap->home_long_press_event) {
            local_ev.type = BAO_GESTURE_HOME_LONG_PRESS;
            if (out_ev) {
                *out_ev = local_ev;
            }
            return local_ev.type;
        }
        local_ev.no_new_frame = true;
        if (out_ev) {
            *out_ev = local_ev;
        }
        return BAO_GESTURE_NONE;
    }

    /* 1. Palm Rejection: > 4 simultaneous contacts cancels tracking until full release */
    if (snap->count > BAO_GT911_MAX_CONTACTS || snap->raw_count > BAO_GT911_MAX_CONTACTS) {
        tracker->palm_suppress = true;
        tracker->tracking      = false;
        local_ev.type          = BAO_GESTURE_NONE;
        local_ev.palm_rejected = true;
        if (out_ev) {
            *out_ev = local_ev;
        }
        return BAO_GESTURE_NONE;
    }

    /* 2. Capacitive Home Key: >= 700 ms long-press vs short tap */
    if (snap->home_long_press_event) {
        local_ev.type = BAO_GESTURE_HOME_LONG_PRESS;
        if (out_ev) {
            *out_ev = local_ev;
        }
        return local_ev.type;
    }
    if (snap->home_tap_event) {
        local_ev.type = BAO_GESTURE_HOME_TAP;
        if (out_ev) {
            *out_ev = local_ev;
        }
        return local_ev.type;
    }

    /* 3. Active finger contact (1..4 points): R1-L15 palm-blob size > 120 rejection */
    if (snap->count > 0u) {
        for (uint8_t i = 0u; i < snap->count && i < BAO_GT911_MAX_CONTACTS; ++i) {
            if (snap->points[i].size > BAO_GT911_PALM_MAX_SIZE) {
                tracker->palm_suppress = true;
                tracker->tracking      = false;
                local_ev.type          = BAO_GESTURE_NONE;
                local_ev.palm_rejected = true;
                if (out_ev) {
                    *out_ev = local_ev;
                }
                return BAO_GESTURE_NONE;
            }
        }
        if (tracker->palm_suppress) {
            local_ev.palm_rejected = true;
            if (out_ev) {
                *out_ev = local_ev;
            }
            return BAO_GESTURE_NONE;
        }
        if (!tracker->tracking) {
            tracker->tracking = true;
            tracker->start_x  = snap->points[0].x;
            tracker->start_y  = snap->points[0].y;
            tracker->last_x   = snap->points[0].x;
            tracker->last_y   = snap->points[0].y;
            tracker->down_ms  = now_ms;
        } else {
            tracker->last_x = snap->points[0].x;
            tracker->last_y = snap->points[0].y;
        }
        if (out_ev) {
            *out_ev = local_ev;
        }
        return BAO_GESTURE_NONE;
    }

    /* 4. Finger lift (count == 0 && raw_count == 0) */
    if (tracker->palm_suppress) {
        tracker->palm_suppress = false;
        tracker->tracking      = false;
        if (out_ev) {
            *out_ev = local_ev;
        }
        return BAO_GESTURE_NONE;
    }
    if (!tracker->tracking) {
        if (out_ev) {
            *out_ev = local_ev;
        }
        return BAO_GESTURE_NONE;
    }

    tracker->tracking = false;
    int32_t dx  = (int32_t)tracker->last_x - (int32_t)tracker->start_x;
    int32_t dy  = (int32_t)tracker->last_y - (int32_t)tracker->start_y;
    int32_t adx = (dx < 0) ? -dx : dx;
    int32_t ady = (dy < 0) ? -dy : dy;
    local_ev.dx = (int16_t)dx;
    local_ev.dy = (int16_t)dy;

    /* Left-margin vertical frontlight-brightness drag (start_x < 64, |dy| >= 32 px) */
    if (tracker->start_x < BAO_GESTURE_FL_MARGIN_MAX_X &&
        ady >= BAO_GESTURE_FL_MIN_DY && ady >= adx) {
        /* Dragging UP (dy < 0) increases brightness; dragging DOWN (dy > 0) decreases */
        int32_t delta = (-dy * 100) / (int32_t)BAO_EPD_HEIGHT;
        if (delta == 0) {
            delta = (dy < 0) ? 1 : -1;
        }
        if (delta < -100) delta = -100;
        if (delta > 100)  delta = 100;
        local_ev.type                    = BAO_GESTURE_FL_BRIGHTNESS_DRAG;
        local_ev.fl_brightness_delta_pct = (int8_t)delta;
        if (out_ev) {
            *out_ev = local_ev;
        }
        return local_ev.type;
    }

    /* Horizontal page swipe left/right (|dx| >= 48 px & |dx| > 2*|dy|) */
    if (adx >= BAO_GESTURE_SWIPE_MIN_DX && adx > (2 * ady)) {
        local_ev.type = (dx < 0) ? BAO_GESTURE_SWIPE_LEFT : BAO_GESTURE_SWIPE_RIGHT;
        if (out_ev) {
            *out_ev = local_ev;
        }
        return local_ev.type;
    }

    /* Reading tap zones: < 200 px prev, 200..599 px menu/chrome, >= 600 px next */
    if (adx < BAO_GESTURE_SWIPE_MIN_DX && ady < BAO_GESTURE_SWIPE_MIN_DX) {
        if (tracker->last_x < BAO_GESTURE_ZONE_LEFT_MAX) {
            local_ev.type = BAO_GESTURE_TAP_LEFT_PREV;
        } else if (tracker->last_x < BAO_GESTURE_ZONE_RIGHT_MIN) {
            local_ev.type = BAO_GESTURE_TAP_CENTER_MENU;
        } else {
            local_ev.type = BAO_GESTURE_TAP_RIGHT_NEXT;
        }
    }

    if (out_ev) {
        *out_ev = local_ev;
    }
    return local_ev.type;
}

/* =========================================================================
 * 3. < 3100 mV Low-Battery Peripheral Rail Guards
 * ========================================================================= */

int bao_ereader_guard_power_touch(bao_gt911_ctx_t *touch, uint16_t vbat_mv) {
    if (!touch) {
        return BAO_ERR_INVAL;
    }
    if (vbat_mv < BAO_EREADER_LOW_BATT_GUARD_MV) {
        (void)bao_gt911_power_off(touch);
        return BAO_ERR_LOW_BATTERY;
    }
    return bao_gt911_init(touch);
}

int bao_ereader_guard_power_wifi(bao_wifi_ctx_t *wifi, uint16_t vbat_mv, uint32_t spi_hz) {
    if (!wifi) {
        return BAO_ERR_INVAL;
    }
    if (vbat_mv < BAO_EREADER_LOW_BATT_GUARD_MV) {
        (void)bao_wifi_power_off(wifi);
        return BAO_ERR_LOW_BATTERY;
    }
    return bao_wifi_power_on(wifi, spi_hz);
}

int bao_ereader_guard_power_frontlight(bao_frontlight_ctx_t *fl, uint16_t vbat_mv,
                                       uint8_t brightness_pct, uint8_t warm_pct) {
    if (!fl) {
        return BAO_ERR_INVAL;
    }
    if (vbat_mv < BAO_EREADER_LOW_BATT_GUARD_MV) {
        bao_fl_prepare_deep_sleep(fl);
        return BAO_ERR_LOW_BATTERY;
    }
    return bao_fl_set(fl, brightness_pct, warm_pct);
}

/* =========================================================================
 * 4. 3-Tier E-Reader Power / Sleep State Machine
 * ========================================================================= */

void bao_ereader_render_sleep_banner(uint8_t *fb_48k) {
    if (!fb_48k) {
        return;
    }
    /* Draw crisp bottom 48-row (y=432..479) bordered Sleep Banner in 1-bpp (white=0xFF, black=0x00) */
    for (uint32_t y = 432u; y < BAO_EPD_HEIGHT; ++y) {
        uint8_t *row = fb_48k + (y * BAO_EPD_ROW_BYTES);
        if (y == 432u || y == 433u || y >= 478u) {
            memset(row, 0x00u, BAO_EPD_ROW_BYTES); /* Top/bottom black border */
        } else {
            memset(row, 0xFFu, BAO_EPD_ROW_BYTES);
            row[0] = 0x3Fu;
            row[BAO_EPD_ROW_BYTES - 1u] = 0xFCu;
            /* Centered decorative sleep emblem bar (cols 36..63) */
            if ((y >= 448u && y <= 452u) || (y >= 460u && y <= 464u)) {
                memset(&row[36], 0x00u, 28u);
            }
        }
    }
}

void bao_ereader_note_activity(bao_ereader_ctx_t *ctx, uint32_t now_ms) {
    if (!ctx) {
        return;
    }
    ctx->last_activity_ms = now_ms;
    if (ctx->power_state == BAO_PWR_LIGHT_IDLE) {
        ctx->power_state = BAO_PWR_ACTIVE_READING;
    }
}

/* Render 800x16 (1,600 B) bottom page-progress footer bar without mutating main 48,000 B page */
static void render_page_footer_subrect(uint8_t footer_1600[1600],
                                       uint32_t page_idx,
                                       uint32_t total_pages) {
    memset(footer_1600, 0xFFu, 1600u);
    /* Crisp top separator rule on row 0 of footer (y=464) */
    memset(footer_1600, 0x00u, BAO_EPD_ROW_BYTES);
    if (total_pages == 0u) {
        total_pages = 1u;
    }
    uint32_t prog_cols = ((page_idx + 1u) * (BAO_EPD_ROW_BYTES - 8u)) / total_pages;
    if (prog_cols == 0u) {
        prog_cols = 1u;
    }
    if (prog_cols > (BAO_EPD_ROW_BYTES - 8u)) {
        prog_cols = BAO_EPD_ROW_BYTES - 8u;
    }
    for (uint32_t r = 6u; r <= 10u; ++r) {
        memset(&footer_1600[(r * BAO_EPD_ROW_BYTES) + 4u], 0x00u, prog_cols);
    }
}

int bao_ereader_turn_page(bao_ereader_ctx_t *ctx, int32_t delta) {
    static uint8_t s_gray8_strip[BAO_EPD_WIDTH * 16u];
    static uint8_t s_gray2_strip[(BAO_EPD_WIDTH * 16u) / 4u];
    static uint8_t s_lsb_strip[(BAO_EPD_WIDTH * 16u) / 8u];
    static uint8_t s_msb_strip[(BAO_EPD_WIDTH * 16u) / 8u];
    static uint8_t s_footer_cur[1600];
    static uint8_t s_footer_prev[1600];
    static bool    s_footer_valid = false;

    if (!ctx || !ctx->fb_48k || !ctx->vol) {
        return BAO_ERR_INVAL;
    }
    int rc = bao_ereader_ensure_storage_mounted(ctx);
    if (rc != BAO_OK) {
        return rc;
    }

    bao_fat32_file_t book;
    memset(&book, 0, sizeof(book));
    if (ctx->bookmark.book_path[0] != '\0') {
        rc = bao_fat32_open_path(ctx->vol, ctx->bookmark.book_path, &book);
    } else {
        rc = BAO_ERR_NOT_FOUND;
    }
    if (rc != BAO_OK) {
        rc = bao_fat32_open_path(ctx->vol, "/BOOKS/BOOK01.X4P", &book);
        if (rc == BAO_OK) {
            memset(ctx->bookmark.book_path, 0, sizeof(ctx->bookmark.book_path));
            memcpy(ctx->bookmark.book_path, "/BOOKS/BOOK01.X4P", 18u);
        } else {
            rc = bao_fat32_open_path(ctx->vol, "/BOOKS/BOOK01.XTC", &book);
            if (rc == BAO_OK) {
                memset(ctx->bookmark.book_path, 0, sizeof(ctx->bookmark.book_path));
                memcpy(ctx->bookmark.book_path, "/BOOKS/BOOK01.XTC", 18u);
            }
        }
    }
    if (rc != BAO_OK) {
        return rc;
    }

    const uint32_t page_stride = ctx->gray4_mode
                                     ? (BAO_EPD_WIDTH * BAO_EPD_HEIGHT)
                                     : BAO_EPD_PLANE_BYTES;
    if (book.file_size == 0u) {
        return BAO_ERR_CORRUPT;
    }
    uint32_t total_pages = (book.file_size + page_stride - 1u) / page_stride;
    if (total_pages == 0u) {
        total_pages = 1u;
    }

    uint32_t cur_page  = ctx->bookmark.page_index;
    uint32_t next_page = cur_page;
    if (delta > 0) {
        uint32_t step = (uint32_t)delta;
        next_page = ((cur_page + step) < total_pages) ? (cur_page + step) : (total_pages - 1u);
    } else if (delta < 0) {
        uint32_t step = (uint32_t)(-delta);
        next_page = (cur_page > step) ? (cur_page - step) : 0u;
    } else if (next_page >= total_pages) {
        next_page = 0u;
    }

    uint32_t page_byte_off = next_page * page_stride;

    /* Preserve previous 1-bpp frame in fb_old_48k via BIO Core 3 DMA when safe */
    if (ctx->fb_old_48k != NULL && !ctx->gray4_mode) {
        uint32_t dst_p = (uint32_t)(uintptr_t)ctx->fb_old_48k;
        uint32_t src_p = (uint32_t)(uintptr_t)ctx->fb_48k;
        if (bao_addr_is_safe_bio_dma(dst_p, BAO_EPD_PLANE_BYTES, true) &&
            bao_addr_is_safe_bio_dma(src_p, BAO_EPD_PLANE_BYTES, false) &&
            bao_bio_dma_start(dst_p, src_p, BAO_EPD_PLANE_BYTES) == BAO_OK) {
            uint32_t final_dst = 0u;
            if (bao_bio_dma_busy()) {
                (void)bao_bio_dma_wait(&final_dst);
            }
        } else {
            memcpy(ctx->fb_old_48k, ctx->fb_48k, BAO_EPD_PLANE_BYTES);
        }
    }

    if (ctx->gray4_mode && ctx->fb_old_48k != NULL) {
        /* 8-bpp grayscale cover/illustration strip-dithered via Atkinson Gray4 + plane encoder */
        for (uint32_t y = 0u; y < BAO_EPD_HEIGHT; y += 16u) {
            uint32_t strip_got = 0u;
            memset(s_gray8_strip, 0xFFu, sizeof(s_gray8_strip));
            rc = bao_fat32_read(&book, page_byte_off + (y * BAO_EPD_WIDTH),
                                s_gray8_strip, (uint32_t)sizeof(s_gray8_strip), &strip_got);
            if (rc != BAO_OK) {
                return rc;
            }
            (void)bao_epd_dither_atkinson_gray4(s_gray8_strip, BAO_EPD_WIDTH, 16u,
                                                s_gray2_strip, s_lsb_strip, s_msb_strip);
            (void)bao_epd_encode_gray4_planes(s_gray2_strip, BAO_EPD_WIDTH, 16u,
                                              ctx->fb_48k + (y * BAO_EPD_ROW_BYTES),
                                              ctx->fb_old_48k + (y * BAO_EPD_ROW_BYTES));
        }
    } else {
        uint32_t got = 0u;
        bao_epd_rot_t rot = (bao_epd_rot_t)(ctx->bookmark.orientation & 3u);
        if (rot != BAO_EPD_ROT_0 && ctx->fb_old_48k != NULL) {
            memset(ctx->fb_old_48k, 0xFFu, BAO_EPD_PLANE_BYTES);
            rc = bao_fat32_read(&book, page_byte_off, ctx->fb_old_48k, BAO_EPD_PLANE_BYTES, &got);
            if (rc != BAO_OK) {
                return rc;
            }
            (void)bao_epd_blit_rotate_1bpp(ctx->fb_48k, ctx->fb_old_48k,
                                           BAO_EPD_WIDTH, BAO_EPD_HEIGHT, rot);
        } else {
            memset(ctx->fb_48k, 0xFFu, BAO_EPD_PLANE_BYTES);
            rc = bao_fat32_read(&book, page_byte_off, ctx->fb_48k, BAO_EPD_PLANE_BYTES, &got);
            if (rc != BAO_OK) {
                return rc;
            }
        }
    }

    /* Render page to EPD (waking panel automatically if returning from LIGHT_IDLE) */
    if (ctx->epd != NULL) {
        if (!ctx->epd->initialized) {
            bao_boot_latch_periph_rail(true);
            rc = bao_epd_init(ctx->epd, BAO_EPD_DEFAULT_SPI_HZ);
            if (rc != BAO_OK) {
                return rc;
            }
        }
        int8_t temp_c = ctx->epd->ambient_temp_c;
        (void)bao_epd_read_temp_c(ctx->epd, &temp_c);
        temp_c = bao_epd_clamp_temp_c(temp_c);

        if (ctx->gray4_mode && ctx->fb_old_48k != NULL) {
            rc = bao_epd_refresh_grayscale(ctx->epd, ctx->fb_48k, ctx->fb_old_48k, false);
        } else {
            bao_epd_refresh_mode_t mode_used = BAO_EPD_MODE_FAST;
            const uint8_t *old_plane =
                ((ctx->bookmark.orientation & 3u) == 0u && ctx->page_turns_rendered > 0u)
                    ? ctx->fb_old_48k
                    : NULL;
            rc = bao_epd_smart_page_refresh(ctx->epd, ctx->fb_48k, old_plane,
                                            temp_c, &mode_used);
        }
        if (rc != BAO_OK) {
            return rc;
        }

        render_page_footer_subrect(s_footer_cur, next_page, total_pages);
        (void)bao_epd_refresh_window_subrect(ctx->epd, s_footer_cur,
                                             s_footer_valid ? s_footer_prev : NULL,
                                             0u, 464u, BAO_EPD_WIDTH, 16u);
        memcpy(s_footer_prev, s_footer_cur, sizeof(s_footer_prev));
        s_footer_valid = true;
    }

    ctx->page_turns_rendered++;
    ctx->bookmark.magic             = BAO_FAT32_BOOKMARK_MAGIC;
    ctx->bookmark.version           = BAO_FAT32_BOOKMARK_VERSION;
    ctx->bookmark.page_index        = next_page;
    ctx->bookmark.byte_offset       = page_byte_off;
    ctx->bookmark.total_pages       = total_pages;
    ctx->bookmark.frontlight_pct    = (ctx->fl != NULL) ? ctx->fl->brightness_pct : 0u;
    ctx->bookmark.warm_pct          = (ctx->fl != NULL) ? ctx->fl->warm_pct : 0u;
    ctx->bookmark.fast_streak_count = (ctx->epd != NULL) ? ctx->epd->fast_streak_count : 0u;
    ctx->bookmark.pages_since_full  = (ctx->epd != NULL) ? ctx->epd->pages_since_full  : 0u;
    ctx->bookmark.rtc_epoch         = bao_int_rtc_get_epoch();

    rc = bao_fat32_save_bookmark(ctx->vol, &ctx->bookmark);
    if (rc == BAO_OK) {
        rc = bao_fat32_flush(ctx->vol);
    }
    return rc;
}

int bao_ereader_ensure_storage_mounted(bao_ereader_ctx_t *ctx) {
    if (!ctx || !ctx->sd || !ctx->vol) {
        return BAO_ERR_INVAL;
    }
    if (ctx->vol->usb_msc_attached) {
        return BAO_ERR_LOCKED;
    }
    if (ctx->vol->mounted && ctx->sd->mounted) {
        return BAO_OK;
    }
    if (!ctx->sd->mounted) {
        uint32_t prev_cap = ctx->sd->sector_count;
        int rc = bao_sd_mount(ctx->sd);
        if (rc != BAO_OK) {
            return rc;
        }
        if (prev_cap > 0u && prev_cap < ctx->sd->sector_count) {
            ctx->sd->sector_count = prev_cap;
        }
        if (ctx->vol->blkdev) {
            bao_sd_fill_blkdev(ctx->sd, ctx->vol->blkdev);
        }
    }
    if (!ctx->vol->mounted && ctx->vol->blkdev) {
        return bao_fat32_mount(ctx->vol, ctx->vol->blkdev);
    }
    return BAO_OK;
}

int bao_ereader_enter_light_idle(bao_ereader_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    /* Tier 2 (5 s): EPD POF + R1-M15 clean FAT32 unmount (arms auto_remount_after_idle) + SD pad-float OFF */
    if (ctx->epd && ctx->epd->initialized) {
        (void)bao_epd_power_off(ctx->epd);
    }
    if (ctx->vol && !ctx->vol->usb_msc_attached) {
        if (ctx->vol->mounted) {
            (void)bao_fat32_unmount(ctx->vol);
        }
        ctx->vol->auto_remount_after_idle = true;
    }
    if (ctx->sd && ctx->sd->mounted) {
        (void)bao_sd_shutdown(ctx->sd);
    }
    ctx->power_state = BAO_PWR_LIGHT_IDLE;
    return BAO_OK;
}

int bao_ereader_enter_deep_standby(bao_ereader_ctx_t *ctx) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }

    uint16_t streak = (ctx->epd != NULL) ? ctx->epd->fast_streak_count : ctx->bookmark.fast_streak_count;
    uint16_t pfull  = (ctx->epd != NULL) ? ctx->epd->pages_since_full  : ctx->bookmark.pages_since_full;
    ctx->bookmark.fast_streak_count = streak;
    ctx->bookmark.pages_since_full  = pfull;
    ctx->bookmark.rtc_epoch         = bao_int_rtc_get_epoch();

    /* 1. Persist atomic CRC-32 bookmark on FAT32 before shutting down SD */
    if (ctx->vol && ctx->vol->mounted && !ctx->vol->usb_msc_attached) {
        (void)bao_fat32_save_bookmark(ctx->vol, &ctx->bookmark);
        (void)bao_fat32_unmount(ctx->vol);
    }
    if (ctx->sd) {
        (void)bao_sd_shutdown(ctx->sd);
    }

    /* 2. Render Sleep Banner, refresh EPD, and issue bao_epd_deep_sleep() + bus release */
    if (ctx->fb_48k) {
        bao_ereader_render_sleep_banner(ctx->fb_48k);
        ctx->sleep_banner_rendered = true;
    }
    if (ctx->epd && ctx->epd->initialized) {
        if (ctx->fb_48k) {
            (void)bao_epd_refresh_fast(ctx->epd, ctx->fb_48k, NULL,
                                       0u, 432u, BAO_EPD_WIDTH, 48u);
        }
        (void)bao_epd_deep_sleep(ctx->epd);
        (void)bao_epd_arbiter_release(ctx->epd);
    }

    /* 3. Persist bookmark offset, page index & fast_streak_count in erratum-safe AORAM */
    bao_mmio_write32(BAO_AORAM_EREADER_MAGIC_ADDR,  BAO_EREADER_SLEEP_COOKIE);
    bao_mmio_write32(BAO_AORAM_EREADER_OFFSET_ADDR, ctx->bookmark.byte_offset);
    bao_mmio_write32(BAO_AORAM_EREADER_PAGE_ADDR,   ctx->bookmark.page_index);
    bao_mmio_write32(BAO_AORAM_EREADER_STREAK_ADDR,
                     ((uint32_t)pfull << 16) | (uint32_t)streak);

    /* 4. Cut GT911 (with TOUCH_RST_N=0), TPS22919 Wi-Fi (PB15=0), Frontlight & enter ~520 uA PD */
    if (ctx->touch) {
        (void)bao_gt911_power_off(ctx->touch);
    }
    ctx->power_state     = BAO_PWR_DEEP_STANDBY;
    ctx->in_deep_standby = true;
    return bao_enter_deep_sleep_power_down(ctx->fl, ctx->wifi, true, BAO_EREADER_SLEEP_COOKIE);
}

int bao_ereader_policy_tick(bao_ereader_ctx_t *ctx, uint32_t now_ms, bool pwr_button_triggered) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (ctx->power_state == BAO_PWR_DEEP_STANDBY || ctx->in_deep_standby) {
        ctx->in_deep_standby = true;
        return BAO_OK;
    }

    uint32_t idle_ms = (uint32_t)(now_ms - ctx->last_activity_ms);
    if (pwr_button_triggered || idle_ms >= BAO_EREADER_DEEP_STANDBY_MS) {
        return bao_ereader_enter_deep_standby(ctx);
    }
    if (ctx->power_state == BAO_PWR_ACTIVE_READING &&
        idle_ms >= BAO_EREADER_LIGHT_IDLE_MS) {
        return bao_ereader_enter_light_idle(ctx);
    }
    return BAO_OK;
}
