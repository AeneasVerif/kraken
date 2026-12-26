static int sd_fat32_mount_book_once(void) {
  if (g_sd_sec_per_clus != 0u) return 0;

  if (sd_read_sector512_psram(0u, PSRAM_SD_SECTOR_BUF) != 0) return -1;
  if (psram_le16(PSRAM_SD_SECTOR_BUF + 510u) != 0xAA55u) return -2;

  uint32_t bpb_lba = 0u;
  const volatile uint8_t *sec0 = (const volatile uint8_t *)(uintptr_t)PSRAM_SD_SECTOR_BUF;
  uint8_t ptype = sec0[0x1BEu + 4u];
  if (ptype == 0x0Bu || ptype == 0x0Cu) {
    bpb_lba = psram_le32(PSRAM_SD_SECTOR_BUF + 0x1BEu + 8u);
    if (bpb_lba == 0u || sd_read_sector512_psram(bpb_lba, PSRAM_SD_SECTOR_BUF) != 0) return -3;
    if (psram_le16(PSRAM_SD_SECTOR_BUF + 510u) != 0xAA55u) return -4;
  }

  uint16_t bps       = psram_le16(PSRAM_SD_SECTOR_BUF + 11u);
  uint8_t  spc       = sec0[13u];
  uint16_t rsvd      = psram_le16(PSRAM_SD_SECTOR_BUF + 14u);
  uint8_t  nfats     = sec0[16u];
  uint16_t fat16     = psram_le16(PSRAM_SD_SECTOR_BUF + 22u);
  uint32_t fat32     = psram_le32(PSRAM_SD_SECTOR_BUF + 36u);
  uint32_t root_clus = psram_le32(PSRAM_SD_SECTOR_BUF + 44u) & 0x0FFFFFFFu;
  if (bps != 512u || spc == 0u || (spc & (spc - 1u)) != 0u ||
      nfats == 0u || fat16 != 0u || fat32 == 0u || root_clus < 2u) {
    return -5;
  }

  g_book_fat_lba  = bpb_lba + (uint32_t)rsvd;
  g_book_data_lba = g_book_fat_lba + (uint32_t)nfats * fat32;

  /* Walk root directory cluster chain with Brent's O(1) cycle detector + 4096-step cap */
  uint32_t clus       = root_clus;
  uint32_t tortoise   = root_clus;
  uint32_t power      = 1u;
  uint32_t lam        = 0u;
  uint32_t cached_fat = 0xFFFFFFFFu;
  uint32_t found_clus = 0u;
  for (uint32_t step = 0u; step < FAT32_MAX_CHAIN_STEP && found_clus == 0u; step++) {
    wdt_pet();
    if (clus < 2u || clus >= 0x0FFFFFF8u) break;
    if (clus == 0x0FFFFFF7u) return -6;
    uint32_t dir_base_lba = g_book_data_lba + (clus - 2u) * (uint32_t)spc;
    for (uint32_t s = 0u; s < spc && found_clus == 0u; s++) {
      if (sd_read_sector512_psram(dir_base_lba + s, PSRAM_SD_SECTOR_BUF) != 0) return -6;
      cached_fat = 0xFFFFFFFFu; /* PSRAM_SD_SECTOR_BUF reused for directory sector */
      for (uint32_t off = 0u; off < 512u; off += 32u) {
        uint8_t c0   = sec0[off];
        uint8_t attr = sec0[off + 11u];
        if (c0 == 0x00u) { step = FAT32_MAX_CHAIN_STEP; break; }
        if (c0 == 0xE5u || attr == 0x0Fu || (attr & 0x18u) != 0u) continue;
        uint8_t e0 = sec0[off + 8u], e1 = sec0[off + 9u], e2 = sec0[off + 10u];
        uint32_t ext_ok =
            (e0 == 'X' && e1 == '4' && e2 == 'P') ||
            (e0 == 'X' && e1 == 'T' && e2 == 'C') ||
            (e0 == 'B' && e1 == 'I' && e2 == 'N') ||
            (e0 == 'P' && e1 == 'G' && e2 == ' ');
        if (ext_ok) {
          uint32_t hi = (uint32_t)psram_le16(PSRAM_SD_SECTOR_BUF + off + 20u);
          uint32_t lo = (uint32_t)psram_le16(PSRAM_SD_SECTOR_BUF + off + 26u);
          found_clus  = ((hi << 16) | lo) & 0x0FFFFFFFu;
          break;
        }
      }
    }
    if (found_clus == 0u) {
      uint32_t next_c = 0u;
      if (fat32_next_cluster_bounded(clus, &cached_fat, &next_c) != 0) return -7;
      if (next_c == tortoise || next_c == clus) return -7; /* Brent O(1) cycle detected! */
      lam++;
      if (lam == power) {
        tortoise = next_c;
        power <<= 1;
        lam = 0u;
      }
      clus = next_c;
    }
  }
  if (found_clus < 2u) return -8;
  g_sd_sec_per_clus = spc;
  g_book_first_clus = found_clus;
  g_book_start_lba  = g_book_data_lba + (found_clus - 2u) * (uint32_t)spc;
  return 0;
}

/*
 * R1-M18: True Multi-Cluster FAT32 Chain Reader (with Brent's O(1) Cycle Detector):
 *   Reads `n_sectors` starting at logical file sector `start_file_sec` across arbitrarily
 *   fragmented FAT32 clusters into `psram_dst` (up to `max_bytes`), coalescing only
 *   physically adjacent clusters into CMD18 runs and failing closed on any corrupt/short chain
 *   (ZERO raw `page_idx * 94` LBA fallback, ZERO 1-sector partial reads!).
 */
__attribute__((noinline))
static int sd_fat32_read_file_sectors_psram(uint32_t start_file_sec,
                                            uint32_t n_sectors,
                                            uint32_t psram_dst,
                                            uint32_t max_bytes) {
  if (g_sd_sec_per_clus == 0u) return -5;

  uint32_t spc         = (uint32_t)g_sd_sec_per_clus;
  uint32_t clus_hops   = start_file_sec / spc;
  uint32_t sec_in_clus = start_file_sec % spc;
  if (clus_hops > FAT32_MAX_CHAIN_STEP) return -9;

  uint32_t clus       = g_book_first_clus;
  uint32_t tortoise   = clus;
  uint32_t power      = 1u;
  uint32_t lam        = 0u;
  uint32_t total_hops = 0u;
  uint32_t cached_fat = 0xFFFFFFFFu;

  /* 1. Seek to starting cluster with Brent's O(1) cycle detector */
  for (uint32_t step = 0u; step < clus_hops; step++) {
    if ((step & 63u) == 0u) wdt_pet();
    uint32_t next_c = 0u;
    if (fat32_next_cluster_bounded(clus, &cached_fat, &next_c) != 0) return -10;
    if (next_c < 2u || next_c >= 0x0FFFFFF7u) return -11;
    if (next_c == tortoise || next_c == clus) return -12; /* Cyclic FAT rejected in O(1)! */
    lam++;
    if (lam == power) {
      tortoise = next_c;
      power <<= 1;
      lam = 0u;
    }
    clus = next_c;
    total_hops++;
  }

  /* 2. Stream all `n_sectors` across cluster boundaries (coalescing contiguous cluster runs) */
  uint32_t secs_left  = n_sectors;
  uint32_t bytes_done = 0u;
  while (secs_left > 0u) {
    if (clus < 2u || clus >= 0x0FFFFFF7u) return -13;
    uint32_t run_start_lba = g_book_data_lba + (clus - 2u) * spc + sec_in_clus;
    uint32_t run_secs      = spc - sec_in_clus;
    if (run_secs > secs_left) run_secs = secs_left;
    sec_in_clus = 0u;

    /* Coalesce physically adjacent next clusters into one CMD18 burst while tracking Brent! */
    while (run_secs < secs_left) {
      if (total_hops >= FAT32_MAX_CHAIN_STEP) return -14;
      uint32_t next_c = 0u;
      if (fat32_next_cluster_bounded(clus, &cached_fat, &next_c) != 0) return -15;
      if (next_c < 2u || next_c >= 0x0FFFFFF7u) return -16; /* Short file / BAD cluster! */
      if (next_c == tortoise || next_c == clus) return -17; /* Cyclic FAT! */
      lam++;
      if (lam == power) {
        tortoise = next_c;
        power <<= 1;
        lam = 0u;
      }
      total_hops++;
      uint32_t prev_c = clus;
      clus = next_c;
      if (next_c != prev_c + 1u) {
        /* Disjoint/fragmented cluster boundary: issue read for current run, then resume at `clus`! */
        goto issue_run_and_continue_at_clus;
      }
      uint32_t add_s = spc;
      if (run_secs + add_s > secs_left) add_s = secs_left - run_secs;
      run_secs += add_s;
    }

    /* Advance `clus` if exact cluster multiple ended and more sectors somehow remained */
    {
      uint32_t rem_b = (bytes_done < max_bytes) ? (max_bytes - bytes_done) : 0u;
      uint32_t run_b = run_secs * SD_SECTOR_BYTES;
      if (rem_b > run_b) rem_b = run_b;
      if (sd_read_contiguous_run_psram(run_start_lba, run_secs, psram_dst + bytes_done, rem_b) != 0) {
        return -18;
      }
      bytes_done += run_b;
      secs_left  -= run_secs;
      break;
    }

issue_run_and_continue_at_clus:
    {
      uint32_t rem_b = (bytes_done < max_bytes) ? (max_bytes - bytes_done) : 0u;
      uint32_t run_b = run_secs * SD_SECTOR_BYTES;
      if (rem_b > run_b) rem_b = run_b;
      if (sd_read_contiguous_run_psram(run_start_lba, run_secs, psram_dst + bytes_done, rem_b) != 0) {
        return -18;
      }
      bytes_done += run_b;
      secs_left  -= run_secs;
    }
  }
  return 0;
}

static inline __attribute__((always_inline)) int sd_load_page_to_psram(uint16_t page_idx, uint32_t psram_dst) {
  int rc = sd_spi_power_on_and_init();
  if (rc != 0) return rc;
  rc = sd_fat32_mount_book_once();
  if (rc == 0) {
    rc = sd_fat32_read_file_sectors_psram((uint32_t)page_idx * SD_SECTORS_PER_PAGE,
                                          SD_SECTORS_PER_PAGE,
                                          psram_dst,
                                          EPD_PLANE_BYTES);
  }
  sd_spi_power_off();
  return rc;
}

// -----------------------------------------------------------------------------
// Dual-Channel Cool/Warm Frontlight Coordinator (qDacPwm10 + U_FL_MUX)
// -----------------------------------------------------------------------------
static void frontlight_apply_dual(uint8_t cool_pct, uint8_t warm_pct, uint32_t c5_mux_en) {
  if (cool_pct > 100u) cool_pct = 100u;
  if (warm_pct > 100u) warm_pct = 100u;
  g_fl_pct      = cool_pct;
  g_fl_warm_pct = warm_pct;

  uint32_t any_on = (cool_pct > 0u) || (warm_pct > 0u && c5_mux_en);
  if (!any_on) {
    DAC_PWM_CFG = 0u;
    (void)pcal_set_out0((uint8_t)(g_pcal_out0 & (uint8_t)~(PCAL_P0_FL_MUX_SEL | PCAL_P0_FL_BOOST_EN)));
    return;
  }

  /* Pre-program TTIHP27a qDacPwm10 gamma 1.6554 cool duty (325/1023 @ 50%) */
  if (cool_pct == 0u) {
    DAC_PWM_CFG = 0u;
  } else {
    uint32_t dec  = cool_pct / 10u;
    uint32_t rem  = cool_pct % 10u;
    uint32_t d0   = k_fl_gamma_decile[dec];
    uint32_t d1   = (dec < 10u) ? k_fl_gamma_decile[dec + 1u] : 1023u;
    uint32_t duty = d0 + (((d1 - d0) * rem) / 10u);
    if (duty == 0u) duty = 1u;
    DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, duty);
  }

  uint8_t next_out = (uint8_t)(g_pcal_out0 | PCAL_P0_FL_BOOST_EN);
  if (c5_mux_en && warm_pct > 0u) next_out |= PCAL_P0_FL_MUX_SEL;
  else                            next_out &= (uint8_t)~PCAL_P0_FL_MUX_SEL;
  (void)pcal_set_out0(next_out);
}

static void frontlight_set_pct(uint8_t pct) {
  frontlight_apply_dual(pct, 0u, 0u);
}

// -----------------------------------------------------------------------------
// Rev K K1 + K5 + K6: GT911 0x5D Strap (47k R_TOUCH_IPD on ui_in[2]), 1-Cycle TOUCH_INT
//                     Polling, Palm Rejection & PCAL6416A Debounced Buttons
// -----------------------------------------------------------------------------
static void gt911_strap_0x5d_and_init(void) {
  wdt_pet();
  /* Power ON U_TOUCH_SW (TPS22919DCKR, P0_2=1) with TOUCH_RST_N=0 (P0_5=0) while passive
   * 47k R_TOUCH_IPD on ui_in[2] (TOUCH_INT) holds TOUCH_INT LOW -> straps GT911 to 0x5D! */
  uint8_t out_rst = (uint8_t)((g_pcal_out0 | PCAL_P0_TOUCH_EN) & (uint8_t)~PCAL_P0_TOUCH_RST_N);
  (void)pcal_set_out0(out_rst);
  delay_cycles(48000u);
  wdt_pet();

  (void)pcal_set_out0((uint8_t)(out_rst | PCAL_P0_TOUCH_RST_N));
  delay_cycles(240000u); /* 5 ms GT911 0x5D address-latch hold */
  wdt_pet();

  (void)i2c_write_reg16_u8(I2C_ADDR_GT911, 0x814Eu, 0x00u);
}

static uint32_t gt911_poll_gesture(void) {
  if ((g_pcal_out0 & PCAL_P0_TOUCH_EN) == 0u) return GESTURE_NONE;

  /* Rev K K6: 1-cycle direct ui_in[2] (TOUCH_INT, active-HIGH) poll!
   * Skip slow I2C polling unless GT911 asserts TOUCH_INT HIGH or Home hold is active! */
  if (((bio_read_ui() & UI_TOUCH_INT_BIT) == 0u) && !(g_input_flags & IFLG_HOME_DOWN)) {
    return GESTURE_NONE;
  }

  uint32_t now = bio_cycle();
  uint8_t  ts  = 0u;
  if (i2c_read_reg16(I2C_ADDR_GT911, 0x814Eu, &ts, 1u) != 0) return GESTURE_NONE;

  uint32_t evt = GESTURE_NONE;

  /* Evaluate 700 ms capacitive Home key long-press even when motionless frames stop arriving */
  if ((g_input_flags & IFLG_HOME_DOWN) && !(g_input_flags & IFLG_HOME_LONG) &&
      (now - g_home_down_cyc) >= LONG_PRESS_CYCLES) {
    g_input_flags |= IFLG_HOME_LONG;
    evt = GESTURE_HOME_LONG;
  }

  if ((ts & 0x80u) == 0u) return evt;

  uint32_t home_now = (ts & 0x10u) != 0u;
  uint32_t cnt      = ts & 0x0Fu;

  if (home_now && !(g_input_flags & IFLG_HOME_DOWN)) {
    g_input_flags = (uint8_t)((g_input_flags | IFLG_HOME_DOWN) & (uint8_t)~IFLG_HOME_LONG);
    g_home_down_cyc = now;
  } else if (!home_now && (g_input_flags & IFLG_HOME_DOWN)) {
    if (!(g_input_flags & IFLG_HOME_LONG)) evt = GESTURE_HOME_TAP;
    g_input_flags &= (uint8_t)~(IFLG_HOME_DOWN | IFLG_HOME_LONG);
  }

  /* Palm / multi-finger noise rejection: count > 4 cancels active gesture & clears 0x814E! */
  if (cnt > GT911_MAX_CONTACTS) {
    (void)i2c_write_reg16_u8(I2C_ADDR_GT911, 0x814Eu, 0x00u);
    g_input_flags &= (uint8_t)~(IFLG_TOUCH_DOWN | IFLG_FL_DRAG);
    return GESTURE_PALM_REJECT;
  }

  uint32_t palm_blob = 0u;
  uint16_t lx = 0u, ly = 0u;
  for (uint32_t i = 0u; i < cnt; i++) {
    if (i2c_read_reg16(I2C_ADDR_GT911, (uint16_t)(0x8150u + i * 8u), g_rx8, 8u) == 0) {
      uint16_t raw_x = (uint16_t)((uint16_t)g_rx8[0] | ((uint16_t)g_rx8[1] << 8));
      uint16_t raw_y = (uint16_t)((uint16_t)g_rx8[2] | ((uint16_t)g_rx8[3] << 8));
      uint16_t csize = (uint16_t)((uint16_t)g_rx8[4] | ((uint16_t)g_rx8[5] << 8));
      if (csize > 120u) palm_blob = 1u;
      if (i == 0u) {
        /* Exact X4 Pro 800x480 landscape transform: swapXY = true, flipY = true */
        uint16_t sx = (raw_y > 799u) ? 799u : raw_y;
        uint16_t sy = (raw_x > 479u) ? 479u : raw_x;
        lx = sx;
        ly = (uint16_t)(479u - sy);
      }
    }
  }

  /* Unconditional status clear on 0x814E so TOUCH_INT_N never latches stuck-LOW! */
  (void)i2c_write_reg16_u8(I2C_ADDR_GT911, 0x814Eu, 0x00u);

  if (palm_blob) {
    g_input_flags &= (uint8_t)~(IFLG_TOUCH_DOWN | IFLG_FL_DRAG);
    return GESTURE_PALM_REJECT;
  }

  if (cnt > 0u) {
    if (!(g_input_flags & IFLG_TOUCH_DOWN)) {
      g_input_flags |= IFLG_TOUCH_DOWN;
      g_input_flags &= (uint8_t)~IFLG_FL_DRAG;
      g_touch_x0 = lx; g_touch_y0 = ly;
      g_touch_x1 = lx; g_touch_y1 = ly;
    } else {
      g_touch_x1 = lx; g_touch_y1 = ly;
      int32_t dy = (int32_t)ly - (int32_t)g_touch_y0;
      if (g_touch_x0 < GT911_FL_EDGE_X_MAX && (dy <= -16 || dy >= 16)) {
        int32_t next_fl = (int32_t)g_fl_pct - (dy / 4);
        frontlight_set_pct((uint8_t)rv_min(rv_max(next_fl, 0), 100));
        g_touch_y0 = ly;
        g_input_flags |= IFLG_FL_DRAG;
        evt = GESTURE_FL_DRAG;
      }
    }
  } else if (g_input_flags & IFLG_TOUCH_DOWN) {
    g_input_flags &= (uint8_t)~IFLG_TOUCH_DOWN;
    if (g_input_flags & IFLG_FL_DRAG) {
      g_input_flags &= (uint8_t)~IFLG_FL_DRAG;
      return GESTURE_FL_DRAG;
    }
    int32_t dx = (int32_t)g_touch_x1 - (int32_t)g_touch_x0;
    int32_t dy = (int32_t)g_touch_y1 - (int32_t)g_touch_y0;
    int32_t adx = (dx < 0) ? -dx : dx;
    int32_t ady = (dy < 0) ? -dy : dy;
    if (adx >= GT911_SWIPE_MIN_PX && adx >= ady) {
      evt = (dx < 0) ? GESTURE_NEXT_PAGE : GESTURE_PREV_PAGE;
    } else if (adx < GT911_SWIPE_MIN_PX && ady < GT911_SWIPE_MIN_PX) {
      if (g_touch_x1 < 200u)       evt = GESTURE_PREV_PAGE;
      else if (g_touch_x1 >= 600u) evt = GESTURE_NEXT_PAGE;
      else                         evt = GESTURE_CENTER_TAP;
    }
  }
  return evt;
}

/* 2-sample hysteresis button debouncer + long-press sleep trigger on PCAL6416A IN1 (0x01) */
static uint32_t buttons_poll_debounced(uint8_t in_val) {
  uint8_t raw = in_val & PCAL_P1_BTN_MASK;
  uint8_t prev_stable = g_btn_stable;
  if (raw == g_btn_raw_prev) {
    g_btn_stable = raw;
  }
  g_btn_raw_prev = raw;

  uint8_t newly_pressed  = (uint8_t)(prev_stable & (uint8_t)~g_btn_stable);
  uint8_t newly_released = (uint8_t)((uint8_t)~prev_stable & g_btn_stable);
  uint32_t now = bio_cycle();

  if (newly_pressed & PCAL_P1_BTN_DN_N) return BTN_EVT_NEXT;
  if (newly_pressed & PCAL_P1_BTN_UP_N) return BTN_EVT_PREV;

  if (newly_pressed & PCAL_P1_BTN_PWR_N) {
    g_input_flags = (uint8_t)((g_input_flags | IFLG_PWR_DOWN) & (uint8_t)~IFLG_PWR_LONG);
    g_pwr_down_cyc = now;
  }
  if ((g_input_flags & IFLG_PWR_DOWN) && !(g_input_flags & IFLG_PWR_LONG) &&
      (now - g_pwr_down_cyc) >= LONG_PRESS_CYCLES) {
    g_input_flags |= IFLG_PWR_LONG;
    return BTN_EVT_SLEEP;
  }
  if (newly_released & PCAL_P1_BTN_PWR_N) {
    uint32_t was_long = (g_input_flags & IFLG_PWR_LONG) != 0u;
    g_input_flags &= (uint8_t)~(IFLG_PWR_DOWN | IFLG_PWR_LONG);
    if (!was_long) return BTN_EVT_SLEEP;
  }
  return BTN_EVT_NONE;
}

static int load_and_dither_gray4_page(uint16_t page_idx) {
  const uint32_t total_gray8 = EPD_WIDTH * EPD_HEIGHT; /* 384,000 B */
  if (g_psram_dirty && g_book_expected_len >= total_gray8) {
    /* R1-M18: Stream 10 x 48-row strips from dedicated PSRAM_BOOK_ARENA_BASE -> PSRAM_GRAY8_STAGE! */
    for (uint32_t strip = 0u; strip < (EPD_HEIGHT / EPD_GRAY8_STRIP_ROWS); strip++) {
      uint32_t y0  = strip * EPD_GRAY8_STRIP_ROWS;
      const volatile uint32_t *src =
          (const volatile uint32_t *)(uintptr_t)(PSRAM_BOOK_ARENA_BASE + strip * EPD_GRAY8_STRIP_BYTES);
      volatile uint32_t *dst = (volatile uint32_t *)(uintptr_t)PSRAM_GRAY8_STAGE;
      for (uint32_t w = 0u; w < (EPD_GRAY8_STRIP_BYTES / 4u); w++) {
        dst[w] = src[w];
      }
      qspi_wait_idle();
      epd_dither_atkinson_strip_to_psram(PSRAM_GRAY8_STAGE, y0, EPD_GRAY8_STRIP_ROWS, 256u);
    }
    return 0;
  }
  /* Load 10 x 75-sector (38,400 B) 8-bpp strips from multi-cluster FAT32 -> PSRAM_GRAY8_STAGE! */
  int rc = sd_spi_power_on_and_init();
  if (rc != 0) return rc;
  rc = sd_fat32_mount_book_once();
  uint32_t base_sec = (uint32_t)page_idx * (10u * SD_SECTORS_GRAY8_STRIP);
  for (uint32_t strip = 0u; rc == 0 && strip < (EPD_HEIGHT / EPD_GRAY8_STRIP_ROWS); strip++) {
    uint32_t y0 = strip * EPD_GRAY8_STRIP_ROWS;
    rc = sd_fat32_read_file_sectors_psram(base_sec + strip * SD_SECTORS_GRAY8_STRIP,
                                          SD_SECTORS_GRAY8_STRIP,
                                          PSRAM_GRAY8_STAGE,
                                          EPD_GRAY8_STRIP_BYTES);
    if (rc != 0) break;
    epd_dither_atkinson_strip_to_psram(PSRAM_GRAY8_STAGE, y0, EPD_GRAY8_STRIP_ROWS, 256u);
  }
  sd_spi_power_off();
  return rc;
}

__attribute__((noinline))
static void execute_page_turn_ex(int32_t delta, uint8_t mode) {
  uint16_t next_idx = g_page_idx;
  if (delta > 0) {
    next_idx = (uint16_t)(g_page_idx + 1u);
  } else if (delta < 0 && g_page_idx > 0u) {
    next_idx = (uint16_t)(g_page_idx - 1u);
  }

  int load_rc = 0;
  if (mode == EPD_MODE_GRAY4) {
    load_rc = load_and_dither_gray4_page(next_idx);
  } else if (!g_psram_dirty) {
    load_rc = sd_load_page_to_psram(next_idx, PSRAM_FB_NEXT);
  }
  if (load_rc != 0) {
    /* R1-M18: Fail closed on SD/FAT32 error — preserve current page & framebuffers intact! */
    return;
  }
  g_page_idx    = next_idx;
  g_psram_dirty = 0u;
  epd_refresh_mode(mode, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
  bookmark_save_psram();
}

static inline __attribute__((always_inline)) void execute_page_turn(int32_t delta) {
  execute_page_turn_ex(delta, EPD_MODE_FAST);
}

// -----------------------------------------------------------------------------
// High-Throughput 1.000 Mbps ESP32-C5 Bridge (PSRAM-Staged 256B Burst + Dual FL)
// -----------------------------------------------------------------------------
static inline __attribute__((always_inline)) int uart_rx_byte_timeout(uint8_t *out, uint32_t max_cyc) {
  uint32_t t0 = bio_cycle();
  while ((UART_CTRL & UART_RX_VALID) == 0u) {
    if ((bio_cycle() - t0) >= max_cyc) return -1;
  }
  *out = (uint8_t)(UART_DATA & 0xFFu);
  return 0;
}

static void c5_send_rsp(uint8_t rsp, uint8_t cmd, uint8_t seq) {
  uart_tx_byte(C5_MAGIC_0);
  uart_tx_byte(C5_MAGIC_1);
  uart_tx_byte(rsp);
  uart_tx_byte(cmd);
  uart_tx_byte(seq);
  uart_tx_flush();
}

/*
 * Pre-Warmed `aligned(128)` Hardware-RTS#-Paced UART Frame Body Receiver (<= 384 B < 512 B I-Cache!):
 *   - Called immediately after `b0 == 0x54` arrives, with `TT_UART_RTS_N = 1` (busy) holding off
 *     `ESP32-C5` byte 1 while `pass == 0` warms all basic blocks into the 512 B I-Cache!
 *   - On `pass == 1`, lowers `TT_UART_RTS_N = 0` (`ready`), receives `[54, cmd, seq, l0, l1, payload, crc]`
 *     with ZERO XIP cache misses (including a 200-cycle mid-burst `TT_UART_RTS_N = 1` stall/resume at
 *     `i == 128`!), and raises `TT_UART_RTS_N = 1` immediately after the final CRC byte!
 */
__attribute__((noinline, aligned(128)))
static int c5_rx_body_cached(uint8_t b0, uint8_t *out_cmd, uint8_t *out_seq, uint16_t *out_plen) {
  const uint32_t byte_tmo = 96000u;
  volatile uint8_t *f = (volatile uint8_t *)(uintptr_t)PSRAM_UART_RX_STAGE;
  uint8_t cmd = 0u, seq = 0u;
  uint16_t plen = 0u;

  uart_rts_busy_high();
  for (uint32_t pass = 0u; pass < 2u; pass++) {
    __asm__ volatile("" : "+r"(pass));
    if (pass) {
      f[0] = b0;
      uart_rts_ready_low();
      uint8_t b1 = 0u;
      if (uart_rx_byte_timeout(&b1, byte_tmo) != 0 || b1 != C5_MAGIC_1) {
        UART_CTRL = UART_BAUD_1MBPS_DIV | UART_CLR_OVERRUN;
        return 0;
      }
      f[1] = b1;
      uint8_t l0 = 0u, l1 = 0u;
      if (uart_rx_byte_timeout(&cmd, byte_tmo) != 0 ||
          uart_rx_byte_timeout(&seq, byte_tmo) != 0 ||
          uart_rx_byte_timeout(&l0,  byte_tmo) != 0 ||
          uart_rx_byte_timeout(&l1,  byte_tmo) != 0) {
        UART_CTRL = UART_BAUD_1MBPS_DIV | UART_CLR_OVERRUN;
        return -1;
      }
      f[2] = cmd; f[3] = seq; f[4] = l0; f[5] = l1;
      plen = (uint16_t)((uint16_t)l0 | ((uint16_t)l1 << 8));
      if (plen > C5_MAX_BURST_PAYLOAD) {
        UART_CTRL = UART_BAUD_1MBPS_DIV | UART_CLR_OVERRUN;
        *out_cmd = cmd; *out_seq = seq;
        return -2;
      }
    }
    uint32_t lim = pass ? ((uint32_t)plen + 2u) : 1u;
    for (uint32_t i = 0u; i < lim; i++) {
      uint8_t rx = 0u;
      if (pass && uart_rx_byte_timeout(&rx, byte_tmo) != 0) {
        UART_CTRL = UART_BAUD_1MBPS_DIV | UART_CLR_OVERRUN;
        *out_cmd = cmd; *out_seq = seq;
        return -3;
      }
      if (!pass || i == 128u) {
        if (pass) uart_rts_busy_high();
      }
      if (pass) f[6u + i] = rx;
      if (!pass || i == 128u) {
        if (pass) {
          qspi_wait_idle();
          delay_cycles(200u);
          uart_rts_ready_low();
        }
      }
    }
    if (pass) {
      uart_rts_busy_high();
    }
  }
  *out_cmd  = cmd;
  *out_seq  = seq;
  *out_plen = plen;
  return 1;
}

__attribute__((noinline))
static int c5_service_uart_nonblocking(void) {
  if ((UART_CTRL & UART_RX_VALID) == 0u) {
    return 0;
  }
  uint8_t b0 = (uint8_t)(UART_DATA & 0xFFu);
  if (b0 != C5_MAGIC_0) return 0;

  uint8_t cmd = 0u, seq = 0u;
  uint16_t plen = 0u;
  int brc = c5_rx_body_cached(b0, &cmd, &seq, &plen);
  if (brc <= 0) {
    uart_rts_ready_low();
    if (brc == -2 || brc == -3) {
      c5_send_rsp(C5_RSP_NAK, cmd, seq);
    }
    return brc;
  }
  volatile uint8_t *f = (volatile uint8_t *)(uintptr_t)PSRAM_UART_RX_STAGE;
  if (UART_CTRL & UART_RX_OVERRUN) {
    UART_CTRL = UART_BAUD_1MBPS_DIV | UART_CLR_OVERRUN;
    uart_rts_ready_low();
    c5_send_rsp(C5_RSP_NAK, cmd, seq);
    return -4;
  }

  qspi_wait_idle();
  uint16_t rx_crc   = (uint16_t)((uint16_t)f[6u + plen] | ((uint16_t)f[7u + plen] << 8));
  uint16_t calc_crc = tv_crc16_ccitt_clmul((const uint8_t *)(uintptr_t)PSRAM_UART_RX_STAGE,
                                           6u + (uint32_t)plen);
  if (rx_crc != calc_crc) {
    uart_rts_ready_low();
    c5_send_rsp(C5_RSP_NAK, cmd, seq);
    return -5;
  }

  /* Sequence-number idempotency: duplicate retransmission after lost ACK -> ACK without re-applying! */
  if ((g_input_flags & IFLG_C5_HAS_SEQ) &&
      cmd != C5_CMD_STATUS &&
      cmd == g_c5_last_cmd && seq == g_c5_last_seq) {
    uart_rts_ready_low();
    c5_send_rsp(C5_RSP_ACK, cmd, seq);
    return 1;
  }

  const volatile uint8_t *pl = &f[6];
  uint8_t rsp = C5_RSP_ACK;

  switch (cmd) {
    case C5_CMD_PING:
    case C5_CMD_I2C_ACQUIRE:
    case C5_CMD_I2C_RELEASE:
      break;

    case C5_CMD_BOOK_BEGIN:
      if (plen >= 8u) {
        uint32_t exp_len = (uint32_t)pl[4] | ((uint32_t)pl[5] << 8) |
                           ((uint32_t)pl[6] << 16) | ((uint32_t)pl[7] << 24);
        /* R1-H07 / Opt 9: Strictly cap book stream to dedicated 1.75 MiB PSRAM Book Arena (<= 0x0060_0000!) */
        if (exp_len > 0u && exp_len <= PSRAM_BOOK_ARENA_SIZE) {
          g_book_expected_len = exp_len;
          g_wifi_sync_active  = true;
        } else {
          g_book_expected_len = 0u;
          g_wifi_sync_active  = false;
          rsp = C5_RSP_NAK;
        }
      } else {
        rsp = C5_RSP_NAK;
      }
      break;

    case C5_CMD_BOOK_BURST256: /* Handles BOTH legacy <=56B C5_CMD_BOOK_CHUNK & 256B PSRAM bursts! */
      if (plen > 6u) {
        uint32_t off = (uint32_t)pl[2] | ((uint32_t)pl[3] << 8) |
                       ((uint32_t)pl[4] << 16) | ((uint32_t)pl[5] << 24);
        uint32_t nbytes = (uint32_t)(plen - 6u);
        uint32_t cap    = g_book_expected_len;
        /* NEW-2 + R1-H07 + Opt 9: Strict underflow-proof bounds check inside [PSRAM_BOOK_ARENA_BASE, +1.75 MiB)
         *   (rejects cap == 0, nbytes > cap, and any straddle past 0x0060_0000 SocHarvard 2 MiB isPsram ceiling!) */
        if (nbytes == 0u || nbytes > 256u || cap > PSRAM_BOOK_ARENA_SIZE ||
            nbytes > PSRAM_BOOK_ARENA_SIZE || off > (PSRAM_BOOK_ARENA_SIZE - nbytes) ||
            nbytes > cap || off > (cap - nbytes)) {
          rsp = C5_RSP_NAK;
          break;
        }
        g_wifi_sync_active = ((off + nbytes) < cap);
        volatile uint8_t *dst = (volatile uint8_t *)(uintptr_t)(PSRAM_BOOK_ARENA_BASE + off);
        for (uint32_t i = 0u; i < nbytes; i++) {
          dst[i] = pl[6u + i];
        }
        qspi_wait_idle();
      } else {
        rsp = C5_RSP_NAK;
      }
      break;

    case C5_CMD_SET_FL_DUAL:
      if (plen >= 2u && pl[0] <= 100u && pl[1] <= 100u) {
        uint32_t c5_mux = (plen >= 3u) ? (uint32_t)pl[2] : (pl[1] > 0u ? 1u : 0u);
        frontlight_apply_dual(pl[0], pl[1], c5_mux);
        bookmark_save_psram();
      } else {
        rsp = C5_RSP_NAK;
      }
      break;

    case C5_CMD_BOOK_COMMIT:
      if (plen >= 8u && g_book_expected_len > 0u && g_book_expected_len <= PSRAM_BOOK_ARENA_SIZE) {
        uint16_t exp_crc = (uint16_t)((uint16_t)pl[6] | ((uint16_t)pl[7] << 8));
        uint16_t got_crc = tv_crc16_ccitt_clmul((const uint8_t *)(uintptr_t)PSRAM_BOOK_ARENA_BASE,
                                                g_book_expected_len);
        if (got_crc != exp_crc) {
          rsp = C5_RSP_NAK;
        } else {
          /* Copy validated book page preview (up to 48,000 B) from Book Arena -> PSRAM_FB_NEXT */
          uint32_t copy_b = (g_book_expected_len < EPD_PLANE_BYTES) ? g_book_expected_len : EPD_PLANE_BYTES;
          uint32_t copy_w = (copy_b + 3u) >> 2;
          const volatile uint32_t *asrc = (const volatile uint32_t *)(uintptr_t)PSRAM_BOOK_ARENA_BASE;
          volatile uint32_t       *fdst = (volatile uint32_t       *)(uintptr_t)PSRAM_FB_NEXT;
          for (uint32_t w = 0u; w < copy_w; w++) {
            fdst[w] = asrc[w];
            if ((w & 1023u) == 0u) wdt_pet();
          }
          qspi_wait_idle();
          g_psram_dirty      = 1u;
          g_wifi_sync_active = false;
        }
      } else {
        rsp = C5_RSP_NAK;
      }
      break;

    case C5_CMD_PAGE_TURN: {
      int32_t dir  = (plen >= 1u && pl[0] == 0u) ? -1 : ((plen >= 1u && pl[0] == 2u) ? 0 : 1);
      uint8_t mode = (plen >= 2u && pl[1] <= EPD_MODE_GRAY4) ? pl[1] : EPD_MODE_FAST;
      execute_page_turn_ex(dir, mode);
      break;
    }

    case C5_CMD_SET_FL:
      if (plen >= 1u) {
        frontlight_set_pct(pl[0]);
        bookmark_save_psram();
      }
      break;

    case C5_CMD_STATUS:
      sensors_update_battery_and_rtc();
      uart_rts_ready_low();
      c5_send_rsp(C5_RSP_ACK, cmd, seq);
      uart_tx_byte((uint8_t)(g_vbat_mv >> 8));
      uart_tx_byte((uint8_t)(g_vbat_mv & 0xFFu));
      uart_tx_byte(g_vbat_soc);
      uart_tx_byte(g_epd_ctrl);
      uart_tx_byte(g_fl_pct);
      uart_tx_byte(g_fl_warm_pct);
      uart_tx_byte(g_fast_streak);
      uart_tx_byte(g_reset_cause);
      uart_tx_flush();
      return 1;

    case C5_CMD_PREPARE_OFF:
      /* Reclaim U_FL_MUX (PCAL P0_6=0), flush ACK, then cut U_WIFI_SW TPS22919DCKR (PCAL P0_3=0 -> 0.1 uA,
       * automatically masking PCAL INT_MASK1=0x80 & gating RX8130CE FOUT=0xC0 OFF!) */
      g_wifi_sync_active = false;
      frontlight_apply_dual(g_fl_pct, 0u, 0u);
      uart_rts_ready_low();
      c5_send_rsp(C5_RSP_ACK, cmd, seq);
      uart_tx_flush();
      delay_cycles(96u);
      (void)pcal_set_out0((uint8_t)(g_pcal_out0 & (uint8_t)~(PCAL_P0_FL_MUX_SEL | PCAL_P0_WIFI_EN)));
      g_input_flags |= IFLG_C5_HAS_SEQ;
      g_c5_last_cmd  = cmd;
      g_c5_last_seq  = seq;
      return 1;

    default:
      rsp = C5_RSP_NAK;
      break;
  }

  if (rsp == C5_RSP_ACK) {
    g_input_flags |= IFLG_C5_HAS_SEQ;
    g_c5_last_cmd  = cmd;
    g_c5_last_seq  = seq;
  }
  uart_rts_ready_low();
  c5_send_rsp(rsp, cmd, seq);
  return 1;
}

// -----------------------------------------------------------------------------
// Rev K K2 + K5 + K6 + Round-8d Zero-AXC-Drain / Zero-Float Deep-Sleep Entry & PCAL6416A Latched Async Wake!
//   - Always keeps PCAL_REG_PULL_EN1 (0x47) = 0x0Fu permanently enabled (ZERO floating CMOS inputs!).
//   - Masks P1_3 (SD_CD_N) in INT_MASK1 (0x88 when Wi-Fi OFF, 0x08 when Wi-Fi ON) and switches P1_3
//     to internal 100 kOhm pull-DOWN (PULL_SEL1 = 0x07u -> 0.00 V, 0.00 uA in BOTH card & empty states!).
//   - When WIFI_PWR_EN == 0 (VDD_3V3_WIFI == 0 V):
//       * Masks PCAL6416A P1_7 + P1_3 (INT_MASK1 = 0x88) so A4 = 0 V (via 71 kOhm AXC PD) has 0.00 uA drain
//       * Disables RX8130CE FOUT (REG_EXT = 0xC0, FSEL=11 OFF -> 1.5 uA instead of 3.5 uA)
//       * Parks TT_UART_TX (uo_out[4] = 0 via uoFunc=0) & TT_UART_RTS_N (uo_out[6] = 0) right before
//         asserting TT_SLEEP_STROBE so 0.00 V sits across SN74AXC4T774 A1..A4 (saving ~180 uA!)
//   - When WIFI_PWR_EN == 1 (iTWT standby): masks only P1_3 (INT_MASK1 = 0x08) & keeps 32.768 kHz FOUT ON!
// -----------------------------------------------------------------------------
#define IO_CFG_PROD_RUN_VAL io_cfg_make_p5d(1u, 0x00u, 0u, (uint32_t)TTINK_HAS_QADC_ASSIST, 1u, 1u, 0u, 0u, 0u, 1u)
#define IO_CFG_PROD_SLP_TX0 io_cfg_make_p5d(0u, 0x00u, 0u, (uint32_t)TTINK_HAS_QADC_ASSIST, 1u, 1u, 0u, 0u, 0u, 1u)

static uint8_t enter_wfe_deep_sleep_and_wake(uint32_t hibernate_low_bat) {
  uint8_t saved_fl_pct = hibernate_low_bat ? 0u : g_fl_pct;

  /* 1. Put panel controller into < 1 uA deep sleep & persist Zbkc-CRC16 bookmark in PSRAM */
  epd_enter_deep_sleep();
  bookmark_save_psram();

  /* 2. Disarm WDT during user reading sleep, park frontlight DAC_PWM_CFG=0, hold RTS#=1 during I2C prep */
  WDT_CFG     = 0u;
  DAC_PWM_CFG = 0u;
  uart_rts_busy_high();

  /* 3. Cut TPS22919DCKR switched rails (PERIPH P0_0=0, SD P0_1=0, TOUCH P0_2=0), drive EPD_RST_N=0
   *    (P0_4=0) & TOUCH_RST_N=0 (P0_5=0 -> zero back-feed!), FL_MUX_SEL=0 (P0_6=0), FL_BOOST_EN=0 (P0_7=0);
   *    R2K8b-M1 + R1R8c-H1/R2K8c-M1: On normal idle sleep (!g_wifi_sync_active) OR low-battery hibernate,
   *    ALWAYS clear PCAL_P0_WIFI_EN = 0 (sleep_out = 0x00), mask INT_MASK1 = 0x88u (P1_7 + P1_3; or 0x08u
   *    when Wi-Fi stays ON), switch P1_3 to internal 100 kOhm pull-DOWN via PULL_SEL1 = 0x07u while keeping
   *    PULL_EN1 = 0x0Fu permanently enabled (0.00 uA in BOTH card & empty states, ZERO floating CMOS input!),
   *    gate RX8130CE FOUT OFF (0xC0), and park TT_UART_TX/RTS_N = 0 -> exact 210.30 uA standalone sleep
   *    even when ESP32-C5 is silent and NEVER sends C5_CMD_PREPARE_OFF! */
  uint8_t sleep_out = (hibernate_low_bat || !g_wifi_sync_active)
                      ? 0x00u
                      : (uint8_t)(g_pcal_out0 & PCAL_P0_WIFI_EN);
  const uint32_t wifi_off_sleep = ((sleep_out & PCAL_P0_WIFI_EN) == 0u);
  if (wifi_off_sleep) {
    g_wifi_sync_active = false;
    (void)pcal_set_out0(sleep_out);
    (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT, RX8130_EXT_FOUT_OFF);
    (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1,
                         (uint8_t)(PCAL_P1_C5_WAKE_N | PCAL_P1_SD_CD_N));
  } else {
    (void)pcal_set_out0(sleep_out);
    (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, PCAL_P1_SD_CD_N);
    (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT, RX8130_EXT_FOUT_32K);
  }
  /* R1R8c-H1 / R2K8c-M1: NEVER clear PULL_EN1[3]! Keep PULL_EN1 (0x47) = 0x0Fu permanently enabled
   * and switch P1_3 (SD_CD_N) to internal 100 kOhm pull-DOWN (PULL_SEL1 = 0x07u -> solidly 0.00 V,
   * 0.00 uA DC current in BOTH empty-slot and card-inserted states, ZERO floating CMOS input!). */
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_SEL1, 0x07u);

  /* 4. Clear stale PCAL6416A Port-1 latch before arming WFE_CFG = 0x88 -> 0x80 on ui_in[3] */
  uint8_t dummy_st = 0u, wake_in1 = 0xFFu;
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &dummy_st, 1u);
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &wake_in1, 1u);

#ifdef TTINK_COSIM_DIAG_PULSE
  /* Diagnostic-only < 0.40 us glitch-filter test pulse (omitted in normal production sleep entry, R8-LOW-02!) */
  uo_lo_set(UO_SLEEP_STROBE);
  __asm__ volatile("nop\nnop\nnop\nnop\nnop\nnop" ::: "memory");
  uo_lo_clr(UO_SLEEP_STROBE);
  delay_cycles(96u);
#endif

  uart_tx_flush();
  if (wifi_off_sleep) {
    /* Park TT_UART_TX (uo_out[4] = 0) & TT_UART_RTS_N (uo_out[6] = 0) -> 0.00 uA SN74AXC4T774 drain! */
    uo_lo_clr(UO_UART_TX_BIO);
    IO_CFG = IO_CFG_PROD_SLP_TX0;
    uart_rts_ready_low();
  }

  WFE_CFG = WFE_PIN_MASK(UI_WAKE_INT_N_BIT) | WFE_CLEAR_CAUSE;
  WFE_CFG = WFE_PIN_MASK(UI_WAKE_INT_N_BIT);

  /* 5. Assert TT_SLEEP_STROBE (uo_out[1] = 1) -> 1G17 (1.0 us RC) -> 1G74 latches Q# = TT_Y_OE = 0
   *    stopping Y_TT 48 MHz while CPU is parked in do_wfi(); upon PCAL6416A INT#=0 async CLR# wake,
   *    Y_TT restarts 48 MHz -> immediately drive uo_out[1] = 0, restore UART TX idle-HIGH, & discharge RC! */
  if ((bio_read_ui() & UI_WAKE_INT_N_BIT) != 0u) {
    uo_lo_set(UO_SLEEP_STROBE);
    do_wfi();
    uo_lo_clr(UO_SLEEP_STROBE);
    if (wifi_off_sleep) {
      IO_CFG = IO_CFG_PROD_RUN_VAL;
    }
    uart_rts_busy_high();
    delay_cycles(192u);
  } else if (wifi_off_sleep) {
    IO_CFG = IO_CFG_PROD_RUN_VAL;
    uart_rts_busy_high();
  }

  /* 6. Wake: clear WFE cause, read latched INT_STATUS1 (0x4D) + IN1 (0x01) -> releases INT# HIGH,
   *    then restore PULL_SEL1 = 0x0Fu (P1_3 internal 100 kOhm pull-UP, keeping PULL_EN1 = 0x0Fu),
   *    wait >= 15 us (>= 720 cycles @ 48 MHz, > 10 RC constants of 100 kOhm * 10 pF), flush IN1
   *    to clear any 0 -> 1 transition latched during pull-up recharge, and restore INT_MASK1 = 0x00u! */
  WFE_CFG = WFE_CLEAR_CAUSE;
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &g_last_wake_src, 1u);
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &wake_in1,        1u);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_SEL1,  0x0Fu);
  delay_cycles(768u);
  uint8_t p13_flush_in1 = 0u;
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &p13_flush_in1,   1u);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1,  0x00u);
  WDT_CFG = WDT_PROD_CFG;
  wdt_pet();
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 | PCAL_P0_PERIPH_EN | PCAL_P0_EPD_RST_N));
  delay_cycles(48000u);
  wdt_pet();

  (void)bookmark_load_psram();
  sensors_update_battery_and_rtc();

  /* Re-enable GT911 touch & frontlight ONLY if battery >= 3100 mV! */
  if (g_vbat_mv == 0u || g_vbat_mv >= VBAT_BROWNOUT_MV) {
    gt911_strap_0x5d_and_init();
    if (saved_fl_pct > 0u) {
      frontlight_set_pct(saved_fl_pct);
    }
  }
  uart_rts_ready_low();
  return wake_in1;
}

/* Enforce < 3100 mV low-battery guard: refuses high-current Wi-Fi/touch/FL, draws icon & hibernates */
static uint32_t enforce_low_battery_guard(uint8_t in_val) {
  uint32_t charging = ((in_val & PCAL_P1_CHG_STAT1_N) == 0u);
  if (g_vbat_mv == 0u || g_vbat_mv >= VBAT_BROWNOUT_MV || charging) {
    g_input_flags &= (uint8_t)~IFLG_LOWBAT_DRAWN;
    return 0u;
  }

  /* Shut down frontlight, Touch (with TOUCH_RST_N = 0!), microSD & Wi-Fi immediately */
  g_wifi_sync_active = false;
  DAC_PWM_CFG = 0u;
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 & (PCAL_P0_PERIPH_EN | PCAL_P0_EPD_RST_N)));

  if (!(g_input_flags & IFLG_LOWBAT_DRAWN)) {
    epd_render_low_battery_icon_psram(PSRAM_FB_NEXT);
    epd_refresh_mode(EPD_MODE_FULL, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
    g_input_flags |= IFLG_LOWBAT_DRAWN;
  }
  (void)enter_wfe_deep_sleep_and_wake(1u);
  return 1u;
}

// =============================================================================
// Main Production Lifecycle (TTInk-X4P Rev K Standalone Interactive E-Reader)
// =============================================================================
__attribute__((noinline, used))
static int reve_prod_main_body(void) {
  /* 1. Configure 1.000 Mbps UART0 (baudDiv=48 @ 48 MHz) & IO_CFG (bioHiEn=1 -> uo_out[6] RTS#!) */
  UART_CTRL = UART_BAUD_1MBPS_DIV | UART_CLR_OVERRUN;

  const uint32_t io_cfg_val = io_cfg_make_p5d(
    /*uoFunc=*/1u,                            /* uo_out[4] = HW UART_TX, uo_out[3:0] = BIO[3:0] */
    /*uioBioEn=*/0x00u,                       /* [R87-M1] strictly 0 on bootPort=00 */
    /*bioInSrc=*/0u,                          /* uiSync2[7:0] */
    /*adcFbEn=*/(uint32_t)TTINK_HAS_QADC_ASSIST, /* 0: BIO-10 drives uo_out[6] TT_UART_RTS_N! */
    /*dacPwmEn=*/1u,                          /* uo_out[7] direct digital FL_COOL_PWM -> U_FL_MUX */
    /*bio9En=*/1u,                            /* uo_out[5] = TT_SPI_DEV_SEL (0=EPD, 1=microSD) */
    /*uioIrqEn=*/0u,
    /*uioWakeEn=*/0u,
    /*edgeSrcUio=*/0u,                        /* [R87-M2] */
    /*bioHiEn=*/1u                            /* Rev K K6: route BIO-10 -> uo_out[6] TT_UART_RTS_N! */
  );

  uint32_t diag0 = csr_read_7c0();
  g_reset_cause  = (uint8_t)(diag0 & 0x03u);
  if (diag0 != 0u) {
    WDT_CFG = 0u;
    csr_write_7c0(diag0);
  }

  bio_set_mask(0xFFu);
  bio_write(UO_EPD_DC_N); /* uo_out[1]=TT_SLEEP_STROBE=0!, uo_out[5]=0 (EPD), uo_out[6]=RTS#=0 */
  IO_CFG      = io_cfg_val;
  DAC_PWM_CFG = 0u;
  WFE_CFG     = WFE_CLEAR_CAUSE;

  /* Single-shot cold-boot BIST of SN74AUP1G17 1.0 us RC glitch filter (< 0.40 us pulse rejected;
   * normal sleep entries in enter_wfe_deep_sleep_and_wake() emit ZERO diagnostic pulses, R8-LOW-02!) */
  uo_lo_set(UO_SLEEP_STROBE);
  __asm__ volatile("nop\nnop\nnop\nnop\nnop\nnop" ::: "memory");
  uo_lo_clr(UO_SLEEP_STROBE);
  delay_cycles(96u);

  g_temp_c            = 25;
  g_last_refresh_temp = 25;
  g_btn_raw_prev      = PCAL_P1_BTN_MASK;
  g_btn_stable        = PCAL_P1_BTN_MASK;
  g_wifi_sync_active  = false;

  /* 2. Init single NXP PCAL6416AHF,128 (0x20) Agile I/O registers + 4x active-HIGH TPS22919DCKR */
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_POL0,      0x00u);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_POL1,      0x00u);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_SEL1, 0x0Fu);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_EN1,  0x0Fu);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN_LATCH1, 0xFFu);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK0, 0xFFu);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, 0x00u);
  uint8_t init_out = (uint8_t)(PCAL_P0_PERIPH_EN | PCAL_P0_WIFI_EN | PCAL_P0_EPD_RST_N);
  (void)pcal_set_out0(init_out);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_CFG0, 0x00u);
  (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_CFG1, 0xFFu);

  uint8_t boot_int_st = 0u, boot_in = 0xFFu;
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &boot_int_st, 1u);
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &boot_in,     1u);

  /* 3. Emit mandatory 0xAA boot-ready byte early (< 5 ms after reset release!) @ 1.000 Mbps */
  uart_tx_byte(C5_BOOT_READY_BYTE);
  uart_tx_flush();
  WDT_CFG = WDT_PROD_CFG;

  /* 4. Init Epson RX8130CE B6 (0x32: CHGEN=0, FSEL=00 32.768 kHz FOUT for C5), upload 80B CW2017 BATINFO */
  (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL1, 0x00u);
  (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT,   0x00u);
  (void)rx8130ce_set_minute_alarm(0u, 0u, 0u);
  (void)cw2017_init_hvlipo();
  sensors_update_battery_and_rtc();

  /* 5. Restore retained PSRAM bookmark if valid, detect single attached EPD controller & init */
  (void)bookmark_load_psram();

  spi_dev_select_epd();
  uint32_t qsaved = qspi_enter_realtime();
  qspi_wait_idle();
  epd_hw_reset();
  g_epd_ctrl = epd_detect_controller_once();
  qspi_exit_realtime(qsaved);
  epd_init_detected_panel(g_epd_ctrl);

  /* Boot low-battery guard (< 3100 mV refuses high-current Touch/Wi-Fi/FL turn-on!) */
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1, &boot_in, 1u);
  if (!enforce_low_battery_guard(boot_in)) {
    gt911_strap_0x5d_and_init();
    if (g_fl_pct > 0u) {
      frontlight_set_pct(g_fl_pct);
    }
  }
  bookmark_save_psram();

  /* 6. Real Production Interactive Reading Event Loop (hardware bio_cycle()-timed auto-sleep!) */
  uint32_t last_active_cyc = bio_cycle();
  for (;;) {
    wdt_pet();

    uint8_t in_val = 0xFFu;
    (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1, &in_val, 1u);
    if (enforce_low_battery_guard(in_val)) {
      last_active_cyc = bio_cycle();
      continue;
    }

    /* Service inbound 1.000 Mbps RTS#/CTS#-paced 0x8408 CRC-16 UART command */
    if (c5_service_uart_nonblocking() != 0) {
      last_active_cyc = bio_cycle();
      continue;
    }

    /* Service 2-sample hysteresis debounced physical buttons + short/long-press sleep */
    uint32_t bevt = buttons_poll_debounced(in_val);
    if (bevt == BTN_EVT_NEXT) {
      execute_page_turn(+1);
      last_active_cyc = bio_cycle();
      continue;
    }
    if (bevt == BTN_EVT_PREV) {
      execute_page_turn(-1);
      last_active_cyc = bio_cycle();
      continue;
    }
    if (bevt == BTN_EVT_SLEEP) {
      uint8_t wake_in = enter_wfe_deep_sleep_and_wake(0u);
      g_btn_raw_prev = PCAL_P1_BTN_MASK;
      g_btn_stable   = PCAL_P1_BTN_MASK;
      if (!enforce_low_battery_guard(wake_in)) {
        if ((wake_in & PCAL_P1_BTN_DN_N) == 0u) {
          execute_page_turn(+1);
        } else if ((wake_in & PCAL_P1_BTN_UP_N) == 0u) {
          execute_page_turn(-1);
        }
      }
      last_active_cyc = bio_cycle();
      continue;
    }

    /* Service GT911 gestures via 1-cycle ui_in[2] TOUCH_INT poll! */
    uint32_t gevt = gt911_poll_gesture();
    if (gevt != GESTURE_NONE) {
      if (gevt == GESTURE_NEXT_PAGE) {
        execute_page_turn(+1);
      } else if (gevt == GESTURE_PREV_PAGE) {
        execute_page_turn(-1);
      } else if (gevt == GESTURE_CENTER_TAP || gevt == GESTURE_HOME_TAP) {
        epd_refresh_mode(EPD_MODE_HALF, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
        bookmark_save_psram();
      } else if (gevt == GESTURE_HOME_LONG) {
        (void)enter_wfe_deep_sleep_and_wake(0u);
      } else if (gevt == GESTURE_FL_DRAG) {
        bookmark_save_psram();
      }
      last_active_cyc = bio_cycle();
      continue;
    }

    /* Hardware cycle-timed idle auto-sleep (30.0 s = 1,440,000,000 bio_cycle() ticks @ 48 MHz!) */
    if ((uint32_t)(bio_cycle() - last_active_cyc) >= IDLE_SLEEP_CYCLES) {
      uint8_t wake_in = enter_wfe_deep_sleep_and_wake(0u);
      if (!enforce_low_battery_guard(wake_in)) {
        if ((wake_in & PCAL_P1_BTN_DN_N) == 0u) {
          execute_page_turn(+1);
        } else if ((wake_in & PCAL_P1_BTN_UP_N) == 0u) {
          execute_page_turn(-1);
        }
      }
      last_active_cyc = bio_cycle();
    }
  }
}

/* Scrub unused D-TCM stack gap [_ebss, sp=0x20000200) before main frame allocation
 * so 4-state foundry RM_IHPSG13_1P_256x32 SRAM never drives X onto QSPI pads during backup! */
__attribute__((naked))
int main(void) {
  __asm__ volatile(
    "la   t0, _ebss\n\t"
    "addi t0, t0, 3\n\t"
    "andi t0, t0, -4\n\t"
    "1:\n\t"
    "bgeu t0, sp, 2f\n\t"
    "sw   zero, 0(t0)\n\t"
    "addi t0, t0, 4\n\t"
    "j    1b\n\t"
    "2:\n\t"
    "j    reve_prod_main_body\n\t"
  );
}
