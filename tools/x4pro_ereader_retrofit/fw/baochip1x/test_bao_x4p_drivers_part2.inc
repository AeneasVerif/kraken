static void test_02_epd_all_three_controllers_and_arbiter(void) {
    static uint8_t fb_new[BAO_EPD_PLANE_BYTES];
    static uint8_t fb_old[BAO_EPD_PLANE_BYTES];
    memset(fb_new, 0xAAu, sizeof(fb_new));
    memset(fb_old, 0x55u, sizeof(fb_old));
    fb_new[0] = 0x12u; /* Top row marker */
    fb_new[BAO_EPD_PLANE_BYTES - 1u] = 0x34u; /* Bottom row marker */

    /* --- Case A: SSD1677 standalone Rev E (ZERO PF5/PA5/PA6 contention!) --- */
    hw_reset_all();
    g_hw.epd_sim_type = BAO_EPD_CTRL_SSD1677;
    mock_set_ext_pin(PIN_EPD_BUSY, false); /* SSD1677 idle LOW */

    bao_epd_ctx_t epd;
    CHECK(bao_epd_init(&epd, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK, "SSD1677 init");
    CHECK(epd.controller == BAO_EPD_CTRL_SSD1677, "Detected SSD1677");
    CHECK(epd.busy_pol == BAO_EPD_BUSY_SSD_IDLE_LOW, "SSD1677 SsdIdleLow polarity");
    CHECK(g_hw.rev_e_pin_contention_violations == 0u, "Zero PF5/PA5/PA6 contention on EPD init");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_full(&epd, fb_new, true) == BAO_OK, "SSD1677 full refresh");
    int idx24 = -1, idx22 = -1, idx20 = -1;
    CHECK(epd_log_has_cmd(0x24u, &idx24) && g_hw.epd_log[idx24].data_len == 48000u, "SSD1677 0x24 48KB");
    CHECK(epd_log_has_cmd(0x22u, &idx22) && g_hw.epd_log[idx22].first_bytes[0] == 0xF7u, "SSD1677 0x22=0xF7");
    CHECK(epd_log_has_cmd(0x20u, &idx20) && idx20 > idx22, "SSD1677 0x20 activation");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_fast(&epd, fb_new, fb_old, 0u, 0u, 800u, 480u) == BAO_OK, "SSD1677 fast");
    CHECK(epd_log_has_cmd(0x22u, &idx22) && g_hw.epd_log[idx22].first_bytes[0] == 0xFCu, "SSD1677 fast 0xFC");

    /* R3-HIGH-02: OOB partial window MUST be rejected cleanly without uint16_t wraparound! */
    CHECK(bao_epd_refresh_fast(&epd, fb_new, fb_old, 700u, 400u, 200u, 100u) == BAO_ERR_INVAL,
          "R3-HIGH-02: Reject OOB EPD partial refresh window");

    /* R3-HIGH-02: Stuck BUSY with timeout_ms=0 clamps to 5000 ms, pets WDT, & returns TIMEOUT! */
    mock_set_ext_pin(PIN_EPD_BUSY, true); /* Stuck busy on SSD1677 */
    uint32_t wdt_pets_before = g_hw.wdt_intclr_count;
    CHECK(bao_epd_wait_busy(&epd, 0u) == BAO_ERR_TIMEOUT,
          "R3-HIGH-02: timeout_ms=0 clamps to bounded 5000 ms timeout");
    CHECK(g_hw.wdt_intclr_count >= wdt_pets_before + 9u,
          "R3-HIGH-02: WDT petted periodically during multi-second EPD busy wait");
    mock_set_ext_pin(PIN_EPD_BUSY, false);

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_grayscale(&epd, fb_new, fb_old, false) == BAO_OK, "SSD1677 grayscale");
    int idx32 = -1;
    CHECK(epd_log_has_cmd(0x32u, &idx32) && g_hw.epd_log[idx32].data_len == 105u, "SSD1677 105B LUT");
    CHECK(bao_epd_deep_sleep(&epd) == BAO_OK, "SSD1677 deep sleep");
    CHECK(bao_epd_arbiter_release(&epd) == BAO_OK, "Standalone EPD bus park");
    uint32_t epd_pc_out_mask = (1u << 0) | (1u << 1) | (1u << 3) | (1u << 4) | (1u << 14);
    uint32_t epd_pc_all_mask = epd_pc_out_mask | (1u << 2) | (1u << 15);
    CHECK((g_hw.gpio_out[BAO_PORT_C] & epd_pc_out_mask) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & epd_pc_all_mask) == 0u,
          "R1-M01: EPD_CS_N & SPIM2 pins parked LOW (0 V) with GPIOPU=0 on arbiter release!");
    CHECK(g_hw.rev_e_pin_contention_violations == 0u, "Zero PF5/PA5/PA6 contention on EPD release");

    /* --- Case B: UC8179 (VER = 00 00 01 FF FF, FLG = 0x13) --- */
    hw_reset_all();
    g_hw.epd_sim_type = BAO_EPD_CTRL_UC8179;
    g_hw.epd_sim_flg  = 0x13u;
    uint8_t ver_8179[5] = { 0x00u, 0x00u, 0x01u, 0xFFu, 0xFFu };
    memcpy(g_hw.epd_sim_ver, ver_8179, 5u);
    mock_set_ext_pin(PIN_EPD_BUSY, true); /* UC81xx idle HIGH */

    CHECK(bao_epd_init(&epd, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK, "UC8179 init");
    CHECK(epd.controller == BAO_EPD_CTRL_UC8179 && epd.detect.lut_ver == 0x01u, "Detected UC8179");
    CHECK(epd.busy_pol == BAO_EPD_BUSY_UC_IDLE_HIGH, "UC8179 UcIdleHigh polarity");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_full(&epd, fb_new, false) == BAO_OK, "UC8179 full");
    int idx13 = -1, idx50 = -1, idx12 = -1;
    CHECK(epd_log_has_cmd(0x13u, &idx13) && g_hw.epd_log[idx13].data_len == 60000u, "UC8179 DTM2 60KB");
    CHECK(g_hw.epd_log[idx13].last_bytes[3] == 0xFFu, "UC8179 trailing 120 pad rows 0xFF");
    CHECK(epd_log_has_cmd(0x50u, &idx50) && g_hw.epd_log[idx50].data_len == 2u, "UC8179 2-byte CDI");
    CHECK(epd_log_has_cmd(0x12u, &idx12), "UC8179 DRF");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_fast(&epd, fb_new, fb_old, 0u, 0u, 800u, 480u) == BAO_OK, "UC8179 fast");
    int idx91 = -1, idx92 = -1;
    CHECK(epd_log_has_cmd(0x91u, &idx91) && epd_log_has_cmd(0x92u, &idx92), "UC8179 PTIN/PTOUT");
    CHECK(bao_epd_refresh_grayscale(&epd, fb_new, fb_old, true) == BAO_OK, "UC8179 gray");

    /* --- Case C: UC8279 (VER = 00 00 68 FF FF, post-PON PSR, 1B CDI, +120 offset, mandatory PTL) --- */
    hw_reset_all();
    g_hw.epd_sim_type = BAO_EPD_CTRL_UC8279;
    g_hw.epd_sim_flg  = 0x13u;
    uint8_t ver_8279[5] = { 0x00u, 0x00u, 0x68u, 0xFFu, 0xFFu };
    memcpy(g_hw.epd_sim_ver, ver_8279, 5u);
    mock_set_ext_pin(PIN_EPD_BUSY, true);

    CHECK(bao_epd_init(&epd, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK, "UC8279 init");
    CHECK(epd.controller == BAO_EPD_CTRL_UC8279 && epd.detect.lut_ver == 0x68u, "Detected UC8279");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_fast(&epd, fb_new, fb_old, 16u, 20u, 200u, 100u) == BAO_OK, "UC8279 fast");
    int idx04 = -1, idx00 = -1, idx90 = -1;
    CHECK(epd_log_has_cmd(0x50u, &idx50) && g_hw.epd_log[idx50].data_len == 1u &&
          g_hw.epd_log[idx50].first_bytes[0] == 0xD7u, "UC8279 1-byte CDI=0xD7");
    CHECK(epd_log_has_cmd(0x04u, &idx04), "UC8279 PON");
    CHECK(epd_log_has_cmd(0x00u, &idx00) && idx00 > idx04, "UC8279 post-PON PSR rewrite!");
    CHECK(epd_log_has_cmd(0x12u, &idx12) && idx00 < idx12, "UC8279 PSR before DRF!");
    CHECK(epd_log_has_cmd(0x90u, &idx90), "UC8279 mandatory PTL 0x90");
    /* Verify +120 gate offset in PTL Y coordinates: yStart = 120+20 = 140 (0x008C), yEnd = 120+119 = 239 (0x00EF) */
    uint16_t ptl_ys = (uint16_t)(((uint16_t)g_hw.epd_log[idx90].first_bytes[4] << 8) |
                                 (uint16_t)g_hw.epd_log[idx90].first_bytes[5]);
    uint16_t ptl_ye = (uint16_t)(((uint16_t)g_hw.epd_log[idx90].first_bytes[6] << 8) |
                                 (uint16_t)g_hw.epd_log[idx90].first_bytes[7]);
    CHECK(ptl_ys == 140u && ptl_ye == 239u, "UC8279 PTL +120 gate offset exact");
    CHECK(epd_log_has_cmd(0x13u, &idx13) && g_hw.epd_log[idx13].data_len == 60000u &&
          g_hw.epd_log[idx13].first_bytes[0] == 0xFFu && g_hw.epd_log[idx13].last_bytes[3] == 0x34u,
          "UC8279 120 leading pad + 480 forward rows");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_grayscale(&epd, fb_new, fb_old, false) == BAO_OK, "UC8279 gray AA");
    int idx20lut = -1, idx11 = -1;
    CHECK(epd_log_has_cmd(0x20u, &idx20lut) && g_hw.epd_log[idx20lut].data_len == 49u, "UC8279 49B AA LUT");
    CHECK(epd_log_has_cmd(0x11u, &idx11), "UC8279 0x11 DSP");

    /* --- Case D: Blank-VER UC8279d RMTP (0xA2) fallback + BOE 0x40 / QY 0x02 dispatch --- */
    hw_reset_all();
    g_hw.epd_sim_type = BAO_EPD_CTRL_UC8279;
    g_hw.epd_sim_flg  = 0x13u;
    memset(g_hw.epd_sim_ver, 0xFFu, 5u);
    g_hw.epd_sim_rmtp[0] = 0xA5u; /* MTP refresh key */
    bao_epd_detect_info_t dinfo;
    CHECK(bao_epd_detect_controller(&dinfo) == BAO_OK, "RMTP fallback probe");
    CHECK(dinfo.controller == BAO_EPD_CTRL_UC8279 && dinfo.used_rmtp_fallback, "RMTP fallback -> UC8279");

    uint8_t ver_boe40[5] = { 0x00u, 0x00u, 0x40u, 0xFFu, 0xFFu };
    memcpy(g_hw.epd_sim_ver, ver_boe40, 5u);
    CHECK(bao_epd_detect_controller(&dinfo) == BAO_OK && dinfo.controller == BAO_EPD_CTRL_UC8179,
          "VER[2]=0x40 BOE -> UC8179");
    uint8_t ver_qy02[5] = { 0x00u, 0x00u, 0x02u, 0xFFu, 0xFFu };
    memcpy(g_hw.epd_sim_ver, ver_qy02, 5u);
    CHECK(bao_epd_detect_controller(&dinfo) == BAO_OK && dinfo.controller == BAO_EPD_CTRL_UC8279,
          "VER[2]=0x02 QY -> UC8279");

    CHECK(g_hw.spi_eot_evt_violations == 0u, "Zero SPIM2 EOT evt=1 violations");
    CHECK(g_hw.spi_clk_violations == 0u, "Zero SPIM2 >25MHz violations");
    CHECK(g_hw.tamper_violations == 0u, "Zero tamper violations");

    g_tests_passed++;
    printf("  [PASS] test_02_epd_all_three_controllers_and_arbiter\n");
}

static void test_03_i2c0_gt911_cw2017_bm8563_rtc(void) {
    hw_reset_all();
    CHECK(bao_i2c0_init(BAO_I2C0_SPEED_HZ) == BAO_OK, "I2C0 init");

    /* Prepare valid GT911 config table (sum(0x8047..0x80FF) mod 256 == 0, initial sw1=0x01 falling edge) */
    g_hw.gt_cfg[0] = 0x41u;
    g_hw.gt_cfg[0x804Du - 0x8047u] = 0x05u; /* bits [1:0]=0x01 (edge) */
    uint8_t sum = 0u;
    for (int i = 0; i < 184; ++i) sum = (uint8_t)(sum + g_hw.gt_cfg[i]);
    g_hw.gt_cfg[184] = (uint8_t)(0u - sum);

    /* Confirm NACK when unpowered */
    CHECK(!bao_i2c0_probe(BAO_GT911_ADDR_DEFAULT), "GT911 NACKs when PB0 OFF");

    /* Init GT911 (straps 0x5D on PB0=0, PA0/PA1 dance) */
    bao_gt911_ctx_t gt;
    CHECK(bao_gt911_init(&gt) == BAO_OK, "GT911 init 0x5D");
    CHECK(gt.addr7 == 0x5Du && strcmp(gt.product_id, "911") == 0, "GT911 ID 911 @ 0x5D");

    /* Test fallback to alt address 0x14 */
    g_hw.gt_force_alt_addr_only = true;
    CHECK(bao_gt911_init(&gt) == BAO_OK && gt.addr7 == 0x14u, "GT911 fallback strap -> 0x14");

    /* Test coordinate transform (swapXY=true, flipY=true) + Home key long-press */
    g_hw.gt_status = 0x91u; /* ready=1, HaveKey=1 (0x10), count=1 */
    uint16_t raw_x = 100u, raw_y = 650u, sz = 42u;
    g_hw.gt_coords[0] = (uint8_t)(raw_x & 0xFFu); g_hw.gt_coords[1] = (uint8_t)(raw_x >> 8);
    g_hw.gt_coords[2] = (uint8_t)(raw_y & 0xFFu); g_hw.gt_coords[3] = (uint8_t)(raw_y >> 8);
    g_hw.gt_coords[4] = (uint8_t)(sz & 0xFFu);    g_hw.gt_coords[5] = (uint8_t)(sz >> 8);

    bao_touch_snapshot_t snap;
    CHECK(bao_gt911_poll(&gt, &snap) == BAO_OK, "GT911 poll");
    CHECK(snap.count == 1u && snap.points[0].x == 650u && snap.points[0].y == 379u,
          "GT911 swapXY=true, flipY=true (100,650)->(650,379)");
    CHECK(snap.home_down && g_hw.gt_status == 0u && g_hw.gt_clear_writes >= 2u, "GT911 status clear");

    /* Advance 700 ms with NO new frame (status=0x00) -> returns BAO_TOUCH_NO_NEW_FRAME & fires motionless Home long-press! */
    bao_mock_delay_ms(BAO_GT911_HOME_LONG_MS);
    CHECK(bao_gt911_poll(&gt, &snap) == BAO_TOUCH_NO_NEW_FRAME, "R1-M16: GT911 motionless poll returns BAO_TOUCH_NO_NEW_FRAME");
    CHECK(snap.home_long_press_event && !snap.buffer_ready, "GT911 700ms Home long-press before ready gate");

    /* Release then test short Home key tap (<700 ms) */
    g_hw.gt_status = 0x80u; /* ready=1, HaveKey=0 */
    CHECK(bao_gt911_poll(&gt, &snap) == BAO_OK && !snap.home_tap_event, "Release after long-press");
    g_hw.gt_status = 0x90u; /* Press */
    CHECK(bao_gt911_poll(&gt, &snap) == BAO_OK && snap.home_down, "Home short press down");
    bao_mock_delay_ms(120u);
    g_hw.gt_status = 0x80u; /* Release at 120 ms */
    CHECK(bao_gt911_poll(&gt, &snap) == BAO_OK && snap.home_tap_event, "Home short tap fires");

    /* Test FREEINK_GT911_INT_WAKE patch + checksum */
    CHECK(bao_gt911_configure_int_wake(&gt) == BAO_OK, "GT911 INT_WAKE config");
    CHECK((g_hw.gt_cfg[0x804Du - 0x8047u] & 0x03u) == 0x02u, "0x804D[1:0] == 0x02 low-level hold");
    uint8_t chk_all = 0u;
    for (int i = 0; i < 185; ++i) chk_all = (uint8_t)(chk_all + g_hw.gt_cfg[i]);
    CHECK(chk_all == 0u, "GT911 updated 185-byte checksum == 0");
    CHECK((g_hw.intcr[BAO_INTCR_TOUCH_INT_N] & BAO_INTCR_INTEN) != 0u, "INTCR3 armed");

    /* Test CW2017 80B OEM BATINFO upload + soft-reset + VCELL math + BQ25185 STAT1#/STAT2# */
    g_hw.cw_regs[0x00u] = 0xA0u; /* Startup before reset */
    g_hw.cw_regs[0x02u] = (12800u >> 8) & 0x3Fu; /* raw14 = 12800 -> (12800*5+8)>>4 = 4000 mV */
    g_hw.cw_regs[0x03u] = (12800u & 0xFFu);
    g_hw.cw_regs[0x0Bu] = 0x00u; /* UPDATE_FLAG clear */
    mock_set_ext_pin(PIN_CHG_STAT1_N, false); /* BQ25185 STAT1#=LOW, STAT2#=HIGH -> Charging! */
    mock_set_ext_pin(PIN_CHG_STAT2_N, true);

    bool uploaded = false;
    CHECK(bao_cw2017_init(&uploaded) == BAO_OK && uploaded, "CW2017 uploaded 80B OEM BATINFO");
    CHECK(memcmp(&g_hw.cw_regs[0x10u], BAO_CW2017_OEM_BATINFO, 80u) == 0, "CW2017 80B verbatim match");
    CHECK(g_hw.cw_reset_seq[0] == 0xF0u && g_hw.cw_reset_seq[1] == 0x30u && g_hw.cw_reset_seq[2] == 0x00u,
          "CW2017 0xF0->0x30->0x00 soft-reset");
    CHECK((g_hw.gpio_pu[BAO_PORT_F] & (1u << 4)) == 0u, "PF4 CHG_STAT1_N pull-up disabled");
    CHECK((g_hw.gpio_pu[BAO_PORT_A] & (1u << 5)) == 0u, "PA5 CHG_STAT2_N pull-up disabled");

    bao_battery_status_t batt;
    CHECK(bao_cw2017_read(&batt) == BAO_OK, "CW2017 read");
    CHECK(batt.vcell_mv == 4000u && batt.soc_pct == 84u && batt.charging &&
          batt.chg_state == BAO_CHG_STATE_CHARGING, "CW2017 4000mV / 84% / BQ25185 charging");
    CHECK(bao_cw2017_raw14_to_mv(13920u) == BAO_BAT_FULL_MV &&
          bao_cw2017_raw14_to_mv(13440u) == 4200u &&
          bao_cw2017_raw14_to_mv(12160u) == BAO_BAT_NOMINAL_MV &&
          bao_cw2017_raw14_to_mv(11841u) == 3700u,
          "CW2017 VCELL rounding formula exact (incl. TW 236257 3800mV nom / 4350mV HV-LiPo)");

    /* Rev G P14: External PCF8563BS/BM8563 (0x51) dropped on Board 1; assert pure BCD helpers,
     * zero I2C0 probes to 0x51, and full Baochip-1x internal 32.768 kHz AO-RTC on Y2! */
    CHECK(BAO_BOARD_HAS_EXT_PCF8563 == 0u && BAO_BOARD_WIFI_PWR_ACTIVE_HIGH == 1u,
          "Rev G board flags: internal AO-RTC (no ext PCF8563) + active-HIGH PB15 TPS22919DCKR");
    for (uint8_t d = 0u; d < 100u; ++d) {
        CHECK(bao_bcd_to_dec(bao_dec_to_bcd(d)) == d, "Pure BCD <-> DEC bijection over 0..99");
    }
    bao_datetime_t dt_dummy;
    bool vl_dummy = false;
    bao_datetime_t dt_set = { 2026u, 12u, 16u, 3u, 19u, 35u, 42u };
    CHECK(bao_bm8563_init() == BAO_ERR_UNSUPPORTED &&
          bao_bm8563_get_time(&dt_dummy, &vl_dummy) == BAO_ERR_UNSUPPORTED &&
          bao_bm8563_set_time(&dt_set) == BAO_ERR_UNSUPPORTED &&
          g_hw.i2c_0x51_probes == 0u,
          "Rev G P14: Legacy BM8563 APIs fail cleanly without probing dropped 0x51 on I2C0");

    bao_int_rtc_init_32k_xtal();
    bao_int_rtc_set_epoch(1797276942u);
    bao_int_rtc_set_alarm(1797277000u);
    CHECK(g_hw.aon_clk32k_sel == 1u && g_hw.aon_clk1hz_fd == 0x3FFFu && g_hw.rtc_cr == 1u,
          "Rev G P14: Internal 32.768 kHz AO-RTC (Y2, AO_CLK32K_SEL=1, FD=0x3FFF, CR=1)");
    CHECK(bao_int_rtc_get_epoch() == 1797276942u && g_hw.rtc_mr == 1797277000u &&
          g_hw.rtc_imsc == 1u, "Internal AO-RTC epoch + alarm match + IMSC armed");
    bao_int_rtc_clear_alarm();
    CHECK(g_hw.rtc_imsc == 0u, "Internal AO-RTC alarm cleared cleanly");

    CHECK(g_hw.tamper_violations == 0u, "Zero tamper violations");
    g_tests_passed++;
    printf("  [PASS] test_03_i2c0_gt911_cw2017_bm8563_rtc\n");
}

static void test_04_sd_spi_retry_pad_float_and_bio_core3_dma(void) {
    hw_reset_all();
    g_hw.sd_sectors[0][510] = 0x55u;
    g_hw.sd_sectors[0][511] = 0xAAu;
    g_hw.sd_fail_first_n_mounts = 2u; /* Fail attempts 1 & 2, succeed on attempt 3! */

    /* R1R8b-H1: Hirose DM3NW-SF-PEJ Normally-Closed (NC) switch: 0 = empty slot, 1 = card inserted */
    bao_sd_ctx_t sd;
    mock_set_ext_pin(PIN_SD_CD_N, false); /* Empty slot (NC switch closed to GND -> LOW) */
    CHECK(!bao_sd_card_inserted(), "NC SD_CD=0 reports empty slot (card absent)");
    CHECK(bao_sd_mount(&sd) == BAO_ERR_NO_CARD, "Empty slot (SD_CD=0) returns BAO_ERR_NO_CARD");
    CHECK(!sd.mounted && mock_gpio_pin_level(PIN_SD_PWR_EN) == 0u && g_hw.sd_pwr_cycles == 0u,
          "Empty slot leaves SD_PWR_EN OFF with 0 power cycles");

    mock_set_ext_pin(PIN_SD_CD_N, true); /* Card inserted (NC switch open -> pulled HIGH) */
    CHECK(bao_sd_card_inserted(), "NC SD_CD=1 reports card inserted");
    CHECK(bao_sd_mount(&sd) == BAO_OK, "SD mount succeeds on attempt 3");
    CHECK(sd.mounted && sd.is_sdhc && sd.mount_attempts_used == 3u, "SD 4-attempt retry + SDHC");
    CHECK(g_hw.sd_pwr_cycles == 3u, "3 OEM 80ms/120ms power cycles");
    CHECK(sd.sector0_sig[0] == 0x55u && sd.sector0_sig[1] == 0xAAu, "CMD17 sector-0 verified");
    CHECK(mock_gpio_pin_level(PIN_SD_PWR_EN) == 1u &&
          (g_hw.gpio_pu[BAO_PORT_C] & (1u << 9)) == 0u,
          "Rev K K5: PC9 SD_PWR_EN held active-HIGH (1, PU=0) while mounted");
    CHECK(g_hw.sdio_access_violations == 0u, "Zero accesses to broken UDMA_SDIO");

    /* Sector write + readback */
    uint8_t wr[512], rd[512];
    for (int i = 0; i < 512; ++i) wr[i] = (uint8_t)((i * 37 + 11) & 0xFF);
    CHECK(bao_sd_write_sectors(&sd, 5u, 1u, wr) == BAO_OK, "SD CMD24 write");
    CHECK(bao_sd_read_sectors(&sd, 5u, 1u, rd) == BAO_OK, "SD CMD17 read");
    CHECK(memcmp(wr, rd, 512u) == 0, "SD 512B write/read exact");

    /* Shutdown & anti-backfeed pad float */
    CHECK(bao_sd_shutdown(&sd) == BAO_OK, "SD shutdown");
    CHECK(mock_gpio_pin_level(PIN_SD_PWR_EN) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & (1u << 9)) == 0u,
          "Rev K K5: PC9 SD_PWR_EN driven LOW (0 = TPS22919DCKR OFF, PU=0)");
    uint32_t sd_mask = (1u << 7) | (1u << 8) | (1u << 11) | (1u << 12);
    CHECK((g_hw.gpio_oe[BAO_PORT_C] & sd_mask) == 0u, "SD pins INPUT on shutdown");
    CHECK((g_hw.gpio_pu[BAO_PORT_C] & sd_mask) == 0u, "SD pins pull-up DISABLED (no backfeed!)");

    /* Real RV32I+BIO Core 3 (mach_3) 700 MHz Mem2Mem DMA copy + R3-HIGH-01 filter & E15 ebreak park! */
    CHECK(bao_bio_dma_init() == BAO_OK, "BIO Core 3 DMA init + IMEM verify");
    CHECK((g_hw.bio_config & BAO_BIO_CFG_DISABLE_FILTER_MEM) == 0u &&
          g_hw.bio_mem_gutter == BAO_IFRAM0_BASE &&
          g_hw.bio_peri_gutter == BAO_IFRAM0_BASE,
          "R3-HIGH-01: BAO_BIO_CONFIG[7]=0 + memGutter=periGutter=0x5000_0000 programmed!");
    CHECK(g_hw.bio_ebreak_parks[BAO_BIO_DMA_CORE_ID] >= 1u,
          "R3-HIGH-01: E15 ebreak park executed before Core 3 IMEM reload!");
    uint32_t src_addr = BAO_SRAM_BASE + 0x1000u;
    uint32_t dst_addr = BAO_IFRAM0_BASE + 0x8000u;
    for (uint32_t i = 0u; i < 256u; ++i) {
        uint32_t pat = 0xA5000000u ^ (i * 0x01010101u);
        memcpy(&g_hw.sram[0x1000u + i * 4u], &pat, 4u);
    }
    uint32_t flushes_before = g_hw.dcache_flush_count;
    CHECK(bao_bio_dma_memcpy(dst_addr, src_addr, 1024u) == BAO_OK, "BIO Core 3 1KB copy");
    CHECK(memcmp(&g_hw.ifram0[0x8000u], &g_hw.sram[0x1000u], 1024u) == 0, "BIO Core 3 data exact");
    CHECK((g_hw.dcache_flush_count - flushes_before) == 2u, "2x .word 0x500F D-cache flushes");

    /* Verify tamper/boot1 rejection in BIO Core 3 DMA */
    CHECK(bao_bio_dma_memcpy(0x5001F000u, src_addr, 64u) == BAO_ERR_TAMPER_ADDR, "BIO DMA rejects boot1 IFRAM0");
    CHECK(bao_bio_dma_memcpy(dst_addr, 0x40000000u, 64u) == BAO_ERR_TAMPER_ADDR, "BIO DMA rejects RRC");
    CHECK(bao_bio_dma_memcpy(0x60060000u, src_addr, 64u) == BAO_ERR_TAMPER_ADDR, "BIO DMA rejects RRAM write");

    CHECK(g_hw.spi_eot_evt_violations == 0u && g_hw.tamper_violations == 0u, "Clean errata ledger");
    g_tests_passed++;
    printf("  [PASS] test_04_sd_spi_retry_pad_float_and_bio_core3_dma\n");
}

static void make_cbw(uint8_t cbw[31], uint32_t tag, uint32_t data_len, uint8_t flags,
                     uint8_t opcode, uint32_t lba, uint16_t count) {
    memset(cbw, 0, 31u);
    cbw[0] = 0x55u; cbw[1] = 0x53u; cbw[2] = 0x42u; cbw[3] = 0x43u; /* 'USBC' */
    cbw[4] = (uint8_t)(tag & 0xFFu); cbw[5] = (uint8_t)(tag >> 8);
    cbw[6] = (uint8_t)(tag >> 16);   cbw[7] = (uint8_t)(tag >> 24);
    cbw[8]  = (uint8_t)(data_len & 0xFFu); cbw[9]  = (uint8_t)(data_len >> 8);
    cbw[10] = (uint8_t)(data_len >> 16);   cbw[11] = (uint8_t)(data_len >> 24);
    cbw[12] = flags;
    cbw[14] = 10u;
    cbw[15] = opcode;
    cbw[17] = (uint8_t)(lba >> 24); cbw[18] = (uint8_t)(lba >> 16);
    cbw[19] = (uint8_t)(lba >> 8);  cbw[20] = (uint8_t)(lba & 0xFFu);
    cbw[22] = (uint8_t)(count >> 8); cbw[23] = (uint8_t)(count & 0xFFu);
}

static int mock_usb_push_event(bao_usb_msc_ctx_t *usb, uint32_t *ev_i, uint8_t *ev_cyc,
                               uint32_t dw0, uint32_t dw1, uint32_t dw2, uint32_t dw3_no_cyc) {
    bao_udc_trb_t *ev = &usb->ifram->event_ring[*ev_i];
    ev->dw0 = dw0;
    ev->dw1 = dw1;
    ev->dw2 = dw2;
    ev->dw3 = dw3_no_cyc | (uint32_t)(*ev_cyc & 1u);
    (*ev_i)++;
    if (*ev_i >= BAO_UDC_EV_RING_LEN) {
        *ev_i = 0u;
        *ev_cyc ^= 1u;
    }
    return bao_udc_irq_handler(usb);
}

static int mock_usb_pump_xfer(bao_usb_msc_ctx_t *usb, uint32_t *ev_i, uint8_t *ev_cyc,
                              uint32_t pei, uint32_t rem_bytes) {
    uint32_t dw3 = (BAO_TRB_TYPE_EV_TRANSFER << BAO_TRB_TYPE_SHIFT) | ((pei & 0x1Fu) << 16);
    return mock_usb_push_event(usb, ev_i, ev_cyc, 0u, 0u, rem_bytes & 0x1FFFFu, dw3);
}

static void test_05_corigine_usb_udc_trb_ring_and_scsi_msc(void) {
    hw_reset_all();
    mock_set_ext_pin(PIN_SD_CD_N, true); /* Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted */
    g_hw.sd_sectors[0][510] = 0x55u;
    g_hw.sd_sectors[0][511] = 0xAAu;

    bao_sd_ctx_t sd;
    bao_blkdev_t blkdev;
    CHECK(bao_sd_mount(&sd) == BAO_OK, "SD mount for USB MSC");
    bao_sd_fill_blkdev(&sd, &blkdev);

    bao_usb_msc_ctx_t usb;
    CHECK(bao_udc_init(&usb, &blkdev) == BAO_OK, "Corigine UDC init");
    CHECK(g_hw.udc_phy_writes == 18u, "18 mandatory PHY tuning writes");
    CHECK(g_hw.udc_soft_resets == 2u, "Double SOFT_RESET");
    CHECK(g_hw.udc_dummy_reads == 72u, "72-word UDC_BASE dummy read");
    CHECK(g_hw.udc_devconfig == BAO_UDC_SPEED_HS, "HS 480 Mbps configured");
    CHECK((g_hw.gpio_oe[BAO_PORT_C] & (1u << 13)) == 0u &&
          (g_hw.gpio_out[BAO_PORT_C] & (1u << 13)) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & (1u << 13)) == 0u &&
          mock_gpio_pin_level(PIN_USB_SE0_PROG_N) == 1u,
          "REV2-C04: PC13 connect releases Hi-Z INPUT (pulled HIGH by external R_PROG_PU, never push-pull HIGH!)");

    /* Verify EPCX indexing by (pei - 2) and MAX_BURST = 15 */
    CHECK(((usb.ifram->epcx[0].dw1 >> 8) & 0xFu) == 15u, "EP1-IN (slot 0 = pei2-2) MAX_BURST=15");
    CHECK(((usb.ifram->epcx[1].dw1 >> 8) & 0xFu) == 15u, "EP1-OUT (slot 1 = pei3-2) MAX_BURST=15");
    CHECK((g_hw.udc_epenable & ((1u << 2) | (1u << 3))) == 0xCu, "EP1 IN/OUT enabled");

    /* Verify 64-TRB ring wrap + LINK TRB + cycle bit toggle + R3-CRIT-11 TRB ring credit check! */
    uint32_t stage_phys = BAO_DMA_UDC_BASE_ADDR + (uint32_t)offsetof(bao_udc_ifram_t, ep_stage[2]);
    for (uint32_t i = 0u; i < 63u; ++i) {
        CHECK(bao_udc_enqueue_bulk_trb(&usb, BAO_UDC_MSC_PEI_IN, stage_phys, 512u) == BAO_OK, "Bulk TRB enqueue");
    }
    /* Ring is now full (63/63 usable slots): next enqueue MUST return BAO_ERR_BUSY! */
    CHECK(bao_udc_enqueue_bulk_trb(&usb, BAO_UDC_MSC_PEI_IN, stage_phys, 512u) == BAO_ERR_BUSY,
          "R3-CRIT-11: Full TRB ring returns BAO_ERR_BUSY instead of overwriting in-flight TRBs");
    /* Reclaim 63 completed TRBs, then push 2 more to confirm wrap & clean credit release */
    bao_udc_ring_reclaim(&usb, BAO_UDC_MSC_PEI_IN, 63u);
    CHECK(bao_udc_enqueue_bulk_trb(&usb, BAO_UDC_MSC_PEI_IN, stage_phys, 512u) == BAO_OK, "Post-reclaim TRB 1");
    CHECK(bao_udc_enqueue_bulk_trb(&usb, BAO_UDC_MSC_PEI_IN, stage_phys, 512u) == BAO_OK, "Post-reclaim TRB 2");
    bao_udc_ring_reclaim(&usb, BAO_UDC_MSC_PEI_IN, 2u);
    CHECK(usb.ep_states[0].wrap_count == 1u && usb.ep_states[0].pcs == 0u, "LINK TRB wrapped & toggled PCS");
    bao_udc_trb_t *link = &usb.ifram->ep_rings[0][BAO_UDC_BULK_RING_LEN - 1u];
    CHECK(((link->dw3 & BAO_TRB_TYPE_MASK) >> BAO_TRB_TYPE_SHIFT) == BAO_TRB_TYPE_LINK &&
          (link->dw3 & BAO_TRB_LINK_TOGGLE_CYCLE) != 0u &&
          (link->dw3 & BAO_TRB_CYCLE) == 1u, "LINK TRB valid");
    /* Verify bulk TRB has TD_SIZE=1 and ISP=0 */
    bao_udc_trb_t *t0 = &usb.ifram->ep_rings[0][0];
    CHECK((t0->dw2 & BAO_TRB_TD_SIZE_ONE) != 0u && (t0->dw3 & BAO_TRB_ISP) == 0u, "TD_SIZE=1, ISP=0");

    /* Verify IRQ-wedge recovery workaround (USBSTS.EINT=1 while IMAN.IP=0) + PORT_STATUS re-arm */
    g_hw.udc_eventconfig &= ~BAO_UDC_EV_SETUP; /* HW auto-clears SETUP on port event */
    g_hw.udc_portsc = BAO_UDC_PORTSC_CCS | (BAO_UDC_SPEED_HS << BAO_UDC_PORTSC_SPEED_SH);
    usb.ifram->event_ring[0].dw3 = (BAO_TRB_TYPE_EV_PORT_CHG << BAO_TRB_TYPE_SHIFT) | 1u;
    g_hw.udc_usbsts |= BAO_UDC_STS_EINT;
    g_hw.udc_iman   &= ~BAO_UDC_IMAN_IP;
    CHECK(dcd_corigine_poll_pending_events(&usb) == 1, "IRQ-wedge poll recovered 1 event");
    CHECK(usb.wedge_recoveries == 1u, "Wedge recovery counted");
    CHECK((g_hw.udc_eventconfig & BAO_UDC_EV_SETUP) != 0u, "SETUP re-armed after PORT_STATUS");
    CHECK(g_hw.udc_upd_ep0_mps_calls == 1u, "CMD_UPDATE_EP0_MPS(64) issued");

    /* R3-CRIT-11: Full USB 2.0 HS GET_DESCRIPTOR (Device, Config+MSC+512B EP, DevQual, Strings) + GET_STATUS + CLEAR_FEATURE! */
    uint32_t ev_i = 1u;
    /* 1. GET_DESCRIPTOR(DEVICE, 18 B) */
    usb.ifram->event_ring[ev_i].dw0 = 0x01000680u; /* bmReq=0x80, bReq=0x06, wVal=0x0100 */
    usb.ifram->event_ring[ev_i].dw1 = 0x00120000u; /* wIdx=0, wLen=18 */
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (1u << BAO_TRB_SETUP_TAG_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && usb.last_ep0_tx_len == 18u &&
          usb.ifram->ep0_stage[0] == 18u && usb.ifram->ep0_stage[1] == BAO_USB_DESC_DEVICE &&
          usb.ifram->ep0_stage[7] == 64u, "GET_DESCRIPTOR(DEVICE) 18B valid in IFRAM");

    /* 2. GET_DESCRIPTOR(CONFIGURATION, 32 B) */
    usb.ifram->event_ring[ev_i].dw0 = 0x02000680u; /* wVal=0x0200 */
    usb.ifram->event_ring[ev_i].dw1 = 0x00200000u; /* wLen=32 */
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (2u << BAO_TRB_SETUP_TAG_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && usb.last_ep0_tx_len == 32u &&
          usb.ifram->ep0_stage[14] == 0x08u && usb.ifram->ep0_stage[15] == 0x06u &&
          usb.ifram->ep0_stage[16] == 0x50u && usb.ifram->ep0_stage[22] == 0x00u &&
          usb.ifram->ep0_stage[23] == 0x02u, "GET_DESCRIPTOR(CONFIG) MSC 0x08/0x06/0x50 + Bulk 512B EP");

    /* 3. GET_DESCRIPTOR(DEVICE_QUALIFIER, 10 B) + Full-Speed 64B MPS + Dynamic UUID iSerial (R1-M14) */
    usb.ifram->event_ring[ev_i].dw0 = 0x06000680u;
    usb.ifram->event_ring[ev_i].dw1 = 0x000A0000u;
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (3u << BAO_TRB_SETUP_TAG_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && usb.last_ep0_tx_len == 10u &&
          usb.ifram->ep0_stage[1] == BAO_USB_DESC_DEVICE_QUALIFIER &&
          usb.ifram->ep0_stage[4] == 0xEFu && usb.ifram->ep0_stage[5] == 0x02u &&
          usb.ifram->ep0_stage[6] == 0x01u,
          "R1-M14: GET_DESCRIPTOR(DEV_QUAL) matches composite IAD class 0xEF/0x02/0x01");

    /* Verify OTHER_SPEED_CONFIG (0x07) advertises 64B FS bulk MPS while running at HS */
    usb.ifram->event_ring[ev_i].dw0 = 0x07000680u;
    usb.ifram->event_ring[ev_i].dw1 = 0x00200000u;
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (1u << BAO_TRB_SETUP_TAG_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 &&
          usb.ifram->ep0_stage[1] == BAO_USB_DESC_OTHER_SPEED_CONFIG &&
          usb.ifram->ep0_stage[22] == 64u && usb.ifram->ep0_stage[23] == 0u,
          "R1-M14: OTHER_SPEED_CONFIG reports 64 B Full-Speed Bulk MPS");

    /* 4. GET_DESCRIPTOR(STRING #2 & #3 dynamic UUID serial) */
    usb.ifram->event_ring[ev_i].dw0 = 0x03020680u;
    usb.ifram->event_ring[ev_i].dw1 = 0x00400409u;
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (1u << BAO_TRB_SETUP_TAG_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && usb.ifram->ep0_stage[1] == BAO_USB_DESC_STRING &&
          usb.ifram->ep0_stage[2] == 'B' && usb.ifram->ep0_stage[4] == 'a', "GET_DESCRIPTOR(STRING #2)");

    usb.ifram->event_ring[ev_i].dw0 = 0x03030680u;
    usb.ifram->event_ring[ev_i].dw1 = 0x00400409u;
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (2u << BAO_TRB_SETUP_TAG_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && usb.ifram->ep0_stage[1] == BAO_USB_DESC_STRING &&
          usb.ifram->ep0_stage[14] == 'B' && usb.ifram->ep0_stage[16] == 'A',
          "R1-M14: STRING #3 iSerialNumber derived dynamically from silicon UUID 0x603E_0000");

    /* 5. SET_FEATURE(EP1_IN HALT) -> GET_STATUS(EP1_IN)==1 -> CLEAR_FEATURE(EP1_IN HALT) -> GET_STATUS==0 */
    usb.ifram->event_ring[ev_i].dw0 = 0x00000302u; /* bmReq=0x02, bReq=SET_FEATURE(0x03), wVal=0 */
    usb.ifram->event_ring[ev_i].dw1 = 0x00000081u; /* wIdx=0x81 (EP1 IN) */
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && (usb.ep_halted_mask & (1u << BAO_UDC_MSC_PEI_IN)) != 0u,
          "SET_FEATURE(ENDPOINT_HALT) halts EP1_IN");
    usb.ifram->event_ring[ev_i].dw0 = 0x00000082u; /* bmReq=0x82, bReq=GET_STATUS(0x00) */
    usb.ifram->event_ring[ev_i].dw1 = 0x00020081u; /* wIdx=0x81, wLen=2 */
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && usb.ifram->ep0_stage[0] == 1u, "GET_STATUS reports halted");
    usb.ifram->event_ring[ev_i].dw0 = 0x00000102u; /* bmReq=0x02, bReq=CLEAR_FEATURE(0x01) */
    usb.ifram->event_ring[ev_i].dw1 = 0x00000081u;
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && (usb.ep_halted_mask & (1u << BAO_UDC_MSC_PEI_IN)) == 0u,
          "CLEAR_FEATURE clears EP1_IN halt");

    /* 6. Test SETUP_PKT (SET_ADDRESS=5) via IRQ handler */
    usb.ifram->event_ring[ev_i].dw0 = 0x00050500u; /* bmReq=0x00, bReq=SET_ADDR(0x05), wVal=5 */
    usb.ifram->event_ring[ev_i].dw1 = 0x00000000u;
    usb.ifram->event_ring[ev_i].dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (2u << BAO_TRB_SETUP_TAG_SHIFT) | 1u;
    ev_i++;
    CHECK(bao_udc_irq_handler(&usb) == 1 && usb.usb_addr == 5u && usb.last_setup_tag == 2u,
          "SETUP SET_ADDRESS(5) handled via IRQ_ARRAY1");

    /*
     * R3-R2-HIGH-01 + R3-CRIT-11: Full event-driven SCSI BOT state-machine verification!
     * Pumps EVERY EP1_OUT and EP1_IN TRANSFER_EVENT through bao_udc_irq_handler(),
     * verifying strict 1-TRB-in-flight EP1_IN sequencing (IDLE -> DATA_IN -> CSW_IN -> IDLE/EJECTED)
     * with ZERO back-to-back double-IOC TRBs and ZERO pipelined READ_10 phase desync!
     */
    uint8_t ev_cyc = 1u;
    uint8_t cbw[31];

    /* 1. TEST_UNIT_READY: IDLE -> CSW_IN -> IDLE */
    make_cbw(cbw, 0x01010101u, 0u, 0x00u, BAO_SCSI_TEST_UNIT_READY, 0u, 0u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == 0u &&
          usb.ep_states[0].pending_trbs == 1u,
          "SCSI TEST_UNIT_READY: IDLE -> CSW_IN (1 TRB in flight)");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE && usb.ep_states[0].pending_trbs == 0u,
          "SCSI TEST_UNIT_READY: CSW_IN -> IDLE");

    /* 2. INQUIRY: IDLE -> DATA_IN (pending=1, NO double-IOC!) -> CSW_IN (pending=1) -> IDLE */
    make_cbw(cbw, 0x11111111u, 36u, 0x80u, BAO_SCSI_INQUIRY, 0u, 0u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_IN && usb.ep_states[0].pending_trbs == 1u,
          "R3-R2-HIGH-01: SCSI INQUIRY queues ONLY 1 DATA_IN TRB (no double-IOC CSW race!)");
    CHECK(memcmp(&usb.ifram->msc_bulk_buf[8], "FreeInk ", 8u) == 0, "INQUIRY vendor FreeInk");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == 0u &&
          usb.ep_states[0].pending_trbs == 1u,
          "SCSI INQUIRY: DATA_IN event -> CSW_IN (1 TRB in flight)");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE && usb.ep_states[0].pending_trbs == 0u,
          "SCSI INQUIRY: CSW_IN event -> IDLE");

    /* 3. MODE_SENSE_6 & READ_CAPACITY_10: strict IDLE -> DATA_IN -> CSW_IN -> IDLE */
    make_cbw(cbw, 0x20202020u, 4u, 0x80u, BAO_SCSI_MODE_SENSE_6, 0u, 0u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_IN && usb.ep_states[0].pending_trbs == 1u,
          "SCSI MODE_SENSE_6: DATA_IN (pending=1)");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.ep_states[0].pending_trbs == 1u,
          "SCSI MODE_SENSE_6: CSW_IN (pending=1)");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE && usb.ep_states[0].pending_trbs == 0u,
          "SCSI MODE_SENSE_6: IDLE");

    make_cbw(cbw, 0x22222222u, 8u, 0x80u, BAO_SCSI_READ_CAPACITY_10, 0u, 0u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_IN && usb.ep_states[0].pending_trbs == 1u,
          "SCSI READ_CAPACITY_10: DATA_IN (pending=1)");
    uint32_t blk_sz = ((uint32_t)usb.ifram->msc_bulk_buf[4] << 24) |
                      ((uint32_t)usb.ifram->msc_bulk_buf[5] << 16) |
                      ((uint32_t)usb.ifram->msc_bulk_buf[6] << 8)  |
                      (uint32_t)usb.ifram->msc_bulk_buf[7];
    CHECK(blk_sz == 512u, "READ_CAPACITY block size == 512");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == 0u,
          "SCSI READ_CAPACITY_10: CSW_IN OK");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE,
          "SCSI READ_CAPACITY_10: IDLE");

    /* 3b. R1-M14: SCSI 0x23 READ_FORMAT_CAPACITIES + Invalid-CBW BOT Reset Recovery */
    make_cbw(cbw, 0x23232323u, 12u, 0x80u, BAO_SCSI_READ_FORMAT_CAPACITIES, 0u, 0u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_IN &&
          usb.ifram->msc_bulk_buf[3] == 8u && usb.ifram->msc_bulk_buf[8] == 0x02u &&
          usb.ifram->msc_bulk_buf[10] == 0x02u && usb.ifram->msc_bulk_buf[11] == 0x00u,
          "R1-M14: SCSI 0x23 READ_FORMAT_CAPACITIES returns 12B Formatted Media 512B descriptor");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE, "READ_FORMAT_CAPACITIES -> CSW -> IDLE");

    /* Short 15-byte invalid CBW -> MUST STALL both Bulk-IN & Bulk-OUT until BOT Reset + CLEAR_FEATURE! */
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 16u) == 1 &&
          usb.msc_bot_reset_recovery_req &&
          (usb.ep_halted_mask & ((1u << BAO_UDC_MSC_PEI_IN) | (1u << BAO_UDC_MSC_PEI_OUT))) ==
              ((1u << BAO_UDC_MSC_PEI_IN) | (1u << BAO_UDC_MSC_PEI_OUT)),
          "R1-M14: Invalid (<31 B) CBW stalls both Bulk-IN and Bulk-OUT and latches Reset Recovery");
    /* Premature CLEAR_FEATURE before BOT Reset must NOT clear bulk stall (BOT §6.6.1) */
    CHECK(mock_usb_push_event(&usb, &ev_i, &ev_cyc, 0x00000102u, 0x00000001u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT)) == 1 &&
          (usb.ep_halted_mask & (1u << BAO_UDC_MSC_PEI_OUT)) != 0u,
          "R1-M14: Premature CLEAR_FEATURE before BOT Reset keeps EP1_OUT stalled");
    /* BULK_ONLY_MASS_STORAGE_RESET (bmReq=0x21, bReq=0xFF, wVal=0, wIdx=0, wLen=0) + CLEAR_FEATURE x2 -> re-arms EP1_OUT! */
    CHECK(mock_usb_push_event(&usb, &ev_i, &ev_cyc, 0x0000FF21u, 0x00000000u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT)) == 1 &&
          !usb.msc_bot_reset_recovery_req,
          "R1-M14: BULK_ONLY_MASS_STORAGE_RESET clears reset-recovery latch");
    CHECK(mock_usb_push_event(&usb, &ev_i, &ev_cyc, 0x00000102u, 0x00000081u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT)) == 1 &&
          mock_usb_push_event(&usb, &ev_i, &ev_cyc, 0x00000102u, 0x00000001u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT)) == 1 &&
          (usb.ep_halted_mask & ((1u << BAO_UDC_MSC_PEI_IN) | (1u << BAO_UDC_MSC_PEI_OUT))) == 0u &&
          usb.ep_states[BAO_UDC_MSC_PEI_OUT - 2u].pending_trbs == 1u,
          "R1-M14: Post-BOT-Reset CLEAR_FEATURE clears bulk halts and re-arms EP1_OUT for next 31B CBW!");
    /* 4. 64-sector (32 KiB = 8 x 4 KiB chunks) streaming WRITE_10 pumped via IRQ events */
    static uint8_t big_wr[64u * 512u];
    static uint8_t big_rd[64u * 512u];
    for (uint32_t i = 0u; i < sizeof(big_wr); ++i) {
        big_wr[i] = (uint8_t)(((i * 29u) ^ (i >> 8) ^ 0xA5u) & 0xFFu);
    }
    make_cbw(cbw, 0x33333333u, sizeof(big_wr), 0x00u, BAO_SCSI_WRITE_10, 16u, 64u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_OUT,
          "64-sector (32 KiB) streaming WRITE_10 armed via IRQ");
    for (uint32_t chunk = 0u; chunk < 8u; ++chunk) {
        memcpy(usb.ifram->msc_bulk_buf, &big_wr[chunk * 4096u], 4096u);
        CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1,
              "32 KiB WRITE_10 4 KiB chunk IRQ event");
    }
    CHECK(usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == BAO_MSC_CSW_STATUS_OK &&
          usb.stream_bytes_done == sizeof(big_wr) && usb.ep_states[0].pending_trbs == 1u,
          "64-sector (32 KiB) WRITE_10 completed cleanly with CSW_IN OK");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE && usb.ep_states[0].pending_trbs == 0u,
          "64-sector WRITE_10: CSW_IN -> IDLE");

    /* 5. R3-R2-HIGH-01 exact regression test: <=8-sector READ_10 immediately followed by pipelined 64-sector READ_10! */
    make_cbw(cbw, 0x41414141u, 4u * 512u, 0x80u, BAO_SCSI_READ_10, 16u, 4u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_IN && usb.ep_states[0].pending_trbs == 1u,
          "R3-R2-HIGH-01: 4-sector READ_10 enters DATA_IN with exactly 1 EP1_IN TRB (no double-IOC!)");
    CHECK(memcmp(usb.ifram->msc_bulk_buf, big_wr, 4u * 512u) == 0, "4-sector READ_10 payload exact");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.ep_states[0].pending_trbs == 1u &&
          usb.csw_status == BAO_MSC_CSW_STATUS_OK,
          "R3-R2-HIGH-01: 4-sector READ_10 DATA_IN event -> CSW_IN (1 TRB)");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE && usb.ep_states[0].pending_trbs == 0u,
          "R3-R2-HIGH-01: 4-sector READ_10 CSW_IN event -> IDLE (0 stale TRBs!)");

    memset(big_rd, 0, sizeof(big_rd));
    make_cbw(cbw, 0x44444444u, sizeof(big_rd), 0x80u, BAO_SCSI_READ_10, 16u, 64u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_IN && usb.ep_states[0].pending_trbs == 1u,
          "64-sector (32 KiB) pipelined READ_10 started cleanly with 1 EP1_IN TRB");
    for (uint32_t chunk = 0u; chunk < 8u; ++chunk) {
        CHECK(usb.msc_phase == BAO_MSC_PHASE_DATA_IN && usb.ep_states[0].pending_trbs == 1u,
              "Each 4 KiB READ_10 chunk has strictly 1 EP1_IN TRB in flight");
        memcpy(&big_rd[chunk * 4096u], usb.ifram->msc_bulk_buf, 4096u);
        CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1,
              "32 KiB READ_10 4 KiB chunk IRQ event");
    }
    CHECK(usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == BAO_MSC_CSW_STATUS_OK &&
          usb.ep_states[0].pending_trbs == 1u &&
          memcmp(big_wr, big_rd, sizeof(big_wr)) == 0,
          "64-sector (32 KiB) streaming READ_10 bit-identical to WRITE_10 via full event ring!");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE && usb.ep_states[0].pending_trbs == 0u,
          "64-sector READ_10: CSW_IN -> IDLE");

    /* 6. Out-of-range READ_10 & WRITE_10 (incl. 32-bit wraparound) -> Sense 0x05/0x21/0x00 */
    make_cbw(cbw, 0x45454545u, 512u, 0x80u, BAO_SCSI_READ_10, blkdev.sector_count, 1u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == BAO_MSC_CSW_STATUS_FAIL &&
          usb.sense_key == 0x05u && usb.sense_asc == 0x21u, "OOB READ_10 -> Sense 0x05/0x21/0x00");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE, "OOB READ_10 CSW -> IDLE");

    make_cbw(cbw, 0x46464646u, 1024u, 0x00u, BAO_SCSI_WRITE_10, 0xFFFFFFFFu, 2u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == BAO_MSC_CSW_STATUS_FAIL &&
          usb.sense_key == 0x05u && usb.sense_asc == 0x21u, "Wraparound WRITE_10 -> Sense 0x05/0x21/0x00");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE, "Wraparound WRITE_10 CSW -> IDLE");

    make_cbw(cbw, 0x47474747u, 18u, 0x80u, BAO_SCSI_REQUEST_SENSE, 0u, 0u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_DATA_IN &&
          usb.ifram->msc_bulk_buf[2] == 0x05u && usb.ifram->msc_bulk_buf[12] == 0x21u &&
          usb.ifram->msc_bulk_buf[13] == 0x00u, "REQUEST_SENSE reports 0x05/0x21/0x00");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.csw_status == 0u, "REQUEST_SENSE -> CSW_IN");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_IDLE, "REQUEST_SENSE -> IDLE");

    /* 7. R3-CRIT-11 + REV2-C04: Deferred PC13 open-drain SE0 Disconnect AFTER CSW ACK! */
    make_cbw(cbw, 0x55555555u, 0u, 0x00u, BAO_SCSI_START_STOP_UNIT, 0u, 0u);
    cbw[19] = 0x02u; /* LoEj=1, Start=0 */
    memcpy(usb.ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], cbw, 31u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_OUT, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_CSW_IN && usb.ejected && usb.pending_eject_disconnect,
          "SCSI Eject queues CSW_IN and arms deferred SE0 disconnect");
    CHECK((g_hw.gpio_oe[BAO_PORT_C] & (1u << 13)) == 0u &&
          mock_gpio_pin_level(PIN_USB_SE0_PROG_N) == 1u && usb.connected,
          "PC13 stays Hi-Z HIGH (connected) while CSW IN TRB is still in flight!");

    /* Deliver TRANSFER_EVENT for EP1_IN confirming host ACKed CSW -> NOW PC13 open-drain LOW fires! */
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_MSC_PEI_IN, 0u) == 1 &&
          usb.msc_phase == BAO_MSC_PHASE_EJECTED && !usb.pending_eject_disconnect && !usb.connected,
          "CSW TRANSFER_EVENT transitions CSW_IN -> EJECTED and triggers deferred SE0 disconnect");
    CHECK((g_hw.gpio_oe[BAO_PORT_C] & (1u << 13)) != 0u &&
          (g_hw.gpio_out[BAO_PORT_C] & (1u << 13)) == 0u &&
          mock_gpio_pin_level(PIN_USB_SE0_PROG_N) == 0u,
          "REV2-C04: PC13 open-drain LOW (OE=1, OUT=0 -> EMS4000RSW SE0 asserted AFTER CSW ACK!)");
    CHECK((g_hw.udc_usbcmd & BAO_UDC_CMD_RUN_STOP) == 0u, "USBCMD.RUN_STOP cleared");

    /* Post-eject TEST_UNIT_READY must fail with NOT READY / MEDIUM NOT PRESENT */
    make_cbw(cbw, 0x66666666u, 0u, 0x00u, BAO_SCSI_TEST_UNIT_READY, 0u, 0u);
    CHECK(bao_msc_handle_cbw(&usb, cbw) == BAO_OK && usb.csw_status == BAO_MSC_CSW_STATUS_FAIL &&
          usb.sense_key == 0x02u && usb.sense_asc == 0x3Au, "Post-eject TEST_UNIT_READY fails cleanly");

    CHECK(g_hw.tamper_violations == 0u && g_hw.rev_e_pin_contention_violations == 0u,
          "Zero tamper or Rev E pin violations");
    g_tests_passed++;
    printf("  [PASS] test_05_corigine_usb_udc_trb_ring_and_scsi_msc\n");
}

static void test_06_frontlight_esp32c5_bio_spi_and_standalone_powerdown(void) {
    hw_reset_all();

    /* --- A. Dual Warm/Cool Frontlight (PWM1 25 kHz 10-bit on 18.5 V boost) --- */
    CHECK(BAO_FL_GAMMA_LUT[0] == 0u && BAO_FL_GAMMA_LUT[1] == 32u &&
          BAO_FL_GAMMA_LUT[50] == 20804u && BAO_FL_GAMMA_LUT[100] == 65535u, "Gamma 1.6554 LUT exact");

    bao_frontlight_ctx_t fl;
    bao_fl_init(&fl, 0u, 100u); /* 10% kick-start threshold */
    CHECK(g_hw.pwm1_threshold == ((1750u - 1u) << 16), "PWM1 25 kHz exact period=1750");

    CHECK(bao_fl_set(&fl, 1u, 50u) == BAO_OK, "FL 1% 50% warm");
    CHECK(fl.last_total_duty10 == 1u && (fl.last_cool_duty10 + fl.last_warm_duty10) == 1u,
          "1% yields >=1 LSB with constant-brightness split");
    CHECK(fl.kickstart_fired && fl.boost_on && mock_gpio_pin_level(PIN_FL_BOOST_EN) == 1u,
          "Boost EN + 30ms kick-start fired from 0");

    CHECK(bao_fl_set(&fl, 50u, 30u) == BAO_OK, "FL 50% 30% warm");
    CHECK((fl.last_cool_duty10 + fl.last_warm_duty10) == fl.last_total_duty10 && fl.last_total_duty10 == 325u,
          "50% gamma total=325, cool+warm preserved");

    /* --- B. ESP32-C5HF4 ESP-Hosted SPI on REAL BIO Core 0 Machine Code + Rev G P08 PB15 active-HIGH --- */
    CHECK(mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u,
          "Rev G P08: PB15 starts LOW at POR via 1.0 kOhm R_WIFI_EN_PD (TPS22919DCKR OFF)");
    bao_wifi_ctx_t wifi;
    CHECK(bao_wifi_power_on(&wifi, 20000000u) == BAO_OK, "ESP32-C5HF4 BIO Core 0 power-on");
    CHECK(g_hw.bio_ebreak_parks[BAO_BIO_WIFI_CORE_ID] >= 1u, "R3-HIGH-01: E15 ebreak park on Core 0");
    CHECK(mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 1u &&
          (g_hw.gpio_oe[BAO_PORT_B] & (1u << 15)) != 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u,
          "Rev G P08: PB15 active-HIGH ON (1 = TPS22919DCKR ON, PU=0)");
    CHECK((g_hw.biosel & 0xF0u) == 0xF0u, "BIOSEL BIO4..BIO7 enabled");

    const char *reply_str = "C5_OK_5GHZ";
    uint16_t rlen = 10u;
    memset(g_hw.wifi_tx_reply, 0, sizeof(g_hw.wifi_tx_reply));
    g_hw.wifi_tx_reply[0] = BAO_ESP_HOSTED_IF_PRIV;
    g_hw.wifi_tx_reply[2] = (uint8_t)(rlen & 0xFFu);
    g_hw.wifi_tx_reply[4] = BAO_ESP_HOSTED_HDR_SIZE;
    memcpy(&g_hw.wifi_tx_reply[BAO_ESP_HOSTED_HDR_SIZE], reply_str, rlen);
    uint32_t csum = 0u;
    for (uint32_t i = 0u; i < BAO_ESP_HOSTED_HDR_SIZE + rlen; ++i) csum += g_hw.wifi_tx_reply[i];
    g_hw.wifi_tx_reply[6] = (uint8_t)(csum & 0xFFu);
    g_hw.wifi_tx_reply[7] = (uint8_t)((csum >> 8) & 0xFFu);
    g_hw.wifi_tx_len = BAO_ESP_HOSTED_HDR_SIZE + rlen;

    mock_set_ext_pin(PIN_WIFI_HANDSHAKE, true);
    mock_set_ext_pin(PIN_WIFI_DATA_READY, true);

    const uint8_t tx_msg[6] = { 'B', 'A', 'O', '1', 'X', '!' };
    uint8_t rx_msg[32] = {0};
    uint16_t rx_got = 0u;
    CHECK(bao_wifi_esp_hosted_txrx(&wifi, BAO_ESP_HOSTED_IF_PRIV,
                                   tx_msg, sizeof(tx_msg), rx_msg, sizeof(rx_msg), &rx_got) == BAO_OK,
          "BIO Core 0 ESP-Hosted SPI txrx");
    CHECK(rx_got == rlen && memcmp(rx_msg, reply_str, rlen) == 0,
          "BIO Core 0 RV32I SPI kernel bit-exact RX from ESP32-C5HF4!");
    CHECK(memcmp(&g_hw.wifi_rx_captured[BAO_ESP_HOSTED_HDR_SIZE], tx_msg, sizeof(tx_msg)) == 0,
          "BIO Core 0 RV32I SPI kernel bit-exact TX to ESP32-C5HF4!");

    /* Unified 0x8408 reflected CRC-16 check ("123456789" == 0x906E) */
    const uint8_t crc_vec[9] = { '1','2','3','4','5','6','7','8','9' };
    CHECK(bao_crc16_hdlc(crc_vec, 9u) == 0x906Eu, "Unified reflected 0x8408 CRC-16 == 0x906E");

    /* Optional ESP UART0 TX (PA3/PA4) */
    CHECK(bao_esp_uart0_init(BAO_ESP_UART_DEFAULT_BAUD) == BAO_OK, "ESP UART0 init");
    CHECK(bao_esp_uart0_tx(crc_vec, 9u) == BAO_OK && g_hw.esp_uart_tx_bytes == 9u, "ESP UART0 DMA TX");

    CHECK(bao_wifi_power_off(&wifi) == BAO_OK, "ESP32-C5HF4 power-off");
    CHECK(mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_B] & (1u << 15)) != 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u,
          "Rev G P08: PB15 driven LOW (0 = TPS22919DCKR 0uA offline, PU=0 so 0uA in 1.0k PD!)");
    CHECK((g_hw.biosel & 0xF0u) == 0u, "BIOSEL cleared on power-off");
    CHECK((g_hw.gpio_pu[BAO_PORT_B] & 0x07F0u) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_B] & 0x07F0u) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_A] & 0x0018u) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_A] & 0x0018u) == 0u,
          "R3-R2-HIGH-03(c): All 9 WiFi/UART pins (PA3/PA4/PB4..PB10) floated with OE=0, PU=0!");

    /* --- C. Standalone BaoInk-X4P Rev G ~520 uA Power-Down (P08 PB15=0 + P14 Internal AO-RTC + PF0) --- */
    CHECK(bao_enter_deep_sleep_power_down(&fl, &wifi, true, 0xC0FFEE42u) == BAO_OK,
          "Enter standalone ~520 uA Power-Down");
    CHECK(mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u,
          "Rev G P08: PB15 stays LOW (0, PU=0) across Power-Down");
    CHECK(mock_gpio_pin_level(PIN_BAO_FL_COOL_PWM) == 0u &&
          mock_gpio_pin_level(PIN_BAO_FL_WARM_PWM) == 0u &&
          mock_gpio_pin_level(PIN_FL_BOOST_EN) == 0u, "Frontlight parked LOW");
    CHECK((g_hw.gpio_oe[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_out[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_C] & (1u << 13)) == 0u &&
          mock_gpio_pin_level(PIN_VBAT_SENSE_EN_N) == 1u &&
          mock_gpio_pin_level(PIN_PERIPH_RAIL_LATCH) == 0u,
          "R3-R2-CRIT-01: PC6 strictly INPUT/PU=0 (no 0.86V cut!), PC13 Hi-Z, PC5 OFF, PA2 OFF");
    CHECK((g_hw.gpio_oe[BAO_PORT_A] & ((1u << 5) | (1u << 6))) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_A] & (1u << 6)) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_F] & ((1u << 4) | (1u << 5))) == 0u,
          "R3-CRIT-04 + P14: PA5/PA6(NC,PU=0)/PF4/PF5 remain strictly INPUT across deep sleep!");
    CHECK(g_hw.aoram[(BAO_AORAM_SAFE_CTX_BASE - BAO_AORAM_BASE) / 4u] == 0xC0FFEE42u, "AORAM safe cookie");
    CHECK(g_hw.aoram_erratum_violations == 0u, "Zero AORAM 0x5030_0000/0x5030_2000 erratum touches");
    CHECK(g_hw.aon_clk32k_sel == 1u && g_hw.aon_clk1hz_fd == BAO_RTC_CLK1HZ_FD_32K &&
          g_hw.rtc_cr == 1u &&
          (g_hw.pmu_wkupmask & ((1u << 16) | (1u << 17) | (1u << 9))) == 0u &&
          g_hw.i2c_0x51_probes == 0u,
          "Rev G P14: Internal 32.768 kHz AO-RTC (Y2) active + PMU_WKUPMASK unmasks PF0/PF1/RTC + 0x51 never probed");
    CHECK(g_hw.pmu_crpd == BAO_PMU_CRPD_DEFAULT && g_hw.pmu_pdar == BAO_PMU_PDAR_ENTER,
          "PMU_CRPD=0x0C & PMU_PDAR=0x5A written");
    CHECK(g_hw.rev_e_pin_contention_violations == 0u && g_hw.tamper_violations == 0u,
          "Zero HW contention or tamper violations");

    g_tests_passed++;
    printf("  [PASS] test_06_frontlight_esp32c5_bio_spi_and_standalone_powerdown\n");
}

/* R5-LOW-02: argv[0]-relative firmware artifact path resolver so host tests pass from ANY cwd! */
static char g_fw_dir_path[1024] = ".";

static void init_fw_dir_from_argv0(const char *argv0) {
    if (!argv0 || argv0[0] == '\0') {
        return;
    }
    char tmp1[1024];
    snprintf(tmp1, sizeof(tmp1), "%s", argv0);
    const char *dir1 = dirname(tmp1);
    char cand[1024];
    snprintf(cand, sizeof(cand), "%s/bao_x4p_firmware.bin", dir1);
    FILE *fp = fopen(cand, "rb");
    if (fp) {
        fclose(fp);
        snprintf(g_fw_dir_path, sizeof(g_fw_dir_path), "%s", dir1);
        return;
    }
    snprintf(cand, sizeof(cand), "%s/../bao_x4p_firmware.bin", dir1);
    fp = fopen(cand, "rb");
    if (fp) {
        fclose(fp);
        snprintf(g_fw_dir_path, sizeof(g_fw_dir_path), "%s/..", dir1);
    }
}

static void resolve_fw_artifact(const char *filename, char *out_buf, size_t out_cap) {
    FILE *fp = fopen(filename, "rb");
    if (fp) {
        fclose(fp);
        snprintf(out_buf, out_cap, "%s", filename);
        return;
    }
    snprintf(out_buf, out_cap, "%s/%s", g_fw_dir_path, filename);
}

static uint8_t *read_file_all(const char *path, size_t *out_len) {
    char resolved[1024];
    resolve_fw_artifact(path, resolved, sizeof(resolved));
    FILE *fp = fopen(resolved, "rb");
    if (!fp) {
        return NULL;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return NULL;
    }
    long sz = ftell(fp);
    if (sz <= 0 || fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return NULL;
    }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) {
        fclose(fp);
        return NULL;
    }
    if (fread(buf, 1u, (size_t)sz, fp) != (size_t)sz) {
        free(buf);
        fclose(fp);
        return NULL;
    }
    fclose(fp);
    *out_len = (size_t)sz;
    return buf;
}

static void init_valid_cw2017_mv(uint16_t mv, uint8_t soc) {
    uint16_t raw14 = (uint16_t)(((uint32_t)mv * 16u + 2u) / 5u);
    g_hw.cw_regs[CW2017_REG_VERSION]     = 0x0Du; /* Engine running */
    g_hw.cw_regs[CW2017_REG_VCELL_H]     = (uint8_t)((raw14 >> 8) & 0x3Fu);
    g_hw.cw_regs[CW2017_REG_VCELL_L]     = (uint8_t)(raw14 & 0xFFu);
    g_hw.cw_regs[CW2017_REG_SOC_INT]     = soc;
    g_hw.cw_regs[CW2017_REG_MODE_CONFIG] = CW2017_MODE_NORMAL;
    g_hw.cw_regs[CW2017_REG_SOC_ALERT]   = CW2017_CONFIG_UPDATE_FLG;
    memcpy(&g_hw.cw_regs[CW2017_REG_BATINFO], BAO_CW2017_OEM_BATINFO, BAO_CW2017_BATINFO_LEN);
}

/* Ephemeral in-memory vendor SignatureInFlash (Ed25519ph) builder for unit tests (ZERO repo seed!) */
static void build_ephemeral_sig_image(uint8_t *out_img,
                                      size_t total_len,
                                      uint32_t function_code,
                                      uint32_t anti_rollback,
                                      const uint8_t *payload_after_768,
                                      size_t payload_len,
                                      const uint8_t ephem_seed[32],
                                      const uint8_t ephem_pk[32]) {
    assert(total_len == (BAO_SIGBLOCK_LEN + payload_len));
    assert(payload_len >= 4u);
    memset(out_img, 0, total_len);
    memcpy(out_img + BAO_SIGBLOCK_LEN, payload_after_768, payload_len);

    bao_sig_in_flash_t hdr;
    memset(&hdr, 0, sizeof(hdr));
    hdr.jal_instruction      = BAO_SIG_JAL_OVER_SIGBLOCK;
    hdr.aad_len              = 0u;
    hdr.sealed.version       = BAO_SIG_VERSION;
    hdr.sealed.magic[0]      = BAO_SIG_MAGIC_0;
    hdr.sealed.magic[1]      = BAO_SIG_MAGIC_1;
    hdr.sealed.signed_len    = (uint32_t)(total_len - BAO_SIG_UNSIGNED_LEN);
    hdr.sealed.function_code = function_code;
    hdr.sealed.anti_rollback = anti_rollback;
    hdr.sealed.min_semver[1] = 1u;
    hdr.sealed.semver[1]     = 1u;
    memcpy(hdr.sealed.pubkeys[0].pk, ephem_pk, BAO_ED25519_PUBKEY_LEN);
    memcpy(hdr.sealed.pubkeys[0].tag, "x4p1", 4u);

    memcpy(out_img, &hdr, sizeof(hdr));
    bao_ed25519ph_sign(hdr.signature,
                       out_img + BAO_SIG_UNSIGNED_LEN,
                       hdr.sealed.signed_len,
                       ephem_seed,
                       ephem_pk);
    memcpy(out_img, &hdr, sizeof(hdr));
}

static void test_07_cold_boot_ed25519_ticktimer_adc_and_trap(void) {
    static uint8_t s_boot_fb[BAO_EPD_PLANE_BYTES];

    /* Load the ACTUAL externally-signed bao_x4p_firmware.bin (ZERO private seed in repo!) */
    size_t real_bin_len = 0u;
    uint8_t *real_bin = read_file_all("bao_x4p_firmware.bin", &real_bin_len);
    CHECK(real_bin != NULL && real_bin_len > BAO_SIGBLOCK_LEN,
          "Loaded actual externally-signed bao_x4p_firmware.bin via argv[0]-relative resolver");

    bao_sig_in_flash_t hdr;
    memcpy(&hdr, real_bin, sizeof(hdr));

    /* --- A0. Official RFC 8032 §7.1 Vector #2 (PureEdDSA), §7.3 (Ed25519ph), & Test-1/Dev-Key Ban! --- */
    static const uint8_t rfc8032_v2_pk[32] = {
        0x3du,0x40u,0x17u,0xc3u,0xe8u,0x43u,0x89u,0x5au,0x92u,0xb7u,0x0au,0xa7u,0x4du,0x1bu,0x7eu,0xbcu,
        0x9cu,0x98u,0x2cu,0xcfu,0x2eu,0xc4u,0x96u,0x8cu,0xc0u,0xcdu,0x55u,0xf1u,0x2au,0xf4u,0x66u,0x0cu
    };
    static const uint8_t rfc8032_v2_msg[1] = { 0x72u };
    static const uint8_t rfc8032_v2_sig[64] = {
        0x92u,0xa0u,0x09u,0xa9u,0xf0u,0xd4u,0xcau,0xb8u,0x72u,0x0eu,0x82u,0x0bu,0x5fu,0x64u,0x25u,0x40u,
        0xa2u,0xb2u,0x7bu,0x54u,0x16u,0x50u,0x3fu,0x8fu,0xb3u,0x76u,0x22u,0x23u,0xebu,0xdbu,0x69u,0xdau,
        0x08u,0x5au,0xc1u,0xe4u,0x3eu,0x15u,0x99u,0x6eu,0x45u,0x8fu,0x36u,0x13u,0xd0u,0xf1u,0x1du,0x8cu,
        0x38u,0x7bu,0x2eu,0xaeu,0xb4u,0x30u,0x2au,0xeeu,0xb0u,0x0du,0x29u,0x16u,0x12u,0xbbu,0x0cu,0x00u
    };
    static const uint8_t banned_rfc8032_v1_pk[32] = {
        0xd7u,0x5au,0x98u,0x01u,0x82u,0xb1u,0x0au,0xb7u,0xd5u,0x4bu,0xfeu,0xd3u,0xc9u,0x64u,0x07u,0x3au,
        0x0eu,0xe1u,0x72u,0xf3u,0xdau,0xa6u,0x23u,0x25u,0xafu,0x02u,0x1au,0x68u,0xf7u,0x07u,0x51u,0x1au
    };
    CHECK(bao_ed25519_verify(rfc8032_v2_sig, rfc8032_v2_msg, 1u, rfc8032_v2_pk),
          "RFC 8032 Vector #2 PureEdDSA signature verified bit-exact");
    CHECK(!bao_boot_is_forbidden_rfc8032_test_pubkey(BAO_BOOT0_OTP_ROOT_PUBKEY) &&
          bao_boot_is_forbidden_rfc8032_test_pubkey(banned_rfc8032_v1_pk),
          "R1-C03: Pinned OTP root pubkey != RFC 8032 Test-1 key & Test-1 key explicitly flagged!");

    bao_sig_in_flash_t bad_pk_src;
    memset(&bad_pk_src, 0, sizeof(bad_pk_src));
    bad_pk_src.jal_instruction = BAO_SIG_JAL_OVER_SIGBLOCK;
    bad_pk_src.sealed.version  = BAO_SIG_VERSION;
    bad_pk_src.sealed.magic[0] = BAO_SIG_MAGIC_0;
    bad_pk_src.sealed.magic[1] = BAO_SIG_MAGIC_1;
    memcpy(bad_pk_src.sealed.pubkeys[0].pk, banned_rfc8032_v1_pk, 32u);
    memcpy(bad_pk_src.sealed.pubkeys[0].tag, "x4p1", 4u);
    CHECK(bao_boot_verify_stage_b_image(real_bin, real_bin_len, &bad_pk_src, NULL, NULL) ==
          BAO_ERR_DEV_KEY_FORBIDDEN,
          "R1-C03: Verifier unconditionally rejects RFC 8032 Test-1 public key with BAO_ERR_DEV_KEY_FORBIDDEN (-25)!");

    /* Also reject developer key slot 3 ("dev ") with BAO_ERR_DEV_KEY_FORBIDDEN */
    memset(&bad_pk_src.sealed.pubkeys[0], 0, sizeof(bao_sig_pubkey_t));
    memcpy(bad_pk_src.sealed.pubkeys[BAO_BOOT1_DEV_KEY_SLOT].pk, BAO_BOOT0_OTP_ROOT_PUBKEY, 32u);
    memcpy(bad_pk_src.sealed.pubkeys[BAO_BOOT1_DEV_KEY_SLOT].tag, "dev ", 4u);
    CHECK(bao_boot_verify_stage_b_image(real_bin, real_bin_len, &bad_pk_src, NULL, NULL) ==
          BAO_ERR_DEV_KEY_FORBIDDEN,
          "Developer slot-3 ('dev ') key rejected with BAO_ERR_DEV_KEY_FORBIDDEN (-25)!");

    /* --- A. Vendor SignatureInFlash (768 B) + RFC 8032 §5.1 Ed25519ph Verification --- */
    hw_reset_all();
    uint32_t masked_entry = 0u, tag_le = 0u;
    CHECK(bao_boot_verify_stage_b_image(real_bin, real_bin_len, NULL, &masked_entry, &tag_le) == BAO_OK &&
          (masked_entry ^ tag_le) == BAO_APP_ENTRY_ADDR,
          "Valid externally-signed 768 B SignatureInFlash (Ed25519ph) passes & unmasks 0x6006_8300");

    uint8_t *bad_bin = (uint8_t *)malloc(real_bin_len);
    CHECK(bad_bin != NULL, "Alloc bad_bin");

    /* Negative header tests: bad magic, bad jal, wrong function_code, non-zero padding, bad signed_len */
    memcpy(bad_bin, real_bin, real_bin_len);
    ((bao_sig_in_flash_t *)(void *)bad_bin)->sealed.magic[0] = 0xDEADBEEFu;
    CHECK(bao_boot_verify_stage_b_image(bad_bin, real_bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_HEADER,
          "Reject bad SignatureInFlash magic[0]");

    memcpy(bad_bin, real_bin, real_bin_len);
    ((bao_sig_in_flash_t *)(void *)bad_bin)->jal_instruction = 0x00000013u; /* nop instead of jal +0x300 */
    CHECK(bao_boot_verify_stage_b_image(bad_bin, real_bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_HEADER,
          "Reject invalid _jal_instruction at +0x000");

    memcpy(bad_bin, real_bin, real_bin_len);
    ((bao_sig_in_flash_t *)(void *)bad_bin)->sealed.function_code = (uint32_t)BAO_FUNC_LOADER;
    CHECK(bao_boot_verify_stage_b_image(bad_bin, real_bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_HEADER,
          "Domain separation: Stage-B rejects FunctionCode::Loader (4) image!");

    memcpy(bad_bin, real_bin, real_bin_len);
    ((bao_sig_in_flash_t *)(void *)bad_bin)->padding[123] = 0x01u;
    CHECK(bao_boot_verify_stage_b_image(bad_bin, real_bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_HEADER,
          "Non-zero byte in 416 B SignatureInFlash padding (+0x160..+0x2FF) rejected");

    memcpy(bad_bin, real_bin, real_bin_len);
    ((bao_sig_in_flash_t *)(void *)bad_bin)->sealed.signed_len = BAO_STAGE_B_MAX_BYTES;
    CHECK(bao_boot_verify_stage_b_image(bad_bin, real_bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_HEADER,
          "Overflowing signed_len rejected by M8 bootHdrGateKernel & partition check");

    /* 1-bit flip in code payload -> Ed25519ph SHA-512 mismatch -> BAO_ERR_BAD_SIG */
    memcpy(bad_bin, real_bin, real_bin_len);
    bad_bin[BAO_SIGBLOCK_LEN + 17u] ^= 0x80u;
    CHECK(bao_boot_verify_stage_b_image(bad_bin, real_bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_SIG,
          "Reject 1-bit-flipped Stage-B payload via Ed25519ph");

    /* Forged Ed25519ph signature -> BAO_ERR_BAD_SIG */
    memcpy(bad_bin, real_bin, real_bin_len);
    ((bao_sig_in_flash_t *)(void *)bad_bin)->signature[13] ^= 0x04u;
    CHECK(bao_boot_verify_stage_b_image(bad_bin, real_bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_SIG,
          "Reject 1-bit-flipped Ed25519ph signature");

    /* Untrusted rogue pubkey with valid self-signature MUST FAIL against Stage-A's pinned pubkeys! */
    uint8_t rogue_seed[32], rogue_pk[32];
    for (uint32_t i = 0u; i < 32u; ++i) rogue_seed[i] = (uint8_t)(0x42u + i * 5u);
    bao_ed25519_derive_pubkey(rogue_pk, rogue_seed);
    uint8_t rogue_img[BAO_SIGBLOCK_LEN + 512u];
    build_ephemeral_sig_image(rogue_img, sizeof(rogue_img), (uint32_t)BAO_FUNC_APP, 1u,
                              real_bin + BAO_SIGBLOCK_LEN, 512u, rogue_seed, rogue_pk);
    CHECK(bao_boot_verify_stage_b_image(rogue_img, sizeof(rogue_img), NULL, NULL, NULL) == BAO_ERR_BAD_SIG,
          "Reject valid Ed25519ph signature from untrusted rogue public key");
    free(bad_bin);

    /* --- B. Healthy Cold Boot on 4.35 V TW 236257 HV-LiPo + TickTimer + BIO Filter + UC8279 --- */
    hw_reset_all();
    g_hw.rcu_rst_stat = BAO_RCU_STAT_POR;
    g_hw.kpc_ctrl     = 0xFFu;
    g_hw.uart2_setup  = BAO_UART_SETUP_DIV(99u); /* boot1 configured 99 MHz perclk */
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);  /* SW_PROG not pressed */
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, true); /* Battery-only boot (VBUS absent) */
    mock_set_ext_pin(PIN_CHG_STAT1_N, true);     /* Open-drain idle HIGH */
    mock_set_ext_pin(PIN_CHG_STAT2_N, true);
    init_valid_cw2017_mv(4350u, 100u);           /* Full 4.35 V TW 236257 HV-LiPo! */

    /* Fill usable IFRAM0/IFRAM1 with garbage AND place sentinel in boot1 0x5001_F000 */
    memset(g_hw.ifram0, 0xA5, BAO_IFRAM0_USABLE_SIZE);
    memset(g_hw.ifram1, 0x5A, BAO_IFRAM1_SIZE);
    const char *boot1_sentinel = "BOOT1_UART_TX_PRESERVED_0x5001F000";
    memcpy(&g_hw.ifram0[BAO_IFRAM0_USABLE_SIZE], boot1_sentinel, strlen(boot1_sentinel) + 1u);

    /* Configure UC8279 panel */
    g_hw.epd_sim_type   = BAO_EPD_CTRL_UC8279;
    g_hw.epd_sim_flg    = 0x05u;
    g_hw.epd_sim_ver[0] = 0x10u;
    g_hw.epd_sim_ver[1] = 0x20u;
    g_hw.epd_sim_ver[2] = 0x42u; /* UC8279 LUT_VER */
    g_hw.epd_sim_ver[3] = 0x01u;
    g_hw.epd_sim_ver[4] = 0x09u;

    bao_boot_ctx_t boot;
    bao_epd_ctx_t  epd;
    CHECK(bao_cold_boot_sequence(&boot, real_bin, real_bin_len,
                                 &epd, s_boot_fb, 5000u) == BAO_OK,
          "Healthy 4.35 V HV-LiPo cold boot passes");
    CHECK(boot.header_verified && boot.ed25519_verified &&
          boot.verified_entry_addr == BAO_BOOT1_ENTRY_DEFAULT,
          "Header & RFC 8032 Ed25519 verified & entry addr recorded");
    CHECK(boot.reset_cause == BAO_RST_COLD_POR && boot.boot_count == 1u,
          "Cold POR classified & AOBUREG boot_count==1");
    CHECK(boot.action == BAO_BOOT_ACTION_NORMAL, "Normal boot action");

    /* Verify CGU PLL + TickTimer + BIO BDMA anti-tamper filter + 32.768 kHz RTC */
    CHECK(g_hw.cgu_fd_fclk == BAO_CGU_FD_FCLK_700M_FAST &&
          g_hw.cgu_fd_aclk == BAO_CGU_FD_ACLK_DIV2 &&
          g_hw.cgu_fd_pclk == BAO_CGU_FD_PCLK_DIV8 &&
          g_hw.cgu_fd_perclk == BAO_CGU_FD_PERCLK_INT7 &&
          g_hw.cgu_set == BAO_CGU_SET_COMMIT,
          "CGU PLL divisors + mandatory 0x32 commit verified");
    CHECK(boot.clocks.ticktimer_enabled &&
          g_hw.ticktimer_clks_per_tick == BAO_TICKTIMER_CLKS_1MS &&
          g_hw.ticktimer_control == 0u,
          "R3-HIGH-02: BAO_TICKTIMER initialized for 1 ms ticks @ 350 MHz ACLK!");
    CHECK(boot.ifram_audit.bio_filter_enabled &&
          (g_hw.bio_config & BAO_BIO_CFG_DISABLE_FILTER_MEM) == 0u &&
          g_hw.bio_mem_gutter == BAO_IFRAM0_BASE &&
          g_hw.bio_peri_gutter == BAO_IFRAM0_BASE,
          "R3-HIGH-01: BIO BDMA filter + gutters programmed at cold boot!");
    CHECK(boot.clocks.fclk_bio_hz == 700000000u && boot.clocks.aclk_cpu_hz == 350000000u &&
          boot.clocks.perclk_udma_hz == 99000000u && boot.clocks.pclk_apb_hz == 43750000u &&
          boot.clocks.rtc_ext_xtal_active && g_hw.aon_clk32k_sel == 1u &&
          g_hw.aon_clk1hz_fd == BAO_RTC_CLK1HZ_FD_32K,
          "All 5 clock domains + 32.768 kHz RTC switchover verified");

    /* Verify usable IFRAM0/IFRAM1 zeroed & boot1 0x5001_F000 sentinel untouched! */
    CHECK(boot.ifram_audit.ifram0_zeroed_bytes == BAO_IFRAM0_USABLE_SIZE &&
          boot.ifram_audit.ifram1_zeroed_bytes == BAO_IFRAM1_SIZE &&
          boot.ifram_audit.boot1_ifram_preserved,
          "IFRAM audit metadata exact");
    CHECK(g_hw.ifram0[0x8000u] == 0u && g_hw.ifram0[BAO_IFRAM0_USABLE_SIZE - 1u] == 0u &&
          g_hw.ifram1[0] == 0u && g_hw.ifram1[BAO_IFRAM1_SIZE - 1u] == 0u,
          "Usable IFRAM0/IFRAM1 cleanly zero-initialized during cold boot");
    CHECK(memcmp(&g_hw.ifram0[BAO_IFRAM0_USABLE_SIZE], boot1_sentinel,
                 strlen(boot1_sentinel) + 1u) == 0,
          "boot1 console buffer at 0x5001_F000 strictly preserved!");
    CHECK(g_hw.kpc_ctrl == 0u &&
          (g_hw.gpio_pu[BAO_PORT_A] & ((1u << 3) | (1u << 4) | (1u << 7))) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & 0x07F0u) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_F] & (1u << 4)) == 0u,
          "KPC disabled, PA3/PA4/PB4..10 WiFi pins floated PU=0, PC6 spare INPUT/PU=0, PA7/PF4 PU=0");

    /* Verify PC13 clean USB SE0 disconnect, 4.35 V HV-LiPo, PA2 latch, XteinkDetect, WDT */
    CHECK(!boot.pc13_prog_held_low && boot.usb_disconnected_at_boot &&
          mock_gpio_pin_level(PIN_USB_SE0_PROG_N) == 0u,
          "PC13 SE0 cleanly disconnects USB during boot");
    CHECK(boot.battery_ok && boot.battery.vcell_mv == 4350u && boot.battery.soc_pct == 100u,
          "4.35 V TW 236257 HV-LiPo battery accepted");
    CHECK(boot.periph_rail_latched && mock_gpio_pin_level(PIN_PERIPH_RAIL_LATCH) == 1u,
          "PA2 master peripheral rail latched HIGH");
    CHECK(boot.epd_dispatched && boot.epd_controller == BAO_EPD_CTRL_UC8279 &&
          g_hw.aobureg[1] == (uint32_t)BAO_EPD_CTRL_UC8279,
          "XteinkDetect boot dispatch identified UC8279 & stored in AOBUREG(1)");
    CHECK(boot.wdt_armed && g_hw.wdt_load == (5000u * 43750u) &&
          g_hw.wdt_control == (BAO_WDT_CTRL_INTEN | BAO_WDT_CTRL_RESEN) &&
          !g_hw.wdt_unlocked,
          "CMSDK WDT armed at 5000 ms (43.75 MHz PCLK) and re-locked");
    uint32_t prev_pet = g_hw.wdt_intclr_count;
    bao_wdt_pet();
    CHECK(g_hw.wdt_intclr_count == prev_pet + 1u && !g_hw.wdt_unlocked,
          "CMSDK WDT pet unlocks, clears & re-locks cleanly");
    CHECK(g_hw.aoram[(BAO_AORAM_SAFE_CTX_BASE - BAO_AORAM_BASE) / 4u] == BAO_BOOT_COOKIE_NORMAL,
          "Safe AORAM normal boot cookie recorded");

    /* --- C. R1-M17: PC13 SW_PROG Held LOW -> DFU Recovery EVEN IF .boot_sig AT 0x6006_8000 IS CORRUPTED! --- */
    hw_reset_all();
    g_hw.rcu_rst_stat = BAO_RCU_STAT_AORSTN;
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, false); /* SW_PROG held LOW at reset! */
    uint8_t corrupt_app_img[1024];
    memset(corrupt_app_img, 0xBAu, sizeof(corrupt_app_img));
    CHECK(bao_cold_boot_sequence(&boot, corrupt_app_img, sizeof(corrupt_app_img),
                                 &epd, s_boot_fb, 5000u) == BAO_OK,
          "R1-M17: PC13 SW_PROG DFU recovery checked FIRST before signature verification!");
    CHECK(boot.reset_cause == BAO_RST_AORSTN_PIN && boot.pc13_prog_held_low &&
          boot.action == BAO_BOOT_ACTION_RECOVERY_DFU && boot.usb_disconnected_at_boot,
          "PC13 LOW enters DFU/UF2/USB-CDC recovery with clean SE0");
    CHECK(mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN) == 0u,
          "Recovery trap skips EPD/Wi-Fi/SD/Touch power-up (all 4 TPS22919DCKR rails = 0 OFF)");
    CHECK(g_hw.aoram[(BAO_AORAM_SAFE_CTX_BASE - BAO_AORAM_BASE) / 4u] == BAO_BOOT_COOKIE_RECOVERY,
          "Recovery cookie persisted in safe AORAM");

    /* --- D. Pre-Boot Battery Brownout Gate (< 3.10 V, no VBUS -> Low-Batt Icon + 0.5 mA PD) --- */
    hw_reset_all();
    g_hw.rcu_rst_stat = BAO_RCU_STAT_POR;
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, true); /* No charger plugged in */
    mock_set_ext_pin(PIN_CHG_STAT1_N, true);
    mock_set_ext_pin(PIN_CHG_STAT2_N, true);
    init_valid_cw2017_mv(3050u, 2u);             /* 3.05 V < 3.10 V brownout threshold! */
    g_hw.epd_sim_type = BAO_EPD_CTRL_SSD1677;

    memset(s_boot_fb, 0xFF, sizeof(s_boot_fb));
    CHECK(bao_cold_boot_sequence(&boot, real_bin, real_bin_len,
                                 &epd, s_boot_fb, 5000u) == BAO_ERR_LOW_BATTERY,
          "Brownout gate trips cleanly at 3.05 V (< 3.10 V)");
    CHECK(boot.action == BAO_BOOT_ACTION_LOW_BATT_POWERDOWN && !boot.battery_ok &&
          boot.low_batt_icon_drawn,
          "Low-battery icon drawn onto EPD before Power-Down");
    uint32_t dark_bytes = 0u;
    for (uint32_t i = 0u; i < BAO_EPD_PLANE_BYTES; ++i) {
        if (s_boot_fb[i] != 0xFFu) dark_bytes++;
    }
    CHECK(dark_bytes > 500u && epd_log_has_cmd(0x20u, NULL) && epd_log_has_cmd(0x10u, NULL),
          "Low-battery icon pixels blitted, refreshed (0x20) & EPD put in Deep Sleep (0x10)");
    CHECK(mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_out[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_C] & (1u << 13)) == 0u &&
          !boot.wdt_armed,
          "All 4 TPS22919DCKR rails OFF (=0), PC6 strictly INPUT, PC13 Hi-Z before ~520 uA Power-Down");
    CHECK((g_hw.pmu_wkupmask & ((1u << 16) | (1u << 17))) == 0u &&
          g_hw.pmu_crpd == BAO_PMU_CRPD_DEFAULT && g_hw.pmu_pdar == BAO_PMU_PDAR_ENTER &&
          g_hw.aoram[(BAO_AORAM_SAFE_CTX_BASE - BAO_AORAM_BASE) / 4u] == BAO_BOOT_COOKIE_LOW_BATT,
          "0.5 mA Power-Down armed on PF1 (VBUS) + PF0 (PWR) with low-batt cookie");

    /* --- E. Trickle-Charge Boot (< 3.10 V WITH BQ25185DLHR PowerPath VBUS + PF1 Wake) --- */
    hw_reset_all();
    g_hw.rcu_rst_stat = BAO_RCU_STAT_PMU_WAKE;
    g_hw.pmu_wkupstat = BAO_PMU_WAKE_PF1;
    g_hw.aobureg[0]   = 4u;
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, false); /* Active-LOW: 5V VBUS plugged in! */
    mock_set_ext_pin(PIN_CHG_STAT1_N, false);     /* BQ25185DLHR charging: STAT1#=LOW, STAT2#=HIGH */
    mock_set_ext_pin(PIN_CHG_STAT2_N, true);
    init_valid_cw2017_mv(3020u, 1u);
    g_hw.epd_sim_type = BAO_EPD_CTRL_SSD1677;

    CHECK(bao_cold_boot_sequence(&boot, real_bin, real_bin_len,
                                 &epd, s_boot_fb, 5000u) == BAO_OK,
          "Trickle-charge boot allowed via BQ25185DLHR PowerPath on VBUS");
    CHECK(boot.reset_cause == BAO_RST_PMU_WAKE_PF1 && boot.boot_count == 5u &&
          boot.action == BAO_BOOT_ACTION_TRICKLE_CHARGE_BOOT && boot.vbus_present &&
          boot.wdt_armed,
          "PF1 VBUS wake classified, boot counter incremented, trickle-charge mode active");

    /* --- E2. Rev G P14 Internal 32.768 kHz AO-RTC Wake & Direct PF0 (BTN_PWR_SENSE_N) Wake --- */
    hw_reset_all();
    g_hw.rcu_rst_stat = BAO_RCU_STAT_PMU_WAKE;
    g_hw.pmu_wkupstat = BAO_PMU_WAKE_RTC;
    g_hw.aobureg[0]   = 7u;
    CHECK(bao_boot_classify_reset(&boot) == BAO_RST_PMU_WAKE_RTC && boot.boot_count == 8u,
          "Rev G P14: Internal 32.768 kHz AO-RTC PMU wake classified cleanly");

    g_hw.rcu_rst_stat = BAO_RCU_STAT_PMU_WAKE;
    g_hw.pmu_wkupstat = BAO_PMU_WAKE_PF0;
    CHECK(bao_boot_classify_reset(&boot) == BAO_RST_PMU_WAKE_PF0 && boot.boot_count == 9u,
          "Rev G P14: Direct PF0 (BTN_PWR_SENSE_N) PMU wake classified cleanly (no D_WAKE_AO)");

    /* --- F. PC5-Gated PA7 ADC3 Fallback (50 us settle + dummy + 4-sample EOC avg) --- */
    hw_reset_all();
    g_hw.rcu_rst_stat  = BAO_RCU_STAT_WDT;
    g_hw.cw_force_nack = true;
    g_hw.adc_data_raw  = 752u; /* 752/1023 * 1208mV * 4.9 = 4351 mV (exact 4.35V HV-LiPo!) */
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, true);
    CHECK(bao_cold_boot_sequence(&boot, real_bin, real_bin_len,
                                 &epd, s_boot_fb, 5000u) == BAO_OK,
          "PA7 ADC3 fallback succeeds when CW2017 NACKs");
    CHECK(boot.reset_cause == BAO_RST_WDT_TIMEOUT && boot.used_adc_vbat_fallback &&
          boot.battery_ok && boot.battery.vcell_mv >= 4340u && boot.battery.vcell_mv <= 4360u,
          "WDT reset classified & PA7 ADC3 390k/100k math reads ~4350 mV");
    CHECK(g_hw.adc_sample_count == 5u && g_hw.adc_pc5_low_samples == 5u &&
          mock_gpio_pin_level(PIN_VBAT_SENSE_EN_N) == 1u,
          "R3-HIGH-02: ADC ran 1 dummy + 4 EOC-polled samples with PC5=LOW, then turned PC5=HIGH OFF");

    /* --- F2. R1-M17: Battery OVP (> 4420 mV) arms bounded WDT retry (NEVER permanent WDT-off brick!) --- */
    hw_reset_all();
    g_hw.rcu_rst_stat  = BAO_RCU_STAT_POR;
    g_hw.cw_force_nack = true;
    g_hw.adc_data_raw  = 780u; /* ~4513 mV > 4420 mV OVP */
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, true);
    CHECK(bao_cold_boot_sequence(&boot, real_bin, real_bin_len,
                                 &epd, s_boot_fb, 5000u) == BAO_ERR_IO &&
          boot.action == BAO_BOOT_ACTION_NONSEC_WDT_RETRY &&
          boot.wdt_armed && g_hw.wdt_control == (BAO_WDT_CTRL_INTEN | BAO_WDT_CTRL_RESEN) &&
          g_hw.wdt_load == (BAO_BOOT_FAULT_RETRY_WDT_MS * 43750u),
          "R1-M17: Battery OVP arms bounded 2000 ms CMSDK WDT retry instead of permanent WDT-off brick!");

    /* --- G. Real VexRiscv Trap Dispatch (IRQ ack vs Fatal Sync Exception) & Fail-Closed Halt --- */
    g_hw.irq_ev_pending[1]  = 1u;
    g_hw.irq_ev_pending[10] = 1u;
    g_hw.intfr              = 0x80u;
    g_hw.ticktimer_ev_pending = 1u;
    CHECK(bao_trap_dispatch(0x8000000Bu, 0x60060500u, 0u) == 0u,
          "R3-CRIT-10: External IRQ trap handled and returns 0 for mret");
    CHECK(g_hw.irq_ev_pending[1] == 0u && g_hw.irq_ev_pending[10] == 0u &&
          g_hw.intfr == 0u && g_hw.ticktimer_ev_pending == 0u,
          "IRQ trap acknowledged all pending sources cleanly (no livelock)");

    CHECK(bao_trap_dispatch(0x00000002u, 0x60060777u, 0xBAD0C0DEu) == 1u,
          "R3-CRIT-10: Fatal sync exception returns 1 (halt, NOT infinite mret!)");
    CHECK(g_hw.aoram[(BAO_AORAM_TRAP_MAGIC_ADDR - BAO_AORAM_BASE) / 4u] == BAO_BOOT_COOKIE_TRAP_FATAL &&
          g_hw.aoram[(BAO_AORAM_TRAP_MEPC_ADDR  - BAO_AORAM_BASE) / 4u] == 0x60060777u &&
          mock_gpio_pin_level(PIN_PERIPH_RAIL_LATCH) == 0u,
          "Sync trap logged crash telemetry to safe AORAM & parked rails safely");

    bao_boot_fail_closed_halt();
    CHECK(g_hw.aoram[(BAO_AORAM_SAFE_CTX_BASE - BAO_AORAM_BASE) / 4u] == BAO_BOOT_COOKIE_FAIL_CLOSED &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 0u,
          "Fail-closed secure boot halt cuts all 4 TPS22919DCKR rails (=0 OFF) & writes cookie");

    CHECK(g_hw.tamper_violations == 0u && g_hw.aoram_erratum_violations == 0u &&
          g_hw.rev_e_pin_contention_violations == 0u && g_hw.i2c_0x51_probes == 0u,
          "Zero tamper, AORAM, Rev E/G pin, or dropped-0x51 probe violations across all cold-boot paths");

    free(real_bin);
    g_tests_passed++;
    printf("  [PASS] test_07_cold_boot_ed25519_ticktimer_adc_and_trap\n");
}

static void test_08_signed_firmware_bin_end_to_end(void) {
    /*
     * End-to-End Vendor `SignatureInFlash` (`Ed25519ph`) Verification on Shipped Stage-B Binary:
     *   Reads the ACTUAL post-link signed `bao_x4p_firmware.bin` from disk, verifies
     *   `bao_boot_verify_stage_b_image() == BAO_OK` against Stage-A's `SignatureInFlash`
     *   at `0x6006_0000`, verifies byte-for-byte identity with `bao_x4p_firmware_signed.bin`,
     *   and confirms 1-bit signature, sealed-field, padding, or payload tampering fails closed!
     */
    hw_reset_all();
    size_t bin_len = 0u;
    uint8_t *bin = read_file_all("bao_x4p_firmware.bin", &bin_len);
    CHECK(bin != NULL && bin_len > BAO_SIGBLOCK_LEN,
          "Loaded actual linked & signed bao_x4p_firmware.bin from disk");

    size_t signed_len = 0u;
    uint8_t *signed_copy = read_file_all("bao_x4p_firmware_signed.bin", &signed_len);
    CHECK(signed_copy != NULL && signed_len == bin_len &&
          memcmp(bin, signed_copy, bin_len) == 0,
          "bao_x4p_firmware.bin is byte-identical to bao_x4p_firmware_signed.bin");
    free(signed_copy);

    bao_sig_in_flash_t hdr;
    memcpy(&hdr, bin, sizeof(hdr));
    CHECK(hdr.jal_instruction == BAO_SIG_JAL_OVER_SIGBLOCK &&
          hdr.sealed.version == BAO_SIG_VERSION &&
          hdr.sealed.magic[0] == BAO_SIG_MAGIC_0 &&
          hdr.sealed.magic[1] == BAO_SIG_MAGIC_1 &&
          hdr.aad_len == 0u &&
          hdr.sealed.function_code == (uint32_t)BAO_FUNC_APP &&
          hdr.sealed.signed_len == (uint32_t)(bin_len - BAO_SIG_UNSIGNED_LEN),
          "Stage-B SignatureInFlash matches exact betrusted-io/xous-core layout!");

    CHECK(bao_boot_verify_stage_b_image(bin, bin_len, NULL, NULL, NULL) == BAO_OK,
          "ACTUAL linked bao_x4p_firmware.bin passes double-checked RFC 8032 §5.1 Ed25519ph!");

    uint8_t *tampered = (uint8_t *)malloc(bin_len);
    CHECK(tampered != NULL, "Alloc tampered copy");

    /* 1. Flip 1 bit in Ed25519ph signature -> BAO_ERR_BAD_SIG */
    memcpy(tampered, bin, bin_len);
    tampered[4u + 7u] ^= 0x01u;
    CHECK(bao_boot_verify_stage_b_image(tampered, bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_SIG,
          "1-bit Ed25519ph signature flip fails closed with BAO_ERR_BAD_SIG");

    /* 2. Flip 1 bit in sealed_data (+0x084..+0x15F) -> BAO_ERR_BAD_SIG */
    memcpy(tampered, bin, bin_len);
    tampered[BAO_SIG_UNSIGNED_LEN + 32u] ^= 0x01u;
    CHECK(bao_boot_verify_stage_b_image(tampered, bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_SIG,
          "1-bit sealed_data flip fails closed with BAO_ERR_BAD_SIG");

    /* 3. Flip 1 bit in actual linked .text/.rodata payload -> BAO_ERR_BAD_SIG */
    memcpy(tampered, bin, bin_len);
    tampered[BAO_SIGBLOCK_LEN + ((bin_len - BAO_SIGBLOCK_LEN) / 2u)] ^= 0x01u;
    CHECK(bao_boot_verify_stage_b_image(tampered, bin_len, NULL, NULL, NULL) == BAO_ERR_BAD_SIG,
          "1-bit payload flip fails closed with BAO_ERR_BAD_SIG");

    free(tampered);
    free(bin);
    g_tests_passed++;
    printf("  [PASS] test_08_signed_firmware_bin_end_to_end\n");
}
