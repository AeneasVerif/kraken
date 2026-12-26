static uint32_t count_epd_cmd_occurrences(uint8_t cmd) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < g_hw.epd_log_count; ++i) {
        if (g_hw.epd_log[i].cmd == cmd) {
            n++;
        }
    }
    return n;
}

static int find_last_epd_cmd(uint8_t cmd) {
    for (int i = (int)g_hw.epd_log_count - 1; i >= 0; --i) {
        if (g_hw.epd_log[i].cmd == cmd) {
            return i;
        }
    }
    return -1;
}

static void test_09_epd_subwindow_half_temp_and_smart_policy(void) {
    static uint8_t fb_new[BAO_EPD_PLANE_BYTES];
    static uint8_t fb_old[BAO_EPD_PLANE_BYTES];
    for (uint32_t i = 0u; i < BAO_EPD_PLANE_BYTES; ++i) {
        fb_new[i] = (uint8_t)((i * 13u + 0x3Cu) & 0xFFu);
        fb_old[i] = (uint8_t)(~fb_new[i]);
    }

    /* --- 1. BUGFIX verification: SSD1677 partial sub-window streams EXACT byte-aligned bytes! --- */
    hw_reset_all();
    g_hw.epd_sim_type       = BAO_EPD_CTRL_SSD1677;
    g_hw.epd_sim_temp_valid = true;
    g_hw.epd_sim_temp_c     = -28; /* Below -10 C -> must clamp to -10 C! */
    mock_set_ext_pin(PIN_EPD_BUSY, false);

    bao_epd_ctx_t epd;
    CHECK(bao_epd_init(&epd, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK, "SSD1677 init for subwindow test");

    /* Window (x=19, y=40, w=122, h=60) -> x_aligned=16..143 (128 px = 16 B/row) x 60 rows = 960 B exact! */
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_fast(&epd, fb_new, fb_old, 19u, 40u, 122u, 60u) == BAO_OK,
          "SSD1677 partial sub-window refresh_fast");
    int idx24 = -1, idx26 = -1, idx44 = -1;
    CHECK(epd_log_has_cmd(0x44u, &idx44), "SSD1677 0x44 RAM X range sent");
    uint16_t x_lo = (uint16_t)((uint16_t)g_hw.epd_log[idx44].first_bytes[0] |
                               ((uint16_t)g_hw.epd_log[idx44].first_bytes[1] << 8));
    uint16_t x_hi = (uint16_t)((uint16_t)g_hw.epd_log[idx44].first_bytes[2] |
                               ((uint16_t)g_hw.epd_log[idx44].first_bytes[3] << 8));
    CHECK(x_lo == 16u && x_hi == 143u, "SSD1677 sub-window X aligned to [16..143]");
    CHECK(epd_log_has_cmd(0x24u, &idx24) && g_hw.epd_log[idx24].data_len == 960u &&
          epd.last_window_bytes == 960u,
          "BUGFIX: SSD1677 0x24 streamed EXACT 960 sub-window bytes (NOT 48,000!)");
    CHECK(epd_log_has_cmd(0x26u, &idx26) && g_hw.epd_log[idx26].data_len == 960u,
          "BUGFIX: SSD1677 0x26 streamed EXACT 960 sub-window bytes");
    CHECK(g_hw.epd_log[idx24].first_bytes[0] == fb_new[40u * BAO_EPD_ROW_BYTES + 2u],
          "Sub-window first byte matches fb_new(row=40, col_byte=2)");

    /* Also verify explicit pre-packed bao_epd_refresh_window_subrect() (32x24 -> 4*24 = 96 B) */
    uint8_t sub_new[96], sub_old[96];
    memset(sub_new, 0xCCu, sizeof(sub_new));
    memset(sub_old, 0x33u, sizeof(sub_old));
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_window_subrect(&epd, sub_new, sub_old, 64u, 80u, 32u, 24u) == BAO_OK,
          "SSD1677 explicit refresh_window_subrect");
    CHECK(epd_log_has_cmd(0x24u, &idx24) && g_hw.epd_log[idx24].data_len == 96u,
          "refresh_window_subrect streamed exact 96 bytes");

    /* --- 2. Temperature read/clamp [-10..+50 C] & SSD1677 0x18/0x1A + HALF scrub --- */
    int8_t rd_t = 0;
    CHECK(bao_epd_read_temp_c(&epd, &rd_t) == BAO_OK && rd_t == -10,
          "SSD1677 0x1B temp sensor -28 C clamped safely to -10 C");
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_set_temp_c(&epd, 85) == BAO_OK && epd.ambient_temp_c == 50,
          "bao_epd_set_temp_c(+85 C) clamped safely to +50 C");
    int idx18 = -1, idx1a = -1;
    CHECK(epd_log_has_cmd(0x18u, &idx18) && g_hw.epd_log[idx18].first_bytes[0] == 0x48u &&
          epd_log_has_cmd(0x1Au, &idx1a) && g_hw.epd_log[idx1a].first_bytes[0] == 50u,
          "SSD1677 0x18=0x48 & 0x1A=+50 C programmed");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_half(&epd, fb_new, false) == BAO_OK, "SSD1677 HALF anti-ghosting scrub");
    int idx22_ts = -1;
    CHECK(count_epd_cmd_occurrences(0x20u) == 2u &&
          epd_log_has_cmd(0x22u, &idx22_ts) && g_hw.epd_log[idx22_ts].first_bytes[0] == 0xDFu,
          "R1-M11: SSD1677 HALF with TSSET override active -> 0x22=0xDF (Mode-2 without bit 0x20 temp reload!)");
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_fast(&epd, fb_new, fb_old, 0u, 0u, 80u, 24u) == BAO_OK &&
          epd_log_has_cmd(0x22u, &idx22_ts) && g_hw.epd_log[idx22_ts].first_bytes[0] == 0xDCu,
          "R1-M11: SSD1677 FAST with TSSET override active -> 0x22=0xDC!");
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_window_subrect(&epd, sub_new, sub_old, 64u, 80u, 32u, 24u) == BAO_OK &&
          epd_log_has_cmd(0x22u, &idx22_ts) && g_hw.epd_log[idx22_ts].first_bytes[0] == 0xDCu,
          "R1-M11: SSD1677 SUBRECT with TSSET override active -> 0x22=0xDC!");
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_full(&epd, fb_new, true) == BAO_OK &&
          epd_log_has_cmd(0x22u, &idx22_ts) && g_hw.epd_log[idx22_ts].first_bytes[0] == 0xD7u,
          "R1-M11: SSD1677 FULL with TSSET override active -> 0x22=0xD7 (omits bit 0x20 temp reload!)");

    /* --- 3. UC8179 & UC8279 HALF scrub (DTM1 0x10 sync!) + TSSET 0xE5/0xE0 + Smart Policy --- */
    hw_reset_all();
    g_hw.epd_sim_type       = BAO_EPD_CTRL_UC8179;
    g_hw.epd_sim_flg        = 0x13u;
    g_hw.epd_sim_temp_valid = true;
    g_hw.epd_sim_temp_c     = 72; /* Clamps to +50 C on 0x40 TSC */
    uint8_t ver_8179[5] = { 0x00u, 0x00u, 0x01u, 0xFFu, 0xFFu };
    memcpy(g_hw.epd_sim_ver, ver_8179, 5u);
    mock_set_ext_pin(PIN_EPD_BUSY, true);
    CHECK(bao_epd_init(&epd, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK && epd.controller == BAO_EPD_CTRL_UC8179,
          "UC8179 init for HALF + TSSET");
    CHECK(bao_epd_read_temp_c(&epd, &rd_t) == BAO_OK && rd_t == 50,
          "UC8179 0x40 TSC +72 C clamped to +50 C");
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_half(&epd, fb_new, false) == BAO_OK, "UC8179 HALF refresh");
    int last10 = find_last_epd_cmd(0x10u);
    CHECK(count_epd_cmd_occurrences(0x12u) == 2u && last10 > find_last_epd_cmd(0x12u) &&
          g_hw.epd_log[last10].first_bytes[0] == fb_new[(BAO_EPD_HEIGHT - 1u) * BAO_EPD_ROW_BYTES],
          "UC8179 HALF runs 2 DRF passes and strictly syncs 0x10 DTM1 old-plane to fb_new!");

    /* R1-M12: UC8179 partial window (y=432, h=48 sleep banner) flips Y range to RAM rows 0..47! */
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_refresh_fast(&epd, fb_new, fb_old, 0u, 432u, 800u, 48u) == BAO_OK,
          "UC8179 partial sleep-banner refresh (y=432, h=48)");
    int idx90_uc81 = -1;
    CHECK(epd_log_has_cmd(0x90u, &idx90_uc81), "UC8179 PTL 0x90 emitted");
    uint16_t uc81_ys = (uint16_t)(((uint16_t)g_hw.epd_log[idx90_uc81].first_bytes[4] << 8) |
                                  (uint16_t)g_hw.epd_log[idx90_uc81].first_bytes[5]);
    uint16_t uc81_ye = (uint16_t)(((uint16_t)g_hw.epd_log[idx90_uc81].first_bytes[6] << 8) |
                                  (uint16_t)g_hw.epd_log[idx90_uc81].first_bytes[7]);
    CHECK(uc81_ys == 0u && uc81_ye == 47u,
          "R1-M12: UC8179 PTL vertically flips (y=432, h=48) -> gate RAM rows [0..47]!");

    hw_reset_all();
    g_hw.epd_sim_type = BAO_EPD_CTRL_UC8279;
    g_hw.epd_sim_flg  = 0x13u;
    uint8_t ver_8279[5] = { 0x00u, 0x00u, 0x68u, 0xFFu, 0xFFu };
    memcpy(g_hw.epd_sim_ver, ver_8279, 5u);
    mock_set_ext_pin(PIN_EPD_BUSY, true);
    CHECK(bao_epd_init(&epd, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK && epd.controller == BAO_EPD_CTRL_UC8279,
          "UC8279 init for smart refresh policy");

    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_set_temp_c(&epd, 22) == BAO_OK, "UC8279 set_temp_c(22 C)");
    int idxe5 = -1, idxe0 = -1;
    CHECK(epd_log_has_cmd(0xE5u, &idxe5) && g_hw.epd_log[idxe5].first_bytes[0] == 22u &&
          epd_log_has_cmd(0xE0u, &idxe0) && g_hw.epd_log[idxe0].first_bytes[0] == 0x02u,
          "UC8279 TSSET 0xE5=22 & 0xE0=0x02 programmed");
    epd.last_scrub_temp_c = 22;

    /* 8 consecutive FAST pages -> 9th automatically upgrades to HALF scrub & resets streak=0! */
    bao_epd_refresh_mode_t mode = BAO_EPD_MODE_FULL;
    for (uint32_t p = 1u; p <= 8u; ++p) {
        CHECK(bao_epd_smart_page_refresh(&epd, fb_new, fb_old, 22, &mode) == BAO_OK &&
              mode == BAO_EPD_MODE_FAST && epd.fast_streak_count == p,
              "Smart policy pages 1..8 run FAST and increment fast_streak_count");
    }
    g_hw.epd_log_count = 0u;
    CHECK(bao_epd_smart_page_refresh(&epd, fb_new, fb_old, 22, &mode) == BAO_OK &&
          mode == BAO_EPD_MODE_HALF && epd.fast_streak_count == 0u,
          "Smart policy page 9 (after 8 FAST) upgrades FAST -> HALF and resets fast_streak_count=0!");
    last10 = find_last_epd_cmd(0x10u);
    CHECK(count_epd_cmd_occurrences(0x12u) == 2u && last10 > find_last_epd_cmd(0x12u) &&
          g_hw.epd_log[last10].last_bytes[3] == fb_new[BAO_EPD_PLANE_BYTES - 1u],
          "UC8279 HALF syncs 0x10 DTM1 old-plane to displayed fb_new");

    /* Temperature shift |28 - 22| = 6 >= 5 C -> immediate HALF scrub! */
    CHECK(bao_epd_smart_page_refresh(&epd, fb_new, fb_old, 23, &mode) == BAO_OK &&
          mode == BAO_EPD_MODE_FAST && epd.fast_streak_count == 1u,
          "1 C delta stays FAST");
    CHECK(bao_epd_smart_page_refresh(&epd, fb_new, fb_old, 28, &mode) == BAO_OK &&
          mode == BAO_EPD_MODE_HALF && epd.fast_streak_count == 0u && epd.last_scrub_temp_c == 28,
          "|temp_c - last_scrub_temp_c| >= 5 C immediately triggers HALF scrub");

    /* Advance to 32nd page -> automatic FULL refresh & full counter reset! */
    epd.pages_since_full = 31u;
    CHECK(bao_epd_smart_page_refresh(&epd, fb_new, fb_old, 28, &mode) == BAO_OK &&
          mode == BAO_EPD_MODE_FULL && epd.pages_since_full == 0u && epd.fast_streak_count == 0u,
          "Every 32nd page upgrades to FULL refresh and resets counters");

    g_tests_passed++;
    printf("  [PASS] test_09_epd_subwindow_half_temp_and_smart_policy\n");
}

static void test_10_epd_4way_rotation_involution_and_atkinson_dither(void) {
    static uint8_t src_fb[BAO_EPD_PLANE_BYTES];
    static uint8_t rot_a[BAO_EPD_PLANE_BYTES];
    static uint8_t rot_b[BAO_EPD_PLANE_BYTES];
    static uint8_t rot_180[BAO_EPD_PLANE_BYTES];

    /* Non-symmetric pseudo-random 1-bpp page pattern across all 384,000 pixels */
    uint32_t lfsr = 0xACE1BA01u;
    for (size_t i = 0u; i < BAO_EPD_PLANE_BYTES; ++i) {
        lfsr = (lfsr >> 1) ^ (-(lfsr & 1u) & 0xB400u);
        src_fb[i] = (uint8_t)((lfsr ^ (i * 31u)) & 0xFFu);
    }

    /* 0 deg identity */
    CHECK(bao_epd_blit_rotate_1bpp(rot_a, src_fb, 800u, 480u, BAO_EPD_ROT_0) == BAO_OK &&
          memcmp(rot_a, src_fb, BAO_EPD_PLANE_BYTES) == 0,
          "ROT_0 is exact bit-for-bit identity");

    /* 180 deg involution: ROT_180(ROT_180(src)) == src */
    CHECK(bao_epd_blit_rotate_1bpp(rot_180, src_fb, 800u, 480u, BAO_EPD_ROT_180) == BAO_OK &&
          memcmp(rot_180, src_fb, BAO_EPD_PLANE_BYTES) != 0,
          "ROT_180 transforms asymmetric framebuffer");
    CHECK(bao_epd_blit_rotate_1bpp(rot_b, rot_180, 800u, 480u, BAO_EPD_ROT_180) == BAO_OK &&
          memcmp(rot_b, src_fb, BAO_EPD_PLANE_BYTES) == 0,
          "ROT_180^2 == identity across all 384,000 pixels");

    /* 90 deg CW (800x480 -> 480x800) followed by 270 deg CW (480x800 -> 800x480) == identity */
    CHECK(bao_epd_blit_rotate_1bpp(rot_a, src_fb, 800u, 480u, BAO_EPD_ROT_90) == BAO_OK,
          "ROT_90 800x480 -> 480x800");
    CHECK(bao_epd_blit_rotate_1bpp(rot_b, rot_a, 480u, 800u, BAO_EPD_ROT_270) == BAO_OK &&
          memcmp(rot_b, src_fb, BAO_EPD_PLANE_BYTES) == 0,
          "ROT_270(ROT_90(src)) == exact identity");

    /* 4x ROT_90 cycle + ROT_90^2 == ROT_180 */
    CHECK(bao_epd_blit_rotate_1bpp(rot_b, rot_a, 480u, 800u, BAO_EPD_ROT_90) == BAO_OK &&
          memcmp(rot_b, rot_180, BAO_EPD_PLANE_BYTES) == 0,
          "ROT_90^2 == ROT_180 bit-for-bit");
    CHECK(bao_epd_blit_rotate_1bpp(rot_a, rot_b, 800u, 480u, BAO_EPD_ROT_90) == BAO_OK &&
          bao_epd_blit_rotate_1bpp(rot_b, rot_a, 480u, 800u, BAO_EPD_ROT_90) == BAO_OK &&
          memcmp(rot_b, src_fb, BAO_EPD_PLANE_BYTES) == 0,
          "ROT_90^4 == identity bit-for-bit");

    /* Allocation-free 8-bpp -> 4-gray & 1-bpp Atkinson dithering (800x480 gradient + extremes) */
    static uint8_t gray8[BAO_EPD_WIDTH * BAO_EPD_HEIGHT];
    static uint8_t gray2[(BAO_EPD_WIDTH * BAO_EPD_HEIGHT) / 4u];
    static uint8_t pl_lsb[BAO_EPD_PLANE_BYTES];
    static uint8_t pl_msb[BAO_EPD_PLANE_BYTES];
    static uint8_t pl_lsb2[BAO_EPD_PLANE_BYTES];
    static uint8_t pl_msb2[BAO_EPD_PLANE_BYTES];
    static uint8_t dither_1b[BAO_EPD_PLANE_BYTES];

    /* Top rows 0..15 pure black (0), bottom rows 464..479 pure white (255), middle smooth ramp + adversarial extremes */
    for (uint32_t y = 0u; y < BAO_EPD_HEIGHT; ++y) {
        for (uint32_t x = 0u; x < BAO_EPD_WIDTH; ++x) {
            uint8_t v;
            if (y < 16u) {
                v = 0u;
            } else if (y >= 464u) {
                v = 255u;
            } else if (y >= 200u && y < 240u) {
                v = ((x ^ y) & 1u) ? 255u : 0u; /* High-frequency extreme stress for clamp [-255..510] */
            } else {
                v = (uint8_t)((x * 255u) / (BAO_EPD_WIDTH - 1u));
            }
            gray8[y * BAO_EPD_WIDTH + x] = v;
        }
    }

    CHECK(bao_epd_dither_atkinson_gray4(gray8, BAO_EPD_WIDTH, BAO_EPD_HEIGHT,
                                        gray2, pl_lsb, pl_msb) == BAO_OK,
          "Atkinson 8-bpp -> 4-gray dithering on full 800x480 frame (0 UBSan overflow)");
    CHECK(bao_epd_encode_gray4_planes(gray2, BAO_EPD_WIDTH, BAO_EPD_HEIGHT,
                                      pl_lsb2, pl_msb2) == BAO_OK &&
          memcmp(pl_lsb, pl_lsb2, BAO_EPD_PLANE_BYTES) == 0 &&
          memcmp(pl_msb, pl_msb2, BAO_EPD_PLANE_BYTES) == 0,
          "bao_epd_encode_gray4_planes matches direct Atkinson plane output bit-for-bit");

    /* Pure black rows must be 0x00 in both planes; pure white rows at bottom must be 0xFF */
    CHECK(pl_lsb[0] == 0x00u && pl_msb[0] == 0x00u &&
          pl_lsb[BAO_EPD_PLANE_BYTES - 1u] == 0xFFu &&
          pl_msb[BAO_EPD_PLANE_BYTES - 1u] == 0xFFu,
          "Atkinson preserves pure black (0x00) and pure white (0xFF) endpoints");

    CHECK(bao_epd_dither_atkinson_1bpp(gray8, BAO_EPD_WIDTH, BAO_EPD_HEIGHT, dither_1b) == BAO_OK &&
          dither_1b[0] == 0x00u && dither_1b[BAO_EPD_PLANE_BYTES - 1u] == 0xFFu,
          "Atkinson 1-bpp dithering produces clean monochrome planes with 0 overflow");

    g_tests_passed++;
    printf("  [PASS] test_10_epd_4way_rotation_involution_and_atkinson_dither\n");
}

/* Helper to format a genuine MBR + FAT32 partition image in g_hw.sd_sectors[0..511] */
static void build_mock_fat32_ereader_card(const uint8_t *book_48k) {
    memset(g_hw.sd_sectors, 0, sizeof(g_hw.sd_sectors));

    /* LBA 0: MBR with Partition 0 = type 0x0C (FAT32 LBA), start LBA=8, length=496 sectors */
    uint8_t *mbr = g_hw.sd_sectors[0];
    mbr[446 + 4]  = 0x0Cu;
    mbr[446 + 8]  = 8u;
    mbr[446 + 12] = (uint8_t)(496u & 0xFFu);
    mbr[446 + 13] = (uint8_t)((496u >> 8) & 0xFFu);
    mbr[510] = 0x55u;
    mbr[511] = 0xAAu;

    /* LBA 8: FAT32 VBR/BPB (512 B/sec, 4 sec/clus = 2 KiB/clus, rsvd=2, 2 FATs x 2 secs, root=2) */
    uint8_t *vbr = g_hw.sd_sectors[8];
    vbr[0]  = 0xEBu; vbr[1] = 0x58u; vbr[2] = 0x90u;
    memcpy(&vbr[3], "BAOFAT32", 8u);
    vbr[11] = 0x00u; vbr[12] = 0x02u; /* 512 B/sector */
    vbr[13] = 4u;                     /* 4 sectors/cluster (2048 B) */
    vbr[14] = 2u;    vbr[15] = 0u;    /* 2 reserved sectors -> FAT1 @ LBA 10, FAT2 @ LBA 12, Data @ LBA 14 */
    vbr[16] = 2u;                     /* 2 FATs */
    vbr[32] = (uint8_t)(496u & 0xFFu);
    vbr[33] = (uint8_t)((496u >> 8) & 0xFFu);
    vbr[36] = 2u;                     /* fat_sz_32 = 2 sectors/FAT */
    vbr[44] = 2u;                     /* root_cluster = 2 */
    vbr[510] = 0x55u;
    vbr[511] = 0xAAu;

    /* Helper macro to write FAT32 entry into both FAT1 (LBA 10..11) and FAT2 (LBA 12..13) */
    #define SET_MOCK_FAT(clus, val) do { \
        uint32_t _bo = (uint32_t)(clus) * 4u; \
        uint32_t _si = _bo / 512u; \
        uint32_t _eo = _bo % 512u; \
        uint32_t _v  = (val); \
        for (uint32_t _f = 0u; _f < 2u; ++_f) { \
            uint8_t *_p = &g_hw.sd_sectors[10u + _f * 2u + _si][_eo]; \
            _p[0] = (uint8_t)(_v & 0xFFu); _p[1] = (uint8_t)((_v >> 8) & 0xFFu); \
            _p[2] = (uint8_t)((_v >> 16) & 0xFFu); _p[3] = (uint8_t)((_v >> 24) & 0xFFu); \
        } \
    } while (0)
    #define CLUS_LBA(c) (14u + (((uint32_t)(c) - 2u) * 4u))

    SET_MOCK_FAT(0u, 0x0FFFFFF8u);
    SET_MOCK_FAT(1u, 0x0FFFFFFFu);
    SET_MOCK_FAT(2u, 0x0FFFFFFFu); /* Root dir */
    SET_MOCK_FAT(3u, 0x0FFFFFFFu); /* /BOOKS subdir */
    SET_MOCK_FAT(4u, 0x0FFFFFFFu); /* LFN novel file (1500 B) */
    /* Malicious cyclic FAT chains: 5 -> 6 -> 5 (2-cycle) and 7 -> 7 (self-loop)! */
    SET_MOCK_FAT(5u, 6u);
    SET_MOCK_FAT(6u, 5u);
    SET_MOCK_FAT(7u, 7u);

    /* 48,000 B book = 24 clusters (24 * 2048 = 49,152 B): clusters 10..20 -> jump to 25..37! */
    uint32_t book_clusters[24];
    for (uint32_t i = 0u; i < 11u; ++i) book_clusters[i] = 10u + i;      /* 10..20 */
    for (uint32_t i = 11u; i < 24u; ++i) book_clusters[i] = 25u + (i - 11u); /* 25..37 */
    for (uint32_t i = 0u; i < 24u; ++i) {
        SET_MOCK_FAT(book_clusters[i], (i + 1u < 24u) ? book_clusters[i + 1u] : 0x0FFFFFFFu);
        uint32_t off = i * 2048u;
        uint32_t rem = (48000u > off) ? (48000u - off) : 0u;
        uint32_t take = (rem > 2048u) ? 2048u : rem;
        if (take > 0u) {
            memcpy(g_hw.sd_sectors[CLUS_LBA(book_clusters[i])], book_48k + off, take);
        }
    }

    /* Populate cluster 4 with LFN test payload (1500 B) */
    uint8_t *c4_ptr = g_hw.sd_sectors[CLUS_LBA(4u)];
    for (uint32_t i = 0u; i < 1500u; ++i) {
        c4_ptr[i] = (uint8_t)((i * 7u + 0x21u) & 0xFFu);
    }

    /* Root Dir (Cluster 2): entry 0 = "BOOKS      " directory -> cluster 3 */
    uint8_t *root_sec = g_hw.sd_sectors[CLUS_LBA(2u)];
    memcpy(&root_sec[0], "BOOKS      ", 11u);
    root_sec[11] = BAO_FAT32_ATTR_DIRECTORY;
    root_sec[26] = 3u;

    /* /BOOKS Dir (Cluster 3):
     *   Entry 0: "BOOK01  XTC" -> cluster 10, size 48000
     *   Entry 1..2: VFAT LFN "LongNovel_Ch01.xtc" + short "LONGNO~1XTC" -> cluster 4, size 1500
     *   Entry 4: "CYCLIC  BIN" -> cluster 5, forged size 524288
     *   Entry 5: "SELFLOOPBIN" -> cluster 7, forged size 524288 */
    uint8_t *bdir = g_hw.sd_sectors[CLUS_LBA(3u)];
    memcpy(&bdir[0], "BOOK01  XTC", 11u);
    bdir[11] = BAO_FAT32_ATTR_ARCHIVE;
    bdir[26] = 10u;
    bdir[28] = (uint8_t)(48000u & 0xFFu);
    bdir[29] = (uint8_t)((48000u >> 8) & 0xFFu);

    const uint8_t short_lfn[11] = { 'L','O','N','G','N','O','~','1','X','T','C' };
    uint8_t chk = 0u;
    for (int i = 0; i < 11; ++i) chk = (uint8_t)((((chk & 1u) ? 0x80u : 0u) + (chk >> 1) + short_lfn[i]));
    static const char k_lfn_str[] = "LongNovel_Ch01.xtc"; /* 18 chars -> seq 2 (chars 13..17) + seq 1 (chars 0..12) */
    static const uint8_t k_offs[13] = { 1,3,5,7,9, 14,16,18,20,22,24, 28,30 };

    uint8_t *lfn2 = &bdir[32];
    memset(lfn2, 0xFFu, 32u);
    lfn2[0] = 0x42u; lfn2[11] = 0x0Fu; lfn2[12] = 0u; lfn2[13] = chk; lfn2[26] = 0u; lfn2[27] = 0u;
    for (uint32_t k = 0u; k < 13u; ++k) {
        uint32_t idx = 13u + k;
        uint16_t ch = (idx < sizeof(k_lfn_str)) ? (uint8_t)k_lfn_str[idx] : 0xFFFFu;
        lfn2[k_offs[k]] = (uint8_t)(ch & 0xFFu);
        lfn2[k_offs[k] + 1u] = (uint8_t)(ch >> 8);
    }

    uint8_t *lfn1 = &bdir[64];
    memset(lfn1, 0xFFu, 32u);
    lfn1[0] = 0x01u; lfn1[11] = 0x0Fu; lfn1[12] = 0u; lfn1[13] = chk; lfn1[26] = 0u; lfn1[27] = 0u;
    for (uint32_t k = 0u; k < 13u; ++k) {
        uint16_t ch = (uint8_t)k_lfn_str[k];
        lfn1[k_offs[k]] = (uint8_t)(ch & 0xFFu);
        lfn1[k_offs[k] + 1u] = (uint8_t)(ch >> 8);
    }

    uint8_t *s_ent = &bdir[96];
    memcpy(s_ent, short_lfn, 11u);
    s_ent[11] = BAO_FAT32_ATTR_ARCHIVE;
    s_ent[26] = 4u;
    s_ent[28] = (uint8_t)(1500u & 0xFFu);
    s_ent[29] = (uint8_t)((1500u >> 8) & 0xFFu);

    uint8_t *cyc = &bdir[128];
    memcpy(cyc, "CYCLIC  BIN", 11u);
    cyc[11] = BAO_FAT32_ATTR_ARCHIVE;
    cyc[26] = 5u;
    cyc[30] = 0x08u; /* 524,288 B forged size */

    uint8_t *slp = &bdir[160];
    memcpy(slp, "SELFLOOPBIN", 11u);
    slp[11] = BAO_FAT32_ATTR_ARCHIVE;
    slp[26] = 7u;
    slp[30] = 0x08u;

    #undef SET_MOCK_FAT
    #undef CLUS_LBA
}

static void test_11_sd_cmd18_cmd25_fat32_cyclic_guard_and_msc_mutex(void) {
    static uint8_t expected_book[BAO_EPD_PLANE_BYTES];
    static uint8_t read_book[BAO_EPD_PLANE_BYTES];
    for (uint32_t i = 0u; i < BAO_EPD_PLANE_BYTES; ++i) {
        expected_book[i] = (uint8_t)(((i * 43u) ^ (i >> 7) ^ 0x5Au) & 0xFFu);
    }

    hw_reset_all();
    mock_set_ext_pin(PIN_SD_CD_N, true); /* Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted */
    build_mock_fat32_ereader_card(expected_book);

    bao_sd_ctx_t sd;
    bao_blkdev_t blkdev;
    CHECK(bao_bio_dma_init() == BAO_OK, "BIO Core 3 DMA init for CMD18/CMD25");
    CHECK(bao_sd_mount(&sd) == BAO_OK, "SD mount on formatted FAT32 card");
    /* Override CSD mock default capacity (1024) to match 512-sector mock array */
    sd.sector_count = MOCK_SD_SECTORS;
    bao_sd_fill_blkdev(&sd, &blkdev);

    /* --- 1. Direct Multi-Block CMD25 (ACMD23 + 0xFC + 0xFD) & CMD18 (+ CMD12) + BIO Core 3 DMA --- */
    static uint8_t multi_wr[12u * 512u]; /* 6 KiB = 8-sec (4 KiB) + 4-sec (2 KiB) BIO DMA chunks */
    static uint8_t multi_rd[12u * 512u];
    for (size_t i = 0u; i < sizeof(multi_wr); ++i) {
        multi_wr[i] = (uint8_t)((i * 19u + 7u) & 0xFFu);
    }
    uint32_t dma_chunks_before = sd.bio_dma_4k_chunks;
    CHECK(bao_sd_write_sectors(&sd, 420u, 12u, multi_wr) == BAO_OK, "CMD25 12-sector multi-block write");
    CHECK(g_hw.sd_acmd23_count >= 1u && g_hw.sd_cmd25_count == 1u &&
          g_hw.sd_stop_tran_0xfd_count == 1u && sd.cmd25_multi_writes == 1u,
          "CMD25 issued ACMD23 pre-erase + 0xFC blocks + 0xFD STOP_TRAN token");
    CHECK(bao_sd_read_sectors(&sd, 420u, 12u, multi_rd) == BAO_OK, "CMD18 12-sector multi-block read");
    CHECK(g_hw.sd_cmd18_count == 1u && g_hw.sd_cmd12_count == 1u && sd.cmd18_multi_reads == 1u &&
          (sd.bio_dma_4k_chunks - dma_chunks_before) == 4u &&
          memcmp(multi_wr, multi_rd, sizeof(multi_wr)) == 0,
          "CMD18 + CMD12 + 4x BIO Core 3 700 MHz DMA chunks bit-exact");

    /* R1-M15: Mid-CMD25 write error MUST send 0xFD STOP_TRAN token before releasing CS! */
    uint32_t stop_fd_before = g_hw.sd_stop_tran_0xfd_count;
    g_hw.sd_inject_cmd25_data_crc_err = true;
    CHECK(bao_sd_write_sectors(&sd, 440u, 4u, multi_wr) == BAO_ERR_IO &&
          g_hw.sd_stop_tran_0xfd_count == (stop_fd_before + 1u) && !g_hw.sd_in_multi_write,
          "R1-M15: CMD25 error path sends 0xFD STOP_TRAN token before releasing CS!");

    /* --- 2. FAT32 MBR Partition Mount, 8.3 + VFAT LFN Lookup & 48,000 B E-Book Read --- */
    bao_fat32_vol_t vol;
    memset(&vol, 0, sizeof(vol));
    CHECK(bao_fat32_mount(&vol, &blkdev) == BAO_OK && vol.vbr_lba == 8u &&
          vol.sec_per_clus == 4u && vol.max_clusters == 122u,
          "FAT32 mounted MBR partition-0 (type 0x0C) cleanly");

    bao_fat32_file_t book_file;
    CHECK(bao_fat32_open_path(&vol, "/books/book01.xtc", &book_file) == BAO_OK &&
          book_file.file_size == 48000u,
          "Case-insensitive 8.3 subdirectory lookup /books/book01.xtc");

    uint32_t got = 0u;
    uint32_t cmd18_before = sd.cmd18_multi_reads;
    CHECK(bao_fat32_read(&book_file, 0u, read_book, BAO_EPD_PLANE_BYTES, &got) == BAO_OK &&
          got == BAO_EPD_PLANE_BYTES && memcmp(read_book, expected_book, BAO_EPD_PLANE_BYTES) == 0 &&
          sd.cmd18_multi_reads > cmd18_before,
          "48,000 B book page streamed across non-contiguous clusters via CMD18 bursts bit-exact!");

    /* Arbitrary unaligned byte-offset read across sector & cluster boundary (offset 2035..2099) */
    uint8_t slice[64];
    CHECK(bao_fat32_read(&book_file, 2035u, slice, sizeof(slice), &got) == BAO_OK &&
          got == sizeof(slice) && memcmp(slice, expected_book + 2035u, sizeof(slice)) == 0,
          "Arbitrary unaligned cross-cluster byte-offset bao_fat32_read exact");

    /* VFAT Long File Name case-insensitive lookup */
    bao_fat32_file_t lfn_file;
    uint8_t lfn_data[1500];
    CHECK(bao_fat32_open_path(&vol, "/BOOKS/longnovel_ch01.XTC", &lfn_file) == BAO_OK &&
          lfn_file.file_size == 1500u &&
          bao_fat32_read(&lfn_file, 0u, lfn_data, sizeof(lfn_data), &got) == BAO_OK &&
          got == 1500u && lfn_data[0] == 0x21u && lfn_data[1499] == (uint8_t)((1499u * 7u + 0x21u) & 0xFFu),
          "VFAT Long File Name (LFN) case-insensitive lookup & read exact");

    /* --- 3. Atomic Single-Sector Bookmark Save/Load & CRC-32 Tamper Detection --- */
    bao_fat32_bookmark_t bm_in, bm_out;
    memset(&bm_in, 0, sizeof(bm_in));
    memcpy(bm_in.book_path, "/BOOKS/BOOK01.XTC", 18u);
    bm_in.byte_offset       = 144000u;
    bm_in.page_index        = 3u;
    bm_in.total_pages       = 120u;
    bm_in.orientation       = (uint8_t)BAO_EPD_ROT_90;
    bm_in.frontlight_pct    = 35u;
    bm_in.warm_pct          = 55u;
    bm_in.fast_streak_count = 6u;
    bm_in.rtc_epoch         = 1797280000u;
    CHECK(bao_fat32_save_bookmark(&vol, &bm_in) == BAO_OK && vol.bookmark_lba != 0u,
          "Atomic single-sector bookmark saved to /BOOKMARK.BIN");
    CHECK(bao_fat32_load_bookmark(&vol, &bm_out) == BAO_OK &&
          bm_out.byte_offset == 144000u && bm_out.page_index == 3u &&
          bm_out.fast_streak_count == 6u && strcmp(bm_out.book_path, "/BOOKS/BOOK01.XTC") == 0,
          "Bookmark loaded with valid magic & IEEE CRC-32");
    /* Flip 1 bit in bookmark sector on disk -> MUST fail with BAO_ERR_CRC! */
    g_hw.sd_sectors[vol.bookmark_lba][16] ^= 0x04u;
    CHECK(bao_fat32_load_bookmark(&vol, &bm_out) == BAO_ERR_CRC,
          "1-bit corrupted bookmark sector rejected with BAO_ERR_CRC");
    g_hw.sd_sectors[vol.bookmark_lba][16] ^= 0x04u; /* Restore */

    /* --- 4. R1-M13: Malicious Cyclic FAT Rejection (5->6->5 and 8 GiB 7->7 Self-Loop in 1 Step!) --- */
    bao_fat32_file_t cyc_file, slp_file;
    uint32_t chain_len = 0u;
    CHECK(bao_fat32_open_path(&vol, "/BOOKS/CYCLIC.BIN", &cyc_file) == BAO_OK,
          "Opened directory entry pointing to cyclic cluster chain 5->6->5");
    CHECK(bao_fat32_validate_chain(&vol, cyc_file.first_cluster, &chain_len) == BAO_ERR_CORRUPT,
          "bao_fat32_validate_chain rejects 5->6->5 cyclic FAT chain with BAO_ERR_CORRUPT (0 hang!)");
    CHECK(bao_fat32_read(&cyc_file, 300000u, read_book, 4096u, &got) == BAO_ERR_CORRUPT,
          "bao_fat32_read seek rejects 5->6->5 cyclic FAT chain with BAO_ERR_CORRUPT (0 hang!)");
    CHECK(bao_fat32_open_path(&vol, "/BOOKS/SELFLOOP.BIN", &slp_file) == BAO_OK,
          "Opened directory entry pointing to self-referencing cluster 7->7");

    /* R1-M13 regression: Simulate an 8 GiB FAT32 volume (16,744,417 clusters) and prove Brent's O(1)
     * cycle detector catches self-loop 7->7 in <= 2 sector reads (< 1 ms, 0 WDT resets)! */
    uint32_t saved_max     = vol.max_clusters;
    uint32_t saved_max_id  = vol.max_cluster_id;
    vol.max_clusters       = 16744417u;
    vol.max_cluster_id     = 16744418u;
    uint32_t reads_before  = g_hw.sd_sector_reads_count;
    CHECK(bao_fat32_validate_chain(&vol, slp_file.first_cluster, &chain_len) == BAO_ERR_CORRUPT &&
          (g_hw.sd_sector_reads_count - reads_before) <= 2u,
          "R1-M13: Brent O(1) detector catches 7->7 self-loop on 8 GiB (16.7M-cluster) FAT32 in 1 step!");
    slp_file.cur_cluster_idx = 0u;
    CHECK(bao_fat32_read(&slp_file, 0u, read_book, BAO_EPD_PLANE_BYTES, &got) == BAO_ERR_CORRUPT,
          "R1-M13: bao_fat32_read immediately rejects self-loop 7->7 via Brent O(1) guard!");

    /* R1-M13: 2M-cluster volume with scattered out-of-bound file offset / chain fails in <= 4097 steps (< 64 ms) */
    vol.max_clusters   = 2000000u;
    vol.max_cluster_id = 2000001u;
    cyc_file.file_size = 64u * 1024u * 1024u;
    cyc_file.cur_cluster_idx = 0u;
    reads_before = g_hw.sd_sector_reads_count;
    CHECK(bao_fat32_read(&cyc_file, 20u * 1024u * 1024u, read_book, 512u, &got) == BAO_ERR_CORRUPT &&
          (g_hw.sd_sector_reads_count - reads_before) <= 16u,
          "R1-M13: 2M-cluster FAT32 lazy read enforces 4096-cluster bound & fails in < 64 ms!");
    vol.max_clusters   = saved_max;
    vol.max_cluster_id = saved_max_id;

    /* R1-L13: Verify SD SPI data CRC-16 corruption rejection & CSD v1.0 capacity parsing */
    uint8_t crc_sec[512];
    g_hw.sd_corrupt_next_read_crc = true;
    CHECK(bao_sd_read_sectors(&sd, 0u, 1u, crc_sec) == BAO_ERR_CRC,
          "R1-L13: Corrupted SD SPI data CRC-16 rejected with BAO_ERR_CRC!");
    bao_sd_ctx_t sd_v1;
    g_hw.sd_use_csd_v1 = true;
    g_hw.cw_regs[0]    = 0x0Du;
    CHECK(bao_sd_mount(&sd_v1) == BAO_OK && sd_v1.sector_count == 8192u,
          "R1-L13: CSD v1.0 (CSD_STRUCTURE=0) capacity parsed accurately (8192 sectors)");
    g_hw.sd_use_csd_v1 = false;

    /* --- 5. Strict FAT32 <-> USB MSC Mutual-Exclusion Lock --- */
    bao_usb_msc_ctx_t usb;
    memset(&usb, 0, sizeof(usb));
    CHECK(bao_storage_enter_usb_msc(&vol, &usb, &blkdev) == BAO_OK &&
          bao_storage_is_usb_msc_attached(&vol) && !vol.mounted && usb.connected,
          "bao_storage_enter_usb_msc flushes/unmounts FAT32 & connects Corigine UDC");
    CHECK(bao_fat32_open_path(&vol, "/BOOKS/BOOK01.XTC", &book_file) == BAO_ERR_LOCKED &&
          bao_fat32_read(&book_file, 0u, slice, 16u, &got) == BAO_ERR_LOCKED &&
          bao_fat32_save_bookmark(&vol, &bm_in) == BAO_ERR_LOCKED &&
          bao_fat32_mount(&vol, &blkdev) == BAO_ERR_LOCKED,
          "All bao_fat32_* I/O strictly forbidden (BAO_ERR_LOCKED) while USB MSC attached!");
    CHECK(bao_storage_exit_usb_msc(&vol, &usb) == BAO_OK &&
          !bao_storage_is_usb_msc_attached(&vol) && vol.mounted && !usb.connected,
          "bao_storage_exit_usb_msc disconnects USB (PC13 SE0) & cleanly remounts FAT32");
    CHECK(bao_fat32_load_bookmark(&vol, &bm_out) == BAO_OK && bm_out.page_index == 3u,
          "FAT32 bookmark readable immediately after exiting USB MSC mode");

    g_tests_passed++;
    printf("  [PASS] test_11_sd_cmd18_cmd25_fat32_cyclic_guard_and_msc_mutex\n");
}

static void test_12_composite_usb_cdc_acm_and_msc_partial_rmw(void) {
    hw_reset_all();
    mock_set_ext_pin(PIN_SD_CD_N, true); /* Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted */
    g_hw.sd_sectors[0][510] = 0x55u;
    g_hw.sd_sectors[0][511] = 0xAAu;

    bao_sd_ctx_t sd;
    bao_blkdev_t blkdev;
    CHECK(bao_bio_dma_init() == BAO_OK && bao_sd_mount(&sd) == BAO_OK, "SD mount for composite USB");
    sd.sector_count = MOCK_SD_SECTORS;
    bao_sd_fill_blkdev(&sd, &blkdev);

    bao_usb_msc_ctx_t usb;
    CHECK(bao_udc_init(&usb, &blkdev) == BAO_OK, "Composite UDC init (MSC + CDC ACM)");

    /* Verify EP1 (PEI 2,3), EP2 CDC Data (PEI 4,5), and EP3 CDC Intr (PEI 6) are all enabled! */
    uint32_t expected_ep_mask = (1u << 2) | (1u << 3) | (1u << 4) | (1u << 5) | (1u << 6);
    CHECK((g_hw.udc_epenable & expected_ep_mask) == expected_ep_mask,
          "Composite endpoints enabled: EP1 MSC (PEI 2/3) + EP2 CDC Bulk (PEI 4/5) + EP3 CDC Intr (PEI 6)");

    uint32_t ev_i = 0u;
    uint8_t  ev_cyc = 1u;

    /* 1. GET_DESCRIPTOR(CONFIGURATION, wLen=255) -> full 98-byte Composite MSC + IAD + CDC ACM descriptor */
    CHECK(mock_usb_push_event(&usb, &ev_i, &ev_cyc,
                              0x02000680u, 0x00FF0000u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (1u << BAO_TRB_SETUP_TAG_SHIFT)) == 1 &&
          usb.last_ep0_tx_len == BAO_USB_CDC_CONFIG_TOTAL_LEN &&
          usb.ifram->ep0_stage[4] == 3u &&
          usb.ifram->ep0_stage[33] == BAO_USB_DESC_INTERFACE_ASSOC,
          "Full 98-byte Composite MSC + IAD + CDC ACM Configuration Descriptor returned");

    /* 2. SET_LINE_CODING (0x20: 921600 baud = 0x000E1000, 1 stop, no parity, 8 bits) + EP0 OUT completion */
    CHECK(mock_usb_push_event(&usb, &ev_i, &ev_cyc,
                              0x00002021u, 0x00070001u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (2u << BAO_TRB_SETUP_TAG_SHIFT)) == 1 &&
          usb.cdc_awaiting_line_coding,
          "CDC SET_LINE_CODING (0x20) armed EP0 OUT data stage");
    uint8_t lc[7] = { 0x00u, 0x10u, 0x0Eu, 0x00u, 0x00u, 0x00u, 0x08u }; /* 921600 8N1 */
    memcpy(usb.ifram->ep0_stage, lc, 7u);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, 1u, 0u) == 1 &&
          !usb.cdc_awaiting_line_coding && usb.cdc_line_coding.dw_dte_rate == 921600u &&
          usb.cdc_line_coding.b_data_bits == 8u,
          "CDC SET_LINE_CODING applied 921600 8N1 on EP0 OUT completion");

    /* 3. GET_LINE_CODING (0x21) reads back exact 7-byte 921600 8N1 coding */
    memset(usb.ifram->ep0_stage, 0, 16u);
    CHECK(mock_usb_push_event(&usb, &ev_i, &ev_cyc,
                              0x000021A1u, 0x00070001u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (3u << BAO_TRB_SETUP_TAG_SHIFT)) == 1 &&
          usb.last_ep0_tx_len == 7u && memcmp(usb.ifram->ep0_stage, lc, 7u) == 0,
          "CDC GET_LINE_CODING (0x21) returned exact 921600 8N1");

    /* 4. SET_CONTROL_LINE_STATE (0x22: DTR=1, RTS=1 -> wVal=0x0003) */
    CHECK(mock_usb_push_event(&usb, &ev_i, &ev_cyc,
                              0x00032221u, 0x00000001u, 0u,
                              (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (1u << BAO_TRB_SETUP_TAG_SHIFT)) == 1 &&
          usb.cdc_dtr && usb.cdc_rts,
          "CDC SET_CONTROL_LINE_STATE (0x22) latched DTR=1 & RTS=1");

    /* 5. Non-blocking CDC TX (bao_usb_cdc_write -> PEI 4) & RX (PEI 5 -> bao_usb_cdc_read) */
    static const char k_log_msg[] = "[X4P] Page 42 rendered in 185 ms\r\n";
    uint32_t written = 0u;
    CHECK(bao_usb_cdc_write(&usb, (const uint8_t *)k_log_msg,
                            (uint32_t)(sizeof(k_log_msg) - 1u), &written) == BAO_OK &&
          written == (uint32_t)(sizeof(k_log_msg) - 1u) && usb.cdc_tx_inflight &&
          memcmp(usb.ifram->ep_stage[BAO_UDC_CDC_PEI_IN], k_log_msg, written) == 0,
          "bao_usb_cdc_write staged console text into IFRAM PEI 4 & rang doorbell");
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_CDC_PEI_IN, 0u) == 1 &&
          !usb.cdc_tx_inflight,
          "CDC PEI 4 TRANSFER_EVENT cleared cdc_tx_inflight");

    static const char k_host_cmd[] = "stat --battery\n";
    uint32_t cmd_len = (uint32_t)(sizeof(k_host_cmd) - 1u);
    memcpy(usb.ifram->ep_stage[BAO_UDC_CDC_PEI_OUT], k_host_cmd, cmd_len);
    CHECK(mock_usb_pump_xfer(&usb, &ev_i, &ev_cyc, BAO_UDC_CDC_PEI_OUT,
                             BAO_UDC_HS_BULK_MPS - cmd_len) == 1,
          "CDC PEI 5 incoming RX packet processed & re-primed");
    uint8_t rx_out[32];
    uint32_t rx_got = 0u;
    CHECK(bao_usb_cdc_read(&usb, rx_out, sizeof(rx_out), &rx_got) == BAO_OK &&
          rx_got == cmd_len && memcmp(rx_out, k_host_cmd, cmd_len) == 0,
          "bao_usb_cdc_read non-blocking round-trip exact");

    /* 6. MSC Partial-Sector Read-Modify-Write (bao_msc_write_bytes / bao_msc_read_bytes) */
    for (uint32_t s = 20u; s <= 22u; ++s) {
        memset(g_hw.sd_sectors[s], (int)(0xA0u + s), 512u);
    }
    /* Write 600 bytes starting at LBA 20 + byte_offset 300 (spans LBA 20[300..511] + LBA 21[0..387]) */
    uint8_t patch[600], rd_patch[600];
    for (uint32_t i = 0u; i < sizeof(patch); ++i) {
        patch[i] = (uint8_t)((i * 11u + 0x55u) & 0xFFu);
    }
    CHECK(bao_msc_write_bytes(&usb, 20u, 300u, patch, sizeof(patch)) == BAO_OK,
          "bao_msc_write_bytes cross-sector partial RMW");
    CHECK(g_hw.sd_sectors[20][299] == (0xA0u + 20u) &&
          g_hw.sd_sectors[21][388] == (0xA0u + 21u),
          "Partial-sector RMW preserved untouched prefix (LBA20[0..299]) and suffix (LBA21[388..511])!");
    CHECK(bao_msc_read_bytes(&usb, 20u, 300u, rd_patch, sizeof(rd_patch)) == BAO_OK &&
          memcmp(patch, rd_patch, sizeof(patch)) == 0,
          "bao_msc_read_bytes cross-sector partial readback exact");

    g_tests_passed++;
    printf("  [PASS] test_12_composite_usb_cdc_acm_and_msc_partial_rmw\n");
}

static void test_13_button_debounce_gt911_gestures_and_3tier_sleep_policy(void) {
    static uint8_t fb[BAO_EPD_PLANE_BYTES];
    memset(fb, 0xFFu, sizeof(fb));

    hw_reset_all();
    /* Idle active-LOW buttons start HIGH */
    mock_set_ext_pin(PIN_BTN_PWR_SENSE_N, true);
    mock_set_ext_pin(PIN_BTN_UP_LEFT_N,   true);
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N,  true);
    mock_set_ext_pin(PIN_SD_CD_N,         true); /* Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted */
    build_mock_fat32_ereader_card(fb);

    g_hw.epd_sim_type = BAO_EPD_CTRL_UC8279;
    g_hw.epd_sim_flg  = 0x13u;
    uint8_t ver_8279[5] = { 0x00u, 0x00u, 0x68u, 0xFFu, 0xFFu };
    memcpy(g_hw.epd_sim_ver, ver_8279, 5u);
    mock_set_ext_pin(PIN_EPD_BUSY, true);

    /* Valid GT911 config table */
    g_hw.gt_cfg[0] = 0x41u;
    g_hw.gt_cfg[0x804Du - 0x8047u] = 0x05u;
    uint8_t csum = 0u;
    for (int i = 0; i < 184; ++i) csum = (uint8_t)(csum + g_hw.gt_cfg[i]);
    g_hw.gt_cfg[184] = (uint8_t)(0u - csum);

    bao_epd_ctx_t        epd;
    bao_sd_ctx_t         sd;
    bao_blkdev_t         blkdev;
    bao_fat32_vol_t      vol;
    bao_gt911_ctx_t      touch;
    bao_frontlight_ctx_t fl;
    bao_wifi_ctx_t       wifi;
    bao_ereader_ctx_t    reader;
    memset(&vol, 0, sizeof(vol));
    memset(&touch, 0, sizeof(touch));
    memset(&fl, 0, sizeof(fl));
    memset(&wifi, 0, sizeof(wifi));

    /* --- 1. < 3100 mV Low-Battery Guard BEFORE powering GT911 / TPS22919 Wi-Fi / Frontlight --- */
    CHECK(bao_ereader_guard_power_touch(&touch, 3050u) == BAO_ERR_LOW_BATTERY &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN) == 0u,
          "< 3100 mV guard blocks powering GT911 (PB0 stays LOW OFF)");
    CHECK(bao_ereader_guard_power_wifi(&wifi, 3099u, 20000000u) == BAO_ERR_LOW_BATTERY &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u,
          "< 3100 mV guard blocks powering TPS22919 Wi-Fi (PB15 stays LOW OFF)");
    CHECK(bao_ereader_guard_power_frontlight(&fl, 3000u, 50u, 50u) == BAO_ERR_LOW_BATTERY &&
          mock_gpio_pin_level(PIN_FL_BOOST_EN) == 0u,
          "< 3100 mV guard blocks powering Frontlight boost (PB3 stays LOW OFF)");

    /* Healthy 3850 mV allows peripheral bring-up */
    CHECK(bao_i2c0_init(BAO_I2C0_SPEED_HZ) == BAO_OK &&
          bao_ereader_guard_power_touch(&touch, 3850u) == BAO_OK &&
          bao_ereader_guard_power_frontlight(&fl, 3850u, 30u, 40u) == BAO_OK &&
          bao_epd_init(&epd, BAO_EPD_DEFAULT_SPI_HZ) == BAO_OK &&
          bao_sd_mount(&sd) == BAO_OK,
          "Healthy 3850 mV brings up GT911, Frontlight, EPD & microSD");
    sd.sector_count = MOCK_SD_SECTORS;
    bao_sd_fill_blkdev(&sd, &blkdev);
    CHECK(bao_fat32_mount(&vol, &blkdev) == BAO_OK, "FAT32 mount for e-reader policy");

    uint32_t t_ms = 1000u;
    bao_ereader_policy_init(&reader, &epd, &sd, &vol, &touch, &fl, &wifi, fb, t_ms);
    memcpy(reader.bookmark.book_path, "/BOOKS/BOOK01.XTC", 18u);
    reader.bookmark.byte_offset = 96000u;
    reader.bookmark.page_index  = 2u;

    /* --- 2. Physical Button Debouncer (25 ms hysteresis, short-click vs >= 700 ms long-press) --- */
    bao_btn_events_t bev;
    /* 12 ms contact bounce on SW_DN_RIGHT (< 25 ms) -> MUST emit NONE! */
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N, false);
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    t_ms += 12u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    CHECK(bev.ev[BAO_BTN_ID_DN_RIGHT] == BAO_BTN_EVT_NONE, "12 ms bounce rejected (< 25 ms hysteresis)");
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N, true);
    t_ms += 30u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    CHECK(bev.ev[BAO_BTN_ID_DN_RIGHT] == BAO_BTN_EVT_NONE, "Bounce release emits NONE");

    /* Clean short click on SW_DN_RIGHT (held 80 ms >= 25 ms, < 700 ms) */
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N, false);
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    t_ms += 30u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev); /* Latches stable_down */
    t_ms += 80u;
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N, true);
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    t_ms += 30u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    CHECK(bev.ev[BAO_BTN_ID_DN_RIGHT] == BAO_BTN_EVT_SHORT_CLICK,
          "Debounced short press+release emits BAO_BTN_EVT_SHORT_CLICK");

    /* Long press on SW_UP_LEFT (>= 700 ms hold -> fires LONG_PRESS once, release emits NONE) */
    mock_set_ext_pin(PIN_BTN_UP_LEFT_N, false);
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    t_ms += 30u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    t_ms += 710u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    CHECK(bev.ev[BAO_BTN_ID_UP_LEFT] == BAO_BTN_EVT_LONG_PRESS,
          ">= 700 ms hold emits BAO_BTN_EVT_LONG_PRESS");
    mock_set_ext_pin(PIN_BTN_UP_LEFT_N, true);
    t_ms += 30u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    t_ms += 30u;
    bao_ereader_poll_buttons(&reader, t_ms, &bev);
    CHECK(bev.ev[BAO_BTN_ID_UP_LEFT] == BAO_BTN_EVT_NONE,
          "Release after LONG_PRESS does not double-fire SHORT_CLICK");

    /* --- 3. GT911 Gesture Classifier: Palm Rejection, Swipes, Left-Margin FL Drag, Tap Zones & Home --- */
    bao_touch_snapshot_t snap;
    bao_gesture_event_t  gev;

    /* A. Palm rejection via real GT911 poll reporting 5 contacts (0x85) -> GESTURE_NONE! */
    g_hw.gt_status = 0x85u; /* ready=1, 5 contacts (> 4!) */
    CHECK(bao_gt911_poll(&touch, &snap) == BAO_OK && snap.raw_count == 5u && snap.count == 4u,
          "GT911 poll safely caps points[] at 4 while reporting raw_count=5");
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms, &gev) == BAO_GESTURE_NONE &&
          gev.palm_rejected,
          "Palm rejection (> 4 contacts) suppresses gesture -> BAO_GESTURE_NONE");
    memset(&snap, 0, sizeof(snap));
    snap.buffer_ready = true; /* Real finger lift frame (count=0, buffer_ready=1) clears palm latch */
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 20u, &gev) == BAO_GESTURE_NONE,
          "Lift after palm emits BAO_GESTURE_NONE");

    /* A2. R1-L15: Single-blob large contact (count=1, size=135 > 120) -> palm rejection! */
    snap.buffer_ready = true;
    snap.count = 1u; snap.raw_count = 1u;
    snap.points[0].x = 400u; snap.points[0].y = 240u; snap.points[0].size = 135u;
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 25u, &gev) == BAO_GESTURE_NONE &&
          gev.palm_rejected,
          "R1-L15: Single-contact blob with size=135 (> 120) triggers palm rejection!");
    snap.count = 0u; snap.raw_count = 0u; snap.points[0].size = 0u;
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 35u, &gev) == BAO_GESTURE_NONE,
          "Lift after size>120 palm clears suppression cleanly");

    /* B. Swipe left (500,240 -> [no new frame!] -> 380,250 -> [no new frame!] -> lift): R1-M16! */
    snap.buffer_ready = true;
    snap.count = 1u; snap.raw_count = 1u; snap.points[0].x = 500u; snap.points[0].y = 240u;
    (void)bao_touch_classify_gesture(&reader.gesture, &snap, t_ms, &gev);
    /* Interleave buffer_ready=false ("no new frame", count=0): MUST preserve tracking (no false tap)! */
    bao_touch_snapshot_t idle_snap;
    memset(&idle_snap, 0, sizeof(idle_snap)); /* buffer_ready = false, count = 0 */
    CHECK(bao_touch_classify_gesture(&reader.gesture, &idle_snap, t_ms + 10u, &gev) == BAO_GESTURE_NONE &&
          gev.no_new_frame && reader.gesture.tracking,
          "R1-M16: buffer_ready=0 preserves active gesture tracking instead of synthesizing false lift!");
    snap.points[0].x = 380u; snap.points[0].y = 250u;
    (void)bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 40u, &gev);
    CHECK(bao_touch_classify_gesture(&reader.gesture, &idle_snap, t_ms + 50u, &gev) == BAO_GESTURE_NONE &&
          reader.gesture.tracking,
          "R1-M16: Second buffer_ready=0 poll mid-swipe still preserves tracking");
    snap.count = 0u; snap.raw_count = 0u; /* Real finger lift with buffer_ready = true */
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 60u, &gev) == BAO_GESTURE_SWIPE_LEFT,
          "Swipe left classified cleanly across interleaved no-new-frame polls");

    /* C. Swipe right (200,240 -> 340,230: dx=+140, dy=-10) */
    snap.buffer_ready = true;
    snap.count = 1u; snap.raw_count = 1u; snap.points[0].x = 200u; snap.points[0].y = 240u;
    (void)bao_touch_classify_gesture(&reader.gesture, &snap, t_ms, &gev);
    snap.points[0].x = 340u; snap.points[0].y = 230u;
    (void)bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 40u, &gev);
    snap.count = 0u; snap.raw_count = 0u;
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 60u, &gev) == BAO_GESTURE_SWIPE_RIGHT,
          "Swipe right classified");

    /* D. Vertical frontlight-brightness drag along left margin (x=32 < 64, y: 360 -> 120, dy=-240) */
    snap.count = 1u; snap.raw_count = 1u; snap.points[0].x = 32u; snap.points[0].y = 360u;
    (void)bao_touch_classify_gesture(&reader.gesture, &snap, t_ms, &gev);
    snap.points[0].x = 36u; snap.points[0].y = 120u;
    (void)bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 50u, &gev);
    snap.count = 0u; snap.raw_count = 0u;
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 70u, &gev) == BAO_GESTURE_FL_BRIGHTNESS_DRAG &&
          gev.fl_brightness_delta_pct == 50,
          "Left-margin upward drag (240/480 px) -> +50% frontlight brightness delta");

    /* E. Left (< 200), Center (200..599), and Right (>= 600) reading tap zones + Home tap/long */
    const uint16_t tap_xs[3] = { 100u, 400u, 720u };
    const bao_gesture_type_t exp_taps[3] = {
        BAO_GESTURE_TAP_LEFT_PREV, BAO_GESTURE_TAP_CENTER_MENU, BAO_GESTURE_TAP_RIGHT_NEXT
    };
    for (int z = 0; z < 3; ++z) {
        snap.count = 1u; snap.raw_count = 1u; snap.points[0].x = tap_xs[z]; snap.points[0].y = 240u;
        (void)bao_touch_classify_gesture(&reader.gesture, &snap, t_ms, &gev);
        snap.count = 0u; snap.raw_count = 0u;
        CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms + 30u, &gev) == exp_taps[z],
              "Reading tap zone classified");
    }
    memset(&snap, 0, sizeof(snap));
    snap.buffer_ready = true;
    snap.home_tap_event = true;
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms, &gev) == BAO_GESTURE_HOME_TAP,
          "Capacitive Home tap classified");
    snap.home_tap_event = false;
    snap.buffer_ready = false; /* Motionless hold with buffer_ready == false */
    snap.home_long_press_event = true;
    CHECK(bao_touch_classify_gesture(&reader.gesture, &snap, t_ms, &gev) == BAO_GESTURE_HOME_LONG_PRESS,
          "Capacitive Home 700 ms long-press classified");

    /* --- 4. 3-Tier Sleep State Machine: ACTIVE_READING -> 5s LIGHT_IDLE -> 300s DEEP_STANDBY --- */
    /* Perform 1 fast EPD refresh so epd.screen_on == true and fast_streak_count == 5 */
    CHECK(bao_epd_refresh_fast(&epd, fb, NULL, 0u, 0u, 800u, 480u) == BAO_OK && epd.screen_on,
          "EPD screen_on active during reading");
    epd.fast_streak_count = 5u;
    epd.pages_since_full  = 17u;
    bao_ereader_note_activity(&reader, t_ms);
    CHECK(reader.power_state == BAO_PWR_ACTIVE_READING, "Starts in ACTIVE_READING");

    /* Advance 5,000 ms -> LIGHT_IDLE (EPD POF + FAT32 clean unmount + SD pad-float shutdown) */
    g_hw.epd_log_count = 0u;
    t_ms += BAO_EREADER_LIGHT_IDLE_MS;
    CHECK(bao_ereader_policy_tick(&reader, t_ms, false) == BAO_OK &&
          reader.power_state == BAO_PWR_LIGHT_IDLE && !epd.screen_on &&
          !vol.mounted && vol.auto_remount_after_idle && !sd.mounted &&
          mock_gpio_pin_level(PIN_SD_PWR_EN) == 0u,
          "R1-M15: 5 s inactivity transitions ACTIVE_READING -> LIGHT_IDLE (EPD POF + FAT32 unmounted + SD PC9=0 OFF)");
    int idx02 = -1;
    CHECK(epd_log_has_cmd(0x02u, &idx02) && !epd_log_has_cmd(0x07u, NULL),
          "LIGHT_IDLE sent EPD POF (0x02) without DSLP (0x07)");

    /* R1-M15: Next FAT32 file read after LIGHT_IDLE automatically re-powers SD & remounts FAT32! */
    bao_ereader_note_activity(&reader, t_ms);
    CHECK(reader.power_state == BAO_PWR_ACTIVE_READING, "Activity wakes LIGHT_IDLE -> ACTIVE_READING");
    sd.sector_count = MOCK_SD_SECTORS; /* Mock card capacity preserved for remount */
    bao_fat32_file_t auto_book;
    uint8_t auto_slice[32];
    uint32_t auto_got = 0u;
    CHECK(bao_fat32_open_path(&vol, "/BOOKS/BOOK01.XTC", &auto_book) == BAO_OK &&
          vol.mounted && sd.mounted &&
          bao_fat32_read(&auto_book, 0u, auto_slice, sizeof(auto_slice), &auto_got) == BAO_OK &&
          auto_got == sizeof(auto_slice),
          "R1-M15: Automatic SD + FAT32 remount on first file read after LIGHT_IDLE succeeds!");

    g_hw.epd_log_count = 0u;
    t_ms += BAO_EREADER_DEEP_STANDBY_MS;
    CHECK(bao_ereader_policy_tick(&reader, t_ms, false) == BAO_OK &&
          reader.power_state == BAO_PWR_DEEP_STANDBY && reader.sleep_banner_rendered,
          "300 s inactivity transitions to DEEP_STANDBY & renders sleep banner");
    int idx07 = -1;
    CHECK(epd_log_has_cmd(0x07u, &idx07) && g_hw.epd_log[idx07].first_bytes[0] == 0xA5u,
          "DEEP_STANDBY issued bao_epd_deep_sleep() (0x07 0xA5)");
    CHECK(g_hw.aoram[(BAO_AORAM_EREADER_MAGIC_ADDR  - BAO_AORAM_BASE) / 4u] == BAO_EREADER_SLEEP_COOKIE &&
          g_hw.aoram[(BAO_AORAM_EREADER_OFFSET_ADDR - BAO_AORAM_BASE) / 4u] == 96000u &&
          (g_hw.aoram[(BAO_AORAM_EREADER_STREAK_ADDR - BAO_AORAM_BASE) / 4u] & 0xFFFFu) == 5u &&
          g_hw.aoram_erratum_violations == 0u,
          "Bookmark & fast_streak_count=5 persisted in erratum-safe AORAM");
    CHECK(mock_gpio_pin_level(PIN_TOUCH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_RST_N) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_A] & (1u << 0)) == 0u &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_FL_BOOST_EN) == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 0u &&
          g_hw.pmu_pdar == BAO_PMU_PDAR_ENTER,
          "GT911 (PB0=0, TOUCH_RST_N=0, PU=0), Wi-Fi (PB15=0), SD (PC9=0), Periph (PA2=0) & FL cut before ~520 uA PD");

    g_tests_passed++;
    printf("  [PASS] test_13_button_debounce_gt911_gestures_and_3tier_sleep_policy\n");
}

static void queue_mock_esp_hosted_reply(uint32_t slot, const uint8_t *payload,
                                        uint16_t payload_len, bool corrupt_crc) {
    uint8_t *f = g_hw.wifi_rpc_replies[slot];
    uint16_t total = (uint16_t)(BAO_ESP_HOSTED_HDR_SIZE + payload_len);
    memset(f, 0, sizeof(g_hw.wifi_rpc_replies[slot]));
    f[0] = BAO_ESP_HOSTED_IF_PRIV;
    f[2] = (uint8_t)(payload_len & 0xFFu);
    f[3] = (uint8_t)(payload_len >> 8);
    f[4] = BAO_ESP_HOSTED_HDR_SIZE;
    if (payload && payload_len > 0u) {
        memcpy(&f[BAO_ESP_HOSTED_HDR_SIZE], payload, payload_len);
    }
    uint32_t sum = 0u;
    for (uint16_t i = 0u; i < total; ++i) {
        sum += f[i];
    }
    uint16_t chk = (uint16_t)(sum & 0xFFFFu);
    if (corrupt_crc) {
        chk ^= 0xFFFFu;
    }
    f[6] = (uint8_t)(chk & 0xFFu);
    f[7] = (uint8_t)(chk >> 8);
    g_hw.wifi_rpc_reply_lens[slot] = total;
}

static void test_14_esp_hosted_wifi_book_sync_to_fat32_and_auto_poweroff(void) {
    static uint8_t dummy_book[BAO_EPD_PLANE_BYTES];
    memset(dummy_book, 0xE7u, sizeof(dummy_book));

    hw_reset_all();
    mock_set_ext_pin(PIN_SD_CD_N, true); /* Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted */
    mock_set_ext_pin(PIN_WIFI_HANDSHAKE,  true);
    mock_set_ext_pin(PIN_WIFI_DATA_READY, true);
    build_mock_fat32_ereader_card(dummy_book);

    bao_sd_ctx_t    sd;
    bao_blkdev_t    blkdev;
    bao_fat32_vol_t vol;
    bao_wifi_ctx_t  wifi;
    memset(&vol, 0, sizeof(vol));
    memset(&wifi, 0, sizeof(wifi));

    CHECK(bao_bio_dma_init() == BAO_OK && bao_sd_mount(&sd) == BAO_OK, "SD mount for Wi-Fi sync");
    sd.sector_count = MOCK_SD_SECTORS;
    bao_sd_fill_blkdev(&sd, &blkdev);
    CHECK(bao_fat32_mount(&vol, &blkdev) == BAO_OK, "FAT32 mount for Wi-Fi sync");

    /* Prepare 600-byte book streamed in 3 ESP-Hosted RPC chunks (240 + 240 + 120) over BIO Core 0! */
    uint8_t cloud_book[600];
    for (uint32_t i = 0u; i < sizeof(cloud_book); ++i) {
        cloud_book[i] = (uint8_t)(((i * 37u) + 0x41u) & 0xFFu);
    }

    /* Frame 0: CONNECT_AP OK reply (status=0, rssi=-45, ip=192.168.1.42) */
    uint8_t ap_ok[6] = { BAO_WIFI_RPC_STATUS_OK, (uint8_t)(-45), 192u, 168u, 1u, 42u };
    queue_mock_esp_hosted_reply(0u, ap_ok, sizeof(ap_ok), false);

    /* Frames 1..3: FETCH_BOOK_CHUNK replies (240B, 240B, 120B + EOF=1) */
    const uint16_t chunk_lens[3] = { 240u, 240u, 120u };
    uint32_t off = 0u;
    for (uint32_t c = 0u; c < 3u; ++c) {
        uint8_t pkt[8u + 240u];
        uint16_t clen = chunk_lens[c];
        pkt[0] = BAO_WIFI_RPC_STATUS_OK;
        pkt[1] = (c == 2u) ? 1u : 0u; /* eof */
        pkt[2] = (uint8_t)(clen & 0xFFu);
        pkt[3] = (uint8_t)(clen >> 8);
        pkt[4] = (uint8_t)(600u & 0xFFu);
        pkt[5] = (uint8_t)((600u >> 8) & 0xFFu);
        pkt[6] = 0u;
        pkt[7] = 0u;
        memcpy(&pkt[8], cloud_book + off, clen);
        queue_mock_esp_hosted_reply(1u + c, pkt, (uint16_t)(8u + clen), false);
        off += clen;
    }
    g_hw.wifi_rpc_queue_count = 4u;
    g_hw.wifi_rpc_queue_idx   = 0u;

    uint8_t  sync_scratch[1024];
    uint32_t synced_bytes = 0u;
    CHECK(bao_wifi_sync_book_to_fat32(&wifi, &vol, "BaoLibrary5G", "Hunter42",
                                      0x2026BA01u, "/BOOKS/SYNC01.XTC",
                                      sync_scratch, sizeof(sync_scratch),
                                      &synced_bytes) == BAO_OK &&
          synced_bytes == 600u && g_hw.wifi_rpc_queue_idx == 4u,
          "ESP-Hosted BIO Core 0 Wi-Fi synced 3-chunk 600 B book into FAT32 /BOOKS/SYNC01.XTC!");

    /* Verify request opcodes captured by BIO Core 0 SPI slave */
    CHECK(g_hw.wifi_rpc_captured[0][BAO_ESP_HOSTED_HDR_SIZE] == BAO_WIFI_RPC_OP_CONNECT_AP &&
          g_hw.wifi_rpc_captured[1][BAO_ESP_HOSTED_HDR_SIZE] == BAO_WIFI_RPC_OP_FETCH_BOOK_CHUNK,
          "Captured BIO Core 0 SPI request frames match CONNECT_AP (0x10) & FETCH_BOOK_CHUNK (0x20)");

    /* Verify guaranteed 0.1 uA PB15=0 TPS22919DCKR auto-power-off & 9-pin float on completion! */
    uint32_t wifi_pb_mask = (1u << 4) | (1u << 5) | (1u << 6) | (1u << 7) |
                            (1u << 8) | (1u << 9) | (1u << 10);
    CHECK(!wifi.powered && mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_B] & wifi_pb_mask) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & wifi_pb_mask) == 0u,
          "PB15=0 (0.1 uA TPS22919DCKR OFF) & all Wi-Fi pins floated PU=0 on sync completion!");

    /* Read synced file back from FAT32 and verify bit-for-bit equality! */
    bao_fat32_file_t synced_file;
    uint8_t verify_buf[600];
    uint32_t rd_len = 0u;
    CHECK(bao_fat32_open_path(&vol, "/BOOKS/SYNC01.XTC", &synced_file) == BAO_OK &&
          synced_file.file_size == 600u &&
          bao_fat32_read(&synced_file, 0u, verify_buf, sizeof(verify_buf), &rd_len) == BAO_OK &&
          rd_len == 600u && memcmp(verify_buf, cloud_book, 600u) == 0,
          "Synced e-book read back from FAT32 matches cloud payload bit-for-bit!");

    /* --- Error Path Verification: Corrupted ESP-Hosted CRC mid-sync MUST still drive PB15=0! --- */
    queue_mock_esp_hosted_reply(0u, ap_ok, sizeof(ap_ok), false);
    uint8_t bad_chunk[16] = { BAO_WIFI_RPC_STATUS_OK, 1u, 8u, 0u, 8u, 0u, 0u, 0u };
    queue_mock_esp_hosted_reply(1u, bad_chunk, sizeof(bad_chunk), true); /* Corrupt CRC! */
    g_hw.wifi_rpc_queue_count = 2u;
    g_hw.wifi_rpc_queue_idx   = 0u;

    CHECK(bao_wifi_sync_book_to_fat32(&wifi, &vol, "BaoLibrary5G", "Hunter42",
                                      0xDEAD0001u, "/BOOKS/BAD.XTC",
                                      sync_scratch, sizeof(sync_scratch),
                                      &synced_bytes) == BAO_ERR_CRC &&
          synced_bytes == 0u,
          "Corrupted ESP-Hosted chunk rejected with BAO_ERR_CRC (not written to FAT32)");
    CHECK(!wifi.powered && mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (1u << 15)) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_B] & wifi_pb_mask) == 0u,
          "Guaranteed PB15=0 (0.1 uA TPS22919DCKR OFF) even on mid-sync error!");

    g_tests_passed++;
    printf("  [PASS] test_14_esp_hosted_wifi_book_sync_to_fat32_and_auto_poweroff\n");
}

static uint32_t g_mock_boot0_jump_calls = 0u;
static void mock_boot0_app_entry_callback(void) {
    g_mock_boot0_jump_calls++;
}

static bool bytes_appear_in_blob(const uint8_t *blob, size_t blob_len,
                                 const uint8_t *needle, size_t needle_len) {
    if (needle_len == 0u || blob_len < needle_len) {
        return false;
    }
    for (size_t off = 0u; off <= (blob_len - needle_len); ++off) {
        if (memcmp(blob + off, needle, needle_len) == 0) {
            return true;
        }
    }
    return false;
}

static void test_15_boot0_rom_anti_rollback_external_key_and_7_verified_kernels(void) {
    /*
     * Closes NEW-1, NEW-4, NEW-10, NEW-12, R1-C03, R2-M7, R1-H06, R1-H11 & R1-M10:
     *   1. Loads BOTH shipped `bao_boot0_rom.bin` (32 KiB @ 0x6006_0000) AND
     *      `bao_x4p_firmware.bin` (@ 0x6006_8000, entry 0x6006_8300) via argv[0]-relative paths.
     *   2. Confirms ALL 7 silicon-verified RV32IM kernel ByteArrays appear verbatim in BOTH binaries!
     *   3. Verifies Stage-A enforces `[0x6006_8000, 0x603D_A000)` RRAM write bounds (`0` unimplemented CSRs),
     *      hands off classified reset cause (PMU wake vs WDT vs POR) via `'BHND'` AORAM mailbox (`0x5030_0020`),
     *      rejects Ed25519 small-order identity point `{0x01, 0x00...}`, and enforces non-volatile
     *      32-byte staged RRAM (`0x6016_0000`) monotonic anti-rollback even when `AOBUREG[0..7]` is zeroed!
     */
    static const uint8_t k_m1_cw2017[20] = {
        0x93,0x12,0x25,0x00, 0x33,0x05,0x55,0x00, 0x13,0x05,0x85,0x00,
        0x13,0x55,0x45,0x00, 0x67,0x80,0x00,0x00
    };
    static const uint8_t k_m1_fl_split[44] = {
        0xb3,0x02,0xb5,0x02, 0x93,0x82,0x22,0x03, 0x93,0xd2,0x22,0x00,
        0x37,0x13,0x00,0x00, 0x13,0x03,0xb3,0x47, 0xb3,0x82,0x62,0x02,
        0x93,0xd2,0x12,0x01, 0xb3,0x05,0x55,0x40, 0x13,0x93,0x05,0x01,
        0x33,0x65,0x53,0x00, 0x67,0x80,0x00,0x00
    };
    static const uint8_t k_m1_msc_lba[32] = {
        0xb3,0x32,0xa6,0x00, 0x33,0x03,0xa6,0x40, 0xb3,0x33,0xb3,0x00,
        0x33,0x3e,0xb0,0x00, 0xb3,0xe2,0x72,0x00, 0x93,0xb2,0x12,0x00,
        0x33,0xf5,0xc2,0x01, 0x67,0x80,0x00,0x00
    };
    static const uint8_t k_m1_gt911[20] = {
        0x93,0x02,0xf0,0x1d, 0xb3,0x82,0xb2,0x40, 0x93,0x92,0x02,0x01,
        0x33,0xe5,0xa2,0x00, 0x67,0x80,0x00,0x00
    };
    static const uint8_t k_m8_ct_eq4[36] = {
        0xb3,0x42,0xe5,0x00, 0x33,0xc3,0xf5,0x00, 0xb3,0xe2,0x62,0x00,
        0x33,0x43,0x06,0x01, 0xb3,0xe2,0x62,0x00, 0x33,0xc3,0x16,0x01,
        0xb3,0xe2,0x62,0x00, 0x13,0xb5,0x12,0x00, 0x67,0x80,0x00,0x00
    };
    static const uint8_t k_m8_boot_gate[48] = {
        0xb3,0x42,0xd5,0x00, 0x13,0xf3,0x35,0x00, 0xb3,0xe2,0x62,0x00,
        0x33,0xb3,0xe5,0x00, 0xb3,0xe2,0x62,0x00, 0xb3,0x83,0xc5,0x00,
        0x33,0xb3,0x77,0x00, 0xb3,0xe2,0x62,0x00, 0x93,0xb2,0x12,0x00,
        0x33,0xb3,0x75,0x00, 0x33,0xf5,0x62,0x00, 0x67,0x80,0x00,0x00
    };
    static const uint8_t k_m8_wdt_reload[16] = {
        0xb7,0xb2,0x00,0x00, 0x93,0x82,0x62,0xae, 0x33,0x05,0x55,0x02,
        0x67,0x80,0x00,0x00
    };

    /* NEW-1: Confirm 0x6005_0000 is forbidden vendor boot1 while 0x6006_0000..0x6006_7FFF is valid user RRAM! */
    CHECK(bao_addr_is_tamper_write_forbidden(0x60050000u, 4u) &&
          !bao_addr_is_tamper_write_forbidden(BAO_BOOT0_ROM_ADDR, BAO_BOOT0_ROM_SIZE) &&
          BAO_BOOT0_ROM_ADDR == 0x60060000u && BAO_BOOT0_ROM_SIZE == 0x00008000u &&
          BAO_APP_SLOT_BASE == 0x60068000u && BAO_APP_ENTRY_ADDR == 0x60068300u,
          "NEW-1: Stage-A sits in valid user RRAM 0x6006_0000..0x6006_7FFF (32 KiB) & Stage-B at 0x6006_8000!");

    /* NEW-12: Reject Ed25519 small-order identity point ({0x01, 0x00...}) on pubkey or R! */
    uint8_t id_pt[32];
    uint8_t zero_sig[64];
    memset(id_pt, 0, sizeof(id_pt));
    memset(zero_sig, 0, sizeof(zero_sig));
    id_pt[0]    = 0x01u;
    zero_sig[0] = 0x01u; /* R = identity, S = 0 -> [0]B == O + [h]O if small-order weren't rejected! */
    CHECK(bao_ed25519_is_small_order_point(id_pt) &&
          !bao_ed25519_verify(zero_sig, (const uint8_t *)"NEW12", 5u, id_pt) &&
          !bao_ed25519_verify(zero_sig, (const uint8_t *)"NEW12", 5u, BAO_BOOT0_OTP_ROOT_PUBKEY),
          "NEW-12: Ed25519 verifier strictly rejects small-order identity pubkey & R == {0x01, 0x00...}!");

    size_t boot0_len = 0u, app_len = 0u;
    uint8_t *boot0_bin = read_file_all("bao_boot0_rom.bin", &boot0_len);
    uint8_t *app_bin   = read_file_all("bao_x4p_firmware.bin", &app_len);
    CHECK(boot0_bin != NULL && boot0_len > 256u && boot0_len <= BAO_BOOT0_ROM_SIZE,
          "NEW-1: Loaded immutable Stage-A bao_boot0_rom.bin (32 KiB @ 0x6006_0000)");
    CHECK(app_bin != NULL && app_len > BAO_BOOT1_HDR_SIZE,
          "Loaded signed Stage-B application bao_x4p_firmware.bin (@ 0x6006_8000)");

    /* R1-H11: Verify ALL 7/7 silicon-verified RV32IM ByteArrays exist verbatim in BOTH binaries! */
    const uint8_t *kernels[7] = {
        k_m1_cw2017, k_m1_fl_split, k_m1_msc_lba, k_m1_gt911,
        k_m8_ct_eq4, k_m8_boot_gate, k_m8_wdt_reload
    };
    const size_t k_lens[7] = { 20u, 44u, 32u, 20u, 36u, 48u, 16u };
    for (uint32_t k = 0u; k < 7u; ++k) {
        CHECK(bytes_appear_in_blob(app_bin, app_len, kernels[k], k_lens[k]),
              "R1-H11: Silicon-verified RV32IM kernel ByteArray present verbatim in bao_x4p_firmware.bin");
        CHECK(bytes_appear_in_blob(boot0_bin, boot0_len, kernels[k], k_lens[k]),
              "R1-H11: Silicon-verified RV32IM kernel ByteArray present verbatim in bao_boot0_rom.bin");
    }

    /* Load actual Stage-A bao_boot0_rom.bin into simulated 0x6006_0000 RRAM! */
    bao_sig_in_flash_t app_hdr;
    memcpy(&app_hdr, app_bin, sizeof(app_hdr));
    CHECK(app_hdr.jal_instruction == BAO_SIG_JAL_OVER_SIGBLOCK &&
          app_hdr.sealed.function_code == (uint32_t)BAO_FUNC_APP,
          "Stage-B SignatureInFlash has jal +0x300 (0x3000006F) & FunctionCode::App (0x100000)");

    /* 1. Stage-A PC13 DFU recovery BEFORE signature verification (corrupted Stage-B still enters DFU!) */
    hw_reset_all();
    memcpy(g_hw.stage_a_rram, boot0_bin, boot0_len);
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, false); /* SW_PROG held LOW */
    g_mock_boot0_jump_calls = 0u;
    bao_boot0_set_mock_jump_hook(mock_boot0_app_entry_callback);
    bao_boot0_set_mock_dfu_pump_hook(NULL);
    uint8_t bricked_img[1024];
    memset(bricked_img, 0xDEu, sizeof(bricked_img));
    bao_boot0_handoff_t hoff;
    CHECK(bao_boot0_verify_and_handoff(bricked_img, sizeof(bricked_img), &hoff) == BAO_OK &&
          hoff.dfu_recovery_entered &&
          !hoff.jumped_to_app && g_mock_boot0_jump_calls == 0u,
          "Stage-A enters USB DFU recovery on PC13 LOW even when Stage-B is corrupted!");

    /* 2. Stage-A classifies PMU wake (RCU_RST_STAT) -> writes 'BHND' (0x5030_0020) -> commits dual-slot A/B
     *    0x6016_0000..0x6016_003F anti-rollback journal -> jumps to 0x6006_8300 (zero PMP CSRs!) */
    hw_reset_all();
    memcpy(g_hw.stage_a_rram, boot0_bin, boot0_len);
    g_hw.rcu_rst_stat = BAO_RCU_STAT_PMU_WAKE;
    g_hw.pmu_wkupstat = BAO_PMU_WAKE_PF0;
    g_hw.aobureg[0]   = 3u;
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, true);
    init_valid_cw2017_mv(4200u, 90u);
    g_mock_boot0_jump_calls = 0u;
    CHECK(bao_boot0_verify_and_handoff(app_bin, app_len, &hoff) == BAO_OK &&
          hoff.jumped_to_app && hoff.jump_target_addr == BAO_APP_ENTRY_ADDR &&
          hoff.stage_a_rram_bounds_guarded &&
          memcmp(g_hw.stage_a_rram, boot0_bin, boot0_len) == 0 &&
          g_hw.rcu_rst_stat == 0u &&
          g_hw.aoram[(BAO_AORAM_HANDOFF_BASE - BAO_AORAM_BASE) / 4u] == BAO_AORAM_HANDOFF_MAGIC &&
          g_mock_boot0_jump_calls == 1u,
          "Stage-A commits dual-slot 0x6016_0000..3F ARB without altering Stage-A bytes & jumps to 0x6006_8300!");

    bao_boot_ctx_t stage_b_boot;
    bao_epd_ctx_t  stage_b_epd;
    static uint8_t stage_b_fb[BAO_EPD_PLANE_BYTES];
    g_hw.epd_sim_type = BAO_EPD_CTRL_SSD1677;
    mock_set_ext_pin(PIN_EPD_BUSY, false);
    CHECK(bao_boot_stage_b_consume_handoff(&stage_b_boot, &stage_b_epd, stage_b_fb, 5000u) == BAO_OK &&
          stage_b_boot.reset_cause == BAO_RST_PMU_WAKE_PF0 &&
          stage_b_boot.boot_count == 4u &&
          stage_b_boot.verified_entry_addr == BAO_APP_ENTRY_ADDR,
          "NEW-10: Stage-B recovers exact BAO_RST_PMU_WAKE_PF0 & boot_count=4 from AORAM (NOT COLD_POR)!");

    /* 3. Forged Stage-B signature -> Stage-A refuses to jump and enters DFU recovery! */
    hw_reset_all();
    memcpy(g_hw.stage_a_rram, boot0_bin, boot0_len);
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    init_valid_cw2017_mv(4200u, 90u);
    g_mock_boot0_jump_calls = 0u;
    uint8_t *forged_bin = (uint8_t *)malloc(app_len);
    CHECK(forged_bin != NULL, "Alloc forged_bin");
    memcpy(forged_bin, app_bin, app_len);
    forged_bin[4u] ^= 0x80u;
    CHECK(bao_boot0_verify_and_handoff(forged_bin, app_len, &hoff) == BAO_ERR_BAD_SIG &&
          hoff.dfu_recovery_entered && !hoff.jumped_to_app && g_mock_boot0_jump_calls == 0u,
          "Stage-A rejects forged Stage-B Ed25519ph signature with 0 jumps & enters USB DFU recovery!");
    free(forged_bin);

    /* 4. Disjoint 32-Byte Staged NV RRAM (0x6016_0000) Anti-Rollback survives ZEROED AOBUREG! */
    hw_reset_all();
    memcpy(g_hw.stage_a_rram, boot0_bin, boot0_len);
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    init_valid_cw2017_mv(4200u, 90u);
    CHECK(bao_boot0_commit_anti_rollback(2u) == BAO_OK &&
          bao_otp_read_monotonic_version() == 2u &&
          g_hw.rram_staged_32b_commits >= 1u &&
          memcmp(g_hw.stage_a_rram, boot0_bin, boot0_len) == 0,
          "Committed anti_rollback=2 to 32B staged RRAM at 0x6016_0000 with ZERO mutations to Stage-A!");
    /* Simulate complete battery pull + POR + AORSTn: zero ALL volatile AOBUREG[0..7]! */
    memset(g_hw.aobureg, 0, sizeof(g_hw.aobureg));
    CHECK(g_hw.aobureg[BAO_OTP_THERM_AOBUREG_IDX] == 0u &&
          g_hw.aobureg[BAO_OTP_VER_AOBUREG_IDX] == 0u &&
          bao_otp_read_monotonic_version() == 2u,
          "After zeroing AOBUREG[0..7], bao_otp_read_monotonic_version() STILL reads 2 from 0x6016_0000!");
    CHECK(bao_boot0_commit_anti_rollback(1u) == BAO_ERR_ROLLBACK,
          "Downward anti-rollback commit rejected after AOBUREG wipe");
    g_mock_boot0_jump_calls = 0u;
    CHECK(bao_boot0_verify_and_handoff(app_bin, app_len, &hoff) == BAO_ERR_ROLLBACK &&
          !hoff.jumped_to_app && g_mock_boot0_jump_calls == 0u,
          "Zeroing AOBUREG after committing floor=2 STILL rejects signed arb=1 image with BAO_ERR_ROLLBACK (-24)!");

    /* Also test large monotonic version jump (0x00020005) surviving AOBUREG wipe */
    CHECK(bao_boot0_commit_anti_rollback(0x00020005u) == BAO_OK,
          "Committed major jump 0x00020005 into 32B staged RRAM record at 0x6016_0000");
    memset(g_hw.aobureg, 0, sizeof(g_hw.aobureg));
    CHECK(bao_otp_read_monotonic_version() == 0x00020005u &&
          bao_boot0_commit_anti_rollback(0x00020004u) == BAO_ERR_ROLLBACK,
          "32B staged NV RRAM record at 0x6016_0000 survives AOBUREG wipe & blocks rollback!");

    bao_boot0_set_mock_jump_hook(NULL);
    free(boot0_bin);
    free(app_bin);
    g_tests_passed++;
    printf("  [PASS] test_15_boot0_rom_anti_rollback_external_key_and_7_verified_kernels\n");
}

typedef struct {
    const uint8_t *good_img;
    uint32_t       good_len;
    const uint8_t *bad_img;
    uint32_t       bad_len;
    uint32_t       ev_i;
    uint8_t        ev_cyc;
    uint32_t       phase;
    uint32_t       cur_off;
    uint16_t       cur_blk;
    bool           saw_bad_verify_err;
    bool           saw_good_dnload_idle;
} mock_dfu_host_state_t;

static mock_dfu_host_state_t g_dfu_host;

static void dfu_push_setup(bao_usb_msc_ctx_t *udc, uint8_t bm_req, uint8_t b_req,
                           uint16_t w_val, uint16_t w_idx, uint16_t w_len) {
    uint32_t dw0 = (uint32_t)bm_req | ((uint32_t)b_req << 8) | ((uint32_t)w_val << 16);
    uint32_t dw1 = (uint32_t)w_idx  | ((uint32_t)w_len << 16);
    uint32_t dw3 = (BAO_TRB_TYPE_SETUP_PKT << BAO_TRB_TYPE_SHIFT) | (1u << BAO_TRB_SETUP_TAG_SHIFT);
    bao_udc_trb_t *ev = &udc->ifram->event_ring[g_dfu_host.ev_i];
    ev->dw0 = dw0;
    ev->dw1 = dw1;
    ev->dw2 = 0u;
    ev->dw3 = (dw3 & ~BAO_TRB_CYCLE) | (g_dfu_host.ev_cyc & 1u);
    g_dfu_host.ev_i++;
    if (g_dfu_host.ev_i >= BAO_UDC_EV_RING_LEN) {
        g_dfu_host.ev_i = 0u;
        g_dfu_host.ev_cyc ^= 1u;
    }
    g_hw.udc_usbsts |= BAO_UDC_STS_EINT;
}

static void dfu_push_ep0_data_out_done(bao_usb_msc_ctx_t *udc, const uint8_t *src, uint16_t len) {
    memcpy(udc->ifram->ep0_stage, src, len);
    bao_udc_trb_t *ev = &udc->ifram->event_ring[g_dfu_host.ev_i];
    ev->dw0 = 0u;
    ev->dw1 = 0u;
    ev->dw2 = 0u;
    ev->dw3 = (BAO_TRB_TYPE_EV_TRANSFER << BAO_TRB_TYPE_SHIFT) |
              (1u << 16) | (g_dfu_host.ev_cyc & 1u);
    g_dfu_host.ev_i++;
    if (g_dfu_host.ev_i >= BAO_UDC_EV_RING_LEN) {
        g_dfu_host.ev_i = 0u;
        g_dfu_host.ev_cyc ^= 1u;
    }
    g_hw.udc_usbsts |= BAO_UDC_STS_EINT;
}

static void mock_dfu_host_pump_cb(bao_usb_msc_ctx_t *udc, uint32_t poll_iter) {
    (void)poll_iter;
    if (g_dfu_host.phase == 0u) {
        /* Phase 0: Upload forged/corrupt Stage-B image via 256B DFU_DNLOAD (0x01) chunks */
        if (g_dfu_host.cur_off < g_dfu_host.bad_len) {
            uint32_t rem = g_dfu_host.bad_len - g_dfu_host.cur_off;
            uint16_t chunk = (rem > 256u) ? 256u : (uint16_t)rem;
            dfu_push_setup(udc, 0x21u, BAO_USB_REQ_DFU_DNLOAD, g_dfu_host.cur_blk, 0u, chunk);
            (void)bao_udc_irq_handler(udc);
            dfu_push_ep0_data_out_done(udc, g_dfu_host.bad_img + g_dfu_host.cur_off, chunk);
            g_dfu_host.cur_off += chunk;
            g_dfu_host.cur_blk++;
        } else {
            /* Send DFU_DNLOAD(wLength=0) manifest trigger -> Stage-A must reject in SRAM! */
            dfu_push_setup(udc, 0x21u, BAO_USB_REQ_DFU_DNLOAD, g_dfu_host.cur_blk, 0u, 0u);
            g_dfu_host.phase = 1u;
        }
    } else if (g_dfu_host.phase == 1u) {
        /* Phase 1: Query DFU_GETSTATUS (0x03) -> verify errVERIFY + dfuERROR, then DFU_CLRSTATUS (0x04) */
        dfu_push_setup(udc, 0xA1u, BAO_USB_REQ_DFU_GETSTATUS, 0u, 0u, 6u);
        (void)bao_udc_irq_handler(udc);
        if (udc->ifram->ep0_stage[0] == BAO_DFU_ERR_VERIFY &&
            udc->ifram->ep0_stage[4] == BAO_DFU_STATE_ERROR) {
            g_dfu_host.saw_bad_verify_err = true;
        }
        dfu_push_setup(udc, 0x21u, BAO_USB_REQ_DFU_CLRSTATUS, 0u, 0u, 0u);
        g_dfu_host.cur_off = 0u;
        g_dfu_host.cur_blk = 0u;
        g_dfu_host.phase   = 2u;
    } else if (g_dfu_host.phase == 2u) {
        /* Phase 2: Stream complete valid signed Stage-B image in 256B DFU_DNLOAD chunks */
        while (g_dfu_host.cur_off < g_dfu_host.good_len) {
            uint32_t rem = g_dfu_host.good_len - g_dfu_host.cur_off;
            uint16_t chunk = (rem > 256u) ? 256u : (uint16_t)rem;
            dfu_push_setup(udc, 0x21u, BAO_USB_REQ_DFU_DNLOAD, g_dfu_host.cur_blk, 0u, chunk);
            (void)bao_udc_irq_handler(udc);
            dfu_push_ep0_data_out_done(udc, g_dfu_host.good_img + g_dfu_host.cur_off, chunk);
            (void)bao_udc_irq_handler(udc);

            if (g_dfu_host.cur_blk == 0u) {
                dfu_push_setup(udc, 0xA1u, BAO_USB_REQ_DFU_GETSTATUS, 0u, 0u, 6u);
                (void)bao_udc_irq_handler(udc);
                if (udc->ifram->ep0_stage[0] == BAO_DFU_STATUS_OK &&
                    udc->ifram->ep0_stage[4] == BAO_DFU_STATE_DNLOAD_IDLE) {
                    g_dfu_host.saw_good_dnload_idle = true;
                }
            }
            g_dfu_host.cur_off += chunk;
            g_dfu_host.cur_blk++;
        }
        /* Final DFU_DETACH (0x00) + DFU_DNLOAD(wLength=0) manifest -> verify -> RRAM write -> jump! */
        dfu_push_setup(udc, 0x21u, BAO_USB_REQ_DFU_DETACH, 0u, 0u, 0u);
        (void)bao_udc_irq_handler(udc);
        dfu_push_setup(udc, 0x21u, BAO_USB_REQ_DFU_DNLOAD, g_dfu_host.cur_blk, 0u, 0u);
        g_dfu_host.phase = 3u;
    }
}

static void test_16_stage_a_usb_dfu_recovery_after_corrupt_0x60068000(void) {
    /*
     * Closes NEW-5 End-to-End:
     *   1. Corrupts Stage-B RRAM at `0x6006_8000` (with PC13 HIGH, normal boot attempt!).
     *   2. Confirms Stage-A detects invalid Stage-B, write-locks Stage-A `0x6006_0000..0x6006_7FFF`,
     *      strictly rejects any RRAM write `< 0x6006_8000`, and enters `bao_boot0_run_usb_dfu_loop()`.
     *   3. First uploads a forged image via `DFU_DNLOAD` -> verifies Stage-A rejects it in Main SRAM
     *      `0x6102_0000` (`DFU_GETSTATUS == errVERIFY`, ZERO writes to `0x6006_8000`!).
     *   4. Sends `DFU_CLRSTATUS`, uploads real signed `bao_x4p_firmware.bin` via `DFU_DNLOAD`,
     *      verifies SRAM Ed25519 + anti-rollback + `entry_addr == 0x6006_8300`, programs RRAM
     *      `0x6006_8000`, verifies RRAM readback CRC-32, and jumps to `0x6006_8300`!
     */
    size_t app_len = 0u;
    uint8_t *app_bin = read_file_all("bao_x4p_firmware.bin", &app_len);
    CHECK(app_bin != NULL && app_len > BAO_BOOT1_HDR_SIZE && app_len <= sizeof(g_hw.stage_b_rram),
          "Loaded signed Stage-B bao_x4p_firmware.bin for USB DFU recovery test");

    /* Build a short tampered Stage-B SignatureInFlash image (corrupt Ed25519ph sig) for negative DFU gate */
    uint32_t bad_len = (uint32_t)(BAO_SIGBLOCK_LEN + 512u);
    uint8_t *bad_bin = (uint8_t *)malloc(bad_len);
    CHECK(bad_bin != NULL, "Alloc bad DFU image");
    memcpy(bad_bin, app_bin, bad_len);
    bao_sig_in_flash_t *bh = (bao_sig_in_flash_t *)(void *)bad_bin;
    bh->sealed.signed_len = bad_len - BAO_SIG_UNSIGNED_LEN;
    bh->signature[3] ^= 0x55u;

    hw_reset_all();
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true); /* PC13 NOT held — DFU triggered by corrupt 0x6006_8000! */
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, false);
    init_valid_cw2017_mv(4150u, 85u);

    /* Corrupt Stage-B RRAM at 0x6006_8000 (simulating torn OTA power loss) */
    memset(g_hw.stage_b_rram, 0xDEu, 1024u);

    /* Confirm Stage-A RRAM programmer strictly rejects writes < 0x6006_8000! */
    CHECK(bao_boot0_program_stage_b_rram(0x60060000u, app_bin, (uint32_t)app_len) == BAO_ERR_TAMPER_ADDR &&
          bao_boot0_program_stage_b_rram(0x60067FE0u, app_bin, (uint32_t)app_len) == BAO_ERR_TAMPER_ADDR &&
          g_hw.stage_b_rram[0] == 0xDEu,
          "NEW-5: Stage-A RRAM programmer strictly rejects any target < 0x6006_8000!");

    memset(&g_dfu_host, 0, sizeof(g_dfu_host));
    g_dfu_host.good_img = app_bin;
    g_dfu_host.good_len = (uint32_t)app_len;
    g_dfu_host.bad_img  = bad_bin;
    g_dfu_host.bad_len  = bad_len;
    g_dfu_host.ev_cyc   = 1u;

    g_mock_boot0_jump_calls = 0u;
    bao_boot0_set_mock_jump_hook(mock_boot0_app_entry_callback);
    bao_boot0_set_mock_dfu_pump_hook(mock_dfu_host_pump_cb);

    bao_boot0_handoff_t hoff;
    CHECK(bao_boot0_verify_and_handoff(NULL, 0u, &hoff) == BAO_OK,
          "NEW-5: Stage-A recovered corrupt 0x6006_8000 via real EP0 USB DFU 1.1 upload!");
    CHECK(g_dfu_host.saw_bad_verify_err && g_dfu_host.saw_good_dnload_idle &&
          hoff.dfu_recovery_entered && hoff.dfu_image_programmed &&
          hoff.dfu_programmed_bytes == (uint32_t)app_len &&
          hoff.anti_rollback_committed && hoff.committed_monotonic_ver >= 1u &&
          hoff.stage_a_rram_bounds_guarded &&
          hoff.jumped_to_app && hoff.jump_target_addr == BAO_APP_ENTRY_ADDR &&
          g_mock_boot0_jump_calls == 1u &&
          g_hw.rram_staged_32b_commits > (app_len / 32u) &&
          memcmp(g_hw.stage_b_rram, app_bin, app_len) == 0,
          "NEW-5: Forged DFU rejected in SRAM, valid signed Stage-B 32B-staged to 0x6006_8000, dual-slot ARB committed & jumped to 0x6006_8300!");

    bao_boot0_set_mock_dfu_pump_hook(NULL);
    bao_boot0_set_mock_jump_hook(NULL);
    free(bad_bin);
    free(app_bin);
    g_tests_passed++;
    printf("  [PASS] test_16_stage_a_usb_dfu_recovery_after_corrupt_0x60068000\n");
}
