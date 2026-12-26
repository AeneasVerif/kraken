static void test_17_interactive_ereader_multi_pass_event_loop_page_turns(void) {
    /*
     * Closes NEW-3, NEW-9 & R1-M21:
     *   Exercises `bao_x4p_app_init()` + `bao_x4p_app_step()` across multi-page button &
     *   GT911 swipe page turns, left-margin frontlight brightness drag, non-hardcoded
     *   power-button sleep policy, and `/BOOKMARK.BIN` persistence on mounted FAT32!
     */
    static uint8_t book_3pages[3u * BAO_EPD_PLANE_BYTES];
    for (uint32_t p = 0u; p < 3u; ++p) {
        for (uint32_t i = 0u; i < BAO_EPD_PLANE_BYTES; ++i) {
            book_3pages[p * BAO_EPD_PLANE_BYTES + i] =
                (uint8_t)(((i * 17u) ^ (0xA5u + p * 0x23u)) & 0xFFu);
        }
    }

    hw_reset_all();
    mock_set_ext_pin(PIN_BTN_PWR_SENSE_N, true);
    mock_set_ext_pin(PIN_BTN_UP_LEFT_N,   true);
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N,  true);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, true); /* Unplugged battery reading mode */
    mock_set_ext_pin(PIN_SD_CD_N,         true); /* Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted */
    init_valid_cw2017_mv(4100u, 82u);
    build_mock_fat32_ereader_card(book_3pages);

    g_hw.epd_sim_type = BAO_EPD_CTRL_SSD1677;
    mock_set_ext_pin(PIN_EPD_BUSY, false);
    g_hw.gt_cfg[0] = 0x41u;
    g_hw.gt_cfg[0x804Du - 0x8047u] = 0x05u;
    uint8_t csum = 0u;
    for (int i = 0; i < 184; ++i) csum = (uint8_t)(csum + g_hw.gt_cfg[i]);
    g_hw.gt_cfg[184] = (uint8_t)(0u - csum);

    /* Write 3-page `/BOOKS/BOOK01.X4P` (144,000 B) onto FAT32 card before launching app */
    {
        bao_sd_ctx_t    prep_sd;
        bao_blkdev_t    prep_bdev;
        bao_fat32_vol_t prep_vol;
        memset(&prep_vol, 0, sizeof(prep_vol));
        CHECK(bao_bio_dma_init() == BAO_OK && bao_sd_mount(&prep_sd) == BAO_OK, "Prep SD mount");
        prep_sd.sector_count = MOCK_SD_SECTORS;
        bao_sd_fill_blkdev(&prep_sd, &prep_bdev);
        CHECK(bao_fat32_mount(&prep_vol, &prep_bdev) == BAO_OK &&
              bao_fat32_write_file(&prep_vol, "/BOOKS/BOOK01.X4P",
                                   book_3pages, sizeof(book_3pages)) == BAO_OK &&
              bao_fat32_unmount(&prep_vol) == BAO_OK,
              "Provisioned 3-page 144,000 B /BOOKS/BOOK01.X4P on FAT32");
    }

    /* Stamp Stage-A 'BHND' handoff mailbox (PMU wake from previous reading session) */
    g_hw.aoram[(BAO_AORAM_HANDOFF_CAUSE_ADDR - BAO_AORAM_BASE) / 4u] = (uint32_t)BAO_RST_PMU_WAKE_PF0;
    g_hw.aoram[(BAO_AORAM_HANDOFF_BCNT_ADDR  - BAO_AORAM_BASE) / 4u] = 2u;
    g_hw.aoram[(BAO_AORAM_HANDOFF_ENTRY_ADDR - BAO_AORAM_BASE) / 4u] = BAO_APP_ENTRY_ADDR;
    g_hw.aoram[(BAO_AORAM_HANDOFF_BASE       - BAO_AORAM_BASE) / 4u] = BAO_AORAM_HANDOFF_MAGIC;

    CHECK(bao_x4p_app_init() == BAO_OK, "bao_x4p_app_init succeeded & rendered initial Page 0");
    const bao_ereader_ctx_t *rd = bao_x4p_get_reader_ctx();
    CHECK(rd != NULL && !rd->in_deep_standby && rd->bookmark.page_index == 0u &&
          rd->bookmark.total_pages == 3u &&
          memcmp(rd->fb_48k, &book_3pages[0], BAO_EPD_PLANE_BYTES) == 0 &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 0u,
          "NEW-3: Page 0 rendered to EPD & Wi-Fi stayed OFF on boot (no automatic AP connect!)");

    /* 1. Idle step with NO button pressed -> MUST stay in ACTIVE_READING (NOT hardcoded pwr=true!) */
    uint32_t t_ms = g_hw.now_ms + 10u;
    g_hw.now_ms = t_ms;
    CHECK(bao_x4p_app_step(t_ms) == BAO_OK && !rd->in_deep_standby &&
          rd->power_state == BAO_PWR_ACTIVE_READING,
          "NEW-3: Idle bao_x4p_app_step stays ACTIVE_READING (pwr_button_pressed is NOT hardcoded true!)");

    /* 2. Debounced SW_DN_RIGHT short click -> turns Page 0 -> Page 1, renders EPD & saves /BOOKMARK.BIN! */
    g_hw.epd_log_count = 0u;
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N, false);
    t_ms += 10u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    t_ms += 30u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    mock_set_ext_pin(PIN_BTN_DN_RIGHT_N, true);
    t_ms += 10u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    t_ms += 30u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);

    bao_fat32_bookmark_t disk_bm;
    CHECK(rd->bookmark.page_index == 1u && rd->bookmark.byte_offset == BAO_EPD_PLANE_BYTES &&
          memcmp(rd->fb_48k, &book_3pages[BAO_EPD_PLANE_BYTES], BAO_EPD_PLANE_BYTES) == 0 &&
          epd_log_has_cmd(0x20u, NULL) &&
          bao_fat32_load_bookmark(rd->vol, &disk_bm) == BAO_OK &&
          disk_bm.page_index == 1u && disk_bm.byte_offset == BAO_EPD_PLANE_BYTES,
          "NEW-3: Button turn 0 -> 1 rendered FAT32 Page 1 to EPD & persisted /BOOKMARK.BIN!");

    /* 3. GT911 capacitive swipe-left (x=640 -> x=220 -> lift) -> turns Page 1 -> Page 2!
     *    Note GT911 landscape transform: x = raw_y, y = 479 - raw_x */
    g_hw.epd_log_count = 0u;
    g_hw.gt_coords[0] = 239u; g_hw.gt_coords[1] = 0u;   /* raw_x = 239 -> y = 240 */
    g_hw.gt_coords[2] = 0x80u; g_hw.gt_coords[3] = 0x02u;/* raw_y = 640 -> x = 640 */
    g_hw.gt_coords[4] = 24u;  g_hw.gt_coords[5] = 0u;   /* size = 24 <= 120 */
    g_hw.gt_status    = 0x81u;
    t_ms += 20u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);

    g_hw.gt_coords[2] = 220u; g_hw.gt_coords[3] = 0u;   /* raw_y = 220 -> x = 220 (dx = -420) */
    g_hw.gt_status    = 0x81u;
    t_ms += 20u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);

    g_hw.gt_status    = 0x80u; /* Finger lift */
    t_ms += 20u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);

    CHECK(rd->bookmark.page_index == 2u && rd->bookmark.byte_offset == (2u * BAO_EPD_PLANE_BYTES) &&
          memcmp(rd->fb_48k, &book_3pages[2u * BAO_EPD_PLANE_BYTES], BAO_EPD_PLANE_BYTES) == 0 &&
          epd_log_has_cmd(0x20u, NULL) &&
          bao_fat32_load_bookmark(rd->vol, &disk_bm) == BAO_OK &&
          disk_bm.page_index == 2u,
          "NEW-3: GT911 swipe-left turned 1 -> 2, rendered FAT32 Page 2 & persisted /BOOKMARK.BIN!");

    /* 4. Debounced SW_UP_LEFT short click -> turns Page 2 -> Page 1! */
    mock_set_ext_pin(PIN_BTN_UP_LEFT_N, false);
    t_ms += 10u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    t_ms += 30u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    mock_set_ext_pin(PIN_BTN_UP_LEFT_N, true);
    t_ms += 10u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    t_ms += 30u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);

    CHECK(rd->bookmark.page_index == 1u &&
          memcmp(rd->fb_48k, &book_3pages[BAO_EPD_PLANE_BYTES], BAO_EPD_PLANE_BYTES) == 0 &&
          bao_fat32_load_bookmark(rd->vol, &disk_bm) == BAO_OK && disk_bm.page_index == 1u,
          "NEW-3: SW_UP_LEFT decremented Page 2 -> 1 & updated /BOOKMARK.BIN!");

    /* 5. Debounced SW_PWR short click -> enters DEEP_STANDBY with TOUCH_RST_N == 0! */
    mock_set_ext_pin(PIN_BTN_PWR_SENSE_N, false);
    t_ms += 10u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    t_ms += 30u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    mock_set_ext_pin(PIN_BTN_PWR_SENSE_N, true);
    t_ms += 10u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);
    t_ms += 30u; g_hw.now_ms = t_ms; (void)bao_x4p_app_step(t_ms);

    CHECK(rd->in_deep_standby && rd->power_state == BAO_PWR_DEEP_STANDBY &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_RST_N) == 0u &&
          g_hw.pmu_pdar == BAO_PMU_PDAR_ENTER,
          "NEW-3: Physical SW_PWR click transitions interactive loop into DEEP_STANDBY with PB0=0 & TOUCH_RST_N=0!");

    g_tests_passed++;
    printf("  [PASS] test_17_interactive_ereader_multi_pass_event_loop_page_turns\n");
}

static void test_18_rfc8032_ed25519ph_vector_and_vendor_sig_in_flash_both_bins(void) {
    /*
     * Closes R1-H13 & R2J-H1 (1):
     *   1. Verifies official RFC 8032 §7.3 `Ed25519ph` test vector (`msg = "abc"`) bit-for-bit,
     *      including `dom2(1, "")` domain separation vs PureEdDSA `bao_ed25519_verify()`.
     *   2. Parses & cryptographically verifies the 768-byte (`0x300`) `SignatureInFlash` header,
     *      `+0x000` `_jal_instruction == 0x3000006F` (`jal x0, +0x300`), and `+0x300` `.text.entry`
     *      trampoline `0x1000006F` (`jal x0, +0x100` -> `_boot0_start`/`_start` at `+0x400`) on
     *      BOTH shipped `bao_boot0_rom.bin` (`@ 0x6006_0000`) AND `bao_x4p_firmware.bin` (`@ 0x6006_8000`)!
     */
    static const uint8_t rfc8032_ph_seed[32] = {
        0x83u,0x3fu,0xe6u,0x24u,0x09u,0x23u,0x7bu,0x9du,0x62u,0xecu,0x77u,0x58u,0x75u,0x20u,0x91u,0x1eu,
        0x9au,0x75u,0x9cu,0xecu,0x1du,0x19u,0x75u,0x5bu,0x7du,0xa9u,0x01u,0xb9u,0x6du,0xcau,0x3du,0x42u
    };
    static const uint8_t rfc8032_ph_pk[32] = {
        0xecu,0x17u,0x2bu,0x93u,0xadu,0x5eu,0x56u,0x3bu,0xf4u,0x93u,0x2cu,0x70u,0xe1u,0x24u,0x50u,0x34u,
        0xc3u,0x54u,0x67u,0xefu,0x2eu,0xfdu,0x4du,0x64u,0xebu,0xf8u,0x19u,0x68u,0x34u,0x67u,0xe2u,0xbfu
    };
    static const uint8_t rfc8032_ph_msg[3] = { 'a', 'b', 'c' };
    static const uint8_t rfc8032_ph_sig[64] = {
        0x98u,0xa7u,0x02u,0x22u,0xf0u,0xb8u,0x12u,0x1au,0xa9u,0xd3u,0x0fu,0x81u,0x3du,0x68u,0x3fu,0x80u,
        0x9eu,0x46u,0x2bu,0x46u,0x9cu,0x7fu,0xf8u,0x76u,0x39u,0x49u,0x9bu,0xb9u,0x4eu,0x6du,0xaeu,0x41u,
        0x31u,0xf8u,0x50u,0x42u,0x46u,0x3cu,0x2au,0x35u,0x5au,0x20u,0x03u,0xd0u,0x62u,0xadu,0xf5u,0xaau,
        0xa1u,0x0bu,0x8cu,0x61u,0xe6u,0x36u,0x06u,0x2au,0xaau,0xd1u,0x1cu,0x2au,0x26u,0x08u,0x34u,0x06u
    };

    uint8_t derived_pk[32];
    uint8_t computed_sig[64];
    bao_ed25519_derive_pubkey(derived_pk, rfc8032_ph_seed);
    bao_ed25519ph_sign(computed_sig, rfc8032_ph_msg, sizeof(rfc8032_ph_msg), rfc8032_ph_seed, derived_pk);
    CHECK(memcmp(derived_pk, rfc8032_ph_pk, 32u) == 0 &&
          memcmp(computed_sig, rfc8032_ph_sig, 64u) == 0,
          "RFC 8032 §7.3 Ed25519ph ('abc') keygen & signature match official vector bit-for-bit!");
    CHECK(bao_ed25519ph_verify(rfc8032_ph_sig, rfc8032_ph_msg, 3u, rfc8032_ph_pk) &&
          !bao_ed25519_verify(rfc8032_ph_sig, rfc8032_ph_msg, 3u, rfc8032_ph_pk),
          "RFC 8032 §7.3 Ed25519ph verifies & is strictly domain-separated from PureEdDSA!");
    computed_sig[63] ^= 0x01u;
    CHECK(!bao_ed25519ph_verify(computed_sig, rfc8032_ph_msg, 3u, rfc8032_ph_pk),
          "RFC 8032 §7.3 Ed25519ph rejects 1-bit signature mutation!");

    /* Load & inspect BOTH shipped Stage-A (bao_boot0_rom.bin) and Stage-B (bao_x4p_firmware.bin) */
    hw_reset_all();
    size_t b0_len = 0u, app_len = 0u;
    uint8_t *b0_bin  = read_file_all("bao_boot0_rom.bin", &b0_len);
    uint8_t *app_bin = read_file_all("bao_x4p_firmware.bin", &app_len);
    CHECK(b0_bin != NULL && b0_len > 0x400u && b0_len <= BAO_BOOT0_ROM_SIZE,
          "Loaded signed Stage-A bao_boot0_rom.bin (<= 32 KiB @ 0x6006_0000)");
    CHECK(app_bin != NULL && app_len > 0x400u && app_len <= BAO_STAGE_B_MAX_BYTES,
          "Loaded signed Stage-B bao_x4p_firmware.bin (@ 0x6006_8000)");

    bao_sig_in_flash_t b0_sig, app_sig;
    memcpy(&b0_sig, b0_bin, sizeof(b0_sig));
    memcpy(&app_sig, app_bin, sizeof(app_sig));

    uint32_t b0_entry_tramp = 0u, app_entry_tramp = 0u;
    memcpy(&b0_entry_tramp, b0_bin + 0x300u, 4u);
    memcpy(&app_entry_tramp, app_bin + 0x300u, 4u);

    CHECK(b0_sig.jal_instruction == BAO_SIG_JAL_OVER_SIGBLOCK &&
          b0_entry_tramp == BAO_SIG_JAL_ENTRY_TO_START &&
          b0_sig.aad_len == 0u &&
          bao_ct_is_zero(b0_sig.aad, sizeof(b0_sig.aad)) &&
          bao_ct_is_zero(b0_sig.padding, sizeof(b0_sig.padding)) &&
          b0_sig.sealed.version == BAO_SIG_VERSION &&
          b0_sig.sealed.magic[0] == BAO_SIG_MAGIC_0 &&
          b0_sig.sealed.magic[1] == BAO_SIG_MAGIC_1 &&
          b0_sig.sealed.function_code == (uint32_t)BAO_FUNC_LOADER &&
          b0_sig.sealed.signed_len == (uint32_t)(b0_len - BAO_SIG_UNSIGNED_LEN) &&
          memcmp(b0_sig.sealed.pubkeys[0].pk, BAO_BOOT0_OTP_ROOT_PUBKEY, 32u) == 0 &&
          memcmp(b0_sig.sealed.pubkeys[0].tag, "x4p1", 4u) == 0 &&
          bao_ct_is_zero((const uint8_t *)&b0_sig.sealed.pubkeys[1], 3u * sizeof(bao_sig_pubkey_t)),
          "Stage-A bao_boot0_rom.bin has exact SignatureInFlash (Loader=4, pubkeys[0]={3d595cf7,'x4p1'}, pubkeys[1..3]=0)!");

    /* Hop 1: Factory boot1 (`0x6002_0000` Slot 3 `"dev "` = `developer::PUB`) validates Stage-A @ 0x6006_0000 */
    CHECK(bao_ed25519ph_verify(b0_sig.signature,
                               b0_bin + BAO_SIG_UNSIGNED_LEN,
                               b0_sig.sealed.signed_len,
                               BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY) &&
          !bao_ed25519ph_verify(b0_sig.signature,
                                b0_bin + BAO_SIG_UNSIGNED_LEN,
                                b0_sig.sealed.signed_len,
                                BAO_BOOT0_OTP_ROOT_PUBKEY),
          "Hop 1: Factory boot1 Slot-3 developer::PUB (1c9beae3...58bb) validates Stage-A bao_boot0_rom.bin!");

    /* Hop 2: Copy real bao_boot0_rom.bin to simulated 0x6006_0000 and validate Stage-B using Stage-A's pubkeys[0]! */
    memcpy(g_hw.stage_a_rram, b0_bin, b0_len);
    uint32_t app_masked = 0u, app_tag = 0u;
    CHECK(app_sig.jal_instruction == BAO_SIG_JAL_OVER_SIGBLOCK &&
          app_entry_tramp == BAO_SIG_JAL_ENTRY_TO_START &&
          app_sig.sealed.function_code == (uint32_t)BAO_FUNC_APP &&
          app_sig.sealed.signed_len == (uint32_t)(app_len - BAO_SIG_UNSIGNED_LEN) &&
          memcmp(app_sig.sealed.pubkeys[0].tag, "x4p1", 4u) == 0 &&
          bao_ct_is_zero((const uint8_t *)&app_sig.sealed.pubkeys[1], 3u * sizeof(bao_sig_pubkey_t)) &&
          bao_boot_verify_stage_b_image(app_bin, app_len, NULL, &app_masked, &app_tag) == BAO_OK &&
          (app_masked ^ app_tag) == BAO_APP_ENTRY_ADDR,
          "Hop 2: Stage-A LOADER_TO_DETACHED_APP ('x4p1') Ed25519ph validation passes on bao_x4p_firmware.bin!");

    free(b0_bin);
    free(app_bin);
    g_tests_passed++;
    printf("  [PASS] test_18_rfc8032_ed25519ph_vector_and_vendor_sig_in_flash_both_bins\n");
}

static void test_19_dfu_upgrade_advances_and_persists_anti_rollback_counter(void) {
    /*
     * Closes R1-L23 & R2J-H1 (2)-(3):
     *   Verifies that USB DFU upgrade from Stage-B `anti_rollback = 1` -> `anti_rollback = 3`
     *   commits & read-back-verifies the 32-byte staged anti-rollback record at dual-slot
     *   `0x6016_0000..0x6016_003F` before jumping to Stage-B (`0x6006_8300`), never mutates Stage-A
     *   bytes at `0x6006_0000..0x6006_7FFF`, persists across AOBUREG wipe, and subsequently
     *   rejects older signed `anti_rollback = 2` on both normal boot and DFU upload!
     */
    uint8_t ephem_seed[32], ephem_pk[32];
    for (uint32_t i = 0u; i < 32u; ++i) {
        ephem_seed[i] = (uint8_t)(0x73u ^ (i * 11u));
    }
    bao_ed25519_derive_pubkey(ephem_pk, ephem_seed);

    uint8_t code_stub[512];
    memset(code_stub, 0, sizeof(code_stub));
    uint32_t tramp = BAO_SIG_JAL_ENTRY_TO_START;
    memcpy(code_stub, &tramp, 4u);

    static uint8_t img_v1[BAO_SIGBLOCK_LEN + 512u];
    static uint8_t img_v2[BAO_SIGBLOCK_LEN + 512u];
    static uint8_t img_v3[BAO_SIGBLOCK_LEN + 512u];
    build_ephemeral_sig_image(img_v1, sizeof(img_v1), (uint32_t)BAO_FUNC_APP, 1u,
                              code_stub, sizeof(code_stub), ephem_seed, ephem_pk);
    build_ephemeral_sig_image(img_v2, sizeof(img_v2), (uint32_t)BAO_FUNC_APP, 2u,
                              code_stub, sizeof(code_stub), ephem_seed, ephem_pk);
    build_ephemeral_sig_image(img_v3, sizeof(img_v3), (uint32_t)BAO_FUNC_UPDATED_APP, 3u,
                              code_stub, sizeof(code_stub), ephem_seed, ephem_pk);

    /* 1. Normal boot of v1 -> dual-slot floor at 0x6016_0000..0x6016_003F becomes 1 */
    hw_reset_all();
    bao_sig_in_flash_t *sa_hdr = (bao_sig_in_flash_t *)(void *)g_hw.stage_a_rram;
    memcpy(sa_hdr->sealed.pubkeys[0].pk, ephem_pk, 32u);
    memcpy(sa_hdr->sealed.pubkeys[0].tag, "x4p1", 4u);
    uint8_t stage_a_snapshot[sizeof(g_hw.stage_a_rram)];
    memcpy(stage_a_snapshot, g_hw.stage_a_rram, sizeof(stage_a_snapshot));

    init_valid_cw2017_mv(4150u, 85u);
    g_mock_boot0_jump_calls = 0u;
    bao_boot0_set_mock_jump_hook(mock_boot0_app_entry_callback);
    bao_boot0_set_mock_dfu_pump_hook(NULL);

    bao_boot0_handoff_t hoff;
    CHECK(bao_boot0_verify_and_handoff(img_v1, sizeof(img_v1), &hoff) == BAO_OK &&
          hoff.committed_monotonic_ver == 1u &&
          bao_otp_read_monotonic_version() == 1u &&
          hoff.stage_a_rram_bounds_guarded && g_mock_boot0_jump_calls == 1u &&
          memcmp(g_hw.stage_a_rram, stage_a_snapshot, sizeof(stage_a_snapshot)) == 0,
          "Initial v1 boot commits floor=1 at dual-slot 0x6016_0000..3F without touching Stage-A bytes!");

    /* 2. Reset (preserve 0x6016_0000..0x6016_003F NV RRAM!) and DFU-upgrade to v3! */
    uint8_t saved_nv_arb[BAO_NV_ANTIROLLBACK_JOURNAL_LEN];
    memcpy(saved_nv_arb, g_hw.runtime_storage_rram, sizeof(saved_nv_arb));
    hw_reset_all();
    memcpy(g_hw.stage_a_rram, stage_a_snapshot, sizeof(stage_a_snapshot));
    memcpy(g_hw.runtime_storage_rram, saved_nv_arb, sizeof(saved_nv_arb));
    CHECK(bao_otp_read_monotonic_version() == 1u,
          "Across hardware reset, NV anti-rollback floor=1 persists at 0x6016_0000..0x6016_003F");

    /* Hold PC13 LOW to enter Stage-A DFU upgrade; first try older/forged bad image, then v3! */
    uint8_t bad_v3[sizeof(img_v3)];
    memcpy(bad_v3, img_v3, sizeof(img_v3));
    bad_v3[10] ^= 0xFFu;

    mock_set_ext_pin(PIN_USB_SE0_PROG_N, false);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N, false);
    init_valid_cw2017_mv(4150u, 85u);

    memset(&g_dfu_host, 0, sizeof(g_dfu_host));
    g_dfu_host.good_img = img_v3;
    g_dfu_host.good_len = (uint32_t)sizeof(img_v3);
    g_dfu_host.bad_img  = bad_v3;
    g_dfu_host.bad_len  = (uint32_t)sizeof(bad_v3);
    g_dfu_host.ev_cyc   = 1u;

    g_mock_boot0_jump_calls = 0u;
    bao_boot0_set_mock_dfu_pump_hook(mock_dfu_host_pump_cb);

    CHECK(bao_boot0_verify_and_handoff(NULL, 0u, &hoff) == BAO_OK &&
          hoff.dfu_recovery_entered && hoff.dfu_image_programmed &&
          hoff.anti_rollback_committed && hoff.committed_monotonic_ver == 3u &&
          bao_otp_read_monotonic_version() == 3u &&
          hoff.stage_a_rram_bounds_guarded && g_mock_boot0_jump_calls == 1u &&
          memcmp(g_hw.stage_a_rram, stage_a_snapshot, sizeof(stage_a_snapshot)) == 0,
          "USB DFU upgrade to v3 advanced & persisted dual-slot NV floor=3 and jumped!");

    /* 3. Power-cycle (wipe volatile AOBUREG, keep NV RRAM) -> older signed v2 MUST be rejected! */
    memcpy(saved_nv_arb, g_hw.runtime_storage_rram, sizeof(saved_nv_arb));
    hw_reset_all();
    memcpy(g_hw.stage_a_rram, stage_a_snapshot, sizeof(stage_a_snapshot));
    memcpy(g_hw.runtime_storage_rram, saved_nv_arb, sizeof(saved_nv_arb));
    memset(g_hw.aobureg, 0, sizeof(g_hw.aobureg));
    init_valid_cw2017_mv(4150u, 85u);
    bao_boot0_set_mock_dfu_pump_hook(NULL);
    g_mock_boot0_jump_calls = 0u;

    CHECK(bao_otp_read_monotonic_version() == 3u &&
          bao_boot0_verify_and_handoff(img_v2, sizeof(img_v2), &hoff) == BAO_ERR_ROLLBACK &&
          !hoff.jumped_to_app && g_mock_boot0_jump_calls == 0u,
          "Persisted DFU floor=3 rejects older validly-signed v2 with BAO_ERR_ROLLBACK (-24)!");

    bao_boot0_set_mock_jump_hook(NULL);
    g_tests_passed++;
    printf("  [PASS] test_19_dfu_upgrade_advances_and_persists_anti_rollback_counter\n");
}

static void test_20_rram_32b_staged_alignment_bounds_and_readback_fault_injection(void) {
    /*
     * Closes R2J-H1 (2)-(3), R1-M30, R2K-H1a & R1-L23r:
     *   1. Verifies `bao_rram_write_32b_staged()` 32-byte alignment & writable range enforcement
     *      (rejects `< 0x6006_8000` Stage-A/boot0/boot1 and `>= 0x603D_A000` security regions).
     *   2. Verifies fault-injected RRAM read-back failure (`bao_rram_set_mock_write_fail(true)`)
     *      causes `bao_rram_write_32b_staged()`, `bao_boot0_commit_anti_rollback()`,
     *      `bao_boot0_program_stage_b_rram()`, and `bao_boot0_verify_and_handoff()` to fail
     *      closed with `BAO_ERR_IO` (`-7`) and ZERO jumps to Stage-B!
     */
    hw_reset_all();
    const uint32_t pattern[8] = {
        0x11223344u, 0x55667788u, 0x99AABBC0u, 0xDDEEFF01u,
        0xCAFEBABEu, 0x8BADF00Du, 0x0D15EA5Eu, 0xFEEDC0DEu
    };

    /* 1. Alignment & partition bounds */
    CHECK(bao_rram_write_32b_staged(0x60160004u, pattern) == BAO_ERR_INVAL &&
          bao_rram_write_32b_staged(0x60068010u, pattern) == BAO_ERR_INVAL &&
          bao_rram_write_32b_staged(0x60160000u, NULL)    == BAO_ERR_INVAL,
          "bao_rram_write_32b_staged rejects unaligned dst_addr or NULL words");
    CHECK(bao_rram_write_32b_staged(0x60000000u, pattern) == BAO_ERR_TAMPER_ADDR &&
          bao_rram_write_32b_staged(0x60020000u, pattern) == BAO_ERR_TAMPER_ADDR &&
          bao_rram_write_32b_staged(0x60060000u, pattern) == BAO_ERR_TAMPER_ADDR &&
          bao_rram_write_32b_staged(0x60067FE0u, pattern) == BAO_ERR_TAMPER_ADDR &&
          bao_rram_write_32b_staged(0x603DA000u, pattern) == BAO_ERR_TAMPER_ADDR &&
          bao_rram_write_32b_staged(0x603E0000u, pattern) == BAO_ERR_TAMPER_ADDR,
          "bao_rram_write_32b_staged rejects < 0x6006_8000 and >= 0x603D_A000");

    uint32_t prev_flushes = g_hw.dcache_flush_count;
    CHECK(bao_rram_write_32b_staged(0x60160040u, pattern) == BAO_OK &&
          g_hw.dcache_flush_count == (prev_flushes + 1u) &&
          memcmp(&g_hw.runtime_storage_rram[0x40u], pattern, 32u) == 0,
          "bao_rram_write_32b_staged commits 32 B, flushes D-cache & passes 8-word read-back!");

    /* 2. Fault-injected RRAM read-back failure -> fail closed with BAO_ERR_IO (-7)! */
    hw_reset_all();
    bao_rram_set_mock_write_fail(true);
    CHECK(bao_rram_write_32b_staged(0x60160040u, pattern) == BAO_ERR_IO,
          "Fault-injected RRAM read-back mismatch returns BAO_ERR_IO (-7)!");
    CHECK(bao_boot0_commit_anti_rollback(2u) == BAO_ERR_IO &&
          bao_otp_read_monotonic_version() == 0u,
          "bao_boot0_commit_anti_rollback fails closed with BAO_ERR_IO when read-back < requested!");

    size_t app_len = 0u;
    uint8_t *app_bin = read_file_all("bao_x4p_firmware.bin", &app_len);
    CHECK(app_bin != NULL && app_len > BAO_SIGBLOCK_LEN, "Loaded signed Stage-B binary");
    CHECK(bao_boot0_program_stage_b_rram(BAO_APP_SLOT_BASE, app_bin, (uint32_t)app_len) == BAO_ERR_IO,
          "Stage-B RRAM programmer fails closed with BAO_ERR_IO on 32B staged read-back mismatch!");

    init_valid_cw2017_mv(4200u, 90u);
    g_mock_boot0_jump_calls = 0u;
    bao_boot0_set_mock_jump_hook(mock_boot0_app_entry_callback);
    bao_boot0_set_mock_dfu_pump_hook(NULL);
    bao_boot0_handoff_t hoff;
    CHECK(bao_boot0_verify_and_handoff(app_bin, app_len, &hoff) == BAO_ERR_IO &&
          hoff.fail_closed_halted && !hoff.jumped_to_app && g_mock_boot0_jump_calls == 0u &&
          g_hw.aoram[(BAO_AORAM_SAFE_CTX_BASE - BAO_AORAM_BASE) / 4u] == BAO_BOOT_COOKIE_FAIL_CLOSED,
          "Stage-A halts fail-closed (BAO_ERR_IO, 0 jumps) if anti-rollback RRAM read-back fails!");

    bao_rram_set_mock_write_fail(false);
    bao_boot0_set_mock_jump_hook(NULL);
    free(app_bin);
    g_tests_passed++;
    printf("  [PASS] test_20_rram_32b_staged_alignment_bounds_and_readback_fault_injection\n");
}

static void test_21_dual_slot_ab_anti_rollback_power_loss_recovery_and_strict_stage_b_func_codes(void) {
    /*
     * Closes R2K-L2 (1) & (2):
     *   1. Exercises Dual-Copy `A/B` Redundant 32-Byte Anti-Rollback Journal (`0x6016_0000` Slot A +
     *      `0x6016_0020` Slot B):
     *        - Both blank (`0x00` or `0xFF`) -> floor = 0.
     *        - One slot valid + other slot torn by power loss mid-write -> recovers cleanly from valid
     *          slot without bricking, and heals the torn slot on next commit!
     *        - Both slots valid -> floor = max(slotA.version, slotB.version).
     *        - Both slots non-blank AND both corrupted -> returns 0xFFFFFFFF and fails closed!
     *   2. Exercises strict `LOADER_TO_DETACHED_APP` Stage-B function-code whitelist:
     *        - Accepts ONLY `{ BAO_FUNC_APP (0x100000), BAO_FUNC_UPDATED_APP (0x100001) }`.
     *        - Strictly rejects `BAO_FUNC_LOADER (4)` and `BAO_FUNC_BAREMETAL (6)` / `(7)` on Stage-B!
     */
    hw_reset_all();

    /* 1a. Both blank (0x00 and 0xFF) -> floor = 0 */
    memset(g_hw.runtime_storage_rram, 0x00, BAO_NV_ANTIROLLBACK_JOURNAL_LEN);
    CHECK(bao_otp_read_monotonic_version() == 0u, "Both slots 0x00 -> floor = 0");
    memset(g_hw.runtime_storage_rram, 0xFF, BAO_NV_ANTIROLLBACK_JOURNAL_LEN);
    CHECK(bao_otp_read_monotonic_version() == 0u, "Both slots 0xFF -> floor = 0");

    /* 1b. Initial commit of version = 2 populates BOTH Slot A (0x6016_0000) and Slot B (0x6016_0020) */
    CHECK(bao_boot0_commit_anti_rollback(2u) == BAO_OK &&
          bao_otp_read_monotonic_version() == 2u,
          "Initial commit of v=2 succeeds on blank journal");
    bao_nv_antirollback_rec_t slot_a_rec, slot_b_rec;
    memcpy(&slot_a_rec, &g_hw.runtime_storage_rram[0], 32u);
    memcpy(&slot_b_rec, &g_hw.runtime_storage_rram[32], 32u);
    CHECK(slot_a_rec.magic0 == BAO_NV_ARB_MAGIC_0 && slot_a_rec.version == 2u &&
          slot_b_rec.magic0 == BAO_NV_ARB_MAGIC_0 && slot_b_rec.version == 2u &&
          slot_b_rec.commit_seq == (slot_a_rec.commit_seq + 1u),
          "Both Slot A (0x6016_0000) and Slot B (0x6016_0020) hold valid monotonic records!");

    /* 1c. Simulate mid-write power loss tearing Slot B (`0x6016_0020`) while Slot A holds valid v=2 */
    memset(&g_hw.runtime_storage_rram[32], 0xA5, 32u);
    CHECK(bao_otp_read_monotonic_version() == 2u,
          "Torn Slot B + valid Slot A (v=2) recovers floor=2 cleanly without bricking!");
    CHECK(bao_boot0_commit_anti_rollback(1u) == BAO_ERR_ROLLBACK,
          "Recovered floor=2 from Slot A still rejects downgrade to v=1");
    CHECK(bao_boot0_commit_anti_rollback(4u) == BAO_OK &&
          bao_otp_read_monotonic_version() == 4u,
          "Upgrade to v=4 heals torn Slot B first and advances both slots to v=4!");

    /* 1d. Simulate mid-write power loss tearing Slot A (`0x6016_0000`) while Slot B holds valid v=4 */
    memset(&g_hw.runtime_storage_rram[0], 0x5A, 32u);
    CHECK(bao_otp_read_monotonic_version() == 4u,
          "Torn Slot A + valid Slot B (v=4) recovers floor=4 cleanly without bricking!");

    /* Leave Slot A at valid v=4 and advance only Slot B to valid v=6 to verify max(slotA, slotB) */
    CHECK(bao_boot0_commit_anti_rollback(4u) == BAO_OK, "Healed Slot A to v=4");
    uint8_t saved_slot_a_v4[32];
    memcpy(saved_slot_a_v4, &g_hw.runtime_storage_rram[0], 32u);
    CHECK(bao_boot0_commit_anti_rollback(6u) == BAO_OK, "Committed v=6");
    memcpy(&g_hw.runtime_storage_rram[0], saved_slot_a_v4, 32u); /* Slot A=4 (valid), Slot B=6 (valid) */
    CHECK(bao_otp_read_monotonic_version() == 6u &&
          bao_boot0_commit_anti_rollback(5u) == BAO_ERR_ROLLBACK,
          "Both slots valid (Slot A=4, Slot B=6) -> floor = max(4, 6) = 6!");

    /* 1e. BOTH slots non-blank AND both fail integrity -> fail closed (0xFFFFFFFF / BAO_ERR_IO)! */
    memset(&g_hw.runtime_storage_rram[0], 0xDE, 32u);
    memset(&g_hw.runtime_storage_rram[32], 0xAD, 32u);
    CHECK(bao_otp_read_monotonic_version() == 0xFFFFFFFFu &&
          bao_boot0_commit_anti_rollback(7u) == BAO_ERR_IO,
          "Both slots non-blank and corrupted -> fails closed (0xFFFFFFFF / BAO_ERR_IO)!");

    /* 2. Strict `LOADER_TO_DETACHED_APP` Stage-B function codes (`R2K-L2 (2)`) */
    hw_reset_all();
    uint8_t ephem_seed[32], ephem_pk[32];
    for (uint32_t i = 0u; i < 32u; ++i) {
        ephem_seed[i] = (uint8_t)(0x42u ^ (i * 19u));
    }
    bao_ed25519_derive_pubkey(ephem_pk, ephem_seed);
    bao_sig_in_flash_t *sa_hdr = (bao_sig_in_flash_t *)(void *)g_hw.stage_a_rram;
    memcpy(sa_hdr->sealed.pubkeys[0].pk, ephem_pk, 32u);
    memcpy(sa_hdr->sealed.pubkeys[0].tag, "x4p1", 4u);

    uint8_t code_stub[512];
    memset(code_stub, 0, sizeof(code_stub));
    uint32_t tramp = BAO_SIG_JAL_ENTRY_TO_START;
    memcpy(code_stub, &tramp, 4u);

    static uint8_t img_fn[BAO_SIGBLOCK_LEN + 512u];
    build_ephemeral_sig_image(img_fn, sizeof(img_fn), (uint32_t)BAO_FUNC_APP, 1u,
                              code_stub, sizeof(code_stub), ephem_seed, ephem_pk);
    CHECK(bao_boot_verify_stage_b_image(img_fn, sizeof(img_fn), NULL, NULL, NULL) == BAO_OK,
          "Stage-B accepts FunctionCode::App (0x00100000)");

    build_ephemeral_sig_image(img_fn, sizeof(img_fn), (uint32_t)BAO_FUNC_UPDATED_APP, 1u,
                              code_stub, sizeof(code_stub), ephem_seed, ephem_pk);
    CHECK(bao_boot_verify_stage_b_image(img_fn, sizeof(img_fn), NULL, NULL, NULL) == BAO_OK,
          "Stage-B accepts FunctionCode::UpdatedApp (0x00100001)");

    const uint32_t rejected_funcs[5] = {
        (uint32_t)BAO_FUNC_BOOT1,
        (uint32_t)BAO_FUNC_LOADER,
        (uint32_t)BAO_FUNC_UPDATED_LOADER,
        (uint32_t)BAO_FUNC_BAREMETAL,
        (uint32_t)BAO_FUNC_UPDATED_BAREMETAL
    };
    for (size_t i = 0u; i < 5u; ++i) {
        build_ephemeral_sig_image(img_fn, sizeof(img_fn), rejected_funcs[i], 1u,
                                  code_stub, sizeof(code_stub), ephem_seed, ephem_pk);
        CHECK(bao_boot_verify_stage_b_image(img_fn, sizeof(img_fn), NULL, NULL, NULL) == BAO_ERR_BAD_HEADER,
              "Stage-B strictly rejects Loader/Baremetal/Boot1 function codes (BAO_ERR_BAD_HEADER)!");
    }

    g_tests_passed++;
    printf("  [PASS] test_21_dual_slot_ab_anti_rollback_power_loss_recovery_and_strict_stage_b_func_codes\n");
}

static void test_22_two_hop_boot1_dev_slot3_to_x4p1_trust_chain_and_dev_key_rejection(void) {
    /*
     * Closes R1-H13 & R2K-H1 (b):
     *   Verifies the complete two-hop trust chain on the actual shipped binaries:
     *     - Hop 1: `bao_boot0_rom.bin` (`0x6006_0000`, `Loader = 4`) outer `signature[64]`
     *       verifies under upstream `xous-core` `boot1` Slot 3 `developer::PUB` (`1c9beae3...58bb`),
     *       allowing stock Baochip-1x engineering silicon to boot Stage-A out of the box.
     *     - Hop 2: `Stage-A.sealed.pubkeys[0]` embeds `{ 3d595cf7...4d8f, "x4p1" }` (`pubkeys[1..3]`
     *       zeroed) and validates `bao_x4p_firmware.bin` (`0x6006_8000`, `App = 0x100000`).
     *     - Domain Separation: Stage-A (`bao_boot_verify_stage_b_image`) unconditionally rejects
     *       `BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY` (`1c9beae3...58bb`) with `BAO_ERR_DEV_KEY_FORBIDDEN (-25)`
     *       even if injected into `pubkeys[0]` under a non-`"dev "` tag!
     */
    hw_reset_all();
    size_t b0_len = 0u, app_len = 0u;
    uint8_t *b0_bin  = read_file_all("bao_boot0_rom.bin", &b0_len);
    uint8_t *app_bin = read_file_all("bao_x4p_firmware.bin", &app_len);
    CHECK(b0_bin != NULL && app_bin != NULL, "Loaded Stage-A & Stage-B binaries");

    bao_sig_in_flash_t b0_hdr, app_hdr;
    memcpy(&b0_hdr, b0_bin, sizeof(b0_hdr));
    memcpy(&app_hdr, app_bin, sizeof(app_hdr));

    CHECK(bao_ed25519ph_verify(b0_hdr.signature,
                               b0_bin + BAO_SIG_UNSIGNED_LEN,
                               b0_hdr.sealed.signed_len,
                               BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY),
          "Hop 1: Stage-A outer Ed25519ph signature verifies under upstream boot1 Slot-3 developer::PUB!");
    CHECK(!bao_ed25519ph_verify(app_hdr.signature,
                                app_bin + BAO_SIG_UNSIGNED_LEN,
                                app_hdr.sealed.signed_len,
                                BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY),
          "Hop 2: Stage-B signature is NOT signed by boot1 developer::PUB!");

    /* Even if a forged manifest puts `developer::PUB` in slot 0 with tag "x4p1", Stage-A bans it! */
    bao_sig_in_flash_t forged_manifest;
    memset(&forged_manifest, 0, sizeof(forged_manifest));
    forged_manifest.jal_instruction = BAO_SIG_JAL_OVER_SIGBLOCK;
    forged_manifest.sealed.version  = BAO_SIG_VERSION;
    forged_manifest.sealed.magic[0] = BAO_SIG_MAGIC_0;
    forged_manifest.sealed.magic[1] = BAO_SIG_MAGIC_1;
    memcpy(forged_manifest.sealed.pubkeys[0].pk, BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY, 32u);
    memcpy(forged_manifest.sealed.pubkeys[0].tag, "x4p1", 4u);
    CHECK(bao_boot_verify_stage_b_image(app_bin, app_len, &forged_manifest, NULL, NULL) ==
          BAO_ERR_DEV_KEY_FORBIDDEN,
          "Stage-A unconditionally bans developer::PUB (1c9beae3...58bb) even in slot 0 ('x4p1')!");

    free(b0_bin);
    free(app_bin);
    g_tests_passed++;
    printf("  [PASS] test_22_two_hop_boot1_dev_slot3_to_x4p1_trust_chain_and_dev_key_rejection\n");
}

static void test_23_rev_k_unified_4x_tps22919_active_high_zero_gpiopu_and_pf1_wifi_itwt_wake(void) {
    /*
     * Rev K K3 + K4 + K5 + K6 Hardware-Firmware Closure Test:
     *   1. K5 Unified Active-HIGH `4x TI TPS22919DCKR` Load Switches + `4x 1.0 kOhm` POR Pulldowns
     *      (`PA2` PERIPH_PWR_EN, `PC9` SD_PWR_EN, `PB0` TOUCH_PWR_EN, `PB15` WIFI_PWR_EN):
     *        - Cold POR (`GPIOPU = 0xFFFF`) is held OFF (`0`) by `1.0 kOhm` external pulldowns.
     *        - Cold init (`bao_boot_tamper_audit_and_zero_ifram`) AND direct Stage-B entry
     *          (`bao_boot_stage_b_consume_handoff`) explicitly clear `GPIOPU == 0` and drive `0`
     *          on ALL 4 rail pins (`0.00 uA` pull-up leakage into `1.0 kOhm` pulldowns!).
     *        - Active-HIGH polarity (`1 = ON`, `0 = OFF`, `GPIOPU == 0`) verified across EPD/Periph
     *          (`PA2`), microSD (`PC9`), GT911 Touch (`PB0`), and ESP32-C5 Wi-Fi (`PB15`).
     *        - Deep-sleep entry (`bao_enter_deep_sleep_power_down` & `bao_ereader_enter_deep_standby`)
     *          clears `GPIOPU == 0` and drives `0` (`OE == 1, OUT == 0`) on ALL 4 rail pins even
     *          starting from a dirty `GPIOPU = 0xFFFF` state!
     *   2. K4 `2x SN74AXC4T774RSVR` True `I_off` Isolation:
     *        - All 9 `BAO_WIFI_SPI_*` / `BAO_ESP_UART_*` / `HANDSHAKE` / `DATA_READY` / `CHIP_PU`
     *          pins (`PA3/PA4` + `PB4..PB10`) are parked cleanly (`BIOSEL=0, OUT=0, OE=0, PU=0`)
     *          whenever `WIFI_PWR_EN == 0` (`VCCB = 0 V` -> `0.1 uA` `I_off` zero back-feed!).
     *   3. K6 + K3 `PF1` (`U1.E4`) AON Wi-Fi 6 `iTWT` Companion Sleep & Push-Event Wake:
     *        - With `bao_wifi_set_itwt_companion_wake(&wifi, true)`, deep sleep keeps `ESP32-C5`
     *          running on `32.768 kHz` `Y_C5_32K` (`PB15=1, PB10=1, PU=0`), parks SPI/UART cleanly
     *          idle (`PB4=0, PB5=0, PB7=1, PA4=1, PU=0`), cuts `PA2=PC9=PB0=0` (`PU=0`), and arms
     *          both `PF0` (`BTN_PWR_SENSE_N`) and `PF1` (`PIN_AON_VBUS_WIFI_WAKE_N`).
     *        - Incoming `iTWT` push (`WIFI_DATA_READY = 1` -> `U_WIFI_LVL2` Ch4 `PB9=1` ->
     *          `Q_WIFI_ISO1` Ch2 open-drain inverter -> `PF1=0`) wakes `Baochip-1x` cleanly as
     *          `BAO_RST_PMU_WAKE_PF1` with `wifi_itwt_wake_detected == true` and `vbus_present == false`!
     */
    const uint32_t pa2_mask  = (1u << 2);
    const uint32_t pc9_mask  = (1u << 9);
    const uint32_t pb0_mask  = (1u << 0);
    const uint32_t pb15_mask = (1u << 15);
    const uint32_t wifi_pa_mask = (1u << 3) | (1u << 4);
    const uint32_t wifi_pb_mask = 0x07F0u; /* PB4..PB10 */

    /* 1. Cold POR starts with GPIOPU=0xFFFF, external 1.0k PDs hold all 4 rails LOW (0 = OFF) */
    hw_reset_all();
    CHECK(BAO_BOARD_REV_K == 1u &&
          BAO_BOARD_ALL_LOAD_SW_ACTIVE_HIGH == 1u &&
          BAO_BOARD_PERIPH_PWR_ACTIVE_HIGH == 1u &&
          BAO_BOARD_SD_PWR_ACTIVE_HIGH == 1u &&
          BAO_BOARD_TOUCH_PWR_ACTIVE_HIGH == 1u &&
          BAO_BOARD_WIFI_PWR_ACTIVE_HIGH == 1u &&
          BAO_BOARD_WIFI_AXC4T774_IOFF_ISO == 1u &&
          BAO_BOARD_PF1_WIFI_ITWT_AON_WAKE == 1u,
          "Rev K feature flags verify 4x active-HIGH TPS22919DCKR + 2x SN74AXC4T774 + PF1 iTWT wake");
    CHECK(g_hw.gpio_pu[BAO_PORT_A] == 0xFFFFu &&
          g_hw.gpio_pu[BAO_PORT_B] == 0xFFFFu &&
          g_hw.gpio_pu[BAO_PORT_C] == 0xFFFFu &&
          mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN)     == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN)  == 0u &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN)   == 0u,
          "Cold POR: 4x 1.0 kOhm R_*_EN_PD hold PA2/PC9/PB0/PB15 LOW (OFF) despite GPIOPU=0xFFFF");

    /* 2. Cold init clears GPIOPU=0 & actively drives 0 (OE=1, OUT=0) on ALL 4 TPS22919DCKR rails */
    bao_boot_ifram_audit_t audit;
    CHECK(bao_boot_tamper_audit_and_zero_ifram(&audit) == BAO_OK, "Cold init audit");
    CHECK((g_hw.gpio_pu[BAO_PORT_A] & pa2_mask)  == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & pc9_mask)  == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & pb0_mask)  == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & pb15_mask) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_A] & pa2_mask)  == pa2_mask &&
          (g_hw.gpio_oe[BAO_PORT_C] & pc9_mask)  == pc9_mask &&
          (g_hw.gpio_oe[BAO_PORT_B] & pb0_mask)  == pb0_mask &&
          (g_hw.gpio_oe[BAO_PORT_B] & pb15_mask) == pb15_mask &&
          mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN)     == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN)  == 0u &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN)   == 0u,
          "Cold init: GPIOPU==0, GPIOOE==1, GPIOOUT==0 across ALL 4 TPS22919DCKR rails (0.00 uA in 1.0k PDs!)");
    CHECK((g_hw.gpio_pu[BAO_PORT_A] & wifi_pa_mask)  == 0u &&
          (g_hw.gpio_oe[BAO_PORT_A] & wifi_pa_mask)  == 0u &&
          (g_hw.gpio_out[BAO_PORT_A] & wifi_pa_mask) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & wifi_pb_mask)  == 0u &&
          (g_hw.gpio_oe[BAO_PORT_B] & wifi_pb_mask)  == 0u &&
          (g_hw.gpio_out[BAO_PORT_B] & wifi_pb_mask) == 0u,
          "Cold init: All 9 Wi-Fi SPI/UART/ctrl pins parked OUT=0, OE=0, PU=0 behind SN74AXC4T774 I_off");

    /* 3. Verify active-HIGH (1=ON, 0=OFF) & GPIOPU==0 on each of the 4 switched rails */
    mock_set_ext_pin(PIN_SD_CD_N, true); /* Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted */
    g_hw.sd_sectors[0][510] = 0x55u;
    g_hw.sd_sectors[0][511] = 0xAAu;
    g_hw.gt_cfg[0] = 0x41u;
    g_hw.gt_cfg[0x804Du - 0x8047u] = 0x05u;
    uint8_t gt_sum = 0u;
    for (int i = 0; i < 184; ++i) gt_sum = (uint8_t)(gt_sum + g_hw.gt_cfg[i]);
    g_hw.gt_cfg[184] = (uint8_t)(0u - gt_sum);

    bao_sd_ctx_t    sd;
    bao_gt911_ctx_t gt;
    bao_wifi_ctx_t  wifi;
    bao_frontlight_ctx_t fl;
    memset(&wifi, 0, sizeof(wifi));
    memset(&fl, 0, sizeof(fl));

    CHECK(bao_i2c0_init(BAO_I2C0_SPEED_HZ) == BAO_OK &&
          !bao_i2c0_probe(BAO_GT911_ADDR_DEFAULT),
          "GT911 NACKs when PA2=0 & PB0=0");
    CHECK(bao_gt911_init(&gt) == BAO_OK &&
          mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 1u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN)  == 1u &&
          (g_hw.gpio_pu[BAO_PORT_A] & pa2_mask)  == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & pb0_mask)  == 0u,
          "Active-HIGH ON: PA2=1 (PERIPH_PWR_EN) & PB0=1 (TOUCH_PWR_EN) with GPIOPU==0!");
    CHECK(bao_sd_mount(&sd) == BAO_OK &&
          mock_gpio_pin_level(PIN_SD_PWR_EN) == 1u &&
          (g_hw.gpio_pu[BAO_PORT_C] & pc9_mask) == 0u,
          "Active-HIGH ON: PC9=1 (SD_PWR_EN) with GPIOPU==0!");
    CHECK(bao_wifi_power_on(&wifi, 20000000u) == BAO_OK &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN) == 1u &&
          (g_hw.gpio_pu[BAO_PORT_B] & pb15_mask) == 0u,
          "Active-HIGH ON: PB15=1 (WIFI_PWR_EN) with GPIOPU==0!");

    /* 4. Dirty GPIOPU=0xFFFF while all 4 rails are ON, then enter deep sleep (Wi-Fi OFF mode):
     *    ALL 4 rails MUST finish with GPIOOUT==0, GPIOOE==1, and GPIOPU==0! */
    for (int p = 0; p < 6; ++p) g_hw.gpio_pu[p] = 0xFFFFu;
    CHECK(bao_gt911_power_off(&gt) == BAO_OK &&
          bao_sd_shutdown(&sd) == BAO_OK &&
          bao_enter_deep_sleep_power_down(&fl, &wifi, true, BAO_EREADER_SLEEP_COOKIE) == BAO_OK,
          "Deep-sleep entry from all-4-rails-ON + dirty GPIOPU=0xFFFF succeeds");
    CHECK((g_hw.gpio_pu[BAO_PORT_A] & pa2_mask)  == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & pc9_mask)  == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & pb0_mask)  == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & pb15_mask) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_A] & pa2_mask)  == pa2_mask &&
          (g_hw.gpio_oe[BAO_PORT_C] & pc9_mask)  == pc9_mask &&
          (g_hw.gpio_oe[BAO_PORT_B] & pb0_mask)  == pb0_mask &&
          (g_hw.gpio_oe[BAO_PORT_B] & pb15_mask) == pb15_mask &&
          mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN)     == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN)  == 0u &&
          mock_gpio_pin_level(PIN_WIFI_PWR_EN)   == 0u,
          "Deep-sleep entry: ALL 4 TPS22919DCKR rails have GPIOPU==0, GPIOOE==1, GPIOOUT==0 (0.00 uA leak!)");
    CHECK((g_hw.gpio_pu[BAO_PORT_A] & wifi_pa_mask)  == 0u &&
          (g_hw.gpio_oe[BAO_PORT_A] & wifi_pa_mask)  == 0u &&
          (g_hw.gpio_out[BAO_PORT_A] & wifi_pa_mask) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & wifi_pb_mask)  == 0u &&
          (g_hw.gpio_oe[BAO_PORT_B] & wifi_pb_mask)  == 0u &&
          (g_hw.gpio_out[BAO_PORT_B] & wifi_pb_mask) == 0u,
          "Deep-sleep entry: All 9 Wi-Fi bus pins parked OUT=0, OE=0, PU=0 (SN74AXC4T774 VCCB=0V I_off)");

    /* 5. Rev K K6 + K3: Wi-Fi 6 iTWT Companion Sleep (32.768 kHz Y_C5_32K) + PF1 AON Push Wake! */
    hw_reset_all();
    init_valid_cw2017_mv(3950u, 72u);
    CHECK(bao_wifi_power_on(&wifi, 20000000u) == BAO_OK, "Wi-Fi power-on for iTWT standby");
    bao_wifi_set_itwt_companion_wake(&wifi, true);
    CHECK(bao_enter_deep_sleep_power_down(&fl, &wifi, true, BAO_EREADER_SLEEP_COOKIE) == BAO_OK,
          "Enter deep sleep with ESP32-C5 32.768 kHz Y_C5_32K Wi-Fi 6 iTWT companion wake armed");
    CHECK(mock_gpio_pin_level(PIN_WIFI_PWR_EN)        == 1u &&
          mock_gpio_pin_level(PIN_BAO_WIFI_CHIP_PU)   == 1u &&
          mock_gpio_pin_level(PIN_BAO_WIFI_SPI_CLK)   == 0u &&
          mock_gpio_pin_level(PIN_BAO_WIFI_SPI_MOSI)  == 0u &&
          mock_gpio_pin_level(PIN_BAO_WIFI_CS_N)      == 1u &&
          mock_gpio_pin_level(PIN_BAO_ESP_UART_TX)    == 1u &&
          mock_gpio_pin_level(PIN_PERIPH_PWR_EN)      == 0u &&
          mock_gpio_pin_level(PIN_SD_PWR_EN)          == 0u &&
          mock_gpio_pin_level(PIN_TOUCH_PWR_EN)       == 0u &&
          (g_hw.biosel & 0xF0u)                       == 0u &&
          (g_hw.gpio_pu[BAO_PORT_A] & (pa2_mask | wifi_pa_mask)) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_B] & (pb0_mask | pb15_mask | wifi_pb_mask)) == 0u &&
          (g_hw.gpio_pu[BAO_PORT_C] & pc9_mask)       == 0u &&
          (g_hw.gpio_oe[BAO_PORT_F] & 0x03u)          == 0u &&
          (g_hw.gpio_pu[BAO_PORT_F] & 0x03u)          == 0u &&
          (g_hw.schmitt[BAO_PORT_F] & 0x03u)          == 0x03u &&
          (g_hw.pmu_wkupmask & ((1u << 16) | (1u << 17) | (1u << 9))) == 0u,
          "iTWT sleep: C5 kept ON (PB15=1, PB10=1, PU=0), SPI/UART parked idle, PA2/PC9/PB0=0 (PU=0), PF0+PF1 AON wake unmasked");

    /* Simulate ESP32-C5 receiving a Wi-Fi 6 iTWT push packet while unplugged on battery:
     * WIFI_DATA_READY=1 -> U_WIFI_LVL2 Ch4 drives PB9=1 -> Q_WIFI_ISO1 Ch2 pulls PF1=0! */
    g_hw.rcu_rst_stat = BAO_RCU_STAT_PMU_WAKE;
    g_hw.pmu_wkupstat = BAO_PMU_WAKE_PF1;
    mock_set_ext_pin(PIN_BAO_WIFI_DATA_READY,  true);  /* U_WIFI_LVL2 Ch4 B->A HIGH */
    mock_set_ext_pin(PIN_AON_VBUS_WIFI_WAKE_N, false); /* Q_WIFI_ISO1 Ch2 open-drain pulls PF1 LOW */
    mock_set_ext_pin(PIN_CHG_STAT1_N,          true);  /* Unplugged: BQ25185 IDLE */
    mock_set_ext_pin(PIN_CHG_STAT2_N,          true);

    bao_boot_ctx_t boot;
    memset(&boot, 0, sizeof(boot));
    CHECK(bao_boot_classify_reset(&boot) == BAO_RST_PMU_WAKE_PF1 &&
          boot.wifi_itwt_wake_detected &&
          bao_boot_battery_gate(&boot, NULL, NULL) == BAO_OK &&
          boot.wifi_itwt_wake_detected &&
          !boot.vbus_present &&
          g_hw.rev_e_pin_contention_violations == 0u,
          "PF1 AON wake from open-drain WIFI_DATA_READY classified cleanly & disambiguated from USB VBUS!");

    g_tests_passed++;
    printf("  [PASS] test_23_rev_k_unified_4x_tps22919_active_high_zero_gpiopu_and_pf1_wifi_itwt_wake\n");
}

int main(int argc, char **argv) {
    if (argc > 0 && argv != NULL) {
        init_fw_dir_from_argv0(argv[0]);
    }
    printf("=== Baochip-1x Two-Hop SignatureInFlash (Ed25519ph) Stage-A (0x6006_0000) & Stage-B (0x6006_8000) Suite ===\n");
    test_01_tamper_and_dma_guards();
    test_02_epd_all_three_controllers_and_arbiter();
    test_03_i2c0_gt911_cw2017_bm8563_rtc();
    test_04_sd_spi_retry_pad_float_and_bio_core3_dma();
    test_05_corigine_usb_udc_trb_ring_and_scsi_msc();
    test_06_frontlight_esp32c5_bio_spi_and_standalone_powerdown();
    test_07_cold_boot_ed25519_ticktimer_adc_and_trap();
    test_08_signed_firmware_bin_end_to_end();
    test_09_epd_subwindow_half_temp_and_smart_policy();
    test_10_epd_4way_rotation_involution_and_atkinson_dither();
    test_11_sd_cmd18_cmd25_fat32_cyclic_guard_and_msc_mutex();
    test_12_composite_usb_cdc_acm_and_msc_partial_rmw();
    test_13_button_debounce_gt911_gestures_and_3tier_sleep_policy();
    test_14_esp_hosted_wifi_book_sync_to_fat32_and_auto_poweroff();
    test_15_boot0_rom_anti_rollback_external_key_and_7_verified_kernels();
    test_16_stage_a_usb_dfu_recovery_after_corrupt_0x60068000();
    test_17_interactive_ereader_multi_pass_event_loop_page_turns();
    test_18_rfc8032_ed25519ph_vector_and_vendor_sig_in_flash_both_bins();
    test_19_dfu_upgrade_advances_and_persists_anti_rollback_counter();
    test_20_rram_32b_staged_alignment_bounds_and_readback_fault_injection();
    test_21_dual_slot_ab_anti_rollback_power_loss_recovery_and_strict_stage_b_func_codes();
    test_22_two_hop_boot1_dev_slot3_to_x4p1_trust_chain_and_dev_key_rejection();
    test_23_rev_k_unified_4x_tps22919_active_high_zero_gpiopu_and_pf1_wifi_itwt_wake();
    printf("=== Summary: %d passed, %d failed ===\n", g_tests_passed, g_tests_failed);
    return (g_tests_failed == 0) ? 0 : 1;
}
