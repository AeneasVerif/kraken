static void test_16_rev_k_uart0_cts_flow_control_stall_resume_and_timeout(void) {
    /*
     * Suite 16 (Rev K K6 Hardware UART0 CTS# Flow Control on GPIO7):
     *   1. Injects mid-burst TT_UART_RTS_N=1 (C5_UART0_CTS=1) twice per 256B BOOK_BURST256 frame
     *      (at wire bytes 64 & 192, holding 40 us each across all 16 bursts = 32 stall events!).
     *   2. Proves 0 TX bytes ever cross UART0 while CTS != 0 (0 FIFO overruns) and full 4096 B
     *      book reassembles bit-identically with matching 0x8408 CRC-16!
     *   3. Proves stuck-HIGH C5_UART0_CTS == 1 fails closed with C5_ERR_TIMEOUT (>= 250 ms).
     *   4. Verifies bare-metal UART0 MMIO configures U0CTS_IN_IDX (7) -> GPIO7 & UART_TX_FLOW_EN.
     */
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK &&
          c5_tt_cold_boot_select_tile(&ctx, 17u, 8u, 250u) == C5_OK,
          "Boot TTIHP27a tile 17 for CTS# flow-control stress");

    uint8_t page_4k[4096];
    for (size_t i = 0u; i < sizeof(page_4k); ++i) {
        page_4k[i] = (uint8_t)((i * 61u + 23u) ^ 0xC3u);
    }
    uint16_t exp_crc = c5_crc16_hdlc(page_4k, sizeof(page_4k));

    board.cts_inject_mid_burst = true;
    board.cts_stall_hold_us    = 40u;
    CHECK(c5_bridge_push_book_burst256(&ctx, 0xC7500001u, page_4k, sizeof(page_4k)) == C5_OK,
          "4096B BOOK_BURST256 succeeds cleanly across 32 mid-frame C5_UART0_CTS stalls!");
    CHECK(board.tx_bytes_while_cts_high == 0u &&
          ctx.uart_cts_stall_events == 32u &&
          ctx.uart_cts_stall_us == (32u * 40u) &&
          board.book_committed && board.book_commit_crc16 == exp_crc &&
          memcmp(board.book_buf, page_4k, sizeof(page_4k)) == 0,
          "ZERO bytes transmitted while C5_UART0_CTS != 0 (0 overruns) & exact 32 x 40 us stall/resume!");

    /* Stuck-HIGH CTS# timeout test */
    board.cts_inject_mid_burst = false;
    board_set_cts(&board, true, 0u); /* Permanent CTS=1 stall */
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_PING, NULL, 0u) == C5_ERR_TIMEOUT &&
          board.tx_bytes_while_cts_high == 0u,
          "Stuck-HIGH C5_UART0_CTS fails closed with C5_ERR_TIMEOUT and 0 overrun bytes!");

    /* Bare-metal UART0 MMIO CTS# routing & stalling check */
    mock_c5_bm_mmio_t mmio;
    memset(&mmio, 0, sizeof(mmio));
    c5_bm_set_host_mmio_hooks(mock_c5_bm_rd32, mock_c5_bm_wr32, &mmio);
    c5_hal_t bm_hal;
    c5_hal_init_baremetal(&bm_hal);
    CHECK(bm_hal.uart1_init(NULL, 1000000u) == C5_OK, "bm_uart0_init");
    CHECK(mmio.uart0_clkdiv == 48u &&
          (mmio.io_mux_gpio[C5_GPIO_UART0_CTS] & C5_IO_MUX_FUN_IE) != 0u &&
          mmio.gpio_func_in_sel[C5_U0CTS_IN_IDX] == (C5_GPIO_SIG_IN_SEL_BIT | C5_GPIO_UART0_CTS) &&
          (mmio.uart0_conf0 & C5_UART_CONF0_TX_FLOW_EN) != 0u,
          "Bare-metal UART0 routes GPIO7 -> U0CTS_IN_IDX (0x600912F0) & enables UART_TX_FLOW_EN!");

    mmio.uart0_status = C5_UART_STATUS_CTSN;
    mmio.gpio_in_val  = (1u << C5_GPIO_UART0_CTS);
    mmio.uart0_cts_auto_clear_reads = 4u;
    uint8_t b_tx = 0x54u;
    CHECK(bm_hal.uart1_write(NULL, &b_tx, 1u) == C5_OK &&
          mmio.uart0_tx_count == 1u && mmio.uart0_last_tx == 0x54u &&
          mmio.uart0_cts_auto_clear_reads == 0u,
          "Bare-metal bm_uart0_write waits for UART_CTSN == 0 before writing UART_FIFO_REG!");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_16_rev_k_uart0_cts_flow_control_stall_resume_and_timeout\n");
}

static void test_17_rev_k_wake_tt_n_pcal6416a_1g74_and_lp_clkrst_32k(void) {
    /*
     * Suite 17 (Rev K K2 + K3 + K6: C5_WAKE_TT_N Active-LOW Wake & LP_CLKRST 32.768 kHz Setup):
     *   1. Simulates TTIHP27a in deep sleep (Y_TT 48 MHz gated OFF by SN74LVC1G74: tt_y_oe=0).
     *   2. Calls c5_wake_tt_pulse() -> pulses GPIO15 LOW for 12 us -> latches PCAL6416A P1_7 ->
     *      pulls INT# (TT_WAKE_INT_N) LOW -> asynchronously clears SN74LVC1G74 CLR# -> restarts
     *      Y_TT 48.000 MHz (tt_y_oe=1) and returns GPIO15 HIGH!
     *   3. Verifies c5_lp_clk_init_32k_ext_or_xtal(true) (Board 2 RX8130CE.FOUT -> OSC_SLOW_CLK=3)
     *      and c5_lp_clk_init_32k_ext_or_xtal(false) (Board 1 Y_C5_32K crystal -> XTAL32K_CLK=1)
     *      on official ESP32-C5 LP_CLKRST (0x600B0400).
     */
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK &&
          c5_tt_cold_boot_select_tile(&ctx, 17u, 8u, 250u) == C5_OK,
          "Boot tile 17");
    CHECK(ctx.wake_tt_n_high && pin_level(&board, C5_GPIO_WAKE_TT_N) && board.pcal_wake_events == 0u,
          "GPIO15 (C5_WAKE_TT_N) idles HIGH (1) at init with zero spurious wake pulses");

    CHECK(c5_wake_tt_pulse(&ctx, 3u) == C5_ERR_INVAL && board.pcal_wake_events == 0u,
          "Reject < 5 us C5_WAKE_TT_N pulse");

    /* Put mock Board 2 into Y_TT gated deep sleep (SN74LVC1G74 Q# = TT_Y_OE = 0) */
    board.tt_y_oe_48m_running   = false;
    board.pcal_p1_7_latched_low = false;
    board.pcal_int_n_low        = false;

    CHECK(c5_wake_tt_pulse(&ctx, 12u) == C5_OK, "12 us active-LOW C5_WAKE_TT_N wake pulse succeeds");
    CHECK(board.pcal_wake_events == 1u && ctx.tt_wake_pulses_sent == 1u &&
          board.pcal_p1_7_latched_low && board.pcal_int_n_low &&
          board.tt_y_oe_48m_running &&
          board.last_wake_low_hold_cyc_48m == (12ULL * 48ULL) &&
          ctx.wake_tt_n_high && pin_level(&board, C5_GPIO_WAKE_TT_N),
          "C5_WAKE_TT_N pulsed LOW 12 us -> PCAL6416A P1_7 latched -> 1G74 CLR# restarted Y_TT 48 MHz -> GPIO15=1!");

    /* Official ESP32-C5 LP_CLKRST (0x600B0400) MMIO check for Board 2 (ext FOUT) & Board 1 (xtal) */
    mock_c5_bm_mmio_t mmio;
    memset(&mmio, 0, sizeof(mmio));
    c5_bm_set_host_mmio_hooks(mock_c5_bm_rd32, mock_c5_bm_wr32, &mmio);

    CHECK(c5_lp_clk_init_32k_ext_or_xtal(true) == C5_OK, "Board 2 external RX8130CE.FOUT 32.768 kHz init");
    CHECK((mmio.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_OSC_SLOW &&
          (mmio.pcr_ctrl_32k_conf & C5_PCR_32K_SEL_MASK) == C5_PCR_32K_SEL_OSC_SLOW &&
          (mmio.lp_aon_gpio_hold0 & (1u << C5_GPIO_XTAL_32K_P)) != 0u &&
          mmio.lp_clk_po_en == 0u &&
          (mmio.io_mux_gpio[C5_GPIO_XTAL_32K_P] & C5_IO_MUX_FUN_IE) != 0u &&
          (mmio.gpio_enable_mask & (1u << C5_GPIO_XTAL_32K_P)) == 0u,
          "Board 2 LP_CLKRST (0x600B0400) selects OSC_SLOW=3, PCR_32K_SEL=2, LP_AON hold & GPIO0 FUN_IE!");

    memset(&mmio, 0, sizeof(mmio));
    CHECK(c5_lp_clk_init_32k_ext_or_xtal(false) == C5_OK, "Board 1 Y_C5_32K 32.768 kHz crystal init");
    CHECK((mmio.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_XTAL32K &&
          (mmio.pcr_ctrl_32k_conf & C5_PCR_32K_SEL_MASK) == C5_PCR_32K_SEL_XTAL32K &&
          (mmio.pmu_hp_sleep_lp_ck_power & C5_PMU_HP_SLEEP_XPD_XTAL32K) != 0u &&
          (mmio.lp_clk_to_hp & C5_LP_CLKRST_ICG_HP_XTAL32K) != 0u &&
          mmio.lp_xtal32k == C5_LP_CLKRST_XTAL32K_DEFAULT,
          "Board 1 LP_CLKRST (+0x2C DBUF=1) + PMU_HP_SLEEP_XPD_XTAL32K (0x600B00AC BIT28) & XTAL32K=1!");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_17_rev_k_wake_tt_n_pcal6416a_1g74_and_lp_clkrst_32k\n");
}

static void test_18_rev_k_non_overlapping_gpio25_26_ttlatch_vs_sd_bus_sel(void) {
    /*
     * Suite 18 (Rev K Non-Overlapping GPIO25/26 U_TTLATCH vs SD_BUS_SEL_C5 Protocol):
     *   1. Cold-boots TTIHP27a while SD_BUS_SEL_C5 (GPIO1) == 0 -> U_TTLATCH latches (1, 1).
     *   2. Rejects SD SPI xfer while SD_BUS_SEL_C5 == 0 with C5_ERR_SD_MUX_CONFLICT (-13).
     *   3. Acquires SD bus (SD_BUS_SEL_C5 = 1), transfers 0x5C/0xA5 over GPIO25 (SD_CLK) /
     *      GPIO26 (SD_MOSI) / GPIO27 (SD_MISO) / GPIO10 (SD_CS_N), and proves GPIO24 (LATCH_CLK)
     *      stays strictly 0 (0 latch edges, U_TTLATCH stays (1,1), TTIHP27a keeps running!).
     *   4. Rejects c5_tt_cold_boot_select_tile() & c5_tt_safe_deselect_tile() while SD_BUS_SEL_C5 == 1
     *      with C5_ERR_SD_MUX_CONFLICT (-13).
     *   5. Releases SD bus cleanly back to TTIHP27a (SD_BUS_SEL_C5 = 0, GPIO25/26 restored to (1,1)).
     */
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK &&
          c5_tt_cold_boot_select_tile(&ctx, 17u, 8u, 250u) == C5_OK,
          "Cold-boot tile 17 with SD_BUS_SEL_C5 == 0");

    uint32_t latch_edges_after_boot = ctx.latch_clock_edges;
    uint8_t rx_b = 0u;
    CHECK(c5_sd_bus_xfer_byte(&ctx, 0x5Cu, &rx_b) == C5_ERR_SD_MUX_CONFLICT,
          "Reject SD SPI transfer on GPIO25/26 when SD_BUS_SEL_C5 == 0");

    CHECK(c5_sd_bus_acquire_c5(&ctx) == C5_OK &&
          ctx.sd_bus_owned_by_c5 && board.sd_mux_owned_by_c5 &&
          pin_level(&board, C5_GPIO_SD_BUS_SEL),
          "Acquired SD_BUS_SEL_C5 (GPIO1 = 1)");

    /* Attempt tile select or deselect while C5 owns SD bus -> MUST reject with 0 latch edges! */
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 19u, 8u, 250u) == C5_ERR_SD_MUX_CONFLICT &&
          c5_tt_safe_deselect_tile(&ctx) == C5_ERR_SD_MUX_CONFLICT &&
          ctx.latch_clock_edges == latch_edges_after_boot &&
          board.latch_clk_while_sd_sel_violations == 0u,
          "Strictly reject U_TTLATCH operations while SD_BUS_SEL_C5 == 1");

    /* Toggle GPIO25 (SD_CLK) & GPIO26 (SD_MOSI) vigorously during SD byte xfers */
    board.sd_slave_tx_pattern = 0xA5u;
    CHECK(c5_sd_bus_xfer_byte(&ctx, 0x3Cu, &rx_b) == C5_OK &&
          rx_b == 0xA5u && board.sd_slave_rx_last == 0x3Cu,
          "Full-duplex SD SPI byte 1 (MOSI=0x3C, MISO=0xA5) over GPIO25/26/27/10");
    board.sd_slave_tx_pattern = 0x69u;
    CHECK(c5_sd_bus_xfer_byte(&ctx, 0x00u, &rx_b) == C5_OK &&
          rx_b == 0x69u && board.sd_slave_rx_last == 0x00u,
          "Full-duplex SD SPI byte 2 (MOSI=0x00 -> GPIO26=0!) over GPIO25/26/27/10");

    CHECK(ctx.latch_clock_edges == latch_edges_after_boot &&
          board.latch_clk_while_sd_sel_violations == 0u &&
          board.s4_vuln1_hw_violations == 0u &&
          board.latch_ctrl_ena_q && board.latch_rst_n_q && board.tt_running,
          "U_TTLATCH held (ENA=1, RST_N=1) rock-solid while GPIO25/26 clocked SD SPI (GPIO24=0)!");

    CHECK(c5_sd_bus_release_to_tt(&ctx) == C5_OK &&
          !ctx.sd_bus_owned_by_c5 && !board.sd_mux_owned_by_c5 &&
          !pin_level(&board, C5_GPIO_SD_BUS_SEL) &&
          pin_level(&board, C5_GPIO_SD_CLK_ENA_D) &&
          pin_level(&board, C5_GPIO_SD_MOSI_RST_D) &&
          board.jtag_or_flash_pin_violations == 0u,
          "Released SD_BUS_SEL_C5 = 0 back to TTIHP27a & restored GPIO25/26 = (1,1)!");

    g_passed++;
    printf("  [PASS] test_18_rev_k_non_overlapping_gpio25_26_ttlatch_vs_sd_bus_sel\n");
}

static void test_19_board2_cold_boot_static_fout_1s_retry_and_deferred_osc_slow(void) {
    /*
     * Suite 19 (Closes R1R8-H2 == R2K8-H1 + R3-M2 + C5-COLD-BOOT):
     *   1. Holds GPIO0 (RX8130CE FOUT, t_str = 0.19 s typ / 1.0 s max) completely static 0 across
     *      cold boot and the entire first 1.00 s, AND suppresses 0xAA on attempt 1 to verify
     *      3-attempt S4-VULN-1 retry in c5_app_board2_cold_boot_init()!
     *   2. Proves Board 2 (-DC5_TARGET_BOARD=2) immediately latches U_TTLATCH (ENA=1, RST_N=1) and
     *      selects TTIHP27a tile 17 at t=0 while keeping LP_CLKRST safely on RC_SLOW (0u)!
     *   3. Proves LP_CLKRST stays on RC_SLOW (0u) throughout t <= 1.00 s (static FOUT=0) AND at
     *      t = 1.15 s (even after >= 8 FOUT edges appear at t = 1.05 s), promoting non-blockingly
     *      only once SYSTIMER uptime >= 1.20 s AND >= 8 GPIO0 edges are observed!
     *   4. Proves c5_power_down_zero_ua() (C5_CMD_PREPARE_C5_OFF) reverts LP_CLKRST back to RC_SLOW (0u)!
     */
    mock_board_t board;
    board_reset(&board);
    board.gpio_ext_in &= ~(1u << C5_GPIO_XTAL_32K_P); /* FOUT completely static 0 at cold power-on! */
    board.tt_suppress_boot_ready      = true;         /* Force attempt-1 0xAA miss -> retry S4-VULN-1! */
    board.tt_suppress_boot_ready_once = true;

    mock_c5_wdt_and_soc_t sim;
    memset(&sim, 0, sizeof(sim));
    c5_bm_set_host_mmio_hooks(mock_wdt_soc_rd32, mock_wdt_soc_wr32, &sim);

    c5_boot_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.hal = make_mock_hal(&board);

    CHECK(c5_app_board2_cold_boot_init(&ctx) == C5_OK,
          "Board 2 cold-boots TTIHP27a cleanly with GPIO0 (FOUT) static 0 and 1st-attempt 0xAA miss");
    CHECK(ctx.tt_boot_ready && ctx.tt_boot_attempts == 2u &&
          board.latch_ctrl_ena_q && board.latch_rst_n_q && board.tt_running &&
          board.mux_counter == 17u && board.s4_vuln1_hw_violations == 0u &&
          board.jtag_or_flash_pin_violations == 0u,
          "U_TTLATCH latched (ENA=1, RST_N=1) on S4-VULN-1 retry #2 with 0 violations!");
    CHECK(ctx.lp_slow_clk_src == C5_LP_SLOW_CLK_SRC_RC_SLOW && !ctx.lp_slow_clk_promoted &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_RC_SLOW &&
          (sim.periph.pcr_ctrl_32k_conf & C5_PCR_32K_SEL_MASK) == C5_PCR_32K_SEL_RC_SLOW,
          "LP_CLKRST remains safely on internal RC_SLOW (0u) at t=0 during cold boot!");

    /* Service loop through first 1.00 s with GPIO0 static 0 -> MUST stay on RC_SLOW (0u)! */
    size_t line_len = 0u, frame_pos = 0u;
    const uint64_t static_checks_us[4] = { 100000ULL, 350000ULL, 750000ULL, 1000000ULL };
    for (size_t i = 0u; i < 4u; ++i) {
        c5_app_board2_service_step(&ctx, static_checks_us[i], &line_len, &frame_pos);
    }
    CHECK(!ctx.lp_slow_clk_promoted && ctx.fout_32k_edges_seen == 0u &&
          ctx.lp_slow_clk_src == C5_LP_SLOW_CLK_SRC_RC_SLOW &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_RC_SLOW,
          "GPIO0 static 0 for full 1.00 s: LP_CLKRST stays on RC_SLOW (0u), TT keeps running!");

    /* RX8130CE FOUT starts toggling at t = 1.05 s (10 edges), still < 1.20 s guard -> still RC_SLOW! */
    for (uint32_t e = 0u; e < 10u; ++e) {
        if ((e & 1u) == 0u) board.gpio_ext_in |=  (1u << C5_GPIO_XTAL_32K_P);
        else                board.gpio_ext_in &= ~(1u << C5_GPIO_XTAL_32K_P);
        c5_app_board2_service_step(&ctx, 1050000ULL + ((uint64_t)e * 10000ULL), &line_len, &frame_pos);
    }
    CHECK(!ctx.lp_slow_clk_promoted && ctx.fout_32k_edges_seen == 10u &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_RC_SLOW,
          "At t = 1.14 s (< 1.20 s): 10 GPIO0 edges counted, LP_CLKRST still holds RC_SLOW (0u)!");

    /* At t = 1.20 s (1,200,000 us) with >= 8 clean GPIO0 edges -> promotes to OSC_SLOW! */
    c5_app_board2_service_step(&ctx, 1200000ULL, &line_len, &frame_pos);
    CHECK(ctx.lp_slow_clk_promoted &&
          ctx.lp_slow_clk_src == C5_LP_SLOW_CLK_SRC_OSC_SLOW &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_OSC_SLOW &&
          (sim.periph.pcr_ctrl_32k_conf & C5_PCR_32K_SEL_MASK) == C5_PCR_32K_SEL_OSC_SLOW &&
          (sim.periph.lp_aon_gpio_hold0 & (1u << C5_GPIO_XTAL_32K_P)) != 0u,
          "At t >= 1.20 s & >= 8 FOUT edges: LP_CLKRST switches to OSC_SLOW (3u, PCR_32K_SEL=2u)!");

    /* Power-down (C5_CMD_PREPARE_C5_OFF) reverts LP_CLKRST back to RC_SLOW (0u) before FOUT stops! */
    CHECK(c5_power_down_zero_ua(&ctx) == C5_OK && ctx.self_powered_off &&
          !ctx.lp_slow_clk_promoted && ctx.lp_slow_clk_src == C5_LP_SLOW_CLK_SRC_RC_SLOW &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_RC_SLOW &&
          (sim.periph.lp_aon_gpio_hold0 & (1u << C5_GPIO_XTAL_32K_P)) == 0u,
          "c5_power_down_zero_ua() cleanly reverts LP_CLKRST to RC_SLOW (0u) before Wi-Fi rail cut!");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_19_board2_cold_boot_static_fout_1s_retry_and_deferred_osc_slow\n");
}

static void test_20_uart0_reg_update_pcr_sclk_systimer_16m_and_board1_xtal32k_pmu(void) {
    /*
     * Suite 20 (Closes R1R8-H3 + R1R8-L3 + R2K8-L6):
     *   1. Verifies bm_uart0_init() configures PCR_UART0_CONF_REG, PCR_UART0_PD_CTRL_REG,
     *      PCR_UART0_SCLK_CONF_REG (XTAL 48 MHz, DIV=0, SCLK_EN=1), UART_CLKDIV_SYNC_REG=48,
     *      UART_CONF0_SYNC_REG (8N1 + UART_TX_FLOW_EN), AND writes/polls UART_REG_UPDATE_REG
     *      (0x60000098 BIT(0)=1) to commit synchronized registers into the UART0 core clock domain!
     *   2. Verifies SYSTIMER UNIT0 (0x6000A000) 16 MHz (16 ticks/us) deterministic delay & millis()!
     *   3. Verifies Board 1 (-DC5_TARGET_BOARD=1) c5_app_board1_cold_boot_init() enables
     *      LP_CLKRST_XTAL32K (DBUF=1) + PMU_HP_SLEEP_XPD_XTAL32K (0x600B00AC BIT(28)), stays on
     *      RC_SLOW (0u) until SYSTIMER >= 500 ms, then switches to XTAL32K (1u) non-blockingly!
     */
    mock_c5_wdt_and_soc_t sim;
    memset(&sim, 0, sizeof(sim));
    sim.periph.pcr_uart0_conf      = C5_PCR_UART0_RST_EN;
    sim.periph.pcr_uart0_pd_ctrl   = C5_PCR_UART0_MEM_FORCE_PD;
    sim.periph.pcr_uart0_sclk_conf = (2u << C5_PCR_UART0_SCLK_SEL_S) | 0x55u;
    sim.periph.uart0_conf0         = C5_UART_CONF0_PARITY_EN;
    sim.periph.uart0_reg_update_auto_clear_reads = 3u;
    sim.periph.systimer_model_active      = true;
    sim.periph.systimer_step_per_snapshot = 80ULL; /* 5 us per snapshot @ 16 ticks/us */
    c5_bm_set_host_mmio_hooks(mock_wdt_soc_rd32, mock_wdt_soc_wr32, &sim);

    c5_systimer_init();
    CHECK((sim.periph.pcr_systimer_conf & (C5_PCR_SYSTIMER_CLK_EN | C5_PCR_SYSTIMER_RST_EN)) ==
              C5_PCR_SYSTIMER_CLK_EN &&
          (sim.periph.pcr_systimer_func_clk_conf &
              (C5_PCR_SYSTIMER_FUNC_CLK_SEL_MASK | C5_PCR_SYSTIMER_FUNC_CLK_EN)) ==
              C5_PCR_SYSTIMER_FUNC_CLK_EN &&
          (sim.periph.systimer_conf & (C5_SYSTIMER_CLK_EN | C5_SYSTIMER_UNIT0_WORK_EN)) ==
              (C5_SYSTIMER_CLK_EN | C5_SYSTIMER_UNIT0_WORK_EN),
          "c5_systimer_init() enables PCR_SYSTIMER XTAL clock & SYSTIMER UNIT0 (16 ticks/us)!");

    uint64_t t_before = sim.periph.systimer_ticks_16m;
    c5_delay_us(25u); /* 25 us * 16 ticks/us = 400 ticks -> exact 5 snapshots (+1 initial = 6)! */
    uint64_t t_after = sim.periph.systimer_latched_ticks_16m;
    CHECK((t_after - t_before) == (25ULL * (uint64_t)C5_SYSTIMER_TICKS_PER_US),
          "SYSTIMER-backed c5_delay_us(25) measures exact 400 ticks @ 16 MHz (CPU-freq independent)!");

    c5_hal_t bm_hal;
    c5_hal_init_baremetal(&bm_hal);
    sim.periph.systimer_ticks_16m = 735ULL * 1000ULL * (uint64_t)C5_SYSTIMER_TICKS_PER_US;
    CHECK(bm_hal.millis(NULL) == 735u, "bm_millis() derives exact ms from 16 MHz SYSTIMER UNIT0");

    CHECK(bm_hal.uart1_init(NULL, 1000000u) == C5_OK, "bm_uart0_init @ 1.000 Mbps");
    CHECK((sim.periph.pcr_uart0_conf & (C5_PCR_UART0_CLK_EN | C5_PCR_UART0_RST_EN)) == C5_PCR_UART0_CLK_EN &&
          (sim.periph.pcr_uart0_pd_ctrl & (C5_PCR_UART0_MEM_FORCE_PU | C5_PCR_UART0_MEM_FORCE_PD)) ==
              C5_PCR_UART0_MEM_FORCE_PU &&
          (sim.periph.pcr_uart0_sclk_conf &
              (C5_PCR_UART0_SCLK_DIV_MASK | C5_PCR_UART0_SCLK_SEL_MASK | C5_PCR_UART0_SCLK_EN)) ==
              (C5_PCR_UART0_SCLK_SEL_XTAL | C5_PCR_UART0_SCLK_EN),
          "PCR_UART0_CONF_REG & PCR_UART0_SCLK_CONF_REG select undivided 48.000 MHz XTAL!");
    CHECK(sim.periph.uart0_reg_update_commits == 2u &&
          sim.periph.uart0_reg_update_polls >= 3u &&
          (sim.periph.uart0_reg_update & C5_UART_REG_UPDATE_BIT) == 0u &&
          sim.periph.uart0_committed_clkdiv == 48u &&
          (sim.periph.uart0_committed_conf0 & C5_UART_CONF0_FRAME_MASK) == C5_UART_CONF0_8N1_BITS &&
          (sim.periph.uart0_committed_conf0 & C5_UART_CONF0_TX_FLOW_EN) != 0u,
          "UART_REG_UPDATE_REG (0x60000098 BIT(0)=1) committed CLKDIV=48 & 8N1+TX_FLOW_EN and polled clear!");

    /* Board-1 non-blocking XTAL32K + PMU XPD_XTAL32K + >= 500 ms promotion test */
    memset(&sim, 0, sizeof(sim));
    c5_bm_set_host_mmio_hooks(mock_wdt_soc_rd32, mock_wdt_soc_wr32, &sim);
    c5_boot_ctx_t b1_ctx;
    memset(&b1_ctx, 0, sizeof(b1_ctx));
    CHECK(c5_app_board1_cold_boot_init(&b1_ctx) == C5_OK, "Board 1 cold-boot init");
    CHECK(sim.periph.lp_xtal32k == C5_LP_CLKRST_XTAL32K_DEFAULT &&
          (sim.periph.pmu_hp_sleep_lp_ck_power & C5_PMU_HP_SLEEP_XPD_XTAL32K) != 0u &&
          (sim.periph.lp_clk_to_hp & C5_LP_CLKRST_ICG_HP_XTAL32K) != 0u &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_RC_SLOW &&
          (sim.periph.spi2_slave & C5_SPI2_SLAVE_MODE_BIT) != 0u &&
          (sim.periph.gpio_enable_mask & (1u << C5_GPIO_TT_SEL_INC)) == 0u,
          "Board 1 enables XTAL32K (DBUF=1) + PMU_HP_SLEEP_XPD_XTAL32K while holding RC_SLOW (0u)!");

    c5_app_board1_service_step(&b1_ctx, 250000ULL);
    c5_app_board1_service_step(&b1_ctx, 499999ULL);
    CHECK(!b1_ctx.lp_slow_clk_promoted &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_RC_SLOW,
          "Board 1 keeps LP_CLKRST on RC_SLOW (0u) while crystal warms up (< 500 ms)");

    c5_app_board1_service_step(&b1_ctx, 500000ULL);
    CHECK(b1_ctx.lp_slow_clk_promoted &&
          b1_ctx.lp_slow_clk_src == C5_LP_SLOW_CLK_SRC_XTAL32K &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_XTAL32K &&
          (sim.periph.pcr_ctrl_32k_conf & C5_PCR_32K_SEL_MASK) == C5_PCR_32K_SEL_XTAL32K,
          "Board 1 promotes LP_CLKRST to XTAL32K (1u) non-blockingly at t = 500 ms!");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_20_uart0_reg_update_pcr_sclk_systimer_16m_and_board1_xtal32k_pmu\n");
}

static void test_21_board2_autonomous_idle_auto_off_5000ms_and_boot_retry_backoff(void) {
    /*
     * Suite 21 (Closes R2K8b-M1 + R1R8b-L5):
     *   1. Verifies R1R8b-L5 backoff retry: suppresses 3 consecutive 0xAA handshakes (failing round 1),
     *      then proves c5_app_board2_cold_boot_retry_loop() waits 500 ms (feeding WDT!) and recovers
     *      cleanly on round 2 rather than halting in wfi with TT held in reset!
     *   2. Verifies R2K8b-M1 autonomous Board-2 idle power-down with ZERO USB console input:
     *      - Stays awake at elapsed = 4,999 ms (< C5_B2_IDLE_AUTO_OFF_MS == 5,000 ms).
     *      - At elapsed == 5,000 ms (with zero USB console commands and idle radio/UART),
     *        c5_app_board2_service_step() autonomously calls c5_power_down_zero_ua(), sending
     *        C5_CMD_PREPARE_C5_OFF (0x30) to TTIHP27a, reverting LP_CLKRST to RC_SLOW (0u),
     *        cutting VDD_3V3_WIFI (0.1 uA), and setting self_powered_off & b2_auto_idle_powered_off!
     *   3. Verifies UART/radio activity resets the 5,000 ms idle timer (no premature power-down!).
     */
    mock_board_t board;
    board_reset(&board);
    board.tt_suppress_boot_ready_count = 3u; /* Fail all 3 attempts in round 1 -> trigger 500 ms backoff! */

    mock_c5_wdt_and_soc_t sim;
    memset(&sim, 0, sizeof(sim));
    c5_bm_set_host_mmio_hooks(mock_wdt_soc_rd32, mock_wdt_soc_wr32, &sim);

    c5_boot_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.hal = make_mock_hal(&board);

    uint32_t t_start_ms = board.now_ms;
    CHECK(c5_app_board2_cold_boot_retry_loop(&ctx, 2u) == C5_OK,
          "R1R8b-L5: cold-boot retry loop recovers on round 2 after 3 missed 0xAA handshakes + 500 ms backoff");
    CHECK(ctx.tt_boot_ready && ctx.b2_idle_timer_armed && !ctx.self_powered_off &&
          (board.now_ms - t_start_ms) >= C5_TT_BOOT_RETRY_BACKOFF_MS &&
          sim.timg_feed_count[0] >= C5_TT_BOOT_RETRY_BACKOFF_MS &&
          sim.lp_wdt_feed_count >= C5_TT_BOOT_RETRY_BACKOFF_MS &&
          board.latch_ctrl_ena_q && board.latch_rst_n_q && board.tt_running,
          "R1R8b-L5: 500 ms backoff fed hardware WDTs every ms & latched TT cleanly on round 2!");

    /* ZERO USB console input: stay awake at 4,999 ms, then autonomously send C5_CMD_PREPARE_OFF at 5,000 ms! */
    size_t line_len = 0u, frame_pos = 0u;
    uint32_t t0_ms = ctx.b2_last_activity_ms;
    CHECK(!board.tt_prepare_off_seen && board.pcal_wifi_pwr_en && board.c5_vdd_wifi_on,
          "Wi-Fi rail ON and no C5_CMD_PREPARE_OFF sent right after cold-boot init");

    board.now_ms = t0_ms + (C5_B2_IDLE_AUTO_OFF_MS - 1u);
    c5_app_board2_service_step(&ctx, (uint64_t)board.now_ms * 1000ULL, &line_len, &frame_pos);
    CHECK(!ctx.self_powered_off && !ctx.b2_auto_idle_powered_off &&
          !board.tt_prepare_off_seen && board.c5_vdd_wifi_on,
          "At elapsed = 4,999 ms (< 5,000 ms): still awake, no premature shutdown");

    board.now_ms = t0_ms + C5_B2_IDLE_AUTO_OFF_MS;
    c5_app_board2_service_step(&ctx, (uint64_t)board.now_ms * 1000ULL, &line_len, &frame_pos);
    CHECK(ctx.self_powered_off && ctx.b2_auto_idle_powered_off &&
          board.tt_prepare_off_seen && !board.pcal_wifi_pwr_en &&
          !board.c5_vdd_wifi_on && board.c5_rail_ua == 0u &&
          (sim.periph.lp_clk_conf & C5_LP_CLKRST_SLOW_CLK_SEL_M) == C5_LP_SLOW_CLK_SRC_RC_SLOW &&
          board.latch_ctrl_ena_q && board.latch_rst_n_q && board.tt_running &&
          board.jtag_or_flash_pin_violations == 0u && board.i2c0_c5_bus_touches == 0u,
          "R2K8b-M1: at elapsed = 5,000 ms w/ ZERO USB console input, autonomously sent C5_CMD_PREPARE_OFF -> 0 uA C5 rail!");

    /* Sub-test 2: Verify UART/radio activity resets the 5,000 ms idle timer (no premature shutdown!) */
    board_reset(&board);
    memset(&sim, 0, sizeof(sim));
    memset(&ctx, 0, sizeof(ctx));
    ctx.hal = make_mock_hal(&board);
    CHECK(c5_app_board2_cold_boot_init(&ctx) == C5_OK, "Fresh Board-2 cold boot for activity-reset check");
    t0_ms = ctx.b2_last_activity_ms;

    /* At t0 + 3,000 ms, send a bridge PING frame (UART activity!) -> refreshes b2_last_activity_ms! */
    board.now_ms = t0_ms + 3000u;
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_PING, NULL, 0u) == C5_OK, "Bridge PING frame at +3,000 ms");
    c5_app_board2_service_step(&ctx, (uint64_t)board.now_ms * 1000ULL, &line_len, &frame_pos);
    CHECK(ctx.b2_last_activity_ms == t0_ms + 3000u && !ctx.self_powered_off,
          "UART bridge activity refreshed b2_last_activity_ms to +3,000 ms");

    /* At t0 + 7,999 ms (4,999 ms after PING) -> still awake! */
    board.now_ms = t0_ms + 3000u + (C5_B2_IDLE_AUTO_OFF_MS - 1u);
    c5_app_board2_service_step(&ctx, (uint64_t)board.now_ms * 1000ULL, &line_len, &frame_pos);
    CHECK(!ctx.self_powered_off && !board.tt_prepare_off_seen,
          "At +4,999 ms after PING: still awake");

    /* At t0 + 8,000 ms (5,000 ms after PING) -> autonomously powers off! */
    board.now_ms = t0_ms + 3000u + C5_B2_IDLE_AUTO_OFF_MS;
    c5_app_board2_service_step(&ctx, (uint64_t)board.now_ms * 1000ULL, &line_len, &frame_pos);
    CHECK(ctx.self_powered_off && ctx.b2_auto_idle_powered_off &&
          board.tt_prepare_off_seen && !board.pcal_wifi_pwr_en && !board.c5_vdd_wifi_on,
          "At +5,000 ms after PING: autonomously invokes c5_power_down_zero_ua()!");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_21_board2_autonomous_idle_auto_off_5000ms_and_boot_retry_backoff\n");
}

int main(void) {
    printf("=== ESP32-C5HF4 TTInk-X4P & BaoInk-X4P Rev K Companion Firmware Verification Suite (21/21) ===\n");
    test_01_rev_k_pin_contract_and_unified_crc16();
    test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch();
    test_03_s4_vuln1_negative_reject_and_safe_deselect();
    test_04_single_master_i2c0_and_zero_ua_shutdown();
    test_05_uart0_and_spi_framed_0x8408_crc16_book_push();
    test_06_wifi6_ble5_sync_fsm_and_auto_poweroff();
    test_07_usb_serial_jtag_console_commands();
    test_08_book_burst256_streaming_and_4p5x_speedup();
    test_09_burst256_crc_corrupt_nak_retry_and_seq_dedup();
    test_10_dual_channel_cool_warm_frontlight_mux_handoff();
    test_11_ledc_10bit_gamma_pwm_and_psram_arena_bounds();
    test_12_esp_hosted_if_priv_c5_slave_rpc_responder();
    test_13_new2_underflow_guard_2phase_spi_and_bm_ledc_mmio();
    test_14_baremetal_fail_closed_no_radio();
    test_15_esp32c5_official_reg_map_and_hw_wdt();
    test_16_rev_k_uart0_cts_flow_control_stall_resume_and_timeout();
    test_17_rev_k_wake_tt_n_pcal6416a_1g74_and_lp_clkrst_32k();
    test_18_rev_k_non_overlapping_gpio25_26_ttlatch_vs_sd_bus_sel();
    test_19_board2_cold_boot_static_fout_1s_retry_and_deferred_osc_slow();
    test_20_uart0_reg_update_pcr_sclk_systimer_16m_and_board1_xtal32k_pmu();
    test_21_board2_autonomous_idle_auto_off_5000ms_and_boot_retry_backoff();
    printf("=== Summary: %d passed, %d failed ===\n", g_passed, g_failed);
    return (g_failed == 0) ? 0 : 1;
}
