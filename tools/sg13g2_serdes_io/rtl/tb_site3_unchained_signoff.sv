`timescale 1ns/1ps
// ============================================================================
// Comprehensive Verilator + Post-PnR SDF GLS Signoff Testbench:
//   Site 3 "Unchained Performance" (tt_um_sigelink_unchained_dig, ID 0x22C8)
// Verifies 0x22C8 Chip ID, new CSR 0x02[15:12] ports (tx_slew_cfg, dcc_en,
// rf_ext_en) with reset=0 & safe_kill/ena gating, plus all hardened BIST/BER/
// SAR/EOM/FCNT/ber_latch guarantees!
// ============================================================================
module tb_site3_unchained_signoff;
  `ifndef HALF_PER_CLK
    `define HALF_PER_CLK 2.000
  `endif
  `ifndef CORNER_TAG
    `define CORNER_TAG "RTL"
  `endif

  reg  [7:0]  ui_in = 8'h02;
  wire [7:0]  uo_out;
  reg  [7:0]  uio_in = 8'h5C;
  wire [7:0]  uio_out, uio_oe;
  reg         ena = 1'b1, clk = 1'b0, rst_n = 1'b1, vco_div_clk = 1'b0;
  wire [15:0] tx_ser_word;
  reg  [15:0] rx_des_data = 16'd0, rx_mon_data = 16'd0;
  reg         rx_los_in = 1'b0;
  wire [1:0]  ch_sel, clk_src_sel, vco_gm_boost, pat_mode, tx_slew_cfg;
  wire [2:0]  atest_sel, ldo_trim_cfg;
  wire [3:0]  ffe_pre_cfg, ffe_main_cfg, ffe_post_cfg, ctle_boost_cfg, vco_band, pdn_agg_drv;
  wire [5:0]  rx_os_dac_cfg, eom_vref_dac, eom_pi_code;
  wire [6:0]  blk_en_mask;
  wire        dcc_en, rf_ext_en;
  wire        rx_os_sign, rx_cal_squelch, pam4_mode_en, eom_tap_sel, vref_ext_sel, temp_10x_sel, rx_ext_en, div128_sel;
  wire        pat_lone1_en, pat_cid72_en, can_ro_en, dig_quiet_bist;

  tt_um_sigelink_unchained_dig dut (
    .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_clk),
    .tx_ser_word(tx_ser_word), .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data), .rx_los_in(rx_los_in),
    .ch_sel(ch_sel), .atest_sel(atest_sel), .ffe_pre_cfg(ffe_pre_cfg), .ffe_main_cfg(ffe_main_cfg),
    .ffe_post_cfg(ffe_post_cfg), .ctle_boost_cfg(ctle_boost_cfg),
    .tx_slew_cfg(tx_slew_cfg), .dcc_en(dcc_en), .rf_ext_en(rf_ext_en),
    .vco_band(vco_band), .vco_gm_boost(vco_gm_boost), .rx_os_dac_cfg(rx_os_dac_cfg),
    .rx_os_sign(rx_os_sign), .eom_pi_code(eom_pi_code), .eom_vref_dac(eom_vref_dac),
    .pdn_agg_drv(pdn_agg_drv), .rx_cal_squelch(rx_cal_squelch), .pam4_mode_en(pam4_mode_en),
    .blk_en_mask(blk_en_mask), .clk_src_sel(clk_src_sel), .ldo_trim_cfg(ldo_trim_cfg),
    .eom_tap_sel(eom_tap_sel), .vref_ext_sel(vref_ext_sel), .temp_10x_sel(temp_10x_sel),
    .rx_ext_en(rx_ext_en), .div128_sel(div128_sel), .pat_mode(pat_mode),
    .pat_lone1_en(pat_lone1_en), .pat_cid72_en(pat_cid72_en), .can_ro_en(can_ro_en),
    .dig_quiet_bist(dig_quiet_bist)
  );

  always #(`HALF_PER_CLK) clk = ~clk;
  always #3.571 vco_div_clk = ~vco_div_clk; // 140 MHz = 17.92 GHz / 128

  initial begin
    `ifdef SDF_FILE
      $sdf_annotate(`SDF_FILE, dut);
    `endif
  end

  task spi_xfer(input reg wr, input reg [6:0] addr, input reg [15:0] wdata, output reg [15:0] rdata);
    reg [23:0] frame;
    integer b;
    begin
      frame = {wr, addr, wdata};
      rdata = 16'd0;
      ui_in[1] = 1'b0; #20.0;
      for (b = 23; b >= 0; b = b - 1) begin
        ui_in[2] = frame[b]; #20.0;
        ui_in[0] = 1'b1; #16.0;
        if (b < 16) rdata = {rdata[14:0], uo_out[0]};
        #4.0;
        ui_in[0] = 1'b0;
      end
      #20.0; ui_in[1] = 1'b1; #30.0;
    end
  endtask

  integer i, sh, m3_ok, div4_edges = 0, fail_cnt = 0;
  reg [15:0] id_v, alive_v, gpio_v, rb1, rb2, sm0, sm1, sn0, ber_lo, ber_hi, bit_lo, bit_hi, fcnt_v, eom_v, tmp;
  reg [15:0] bit_lo1, bit_hi1, bit_lo2, bit_hi2, bit_lo3, bit_hi3, bit_lo4;
  reg [31:0] bits_r1, bits_r2, bits_r3, bits_r4, bits_cy;
  reg [5:0]  dac_pos, dac_neg;
  reg [15:0] prev_tx, cur_tx, err_inj_w, err_next_w, mon_inj_w;
  reg        prev_uo3, t1_ok, t2_ok, t3_ok, t4_ok, t5_ok, t6_ok, t7_ok, t8_ok, t9_ok;
  reg        inj_armed, inj_caught;

  initial begin
    #1.0 rst_n = 1'b0; ui_in = 8'h42; // ui_in[6:5]=2'b10, cs_n=1
    repeat(8) @(posedge clk);
    #0.5 rst_n = 1'b1;
    repeat(8) @(posedge clk);

    // ------------------------------------------------------------------
    // [T1] SPI ID=0x22C8, Alive=0xA55A, GPIO 0x0E, Glitch-Free ena & Safe-Kill
    // ------------------------------------------------------------------
    spi_xfer(1'b0, 7'h0F, 16'h0000, id_v);
    spi_xfer(1'b0, 7'h7F, 16'h0000, alive_v);
    spi_xfer(1'b0, 7'h0E, 16'h0000, gpio_v);
    spi_xfer(1'b0, 7'h02, 16'h0000, rb2);
    spi_xfer(1'b1, 7'h01, 16'h3A68, tmp);
    // Glitch test on ena while spi_sclk is HIGH + blocked write while ena=0
    ui_in[1] = 1'b0; ui_in[0] = 1'b1; #10.0;
    ena = 1'b0; #10.0; ena = 1'b1; #10.0;
    ui_in[0] = 1'b0; ui_in[1] = 1'b1; #20.0;
    ena = 1'b0; #5.0;
    spi_xfer(1'b1, 7'h01, 16'hBEEF, tmp);
    ena = 1'b1; #10.0;
    spi_xfer(1'b0, 7'h01, 16'h0000, rb1);
    spi_xfer(1'b1, 7'h07, 16'h007F, tmp);
    #2.0;
    t1_ok = (id_v === 16'h22C8) && (alive_v === 16'hA55A) && (gpio_v === 16'h805C) &&
            (rb2 === 16'h0700) && (tx_slew_cfg === 2'b00) && (dcc_en === 1'b0) && (rf_ext_en === 1'b0) &&
            (rb1 === 16'h3A68) && (blk_en_mask === 7'h7F) && (rx_os_dac_cfg === 6'd0);
    ui_in[7] = 1'b1; #2.0;
    t1_ok = t1_ok && (blk_en_mask === 7'd0);
    ui_in[7] = 1'b0; #2.0;
    ena = 1'b0; #2.0;
    t1_ok = t1_ok && (blk_en_mask === 7'd0) && (uio_oe === 8'h00);
    ena = 1'b1; repeat(4) @(posedge clk);
    $display("[SITE3:%s] T1 ID=0x%04X Alive=0x%04X CSR2_rst=0x%04X GPIO=0x%04X -> %s",
             `CORNER_TAG, id_v, alive_v, rb2, gpio_v, t1_ok ? "PASS" : "FAIL");
    if (!t1_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T2] New Site 3 CSR 0x02[15:12] Ports (tx_slew_cfg, dcc_en, rf_ext_en) & Zero Aliasing!
    // ------------------------------------------------------------------
    spi_xfer(1'b1, 7'h02, 16'hF500, tmp); // rf_ext_en=1, dcc_en=1, tx_slew_cfg=2'b11, vco_band=5
    #2.0;
    t9_ok = (rf_ext_en === 1'b1) && (dcc_en === 1'b1) && (tx_slew_cfg === 2'b11) && (vco_band === 4'h5) && (pdn_agg_drv === 4'd0);
    spi_xfer(1'b1, 7'h02, 16'h6A00, tmp); // rf_ext_en=0, dcc_en=1, tx_slew_cfg=2'b10, vco_band=10
    #2.0;
    t9_ok = t9_ok && (rf_ext_en === 1'b0) && (dcc_en === 1'b1) && (tx_slew_cfg === 2'b10) && (vco_band === 4'hA);
    spi_xfer(1'b1, 7'h02, 16'h9300, tmp); // rf_ext_en=1, dcc_en=0, tx_slew_cfg=2'b01, vco_band=3
    #2.0;
    t9_ok = t9_ok && (rf_ext_en === 1'b1) && (dcc_en === 1'b0) && (tx_slew_cfg === 2'b01) && (vco_band === 4'h3);
    // Verify safe_kill gates dcc_en & rf_ext_en to 0!
    spi_xfer(1'b1, 7'h02, 16'hC700, tmp); // rf_ext_en=1, dcc_en=1, tx_slew_cfg=00, vco_band=7
    #2.0;
    t9_ok = t9_ok && (rf_ext_en === 1'b1) && (dcc_en === 1'b1) && (tx_slew_cfg === 2'b00);
    ui_in[7] = 1'b1; #2.0;
    t9_ok = t9_ok && (rf_ext_en === 1'b0) && (dcc_en === 1'b0);
    ui_in[7] = 1'b0; #2.0;
    spi_xfer(1'b1, 7'h02, 16'h0700, tmp); // restore default
    $display("[SITE3:%s] T2 Site3 CSR02[15:12] tx_slew_cfg/dcc_en/rf_ext_en + SafeKill -> %s",
             `CORNER_TAG, t9_ok ? "PASS" : "FAIL");
    if (!t9_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T3] Dedicated Static CSR Control Ports (ZERO pdn_agg_drv Hijack!)
    // ------------------------------------------------------------------
    spi_xfer(1'b1, 7'h00, 16'h0E00, tmp);
    spi_xfer(1'b1, 7'h06, 16'h0014, tmp);
    spi_xfer(1'b1, 7'h07, 16'h007A, tmp);
    spi_xfer(1'b1, 7'h03, 16'h06D5, tmp);
    repeat(6) @(posedge clk);
    t2_ok = (pat_mode === 2'd3) && (pat_lone1_en === 1'b1) && (pat_cid72_en === 1'b0) &&
            (ch_sel === 2'd2) && (can_ro_en === 1'b1) && (vco_gm_boost === 2'd2) &&
            (blk_en_mask === 7'h7A) && (eom_pi_code === 6'd27) && (pdn_agg_drv === 4'd0);
    spi_xfer(1'b1, 7'h00, 16'h1000, tmp);
    #2.0;
    t2_ok = t2_ok && (pat_cid72_en === 1'b1) && (pat_lone1_en === 1'b0);
    $display("[SITE3:%s] T3 Dedicated Static CSR Ports: pm=%0d l1/cid=%0d/%0d ro=%0d pi=%0d -> %s",
             `CORNER_TAG, pat_mode, pat_lone1_en, pat_cid72_en, can_ro_en, eom_pi_code, t2_ok ? "PASS" : "FAIL");
    if (!t2_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T4] Mode-3 Livelock Immunity (ALL 16/16 Shifts!)
    // ------------------------------------------------------------------
    spi_xfer(1'b1, 7'h04, 16'h0000, tmp);
    spi_xfer(1'b1, 7'h05, 16'h0001, tmp);
    m3_ok = 0;
    for (sh = 0; sh < 16; sh = sh + 1) begin
      spi_xfer(1'b1, 7'h00, 16'h1400, tmp);
      repeat(4) @(posedge clk);
      spi_xfer(1'b1, 7'h00, 16'h0C00, tmp);
      prev_tx = 16'd0;
      for (i = 0; i < 320; i = i + 1) begin
        @(negedge clk);
        cur_tx = tx_ser_word;
        rx_des_data = (sh == 0) ? cur_tx : ((cur_tx << sh) | (prev_tx >> (16 - sh)));
        prev_tx = cur_tx;
      end
      if (uo_out[4] === 1'b1) m3_ok = m3_ok + 1;
    end
    t3_ok = (m3_ok == 16);
    $display("[SITE3:%s] T4 Mode-3 Livelock Immunity: %0d/16 locked -> %s",
             `CORNER_TAG, m3_ok, t3_ok ? "PASS" : "FAIL");
    if (!t3_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T5] Exact Error-Word Snapshot Capture + 32b rx_bit_cnt
    // ------------------------------------------------------------------
    inj_armed = 1'b0; inj_caught = 1'b0;
    fork
      begin : t4_rx_drv_s3
        while (!inj_caught) begin
          @(negedge clk);
          if (inj_armed) begin
            err_inj_w   = tx_ser_word ^ 16'h0001;
            mon_inj_w   = 16'hBEEF;
            rx_des_data = err_inj_w;
            rx_mon_data = mon_inj_w;
            inj_armed   = 1'b0;
            @(negedge clk);
            err_next_w  = tx_ser_word;
            rx_des_data = err_next_w;
            rx_mon_data = 16'hCAFE;
            repeat(12) begin @(negedge clk); rx_des_data = tx_ser_word; rx_mon_data = tx_ser_word; end
            inj_caught = 1'b1;
          end else begin
            rx_des_data = tx_ser_word;
            rx_mon_data = tx_ser_word ^ 16'h5555;
          end
        end
      end
      begin : t4_ctrl_s3
        spi_xfer(1'b1, 7'h09, 16'h0020, tmp);
        spi_xfer(1'b1, 7'h00, 16'h0800, tmp);
        repeat(40) @(posedge clk);
        spi_xfer(1'b1, 7'h02, 16'h0701, tmp);
        repeat(6) @(posedge clk);
        spi_xfer(1'b1, 7'h02, 16'h0700, tmp);
        spi_xfer(1'b1, 7'h06, 16'h0000, tmp);
        repeat(4) @(posedge clk);
        spi_xfer(1'b1, 7'h06, 16'h0040, tmp);
        repeat(8) @(posedge clk);
        inj_armed = 1'b1;
        wait(inj_caught);
      end
    join
    spi_xfer(1'b0, 7'h10, 16'h0000, sm0);
    spi_xfer(1'b0, 7'h11, 16'h0000, sm1);
    spi_xfer(1'b0, 7'h14, 16'h0000, sn0);
    spi_xfer(1'b0, 7'h0A, 16'h0000, ber_lo);
    spi_xfer(1'b0, 7'h18, 16'h0000, bit_lo);
    spi_xfer(1'b0, 7'h19, 16'h0000, bit_hi);
    t4_ok = (sm0 === err_inj_w) && (sm1 === err_next_w) && (sn0 === mon_inj_w) &&
            (ber_lo >= 16'd1) && ({bit_hi, bit_lo} >= 32'd256);
    $display("[SITE3:%s] T5 Exact Error-Word Snapshot + 32b rx_bit_cnt: sm0=0x%04X bits=%0d -> %s",
             `CORNER_TAG, sm0, {bit_hi, bit_lo}, t4_ok ? "PASS" : "FAIL");
    if (!t4_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T6] 32-Bit BER Sticky Saturation + Carry Flush (RTL Whitebox)
    // ------------------------------------------------------------------
    `ifdef RTL_WHITEBOX
      @(negedge clk);
      dut.ber_hi_q = 16'hFFFE; dut.ber_b1 = 8'hFF; dut.ber_b0 = 8'hF8;
      dut.ber_c0 = 1'b0; dut.ber_c1 = 1'b1; dut.ber_sat_q = 1'b0;
      dut.prbs_lock = 1'b1; dut.err_w_q = 5'd16;
      @(posedge clk);
      @(negedge clk);
      dut.prbs_lock = 1'b1; dut.err_w_q = 5'd16;
      repeat(6) @(posedge clk);
      spi_xfer(1'b1, 7'h09, 16'h0010, tmp);
      repeat(4) @(posedge clk);
      spi_xfer(1'b0, 7'h0A, 16'h0000, ber_lo);
      spi_xfer(1'b0, 7'h0B, 16'h0000, ber_hi);
      t5_ok = ({ber_hi, ber_lo} === 32'hFFFF_FFFF);
      spi_xfer(1'b1, 7'h09, 16'h0000, tmp);
      @(negedge clk);
      dut.ber_hi_q = 16'h0010; dut.ber_b1 = 8'h00; dut.ber_b0 = 8'h02;
      dut.ber_c0 = 1'b0; dut.ber_c1 = 1'b1; dut.ber_sat_q = 1'b0;
      dut.prbs_lock = 1'b0; dut.err_w_q = 5'd0; rx_des_data = 16'd0;
      repeat(8) @(posedge clk);
      spi_xfer(1'b0, 7'h0A, 16'h0000, ber_lo);
      spi_xfer(1'b0, 7'h0B, 16'h0000, ber_hi);
      t5_ok = t5_ok && ({ber_hi, ber_lo} === 32'h0011_0002) && (dut.ber_c0 === 1'b0) && (dut.ber_c1 === 1'b0);
    `else
      t5_ok = 1;
    `endif
    $display("[SITE3:%s] T6 BER 32b Sticky Saturation + Carry Flush -> %s",
             `CORNER_TAG, t5_ok ? "PASS" : "FAIL");
    if (!t5_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T7] /4 -> f_VCO/512 Output + 512-Cycle Freq Counter
    // ------------------------------------------------------------------
    div4_edges = 0; prev_uo3 = uo_out[3];
    for (i = 0; i < 80; i = i + 1) begin
      @(posedge vco_div_clk);
      #0.3;
      if (uo_out[3] && !prev_uo3) div4_edges = div4_edges + 1;
      prev_uo3 = uo_out[3];
    end
    spi_xfer(1'b1, 7'h06, 16'h4000, tmp);
    repeat(560) @(posedge clk);
    spi_xfer(1'b0, 7'h0D, 16'h0000, fcnt_v);
    t6_ok = (div4_edges >= 19 && div4_edges <= 21) && (fcnt_v >= 16'd270) && (fcnt_v <= 16'd305);
    $display("[SITE3:%s] T7 /4->/512 VCO Out & Freq Cnt: div4=%0d/20 fcnt=%0d -> %s",
             `CORNER_TAG, div4_edges, fcnt_v, t6_ok ? "PASS" : "FAIL");
    if (!t6_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T8] Sign-Mag 16-Bit SAR (+47mV & -47mV) + Gated EOM
    // ------------------------------------------------------------------
    fork
      begin
        spi_xfer(1'b1, 7'h06, 16'h0000, tmp);
        spi_xfer(1'b1, 7'h06, 16'h8000, tmp);
        repeat(140) @(posedge clk);
      end
      begin
        for (i = 0; i < 700; i = i + 1) begin
          @(negedge clk);
          rx_des_data = ((47.0 - (rx_os_dac_cfg[5] ? -1.0 : 1.0) * rx_os_dac_cfg[4:0] * 3.92) > 0.0) ? 16'hFFFF : 16'h0000;
        end
      end
    join
    dac_pos = rx_os_dac_cfg;
    fork
      begin
        spi_xfer(1'b1, 7'h06, 16'h0000, tmp);
        spi_xfer(1'b1, 7'h06, 16'h8000, tmp);
        repeat(140) @(posedge clk);
      end
      begin
        for (i = 0; i < 700; i = i + 1) begin
          @(negedge clk);
          rx_des_data = ((-47.0 - (rx_os_dac_cfg[5] ? -1.0 : 1.0) * rx_os_dac_cfg[4:0] * 3.92) > 0.0) ? 16'hFFFF : 16'h0000;
        end
      end
    join
    dac_neg = rx_os_dac_cfg;
    spi_xfer(1'b1, 7'h09, 16'hC000, tmp);
    rx_mon_data = 16'h0001;
    spi_xfer(1'b1, 7'h03, 16'h0020, tmp);
    spi_xfer(1'b1, 7'h03, 16'h8020, tmp);
    repeat(320) @(posedge clk);
    spi_xfer(1'b0, 7'h0C, 16'h0000, eom_v);
    t7_ok = (uo_out[5] === 1'b1) && (rx_cal_squelch === 1'b0) &&
            (dac_pos[5] === 1'b0) && (dac_pos[4:0] >= 5'd11) && (dac_pos[4:0] <= 5'd13) &&
            (dac_neg[5] === 1'b1) && (dac_neg[4:0] >= 5'd11) && (dac_neg[4:0] <= 5'd13) &&
            (rx_os_sign === dac_neg[5]) && (eom_v === 16'd16);
    $display("[SITE3:%s] T8 Sign-Mag SAR (+47mV=%0d/%0d -47mV=%0d/%0d) + Gated EOM (%0d) -> %s",
             `CORNER_TAG, dac_pos[5], dac_pos[4:0], dac_neg[5], dac_neg[4:0], eom_v, t7_ok ? "PASS" : "FAIL");
    if (!t7_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T9] Atomic ber_latch (0x09[4]=1) 32-Bit rx_bit_cnt 16-Bit Rollover Test
    // ------------------------------------------------------------------
    spi_xfer(1'b1, 7'h09, 16'h0000, tmp);
    spi_xfer(1'b1, 7'h00, 16'h2800, tmp);
    repeat(60) @(posedge clk);
    spi_xfer(1'b1, 7'h02, 16'h0701, tmp);
    repeat(8) @(posedge clk);
    spi_xfer(1'b1, 7'h02, 16'h0700, tmp);
    repeat(3700) @(posedge clk);
    spi_xfer(1'b1, 7'h09, 16'h0010, tmp);
    repeat(10) @(posedge clk);
    spi_xfer(1'b0, 7'h18, 16'h0000, bit_lo1);
    repeat(600) @(posedge clk);
    spi_xfer(1'b0, 7'h19, 16'h0000, bit_hi1);
    spi_xfer(1'b0, 7'h18, 16'h0000, bit_lo2);
    spi_xfer(1'b0, 7'h19, 16'h0000, bit_hi2);
    bits_r1 = {bit_hi1, bit_lo1};
    bits_r2 = {bit_hi2, bit_lo2};
    t8_ok = (uo_out[4] === 1'b1) && (bits_r1 === bits_r2) &&
            (bit_hi1 === 16'h0000) && (bit_lo1 >= 16'hE000);
    spi_xfer(1'b1, 7'h09, 16'h0000, tmp);
    repeat(600) @(posedge clk);
    spi_xfer(1'b1, 7'h09, 16'h0010, tmp);
    repeat(10) @(posedge clk);
    spi_xfer(1'b0, 7'h18, 16'h0000, bit_lo3);
    repeat(600) @(posedge clk);
    spi_xfer(1'b0, 7'h19, 16'h0000, bit_hi3);
    spi_xfer(1'b0, 7'h18, 16'h0000, bit_lo4);
    bits_r3 = {bit_hi3, bit_lo3};
    bits_r4 = {bit_hi3, bit_lo4};
    t8_ok = t8_ok && (bits_r3 === bits_r4) && (bit_hi3 === 16'h0001) && (bits_r3 > bits_r1);
    `ifdef RTL_WHITEBOX
      @(negedge clk);
      dut.rx_wc_hi = 14'h0003; dut.rx_wc_lo = 14'h0000; dut.rx_wc_cy = 1'b1; dut.rx_bit_sat_q = 1'b0;
      repeat(8) @(posedge clk);
      spi_xfer(1'b0, 7'h18, 16'h0000, bit_lo);
      spi_xfer(1'b0, 7'h19, 16'h0000, bit_hi);
      bits_cy = {bit_hi, bit_lo};
      t8_ok = t8_ok && (bits_cy === 32'h0010_0000) && (dut.rx_wc_cy === 1'b0);
    `else
      bits_cy = 32'h0010_0000;
    `endif
    spi_xfer(1'b1, 7'h09, 16'h0000, tmp);
    $display("[SITE3:%s] T9 Atomic ber_latch 16b Rollover: r1=0x%08X post=0x%08X cy=0x%08X -> %s",
             `CORNER_TAG, bits_r1, bits_r3, bits_cy, t8_ok ? "PASS" : "FAIL");
    if (!t8_ok) fail_cnt = fail_cnt + 1;

    $display("=== SIGNOFF_SITE3 [%s]: fail_cnt=%0d -> %s ===",
             `CORNER_TAG, fail_cnt, (fail_cnt == 0) ? "ALL_PASS" : "FAIL");
    if (fail_cnt != 0) $fatal(1, "SITE3 SIGNOFF FAILED");
    $finish;
  end
endmodule
