`timescale 1ns/1ps
// ============================================================================
// Comprehensive Verilator + Post-PnR SDF GLS Signoff Testbench:
//   Option A 2x2 Compact Canary (tt_um_sigelink_canary_2x2_compact, ID 0x22C2)
// Verifies EVERY M1-M5 Option A bug fix!
// ============================================================================
module tb_optA_compact_signoff;
  `ifndef HALF_PER_CLK
    `define HALF_PER_CLK 2.000
  `endif
  `ifndef CORNER_TAG
    `define CORNER_TAG "RTL"
  `endif

  reg  [7:0] ui_in = 8'h02;
  wire [7:0] uo_out;
  reg  [7:0] uio_in = 8'hA3;
  wire [7:0] uio_out, uio_oe;
  reg        ena = 1'b1, clk = 1'b0, rst_n = 1'b1, vco_div_clk = 1'b0;
  wire [7:0] tx_ser_word;
  reg  [7:0] rx_des_data = 8'd0, rx_mon_data = 8'd0;
  reg        rx_los_in = 1'b0;
  wire [1:0] ch_sel, clk_src_sel, vco_gm_boost;
  wire [2:0] atest_sel, ldo_trim_cfg;
  wire [3:0] ffe_pre_cfg, ffe_main_cfg, ffe_post_cfg, ctle_boost_cfg, dfe_h1_cfg, vco_band, pdn_agg_drv;
  wire [5:0] rx_os_dac_cfg, eom_vref_dac, eom_pi_code;
  wire [6:0] blk_en_mask;
  wire       rx_os_sign, rx_cal_squelch, pam4_mode_en, eom_tap_sel, vref_ext_sel, temp_10x_sel, rx_ext_en, div128_sel;
  wire       prbs_pat_sel, th_clk_en, can_ro_en, dig_quiet_bist;

  tt_um_sigelink_canary_2x2_compact dut (
    .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_clk),
    .tx_ser_word(tx_ser_word), .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data), .rx_los_in(rx_los_in),
    .ch_sel(ch_sel), .atest_sel(atest_sel), .ffe_pre_cfg(ffe_pre_cfg), .ffe_main_cfg(ffe_main_cfg),
    .ffe_post_cfg(ffe_post_cfg), .ctle_boost_cfg(ctle_boost_cfg), .dfe_h1_cfg(dfe_h1_cfg),
    .vco_band(vco_band), .vco_gm_boost(vco_gm_boost), .rx_os_dac_cfg(rx_os_dac_cfg),
    .rx_os_sign(rx_os_sign), .eom_pi_code(eom_pi_code), .eom_vref_dac(eom_vref_dac),
    .pdn_agg_drv(pdn_agg_drv), .rx_cal_squelch(rx_cal_squelch), .pam4_mode_en(pam4_mode_en),
    .blk_en_mask(blk_en_mask), .clk_src_sel(clk_src_sel), .ldo_trim_cfg(ldo_trim_cfg),
    .eom_tap_sel(eom_tap_sel), .vref_ext_sel(vref_ext_sel), .temp_10x_sel(temp_10x_sel),
    .rx_ext_en(rx_ext_en), .div128_sel(div128_sel), .prbs_pat_sel(prbs_pat_sel),
    .th_clk_en(th_clk_en), .can_ro_en(can_ro_en), .dig_quiet_bist(dig_quiet_bist)
  );

  // Switchable clk period (4 ns nominal, 100 ns = 10 MHz for 16-bit vco_cnt_q non-overflow proof!)
  real clk_half_per = `HALF_PER_CLK;
  real vco_half_per = 3.571; // 140 MHz = 17.92 GHz / 128!
  always #(clk_half_per) clk = ~clk;
  always #(vco_half_per) vco_div_clk = ~vco_div_clk;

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

  integer i, sh, m3_ok, fail_cnt = 0, div4_edges = 0, vco_edges = 0;
  reg [15:0] id_v, alive_v, gpio_v, rb1, eom_w0, eom_w16, fcnt_v, snap_v, ber_v, bit_lo, bit_hi, tmp;
  reg [5:0]  dac_pos, dac_neg;
  reg [7:0]  prev_tx, cur_tx, err_inj_word, err_next_word, tx_d1, tx_d2;
  reg        prev_uo3, t1_ok, t2_ok, t3_ok, t4_ok, t5_ok, t6_ok, t7_ok;
  reg        inj_armed, inj_caught;

  initial begin
    #1.0 rst_n = 1'b0; ui_in = 8'h62; // ui_in[6:5]=2'b11, cs_n=1
    repeat(8) @(posedge clk);
    #0.5 rst_n = 1'b1;
    repeat(8) @(posedge clk);

    // ------------------------------------------------------------------
    // [T1] SPI ID=0x22C2, Alive=0xA55A, GPIO 0x0E, Clockless Safe-Kill & Glitch-Free ena
    // ------------------------------------------------------------------
    spi_xfer(1'b0, 7'h0F, 16'h0000, id_v);
    spi_xfer(1'b0, 7'h7F, 16'h0000, alive_v);
    spi_xfer(1'b0, 7'h0E, 16'h0000, gpio_v);
    spi_xfer(1'b1, 7'h01, 16'h3A68, tmp);
    // Glitch test: hold spi_sclk (ui_in[0]) HIGH and toggle ena 1->0->1, plus attempt write while ena=0!
    ui_in[1] = 1'b0; ui_in[0] = 1'b1; #10.0;
    ena = 1'b0; #10.0;
    ena = 1'b1; #10.0;
    ui_in[0] = 1'b0; ui_in[1] = 1'b1; #20.0;
    ena = 1'b0; #5.0;
    spi_xfer(1'b1, 7'h01, 16'hDEAD, tmp); // Must be blocked!
    ena = 1'b1; #10.0;
    spi_xfer(1'b0, 7'h01, 16'h0000, rb1);
    // Clockless safe-kill check
    spi_xfer(1'b1, 7'h07, 16'h007F, tmp);
    #2.0;
    t1_ok = (id_v === 16'h22C2) && (alive_v === 16'hA55A) && (gpio_v === 16'hC0A3) &&
            (rb1 === 16'h3A68) && (blk_en_mask === 7'h7F) && (rx_os_dac_cfg === 6'd0);
    ui_in[7] = 1'b1; #2.0;
    t1_ok = t1_ok && (blk_en_mask === 7'd0);
    ui_in[7] = 1'b0; #2.0;
    ena = 1'b0; #5.0;
    t1_ok = t1_ok && (blk_en_mask === 7'd0) && (uio_oe === 8'h00);
    ena = 1'b1; repeat(4) @(posedge clk);
    $display("[OPTA:%s] T1 ID/Alive/GPIO/GlitchFreeEna/SafeKill: id=0x%04X gpio=0x%04X rb1=0x%04X -> %s",
             `CORNER_TAG, id_v, gpio_v, rb1, t1_ok ? "PASS" : "FAIL");
    if (!t1_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T2] Dedicated Static CSR Control Ports (ZERO pdn_agg_drv Hijack!)
    // ------------------------------------------------------------------
    // csr6: vco_gm_boost=2(bits4:3), can_ro_en=1(bit2), th_clk_en=1(bit1), prbs_pat_sel=1(bit0) -> 0x0017
    spi_xfer(1'b1, 7'h06, 16'h0017, tmp);
    // csr7: ldo_trim=5(bits11:9), blk_en_mask=0x55(bits6:0) -> 0x0A55
    spi_xfer(1'b1, 7'h07, 16'h0A55, tmp);
    // csr0: ch_sel=2(bits9:8), atest_sel=6(bits7:5) -> 0x02C0
    spi_xfer(1'b1, 7'h00, 16'h02C0, tmp);
    // csr3: eom_pi_code=42(bits11:6 -> 0x0A80), eom_vref=21 -> 0x0A95
    spi_xfer(1'b1, 7'h03, 16'h0A95, tmp);
    repeat(6) @(posedge clk);
    t2_ok = (prbs_pat_sel === 1'b1) && (th_clk_en === 1'b1) && (can_ro_en === 1'b1) &&
            (vco_gm_boost === 2'd2) && (ldo_trim_cfg === 3'd5) && (blk_en_mask === 7'h55) &&
            (ch_sel === 2'd2) && (atest_sel === 3'd6) && (eom_pi_code === 6'd42) &&
            (pdn_agg_drv === 4'd0);
    $display("[OPTA:%s] T2 Dedicated Static CSR Ports (pdn_agg=%0d): prbs=%0d th=%0d ro=%0d gm=%0d pi=%0d -> %s",
             `CORNER_TAG, pdn_agg_drv, prbs_pat_sel, th_clk_en, can_ro_en, vco_gm_boost, eom_pi_code, t2_ok ? "PASS" : "FAIL");
    if (!t2_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T3] 5-Bit pat_seq_cnt & eom_word_sel[4:0] 72-CID Non-Aliasing Proof!
    //      Word 0 == 8'hFF (72 ones) vs Word 16 == 8'h00 (72 zeros)!
    // ------------------------------------------------------------------
    spi_xfer(1'b1, 7'h00, 16'h1000, tmp); // pat_mode=4 (72-CID), external RX
    // Gate word 0 (csr9[9]=0, [13:10]=0): eom_raw_ones=1, eom_gate_en=1, word=0, bit=0 -> 0xC000
    spi_xfer(1'b1, 7'h09, 16'hC000, tmp);
    spi_xfer(1'b1, 7'h03, 16'h0020, tmp);
    spi_xfer(1'b1, 7'h03, 16'h8020, tmp); // dwell=0 -> 16 gated samples of word 0!
    // Note: in RTL pat_seq_cnt advances 1 cycle before tx_ser_word, so feed rx_mon_data = (word==0..8 ? FF : 00) aligned to tx_ser_word!
    // Even cleaner: feed rx_mon_data = tx_ser_word (which is 8'hFF on pat_seq_cnt==1..9 and 8'h00 on pat_seq_cnt==10..18 -> check word 2 vs word 18!)
    // Word 2 (tx_ser_word = 8'hFF -> 16/16 ones!) vs Word 18 (tx_ser_word = 8'h00 -> 0/16 ones! Both have [3:0]==2!)
    spi_xfer(1'b1, 7'h09, 16'hC800, tmp); // word_sel = 5'd2 (csr9[9]=0, [13:10]=2)
    spi_xfer(1'b1, 7'h03, 16'h0020, tmp);
    spi_xfer(1'b1, 7'h03, 16'h8020, tmp);
    for (i = 0; i < 650; i = i + 1) begin
      @(negedge clk);
      rx_mon_data = tx_ser_word;
    end
    spi_xfer(1'b0, 7'h0C, 16'h0000, eom_w0);

    // Now gate word 18 = 5'b10010 (csr9[9]=1, [13:10]=2 -> 0xCA00!)
    // Old 4-bit RTL aliased word 2 and word 18 identically (both gave ~8/16)!
    spi_xfer(1'b1, 7'h09, 16'hCA00, tmp);
    spi_xfer(1'b1, 7'h03, 16'h0020, tmp);
    spi_xfer(1'b1, 7'h03, 16'h8020, tmp);
    for (i = 0; i < 650; i = i + 1) begin
      @(negedge clk);
      rx_mon_data = tx_ser_word;
    end
    spi_xfer(1'b0, 7'h0C, 16'h0000, eom_w16);
    t3_ok = (eom_w0 === 16'd16) && (eom_w16 === 16'd0);
    $display("[OPTA:%s] T3 5-Bit 72-CID Non-Aliasing (word2=%0d exp 16, word18=%0d exp 0): -> %s",
             `CORNER_TAG, eom_w0, eom_w16, t3_ok ? "PASS" : "FAIL");
    if (!t3_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T4] 2-Cycle-Delayed rx_d_s2 Exact Error Word Snapshot Capture!
    // ------------------------------------------------------------------
    // Drive external RX continuously in background while SPI configures & arms!
    inj_armed = 1'b0; inj_caught = 1'b0;
    fork
      begin : t4_rx_drv
        while (!inj_caught) begin
          @(negedge clk);
          if (inj_armed) begin
            err_inj_word  = tx_ser_word ^ 8'h01;
            rx_des_data   = err_inj_word;
            inj_armed     = 1'b0;
            @(negedge clk);
            err_next_word = tx_ser_word;
            rx_des_data   = err_next_word;
            repeat(12) begin @(negedge clk); rx_des_data = tx_ser_word; end
            inj_caught = 1'b1;
          end else begin
            rx_des_data = tx_ser_word;
          end
        end
      end
      begin : t4_ctrl
        spi_xfer(1'b1, 7'h09, 16'h0020, tmp); // err_trig_snap=1
        spi_xfer(1'b1, 7'h00, 16'h0400, tmp); // lb_dig=0, pat_mode=1 (PRBS-15, prec_en=0)
        repeat(40) @(posedge clk);
        spi_xfer(1'b1, 7'h02, 16'h4701, tmp);
        repeat(6) @(posedge clk);
        spi_xfer(1'b1, 7'h02, 16'h4700, tmp);
        spi_xfer(1'b1, 7'h06, 16'h0000, tmp);
        repeat(4) @(posedge clk);
        spi_xfer(1'b1, 7'h06, 16'h0040, tmp); // arm error-triggered snapshot while RX tracks live PRBS!
        repeat(8) @(posedge clk);
        inj_armed = 1'b1;
        wait(inj_caught);
      end
    join
    spi_xfer(1'b0, 7'h10, 16'h0000, snap_v);
    spi_xfer(1'b0, 7'h0A, 16'h0000, ber_v);
    spi_xfer(1'b0, 7'h18, 16'h0000, bit_lo);
    spi_xfer(1'b0, 7'h19, 16'h0000, bit_hi);
    t4_ok = (snap_v[7:0] === err_inj_word) && (snap_v[15:8] === err_next_word) &&
            (ber_v >= 16'd1) && ({bit_hi, bit_lo} >= 32'd128);
    $display("[OPTA:%s] T4 Exact Error-Word Snapshot + 32b rx_bit_cnt: got=0x%04X exp=0x%02X%02X ber=%0d bits=%0d -> %s",
             `CORNER_TAG, snap_v, err_next_word, err_inj_word, ber_v, {bit_hi, bit_lo}, t4_ok ? "PASS" : "FAIL");
    if (!t4_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T5] Mode-3 Livelock Immunity (csr_pat = 16'h0100, ALL 8/8 Bit Shifts!)
    // ------------------------------------------------------------------
    spi_xfer(1'b1, 7'h04, 16'h0100, tmp); // csr_pat_lo = 8'h00, csr_pat_hi = 8'h01 (exact livelock case!)
    m3_ok = 0;
    for (sh = 0; sh < 8; sh = sh + 1) begin
      spi_xfer(1'b1, 7'h00, 16'h1400, tmp); // exit mode 3
      repeat(4) @(posedge clk);
      spi_xfer(1'b1, 7'h00, 16'h0C00, tmp); // enter mode 3 external RX
      prev_tx = 8'd0;
      for (i = 0; i < 200; i = i + 1) begin
        @(negedge clk);
        cur_tx = tx_ser_word;
        rx_des_data = (sh == 0) ? cur_tx : ((cur_tx << sh) | (prev_tx >> (8 - sh)));
        prev_tx = cur_tx;
      end
      if (uo_out[4] === 1'b1) m3_ok = m3_ok + 1;
    end
    t5_ok = (m3_ok == 8);
    $display("[OPTA:%s] T5 Mode-3 Livelock Immunity (csr_pat=0x0100): %0d/8 shifts locked -> %s",
             `CORNER_TAG, m3_ok, t5_ok ? "PASS" : "FAIL");
    if (!t5_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T6] 16-Bit vco_cnt_q Non-Overflow (>4095!) & Exact /4 -> f_VCO/512 Out
    // ------------------------------------------------------------------
    // Verify uo_out[3] toggles at EXACT vco_div_clk / 4!
    div4_edges = 0; vco_edges = 0; prev_uo3 = uo_out[3];
    for (i = 0; i < 80; i = i + 1) begin
      @(posedge vco_div_clk);
      #0.3;
      vco_edges = vco_edges + 1;
      if (uo_out[3] && !prev_uo3) div4_edges = div4_edges + 1;
      prev_uo3 = uo_out[3];
    end
    // Test 16-bit non-overflow: f_clk = 10 MHz (half_per=50ns) vs vco_div_clk = 140 MHz -> 256*14 = 3584
    // Push to 20x ratio (half_per=71.42ns -> 256*20 = 5120 > 4095 old 12-bit max!)
    clk_half_per = 71.42;
    repeat(4) @(posedge clk);
    spi_xfer(1'b1, 7'h06, 16'h4000, tmp); // start freq counter
    repeat(290) @(posedge clk);
    spi_xfer(1'b0, 7'h0D, 16'h0000, fcnt_v);
    clk_half_per = `HALF_PER_CLK;
    t6_ok = (div4_edges >= 19 && div4_edges <= 21) && (fcnt_v > 16'd4900) && (fcnt_v < 16'd5350);
    $display("[OPTA:%s] T6 16-Bit VCO Cnt Non-Overflow & /4->/512 Out: div4=%0d/20 fcnt=%0d (exp ~5120 > 4095!) -> %s",
             `CORNER_TAG, div4_edges, fcnt_v, t6_ok ? "PASS" : "FAIL");
    if (!t6_ok) fail_cnt = fail_cnt + 1;

    // ------------------------------------------------------------------
    // [T7] Sign-Magnitude 8-Bit SAR (+47mV & -47mV) & Dedicated rx_os_sign!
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
          rx_des_data = ((47.0 - (rx_os_dac_cfg[5] ? -1.0 : 1.0) * rx_os_dac_cfg[4:0] * 3.92) > 0.0) ? 8'hFF : 8'h00;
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
          rx_des_data = ((-47.0 - (rx_os_dac_cfg[5] ? -1.0 : 1.0) * rx_os_dac_cfg[4:0] * 3.92) > 0.0) ? 8'hFF : 8'h00;
        end
      end
    join
    dac_neg = rx_os_dac_cfg;
    t7_ok = (uo_out[5] === 1'b1) && (rx_cal_squelch === 1'b0) &&
            (dac_pos[5] === 1'b0) && (dac_pos[4:0] >= 5'd11) && (dac_pos[4:0] <= 5'd13) &&
            (dac_neg[5] === 1'b1) && (dac_neg[4:0] >= 5'd11) && (dac_neg[4:0] <= 5'd13) &&
            (rx_os_sign === dac_neg[5]);
    $display("[OPTA:%s] T7 Sign-Mag SAR (+47mV=%0d/%0d -47mV=%0d/%0d sq=%0d): -> %s",
             `CORNER_TAG, dac_pos[5], dac_pos[4:0], dac_neg[5], dac_neg[4:0], rx_cal_squelch, t7_ok ? "PASS" : "FAIL");
    if (!t7_ok) fail_cnt = fail_cnt + 1;

    $display("=== SIGNOFF_OPTA [%s]: fail_cnt=%0d -> %s ===",
             `CORNER_TAG, fail_cnt, (fail_cnt == 0) ? "ALL_PASS" : "FAIL");
    if (fail_cnt != 0) $fatal(1, "OPTA SIGNOFF FAILED");
    $finish;
  end
endmodule
