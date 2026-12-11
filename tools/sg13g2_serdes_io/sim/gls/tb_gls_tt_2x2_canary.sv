`timescale 1ns/1ps
module tb_gls_tt_2x2_canary;
  reg [7:0] ui_in = 8'h00; // Driven to spi_cs_n=1 at #1.0 reset!
  wire [7:0] uo_out;
  reg [7:0] uio_in = 8'h00;
  wire [7:0] uio_out, uio_oe;
  reg ena = 1'b1, clk = 1'b0, rst_n = 1'b1, ref_clk = 1'b0, vco_div_clk = 1'b0;
  wire [15:0] tx_ser_word;
  reg [15:0] rx_des_data = 16'd0, rx_mon_data = 16'd0;
  reg rx_los_in = 1'b0;
  wire [1:0] ch_sel, clk_src_sel;
  wire [2:0] atest_sel, ldo_trim_cfg;
  wire [3:0] ffe_pre_cfg, ffe_main_cfg, ffe_post_cfg, ctle_boost_cfg, dfe_h1_cfg, vco_band, pdn_agg_drv;
  wire [5:0] rx_os_dac_cfg, eom_vref_dac;
  wire [6:0] eom_pi_code, blk_en_mask;
  wire rx_cal_squelch, pam4_mode_en, eom_tap_sel, vref_ext_sel, temp_10x_sel, rx_ext_en, div128_sel;

  tt_um_sigelink_2x2_canary dut (
    .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk), .rst_n(rst_n), .ref_clk(ref_clk), .vco_div_clk(vco_div_clk),
    .tx_ser_word(tx_ser_word), .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data), .rx_los_in(rx_los_in),
    .ch_sel(ch_sel), .atest_sel(atest_sel), .ffe_pre_cfg(ffe_pre_cfg), .ffe_main_cfg(ffe_main_cfg),
    .ffe_post_cfg(ffe_post_cfg), .ctle_boost_cfg(ctle_boost_cfg), .dfe_h1_cfg(dfe_h1_cfg),
    .vco_band(vco_band), .rx_os_dac_cfg(rx_os_dac_cfg), .eom_pi_code(eom_pi_code),
    .eom_vref_dac(eom_vref_dac), .pdn_agg_drv(pdn_agg_drv), .rx_cal_squelch(rx_cal_squelch),
    .pam4_mode_en(pam4_mode_en), .blk_en_mask(blk_en_mask), .clk_src_sel(clk_src_sel),
    .ldo_trim_cfg(ldo_trim_cfg), .eom_tap_sel(eom_tap_sel), .vref_ext_sel(vref_ext_sel),
    .temp_10x_sel(temp_10x_sel), .rx_ext_en(rx_ext_en), .div128_sel(div128_sel)
  );

  always #(`HALF_PER) clk = ~clk;
  always #5.0 ref_clk = ~ref_clk;
  always #2.0 vco_div_clk = ~vco_div_clk;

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
      ui_in[1] = 1'b0; #12.0;
      for (b = 23; b >= 0; b = b - 1) begin
        ui_in[2] = frame[b]; #12.0;
        ui_in[0] = 1'b1; #10.0;
        if (b < 16) rdata = {rdata[14:0], uo_out[0]};
        #2.0;
        ui_in[0] = 1'b0;
      end
      #12.0; ui_in[1] = 1'b1; #25.0;
    end
  endtask

  reg [15:0] id_v, alive_v, rb1, ber_v, sm0, sn0, eom_raw_v;
  reg boot_safe, kill_ok, ena0_ok, p31_lock, m3_lock;

  initial begin
    #1.0 rst_n = 1'b0; ui_in = 8'h02;
    repeat(6) @(posedge clk);
    #0.5 rst_n = 1'b1;
    repeat(8) @(posedge clk);

    boot_safe = (blk_en_mask === 7'd0);
    spi_xfer(1'b0, 7'h0F, 16'h0000, id_v);
    spi_xfer(1'b0, 7'h7F, 16'h0000, alive_v);
    spi_xfer(1'b1, 7'h01, 16'h3A68, rb1);
    spi_xfer(1'b0, 7'h01, 16'h0000, rb1);

    // Enable all 7 analog blocks, test instant safe-kill + ena==0 compliance!
    spi_xfer(1'b1, 7'h07, 16'h007F, ber_v);
    repeat(6) @(posedge clk);
    ui_in[7] = 1'b1; #2.0;
    kill_ok = (blk_en_mask === 7'd0);
    ui_in[7] = 1'b0; #2.0;
    ena = 1'b0; #2.0;
    ena0_ok = (blk_en_mask === 7'd0) && (uio_oe === 8'h00);
    ena = 1'b1; repeat(6) @(posedge clk);

    // Mode 3 lone-1 auto-align lock check
    spi_xfer(1'b1, 7'h04, 16'h0001, ber_v);
    spi_xfer(1'b1, 7'h05, 16'h0000, ber_v);
    spi_xfer(1'b1, 7'h00, 16'h2D00, ber_v); // lb_dig=1, pat_mode=3, ch=1
    repeat(35) @(posedge clk);
    m3_lock = uo_out[4];

    // PRBS-31 + 1/(1+D) precoder + 1-bit error inject -> BER over SPI
    spi_xfer(1'b1, 7'h00, 16'h6B00, ber_v); // prec_en=1, lb_dig=1, PRBS-31, ch=3
    repeat(35) @(posedge clk);
    spi_xfer(1'b1, 7'h02, 16'h4701, ber_v);
    repeat(5) @(posedge clk);
    spi_xfer(1'b1, 7'h02, 16'h4700, ber_v);
    repeat(5) @(posedge clk);
    spi_xfer(1'b1, 7'h00, 16'h6B01, ber_v); // err_inj=1
    repeat(25) @(posedge clk);
    p31_lock = uo_out[4];
    spi_xfer(1'b0, 7'h0A, 16'h0000, ber_v);

    // 32-bit raw snapshot + CSR 0x09 (eom_raw_ones=1, eom_gate_en=1, bit=0 -> 16/16!) check!
    spi_xfer(1'b1, 7'h00, 16'h0000, sm0);
    rx_des_data = 16'hCAFE; rx_mon_data = 16'hBEEF;
    spi_xfer(1'b1, 7'h06, 16'h0040, sm0);
    repeat(8) @(posedge clk);
    spi_xfer(1'b0, 7'h10, 16'h0000, sm0);
    spi_xfer(1'b0, 7'h14, 16'h0000, sn0);
    spi_xfer(1'b1, 7'h09, 16'hC000, eom_raw_v); // eom_raw_ones=1, eom_gate_en=1, word=0, bit=0
    spi_xfer(1'b1, 7'h03, 16'h0020, eom_raw_v);
    spi_xfer(1'b1, 7'h03, 16'h8020, eom_raw_v); // dwell=16 gated samples (bit 0 of 0xBEEF is 1 -> exp 16!)
    repeat(300) @(posedge clk);
    spi_xfer(1'b0, 7'h0C, 16'h0000, eom_raw_v);

    $display("GLS_CANARY [%s]: id=0x%04X alive=0x%04X spi=0x%04X safe=%0d kill=%0d ena0=%0d m3=%0d p31=%0d ber=%0d snap=0x%04X/0x%04X csr9_eom=%0d -> %s",
             `CORNER_TAG, id_v, alive_v, rb1, boot_safe, kill_ok, ena0_ok, m3_lock, p31_lock, ber_v, sm0, sn0, eom_raw_v,
             (id_v===16'h22C4 && alive_v===16'hA55A && rb1===16'h3A68 && boot_safe===1 && kill_ok===1 && ena0_ok===1 && m3_lock===1 && p31_lock===1 && ber_v>=3 && sm0===16'hCAFE && sn0===16'hBEEF && eom_raw_v===16'd16) ? "PASS" : "FAIL");
    if (!(id_v===16'h22C4 && alive_v===16'hA55A && rb1===16'h3A68 && boot_safe===1 && kill_ok===1 && ena0_ok===1 && m3_lock===1 && p31_lock===1 && ber_v>=3 && sm0===16'hCAFE && sn0===16'hBEEF && eom_raw_v===16'd16))
      $fatal(1, "GLS_CANARY FAIL");
    $finish;
  end
endmodule
