`timescale 1ns/1ps
module tb_gls_v3;
  reg clk_tx_word = 0, clk_rx_word = 0, ref_clk = 0, vco_div_clk = 0;
  reg rst_n = 1;
  reg spi_sclk = 0, spi_cs_n = 0, spi_mosi = 0;
  wire spi_miso;
  reg [63:0] tx_data_in = 64'd0;
  reg [1:0]  tx_hdr_in = 2'b01;
  wire tx_gb_ready;
  wire [63:0] tx_ser_word;
  reg [63:0] rx_des_data = 64'd0, rx_des_edge = 64'd0, rx_mon_data = 64'd0;
  reg rx_los_in = 0;
  wire [63:0] rx_data_out;
  wire [1:0]  rx_hdr_out;
  wire rx_valid_out, rx_lane_align;
  wire [3:0] ffe_pre_cfg, ffe_main_cfg, ffe_post_cfg, ctle_boost_cfg, dfe_h1_cfg, vco_band;
  wire [5:0] rx_os_dac_cfg, eom_vref_dac;
  wire [6:0] pi_code, eom_pi_code;
  wire pma_lb_en, rx_cal_squelch, cdr_lock, block_lock, prbs_lock, afc_done, os_cal_done;

  sg13g2_serdes_digital_v3_1 dut (
    .clk_tx_word(clk_tx_word), .clk_rx_word(clk_rx_word),
    .ref_clk(ref_clk), .vco_div_clk(vco_div_clk), .rst_n(rst_n),
    .spi_sclk(spi_sclk), .spi_cs_n(spi_cs_n), .spi_mosi(spi_mosi), .spi_miso(spi_miso),
    .tx_data_in(tx_data_in), .tx_hdr_in(tx_hdr_in), .tx_gb_ready(tx_gb_ready), .tx_ser_word(tx_ser_word),
    .rx_des_data(rx_des_data), .rx_des_edge(rx_des_edge), .rx_mon_data(rx_mon_data), .rx_los_in(rx_los_in),
    .rx_data_out(rx_data_out), .rx_hdr_out(rx_hdr_out), .rx_valid_out(rx_valid_out), .rx_lane_align(rx_lane_align),
    .ffe_pre_cfg(ffe_pre_cfg), .ffe_main_cfg(ffe_main_cfg), .ffe_post_cfg(ffe_post_cfg),
    .ctle_boost_cfg(ctle_boost_cfg), .dfe_h1_cfg(dfe_h1_cfg), .rx_os_dac_cfg(rx_os_dac_cfg),
    .pi_code(pi_code), .eom_pi_code(eom_pi_code), .eom_vref_dac(eom_vref_dac),
    .vco_band(vco_band), .pma_lb_en(pma_lb_en), .rx_cal_squelch(rx_cal_squelch),
    .cdr_lock(cdr_lock), .block_lock(block_lock), .prbs_lock(prbs_lock),
    .afc_done(afc_done), .os_cal_done(os_cal_done)
  );

  always #(`HALF_PER) clk_tx_word = ~clk_tx_word;
  always #(`HALF_PER) clk_rx_word = ~clk_rx_word;
  always #3.2 ref_clk = ~ref_clk;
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
      spi_cs_n = 0;
      #10.0;
      for (b = 23; b >= 0; b = b - 1) begin
        spi_mosi = frame[b];
        #10.0;
        spi_sclk = 1;
        #8.0;
        if (b < 16) rdata = {rdata[14:0], spi_miso};
        #2.0;
        spi_sclk = 0;
      end
      #10.0;
      spi_cs_n = 1;
      #20.0;
    end
  endtask

  integer i, ok_c49 = 0, ok_pam4 = 0, tx_idx = 0, rx_idx = 0, c49_was_locked = 0;
  reg [15:0] rd_val, ber_lo;
  reg [63:0] sent_q [0:255];
  reg [1:0]  sent_h [0:255];
  reg [63:0] pam_q  [0:63];
  integer    pam_tx = 0, pam_rx = 0, started_c49 = 0, found = 0;

  initial begin
    #1.0 rst_n = 0; spi_cs_n = 1;
    repeat(6) @(posedge clk_tx_word);
    #0.5 rst_n = 1;
    repeat(6) @(posedge clk_tx_word);

    // 1. 4-Pin SPI Write + Readback check!
    spi_xfer(1'b1, 7'h01, 16'h3A68, rd_val);
    spi_xfer(1'b0, 7'h01, 16'h0000, rd_val);

    // 2. Clause 49 64b/66b Gearbox + Scrambler + Async Elastic FIFO (Near-End Digital Loopback)
    // csr_ctrl0: lb_mode=1 (bit 11), rx_mode=1 (bit 6), tx_mode=1 (bit 3), cdr_en=1 (bit 0)
    spi_xfer(1'b1, 7'h00, 16'h0849, rd_val);
    repeat(6) @(posedge clk_tx_word);
    for (i = 0; i < 420; i = i + 1) begin
      @(posedge clk_tx_word);
      #0.30; // Launch tx_data_in at +0.30ns after posedge (matches macro.sdc set_input_delay -max 0.30!)
      if (tx_gb_ready) begin
        tx_data_in = (64'h9E3779B97F4A7C15 * (tx_idx + 1)) ^ 64'hA55A5AA5F00F0FF0;
        tx_hdr_in  = (tx_idx % 16 == 0) ? 2'b10 : 2'b01;
        sent_q[tx_idx & 255] = tx_data_in;
        sent_h[tx_idx & 255] = tx_hdr_in;
        tx_idx = tx_idx + 1;
      end
      @(negedge clk_tx_word); // Sample registered outputs cleanly mid-cycle!
      if (block_lock && rx_valid_out) begin
        if (!started_c49) begin
          // Align rx_idx to first matching word after block_lock (search recent 256 words!)
          found = 0;
          for (rx_idx = (tx_idx > 250 ? tx_idx - 250 : 0); rx_idx < tx_idx && !found; rx_idx = rx_idx + 1) begin
            if (rx_data_out === sent_q[rx_idx & 255] && rx_hdr_out === sent_h[rx_idx & 255]) begin
              started_c49 = 1;
              ok_c49 = ok_c49 + 1;
              found = 1;
            end
          end
        end else begin
          if (rx_data_out === sent_q[rx_idx & 255] && rx_hdr_out === sent_h[rx_idx & 255]) ok_c49 = ok_c49 + 1;
          rx_idx = rx_idx + 1;
        end
      end
    end
    c49_was_locked = block_lock;

    // 3. PAM-4 Gray Mapper/Demapper over Async Elastic FIFO
    // csr_ctrl0: lb_mode=1 (0x0800) | rx_mode=2 (0x0080) | tx_mode=2 (0x0010) | cdr_en=1 = 0x0891
    spi_xfer(1'b1, 7'h00, 16'h0891, rd_val);
    repeat(12) @(posedge clk_tx_word);
    for (i = 0; i < 50; i = i + 1) begin
      @(posedge clk_tx_word);
      #0.30;
      tx_data_in = 64'hD1B54A32D192ED03 * (i + 7);
      pam_q[pam_tx & 63] = tx_data_in;
      pam_tx = pam_tx + 1;
      @(negedge clk_tx_word);
      if (i >= 10 && rx_valid_out) begin
        found = 0;
        for (pam_rx = 0; pam_rx < pam_tx && !found; pam_rx = pam_rx + 1) begin
          if (rx_data_out === pam_q[pam_rx & 63]) begin
            ok_pam4 = ok_pam4 + 1;
            found = 1;
          end
        end
      end
    end

    // 4. PRBS-31 Self-Sync Lock + Single-Bit Error Injection -> read BER over SPI 0x0A!
    // csr_ctrl0: lb_mode=1 (0x0800) | prbs_sel=2 (0x0400) | rx_mode=3 (0x00C0) | tx_mode=5 (0x0028) | cdr_en=1 = 0x0CE9
    spi_xfer(1'b1, 7'h00, 16'h0CE9, rd_val);
    repeat(40) @(posedge clk_tx_word);
    spi_xfer(1'b1, 7'h02, 16'h1120, rd_val); // ber_clr=1
    repeat(6) @(posedge clk_tx_word);
    spi_xfer(1'b1, 7'h02, 16'h0120, rd_val); // ber_clr=0
    repeat(10) @(posedge clk_tx_word);
    spi_xfer(1'b1, 7'h02, 16'h0920, rd_val); // tx_err_inj=1 (pulse)
    repeat(6) @(posedge clk_tx_word);
    spi_xfer(1'b1, 7'h02, 16'h0120, rd_val); // tx_err_inj=0
    repeat(20) @(posedge clk_tx_word);
    spi_xfer(1'b0, 7'h0A, 16'h0000, ber_lo);

    // Re-read SPI 0x01 for final print
    spi_xfer(1'b0, 7'h01, 16'h0000, rd_val);
    $display("GLS_V3_1 [%s]: spi=0x%04X c49_lock=%0d c49_exact=%0d pam4_exact=%0d/40 prbs31_lock=%0d spi_ber=%0d (exp 3) -> %s",
             `CORNER_TAG, rd_val, c49_was_locked, ok_c49, ok_pam4, prbs_lock, ber_lo,
             (rd_val===16'h3A68 && c49_was_locked===1 && ok_c49>=60 && ok_pam4==40 && prbs_lock===1 && ber_lo==3) ? "PASS" : "FAIL");
    if (!(rd_val===16'h3A68 && c49_was_locked===1 && ok_c49>=60 && ok_pam4==40 && prbs_lock===1 && ber_lo==3)) $fatal(1, "GLS_V3_1 FAIL");
    $finish;
  end
endmodule
