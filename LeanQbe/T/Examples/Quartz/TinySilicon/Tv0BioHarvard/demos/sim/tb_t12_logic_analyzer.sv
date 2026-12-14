`timescale 1ns/1ps
// =============================================================================
// Track 12 Deliverable 2 TB: 12.000 Msps (4.000 cyc/sample) 8-Channel Triggered
//                            Logic Analyzer w/ Zbb CTZ RLE & Zbkc CLMUL CRC-8
//   Clock: 48.0 MHz | bootPort = 2'b10 (1-bit SPI Flash, ALL 8 uio[7:0] free!)
//   Verification:
//     1. Wait for DUT ready byte 0x51 on HW UART TX (uo_out[4], baudDiv=8).
//     2. Drive 256 exact 83.333 ns (4-cycle) 8-channel digital protocol samples
//        on uio_in[7:0] (Pass-5D edgeSrcUio=1 triggers directly on uio[0], ZERO ui_in jumpers!),
//        containing fast 1-sample-wide 12.000 Msps bursts at start, middle, and
//        very end of the 256-sample window plus long flat runs (>4.5x RLE!).
//     3. Assert ZERO Flash CS0# refills during the entire 256-sample capture!
//     4. Capture framed RLE packet [0x5A, num_pairs, (val, len)..., crc8] from
//        HW UART TX, verify Zbkc CLMUL CRC-8 (poly 0x131 reflected 0x8C),
//        decompress back to 256 x 8-bit samples, and assert 256/256 bit-exact
//        match (0 mismatches), comp_ratio >= 4.0x, and HW UART 0xAA PASS!
// =============================================================================
module tb_t12_logic_analyzer;
  reg clk = 1'b0, rst_n = 1'b1, ena = 1'b1;
  always #10.416667 clk = ~clk; // 48.0 MHz (exact 4 cyc = 83.333 ns = 12.000 Msps!)

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10 (1-bit SPI Flash)
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  // 8-channel Logic Analyzer stimulus driven directly into uio_in[7:0]
  // Pass-5D ZERO-JUMPER proof: ui_in[5:1] = 5'b00000 (edgeSrcUio=1 triggers on uio[0]!)
  reg [7:0] probe_ch = 8'h00;

  // Hold ui_in[7:6] = 2'b10 static across reset!
  wire [7:0] ui_in  = {2'b10, 5'b00000, fl_sd_out[1]};
  wire [7:0] uio_in = probe_ch;

  qspi_flash_model u_flash (
    .rst_n(rst_n), .cs_n(fl_cs_n), .sck(fl_sck),
    .sd_in(fl_sd_in), .sd_in_oe(fl_sd_in_oe),
    .sd_out(fl_sd_out), .sd_out_oe(fl_sd_oe)
  );

  tt_um_tv0bio_harvard u_dut (
    .ui_in(ui_in), .uo_out(uo_out),
    .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk), .rst_n(rst_n)
  );

`ifdef USE_SDF
  `ifndef SDF_FILE
    `define SDF_FILE "dut.sdf"
  `endif
  initial $sdf_annotate(`SDF_FILE, u_dut);
`endif

  // HW UART TX Monitor (uo_out[4], baudDiv=8 = 6.000 Mbps)
  wire       hw_rx_v;
  wire [7:0] hw_rx_b;
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(hw_rx_v), .rx_byte(hw_rx_b)
  );

  // Reference 256-sample 8-channel digital waveform + decompressed readout
  reg [7:0] exp_wave [0:255];
  reg [7:0] dec_wave [0:255];
  reg [7:0] rle_raw  [0:255];

  integer cyc = 0;
  reg       got_ready      = 1'b0;
  reg       got_aa         = 1'b0;
  reg       got_fail       = 1'b0;
  reg [7:0] fail_code      = 8'h00;
  reg       capture_active = 1'b0;
  reg       prev_fl_cs_n   = 1'b1;
  integer   hot_flash_txns = 0;
  integer   oe_errs        = 0;

  // UART RLE Packet Receiver FSM
  localparam [2:0]
    RX_WAIT_READY = 3'd0,
    RX_WAIT_SYNC  = 3'd1,
    RX_NUM_PAIRS  = 3'd2,
    RX_PAYLOAD    = 3'd3,
    RX_CRC8       = 3'd4,
    RX_DONE       = 3'd5;

  reg [2:0] rx_st         = RX_WAIT_READY;
  integer   rx_num_pairs  = 0;
  integer   rx_pay_idx    = 0;
  reg [7:0] rx_crc8       = 8'h00;
  reg       pkt_received  = 1'b0;

  // Dallas/Maxim CRC-8 reference (poly 0x131 reflected 0x8C, matches tv_ow_crc8_clmul!)
  function [7:0] crc8_update(input [7:0] crc, input [7:0] data);
    integer b;
    reg [7:0] c;
    begin
      c = crc ^ data;
      for (b = 0; b < 8; b = b + 1) begin
        if (c[0]) c = (c >> 1) ^ 8'h8C;
        else      c = (c >> 1);
      end
      crc8_update = c;
    end
  endfunction

  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (!rst_n) begin
      prev_fl_cs_n <= 1'b1;
      rx_st        <= RX_WAIT_READY;
      got_ready    <= 1'b0;
      got_aa       <= 1'b0;
      got_fail     <= 1'b0;
      pkt_received <= 1'b0;
    end else begin
      // Assert ZERO Flash CS0# refills during the entire 256-sample 12.000 Msps capture!
      if (capture_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          $display("ERROR [T12_LA cyc=%0d]: Flash CS0# refill during 12.000 Msps capture!", cyc);
          hot_flash_txns <= hot_flash_txns + 1;
        end
        if (uio_oe !== 8'h00) begin
          $display("ERROR [T12_LA cyc=%0d]: DUT drove uio_oe=0x%02h during Logic Analyzer capture!", cyc, uio_oe);
          oe_errs <= oe_errs + 1;
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // HW UART Packet & Status Monitor
      if (hw_rx_v) begin
        case (rx_st)
          RX_WAIT_READY: begin
            $display("[T12_LA cyc=%0d] HW_UART=0x%02h (armed ready)", cyc, hw_rx_b);
            if (hw_rx_b == 8'h51) begin
              got_ready <= 1'b1;
              rx_st     <= RX_WAIT_SYNC;
            end else if ((hw_rx_b & 8'hF0) == 8'hF0) begin
              got_fail  <= 1'b1;
              fail_code <= hw_rx_b;
            end
          end

          RX_WAIT_SYNC: begin
            if (hw_rx_b == 8'h5A) begin
              $display("[T12_LA cyc=%0d] RLE packet SYNC 0x5A received!", cyc);
              rx_st <= RX_NUM_PAIRS;
            end else if ((hw_rx_b & 8'hF0) == 8'hF0) begin
              got_fail  <= 1'b1;
              fail_code <= hw_rx_b;
            end
          end

          RX_NUM_PAIRS: begin
            rx_num_pairs <= hw_rx_b;
            rle_raw[0]   <= hw_rx_b;
            rx_pay_idx   <= 0;
            $display("[T12_LA cyc=%0d] RLE num_pairs=%0d (%0d payload bytes)",
                     cyc, hw_rx_b, hw_rx_b * 2);
            if (hw_rx_b == 0) rx_st <= RX_CRC8;
            else              rx_st <= RX_PAYLOAD;
          end

          RX_PAYLOAD: begin
            rle_raw[1 + rx_pay_idx] <= hw_rx_b;
            if (rx_pay_idx + 1 >= rx_num_pairs * 2) begin
              rx_st <= RX_CRC8;
            end else begin
              rx_pay_idx <= rx_pay_idx + 1;
            end
          end

          RX_CRC8: begin
            rx_crc8      <= hw_rx_b;
            pkt_received <= 1'b1;
            $display("[T12_LA cyc=%0d] RLE packet CRC-8=0x%02h received!", cyc, hw_rx_b);
            rx_st        <= RX_DONE;
          end

          RX_DONE: begin
            $display("[T12_LA cyc=%0d] HW_UART=0x%02h", cyc, hw_rx_b);
            if (hw_rx_b == 8'hAA) got_aa <= 1'b1;
            else if ((hw_rx_b & 8'hF0) == 8'hF0) begin
              got_fail  <= 1'b1;
              fail_code <= hw_rx_b;
            end
          end
        endcase
      end
    end
  end

  // Build realistic 256-sample 8-channel digital waveform:
  //   - Sample 0: CH0 rises 0->1 (triggers QWAIT_UI_RISE!), fast 1-sample SPI-like
  //     clock on CH1 + data pattern on CH7:2 at START (0..7), MIDDLE (56..63),
  //     and END (248..255) to verify strict 4.000 cyc/sample across full 256 slots!
  //   - Long flat protocol idle/hold spans between bursts to achieve >4.5x RLE!
  integer wi, si, pi, di, mismatches, dec_total;
  reg [7:0] calc_crc8, p_val, p_len;
  real comp_ratio;
  reg [8*512-1:0] hex_path;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: +HEX_FILE=<path> required");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Build 256-sample golden 8-channel stimulus (28 RLE pairs -> 4.57x compression!)
    // [0..7]: CH0=1 trigger + 6 MHz SPI-like clock on CH1 (1-sample edges!) + data on CH7:2
    exp_wave[0] = 8'h81; // CH0 0->1 rising edge trigger!
    exp_wave[1] = 8'h83; // CH1=1
    exp_wave[2] = 8'h41; // CH1=0
    exp_wave[3] = 8'h43; // CH1=1
    exp_wave[4] = 8'h21; // CH1=0
    exp_wave[5] = 8'h23; // CH1=1
    exp_wave[6] = 8'h11; // CH1=0
    exp_wave[7] = 8'h13; // CH1=1
    // [8..55]: 48-sample flat hold (0xA5)
    for (wi = 8; wi < 56; wi = wi + 1) exp_wave[wi] = 8'hA5;
    // [56..63]: 8-sample mid-window 12.000 Msps burst across all 8 channels
    exp_wave[56] = 8'h3C;
    exp_wave[57] = 8'hC3;
    exp_wave[58] = 8'h5A;
    exp_wave[59] = 8'hA5;
    exp_wave[60] = 8'hF0;
    exp_wave[61] = 8'h0F;
    exp_wave[62] = 8'h12;
    exp_wave[63] = 8'h34;
    // [64..127]: 64-sample flat hold (0x5A)
    for (wi = 64; wi < 128; wi = wi + 1) exp_wave[wi] = 8'h5A;
    // [128..191]: 64-sample flat hold (0xC3)
    for (wi = 128; wi < 192; wi = wi + 1) exp_wave[wi] = 8'hC3;
    // [192..247]: 56-sample flat hold (0x01)
    for (wi = 192; wi < 248; wi = wi + 1) exp_wave[wi] = 8'h01;
    // [248..255]: 8-sample end-of-window 12.000 Msps burst (verifies 0 drift @ 21.333 us!)
    exp_wave[248] = 8'h80;
    exp_wave[249] = 8'h42;
    exp_wave[250] = 8'h24;
    exp_wave[251] = 8'h18;
    exp_wave[252] = 8'hE7;
    exp_wave[253] = 8'hDB;
    exp_wave[254] = 8'hBD;
    exp_wave[255] = 8'h7E;

    // Mandatory reset sequence (ui_in[7:6] = 2'b10 held static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // Wait for DUT ready marker 0x51
    while (!got_ready && !got_fail && cyc < 40000) @(posedge clk);
    if (!got_ready) begin
      $display("ERROR: Timeout waiting for DUT armed ready byte 0x51!");
    end else begin
      // Give DUT generous time to refill 128B hot line on 1-bit SPI Flash (if needed)
      // and park cleanly at QWAIT_UI_RISE before Sample 0 rising edge!
      repeat (3000) @(posedge clk);

      $display("[T12_LA cyc=%0d] Driving 256 x 8-ch samples @ EXACT 12.000 Msps (4 cyc/sample = 83.333 ns)...", cyc);
      capture_active = 1'b1;
      for (si = 0; si < 256; si = si + 1) begin
        probe_ch = exp_wave[si];
        repeat (4) @(posedge clk); // EXACT 4.000 cycles/sample = 83.333 ns = 12.000 Msps!
      end
      probe_ch = 8'h00;
      // Hold capture_active through the final 4-cycle epilogue store (2-FF sync + store)
      repeat (4) @(posedge clk);
      capture_active = 1'b0;
      $display("[T12_LA cyc=%0d] Finished driving 256-sample waveform (hot_flash_txns=%0d)",
               cyc, hot_flash_txns);
    end

    // Wait for RLE packet + HW UART 0xAA PASS
    while (!got_aa && !got_fail && cyc < 120000) @(posedge clk);
    repeat (20) @(posedge clk);

    // Verify Zbkc CLMUL CRC-8 and decompress RLE pairs back to 256 samples
    calc_crc8 = 8'h00;
    for (wi = 0; wi < 1 + 2 * rx_num_pairs; wi = wi + 1) begin
      calc_crc8 = crc8_update(calc_crc8, rle_raw[wi]);
    end

    dec_total  = 0;
    mismatches = 0;
    for (wi = 0; wi < 256; wi = wi + 1) dec_wave[wi] = 8'h00;

    if (pkt_received) begin
      for (pi = 0; pi < rx_num_pairs; pi = pi + 1) begin
        p_val = rle_raw[1 + 2 * pi];
        p_len = rle_raw[2 + 2 * pi];
        for (di = 0; di < p_len; di = di + 1) begin
          if (dec_total < 256) dec_wave[dec_total] = p_val;
          dec_total = dec_total + 1;
        end
      end
    end

    for (wi = 0; wi < 256; wi = wi + 1) begin
      if (dec_wave[wi] !== exp_wave[wi]) begin
        if (mismatches < 12) begin
          $display("ERROR [T12_LA] Sample[%0d] mismatch: got=0x%02h exp=0x%02h",
                   wi, dec_wave[wi], exp_wave[wi]);
        end
        mismatches = mismatches + 1;
      end
    end

    comp_ratio = (rx_num_pairs > 0) ? (256.0 / (2.0 * rx_num_pairs)) : 0.0;

    $display("======================================================================");
    $display("TRACK 12 DELIVERABLE 2: 12.000 Msps 8-CH LOGIC ANALYZER REPORT @ 48 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART ready=%b pkt=%b 0xAA=%b fail=%b(0x%02h) | Flash 0x03=%0d errs=%0d/%0d",
             cyc, got_ready, pkt_received, got_aa, got_fail, fail_code,
             u_flash.txns_03, u_flash.err_illegal_cmd, u_flash.err_r1_mode);
    $display("Decoded=%0d/256 | Mismatches=%0d | RLE pairs=%0d (%0d B -> %.2fx) | CRC-8 got=0x%02h exp=0x%02h",
             dec_total, mismatches, rx_num_pairs, 2 * rx_num_pairs, comp_ratio, rx_crc8, calc_crc8);
    $display("hot_flash_txns=%0d | oe_errs=%0d", hot_flash_txns, oe_errs);

    if (got_ready && pkt_received && got_aa && !got_fail &&
        rx_crc8 == calc_crc8 && dec_total == 256 && mismatches == 0 &&
        comp_ratio >= 4.0 && hot_flash_txns == 0 && oe_errs == 0 &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT T12_LOGIC_ANALYZER PASS clk_mhz=48.0 rate_msps=12.000 channels=8 samples=256/256 mismatches=0 rle_pairs=%0d comp_ratio=%.2fx ctz_used=1 hot_flash_txns=%0d cyc=%0d",
               rx_num_pairs, comp_ratio, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T12_LOGIC_ANALYZER FAIL clk_mhz=48.0 rate_msps=12.000 channels=8 samples=%0d/256 mismatches=%0d rle_pairs=%0d comp_ratio=%.2fx crc_ok=%b hot_flash_txns=%0d oe_errs=%0d got_aa=%b fail=0x%02h cyc=%0d",
               dec_total, mismatches, rx_num_pairs, comp_ratio, (rx_crc8 == calc_crc8),
               hot_flash_txns, oe_errs, got_aa, fail_code, cyc);
    end
    $finish;
  end
endmodule
