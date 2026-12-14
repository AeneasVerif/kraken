`timescale 1ns/1ps
// =============================================================================
// Track 2 Demo 1 Testbench: Exact 800 kHz WS2812B NeoPixel Wire-Level Decoder
// External Tiny Tapeout pins ONLY (RTL & Post-GRT SDF GLS compatible!).
//   bootPort = 2'b00 (Quad QSPI Flash), 48.0 MHz off-notch clock (20.833 ns/cyc)
//   uo_out[0] = WS2812B DIN
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> expects 0xAA on PASS)
// =============================================================================
module tb_t2_ws2812b;
  localparam real CLK_HALF_NS = 10.416667; // 48.0 MHz (off 50 MHz LC PDN notch!)
  localparam real CLK_PER_NS  = 20.833333; // 20.8333 ns/cyc -> 60 cyc = 1250.0 ns exact!
  localparam integer MAX_CYC  = 120000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort=00 Stock QSPI Flash pin wiring
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 4'b0000};
  wire [7:0] uio_in = {
    2'b11,
    fl_sd_oe ? fl_sd_out[3] : uio_out[5],
    fl_sd_oe ? fl_sd_out[2] : uio_out[4],
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : uio_out[2],
    fl_sd_oe ? fl_sd_out[0] : uio_out[1],
    1'b1
  };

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
  reg [8*512-1:0] sdf_file;
  initial begin
    if ($value$plusargs("SDF_FILE=%s", sdf_file)) begin
      $sdf_annotate(sdf_file, u_dut);
    end
  end
`endif

  // HW UART TX Monitor on uo_out[4]
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  // Expected 4 RGB LEDs = 12 bytes = 96 bits
  reg [7:0] exp_bytes [0:11];
  reg [7:0] got_bytes [0:11];

  // Wire-level WS2812B decoder state
  wire din = uo_out[0];
  reg  prev_din = 1'b0;
  reg  seen_high = 1'b0;
  integer rise_cyc = 0;
  integer fall_cyc = 0;
  integer cur_th   = 0;
  integer cur_bit_val = 0;
  integer bit_cnt  = 0;
  reg [7:0] cur_byte = 8'h00;

  integer min_t0h = 999999, max_t0h = 0;
  integer min_t0l = 999999, max_t0l = 0;
  integer min_t1h = 999999, max_t1h = 0;
  integer min_t1l = 999999, max_t1l = 0;
  integer min_per = 999999, max_per = 0;
  integer timing_errs = 0;
  integer latch_low_cyc = 0;
  reg     latch_ok = 1'b0;

  reg got_aa = 1'b0, got_fail = 1'b0;
  reg [7:0] fail_b = 8'h00;
  integer cyc = 0;

  // WS2812B Datasheet tolerances @ 48.0 MHz (20.833 ns/cyc):
  //   T0H: 250-550 ns -> 12-26 cyc (target 19-20 cyc = 396-417 ns)
  //   T0L: 700-1000 ns -> 34-48 cyc (target 40-41 cyc = 833-854 ns)
  //   T1H: 650-950 ns -> 32-45 cyc (target 38-40 cyc = 792-833 ns)
  //   T1L: 300-600 ns -> 15-28 cyc (target 20-22 cyc = 417-458 ns)
  //   Period: 1100-1400 ns -> 53-67 cyc (target 60 cyc = 1250.0 ns exact!)
  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (rx_v) begin
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin got_fail <= 1'b1; fail_b <= rx_b; end
    end

    if (!rst_n) begin
      prev_din <= 1'b0;
      seen_high <= 1'b0;
    end else begin
      if (!prev_din && din === 1'b1) begin
        if (seen_high) begin : close_prev_bit
          integer tl, per;
          tl  = cyc - fall_cyc;
          per = cur_th + tl;
          if (per < min_per) min_per = per;
          if (per > max_per) max_per = per;
          if (cur_bit_val == 0) begin
            if (tl < min_t0l) min_t0l = tl;
            if (tl > max_t0l) max_t0l = tl;
            if (tl < 34 || tl > 48 || per < 53 || per > 67) begin
              $display("[WS2812 ERR] bit=%0d val=0 T0H=%0d T0L=%0d per=%0d", bit_cnt - 1, cur_th, tl, per);
              timing_errs = timing_errs + 1;
            end
          end else begin
            if (tl < min_t1l) min_t1l = tl;
            if (tl > max_t1l) max_t1l = tl;
            if (tl < 15 || tl > 28 || per < 53 || per > 67) begin
              $display("[WS2812 ERR] bit=%0d val=1 T1H=%0d T1L=%0d per=%0d", bit_cnt - 1, cur_th, tl, per);
              timing_errs = timing_errs + 1;
            end
          end
        end
        rise_cyc  <= cyc;
        seen_high <= 1'b1;
      end else if (prev_din && din === 1'b0) begin
        begin : decode_bit
          integer th, bv;
          th = cyc - rise_cyc;
          cur_th = th;
          fall_cyc <= cyc;
          if (th >= 12 && th <= 26) begin
            bv = 0;
            if (th < min_t0h) min_t0h = th;
            if (th > max_t0h) max_t0h = th;
          end else if (th >= 32 && th <= 45) begin
            bv = 1;
            if (th < min_t1h) min_t1h = th;
            if (th > max_t1h) max_t1h = th;
          end else begin
            bv = (th >= 29) ? 1 : 0;
            $display("[WS2812 ERR] bit=%0d out-of-spec TH=%0d cyc (%.1f ns)", bit_cnt, th, th * CLK_PER_NS);
            timing_errs = timing_errs + 1;
          end
          cur_bit_val = bv;
          cur_byte = {cur_byte[6:0], bv[0]};
          if ((bit_cnt % 8) == 7 && (bit_cnt / 8) < 12) begin
            got_bytes[bit_cnt / 8] = cur_byte;
          end
          bit_cnt = bit_cnt + 1;
        end
      end else if (seen_high && din === 1'b0 && bit_cnt == 96) begin
        latch_low_cyc = cyc - fall_cyc;
        if (latch_low_cyc >= 2400) latch_ok = 1'b1; // >= 50.0 us @ 48 MHz
      end
      prev_din <= (din === 1'b1);
    end
  end

  reg [8*512-1:0] hex_path;
  integer i, data_errs;

  initial begin
    exp_bytes[0]  = 8'hA5; exp_bytes[1]  = 8'h3C; exp_bytes[2]  = 8'hFF;
    exp_bytes[3]  = 8'h00; exp_bytes[4]  = 8'h81; exp_bytes[5]  = 8'h5A;
    exp_bytes[6]  = 8'h12; exp_bytes[7]  = 8'h34; exp_bytes[8]  = 8'h56;
    exp_bytes[9]  = 8'hFE; exp_bytes[10] = 8'h01; exp_bytes[11] = 8'hC3;
    for (i = 0; i < 12; i = i + 1) got_bytes[i] = 8'h00;

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (10) @(posedge clk);

    data_errs = 0;
    for (i = 0; i < 12; i = i + 1) begin
      if (got_bytes[i] !== exp_bytes[i]) begin
        $display("[WS2812 DATA ERR] byte[%0d] got=0x%02h exp=0x%02h", i, got_bytes[i], exp_bytes[i]);
        data_errs = data_errs + 1;
      end
    end

    $display("WS2812B_STATS fclk=48MHz bits=%0d T0H=%0d..%0dcyc(%.1f..%.1fns) T0L=%0d..%0dcyc(%.1f..%.1fns) T1H=%0d..%0dcyc(%.1f..%.1fns) T1L=%0d..%0dcyc(%.1f..%.1fns) PER=%0d..%0dcyc(%.1f..%.1fns) latch=%0dcyc(%.1fus)",
             bit_cnt,
             min_t0h, max_t0h, min_t0h*CLK_PER_NS, max_t0h*CLK_PER_NS,
             min_t0l, max_t0l, min_t0l*CLK_PER_NS, max_t0l*CLK_PER_NS,
             min_t1h, max_t1h, min_t1h*CLK_PER_NS, max_t1h*CLK_PER_NS,
             min_t1l, max_t1l, min_t1l*CLK_PER_NS, max_t1l*CLK_PER_NS,
             min_per, max_per, min_per*CLK_PER_NS, max_per*CLK_PER_NS,
             latch_low_cyc, (latch_low_cyc*CLK_PER_NS)/1000.0);

    if (got_aa && !got_fail && bit_cnt == 96 && data_errs == 0 && timing_errs == 0 &&
        latch_ok && u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT T2_WS2812B PASS fclk=48MHz bits=96/96 T0H=%.1f..%.1fns T0L=%.1f..%.1fns T1H=%.1f..%.1fns T1L=%.1f..%.1fns Tbit=%.1f..%.1fns latch_us=%.1f cyc=%0d",
               min_t0h*CLK_PER_NS, max_t0h*CLK_PER_NS, min_t0l*CLK_PER_NS, max_t0l*CLK_PER_NS,
               min_t1h*CLK_PER_NS, max_t1h*CLK_PER_NS, min_t1l*CLK_PER_NS, max_t1l*CLK_PER_NS,
               min_per*CLK_PER_NS, max_per*CLK_PER_NS, (latch_low_cyc*CLK_PER_NS)/1000.0, cyc);
    end else begin
      $display("RESULT T2_WS2812B FAIL got_aa=%b got_fail=%b(0x%02h) bits=%0d data_errs=%0d timing_errs=%0d latch_ok=%b fl_err=%0d/%0d cyc=%0d",
               got_aa, got_fail, fail_b, bit_cnt, data_errs, timing_errs, latch_ok,
               u_flash.err_illegal_cmd, u_flash.err_r1_mode, cyc);
    end
    $finish;
  end
endmodule
