`timescale 1ns/1ps
// =============================================================================
// Track 2 Demo 4 Testbench: Wire-Level Intel 8080 ST7789/OLED Display Controller
// External Tiny Tapeout pins ONLY (RTL & Post-GRT SDF GLS compatible!).
//   bootPort = 2'b10 (1-bit SPI Flash on uo_out[0,1,3] & ui_in[0]), 48.0 MHz
//   uio[7:0]  = 8-bit parallel data bus D[7:0] (uio_oe == 8'hFF)
//   uo_out[5] = WR# active-low strobe (Pass-5C BIO-9, latches on rising edge!)
//   uo_out[7] = D/C# (0=Command, 1=Data, driven by HW DAC_PWM static rail!)
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> expects 0xAA on PASS)
//   Optional +SAFE_MUX=1 checks Safe TT-Mux Silicon mode (min_wrl >= 4 cyc = 83.3 ns).
// =============================================================================
module tb_t2_tft8080;
  localparam real CLK_HALF_NS = 10.416667; // 48.0 MHz (off 50 MHz LC PDN notch!)
  localparam real CLK_PER_NS  = 20.833333; // 20.8333 ns/cyc
  localparam integer MAX_CYC  = 200000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort=10 (1-bit SPI Flash on uo_out[0]=CS#, uo_out[1]=SCK, uo_out[3]=MOSI, ui_in[0]=MISO)
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 3'b000, fl_sd_out[1]};
  wire [7:0] uio_in = 8'hFF;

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

  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  // Expected 32 RGB565 pixel bytes
  reg [7:0] exp_fb [0:31];
  reg [7:0] vram   [0:31];

  // Wire-level 8080 TFT Controller State
  wire       wr_n  = (uo_out[5] === 1'b1);
  wire       dc_n  = (uo_out[7] === 1'b1);
  wire [7:0] d_bus = uio_out;

  reg        bus_armed   = 1'b0;
  reg        prev_wr_n   = 1'b1;
  reg [7:0]  prev_d      = 8'h00;
  reg        prev_dc     = 1'b0;
  reg        wr_low_seen = 1'b0;
  reg [7:0]  d_at_fall   = 8'h00;
  reg        dc_at_fall  = 1'b0;
  integer    wr_low_cyc  = 0;
  integer    min_wrl_cyc = 999999;

  // ST7789 command / window state
  reg [7:0]  cur_cmd = 8'h00;
  integer    param_idx = 0;
  reg [7:0]  caset_p [0:3];
  reg [7:0]  raset_p [0:3];
  integer    caset_cnt = 0, raset_cnt = 0, ramwr_cnt = 0;
  integer    pix_bytes = 0;
  integer    total_strobes = 0;
  integer    setup_hold_errs = 0;
  integer    proto_errs = 0;

  // Throughput measurement during 32-byte RAMWR burst
  integer    first_pix_cyc = 0;
  integer    last_pix_cyc  = 0;
  integer    prev_pix_cyc  = 0;
  integer    min_pix_delta = 999999, max_pix_delta = 0;

  // Hold verification on cycle immediately following WR# rising edge
  reg        hold_check = 1'b0;
  reg [7:0]  hold_exp_d = 8'h00;

  reg got_aa = 1'b0, got_fail = 1'b0;
  reg [7:0] fail_b = 8'h00;
  integer cyc = 0;

  always @(posedge clk) begin : tft8080_mon
    integer delta;
    cyc <= cyc + 1;

    if (rx_v) begin
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin got_fail <= 1'b1; fail_b <= rx_b; end
    end

    if (!rst_n) begin
      bus_armed <= 1'b0;
      prev_wr_n <= 1'b1;
      wr_low_seen <= 1'b0;
      hold_check <= 1'b0;
    end else begin
      if (!bus_armed) begin
        // Arm once 8-bit parallel data bus is active (uio_oe==0xFF) AND WR# is idle HIGH
        if (uio_oe === 8'hFF && wr_n === 1'b1) begin
          bus_armed <= 1'b1;
          prev_wr_n <= 1'b1;
          prev_d    <= d_bus;
          prev_dc   <= dc_n;
        end
      end else begin
        // Verify 1-cycle hold time (t_DH >= 20 ns) after previous WR# rising edge
        if (hold_check) begin
          if (d_bus !== hold_exp_d && wr_n === 1'b1) begin
            $display("[8080 HOLD ERR] cyc=%0d D changed while WR# high: got=0x%02h exp=0x%02h",
                     cyc, d_bus, hold_exp_d);
            setup_hold_errs = setup_hold_errs + 1;
          end
          hold_check <= 1'b0;
        end

        if (prev_wr_n && !wr_n) begin
          // WR# falling edge
          if (uio_oe !== 8'hFF) begin
            $display("[8080 OE ERR] cyc=%0d uio_oe=0x%02h during WR# low", cyc, uio_oe);
            setup_hold_errs = setup_hold_errs + 1;
          end
          wr_low_seen <= 1'b1;
          wr_low_cyc  <= 1;
          d_at_fall   <= d_bus;
          dc_at_fall  <= dc_n;
        end else if (!prev_wr_n && !wr_n) begin
          // WR# held low: D[7:0] and D/C# must remain stable
          if (d_bus !== d_at_fall || dc_n !== dc_at_fall) begin
            $display("[8080 STABILITY ERR] cyc=%0d D/DC changed during WR# low", cyc);
            setup_hold_errs = setup_hold_errs + 1;
          end
          wr_low_cyc <= wr_low_cyc + 1;
        end else if (!prev_wr_n && wr_n) begin
          // WR# rising edge: latch D[7:0] & D/C#!
          // Check setup (D[7:0] & D/C# were stable at prev cycle AND still match at rise edge!)
          if (uio_oe !== 8'hFF || d_bus !== prev_d || dc_n !== prev_dc || !wr_low_seen) begin
            $display("[8080 SETUP ERR] cyc=%0d oe=0x%02h d=0x%02h/prev=0x%02h dc=%b/prev=%b",
                     cyc, uio_oe, d_bus, prev_d, dc_n, prev_dc);
            setup_hold_errs = setup_hold_errs + 1;
          end
          if (wr_low_cyc < min_wrl_cyc) min_wrl_cyc = wr_low_cyc;
          wr_low_seen <= 1'b0;
          hold_check  <= 1'b1;
          hold_exp_d  <= prev_d;
          total_strobes = total_strobes + 1;

          // Process 8080 command / data byte
          if (!prev_dc) begin
            // Command write (D/C# == 0)
            cur_cmd   <= prev_d;
            param_idx <= 0;
            if (prev_d == 8'h2A)      caset_cnt = caset_cnt + 1;
            else if (prev_d == 8'h2B) raset_cnt = raset_cnt + 1;
            else if (prev_d == 8'h2C) ramwr_cnt = ramwr_cnt + 1;
            else begin
              $display("[8080 CMD ERR] unexpected cmd 0x%02h at cyc=%0d", prev_d, cyc);
              proto_errs = proto_errs + 1;
            end
          end else begin
            // Data write (D/C# == 1)
            if (cur_cmd == 8'h2A) begin
              if (param_idx < 4) caset_p[param_idx] = prev_d;
              else proto_errs = proto_errs + 1;
              param_idx <= param_idx + 1;
            end else if (cur_cmd == 8'h2B) begin
              if (param_idx < 4) raset_p[param_idx] = prev_d;
              else proto_errs = proto_errs + 1;
              param_idx <= param_idx + 1;
            end else if (cur_cmd == 8'h2C) begin
              if (pix_bytes == 0) begin
                first_pix_cyc = cyc;
                prev_pix_cyc  = cyc;
              end else begin
                delta = cyc - prev_pix_cyc;
                if (delta < min_pix_delta) min_pix_delta = delta;
                if (delta > max_pix_delta) max_pix_delta = delta;
                prev_pix_cyc = cyc;
              end
              last_pix_cyc = cyc;
              if (pix_bytes < 32) vram[pix_bytes] = prev_d;
              pix_bytes = pix_bytes + 1;
            end else begin
              proto_errs = proto_errs + 1;
            end
          end
        end

        prev_wr_n <= wr_n;
        prev_d    <= d_bus;
        prev_dc   <= dc_n;
      end
    end
  end

  reg [8*512-1:0] hex_path;
  integer i, fb_errs, burst_cyc, safe_mux_mode;
  real    sustained_mbs, peak_strobe_mhz;
  reg     win_ok, rate_ok;

  initial begin
    safe_mux_mode = 0;
    if ($value$plusargs("SAFE_MUX=%d", safe_mux_mode)) ;
    exp_fb[ 0]=8'hF8; exp_fb[ 1]=8'h00; exp_fb[ 2]=8'h07; exp_fb[ 3]=8'hE0;
    exp_fb[ 4]=8'h00; exp_fb[ 5]=8'h1F; exp_fb[ 6]=8'hFF; exp_fb[ 7]=8'hE0;
    exp_fb[ 8]=8'h07; exp_fb[ 9]=8'hFF; exp_fb[10]=8'hF8; exp_fb[11]=8'h1F;
    exp_fb[12]=8'hFF; exp_fb[13]=8'hFF; exp_fb[14]=8'h00; exp_fb[15]=8'h00;
    exp_fb[16]=8'h12; exp_fb[17]=8'h34; exp_fb[18]=8'h56; exp_fb[19]=8'h78;
    exp_fb[20]=8'h9A; exp_fb[21]=8'hBC; exp_fb[22]=8'hDE; exp_fb[23]=8'hF0;
    exp_fb[24]=8'hA5; exp_fb[25]=8'h5A; exp_fb[26]=8'h3C; exp_fb[27]=8'hC3;
    exp_fb[28]=8'h42; exp_fb[29]=8'h08; exp_fb[30]=8'hCE; exp_fb[31]=8'h79;
    for (i = 0; i < 32; i = i + 1) vram[i] = 8'h00;
    for (i = 0; i < 4; i = i + 1) begin caset_p[i] = 8'hFF; raset_p[i] = 8'hFF; end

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

    fb_errs = 0;
    for (i = 0; i < 32; i = i + 1) begin
      if (vram[i] !== exp_fb[i]) begin
        $display("[8080 VRAM ERR] byte[%0d] got=0x%02h exp=0x%02h", i, vram[i], exp_fb[i]);
        fb_errs = fb_errs + 1;
      end
    end

    win_ok = (caset_cnt == 1) && (raset_cnt == 1) && (ramwr_cnt == 1) &&
             (caset_p[0] == 8'h00) && (caset_p[1] == 8'h00) &&
             (caset_p[2] == 8'h00) && (caset_p[3] == 8'h0F) &&
             (raset_p[0] == 8'h00) && (raset_p[1] == 8'h00) &&
             (raset_p[2] == 8'h00) && (raset_p[3] == 8'h01);

    // Sustained burst throughput over all 32 pixel bytes (total span = last - first + avg_byte_cyc)
    // Using exact span across 31 inter-byte intervals (31 bytes / (last - first)) and 32 bytes / (span + min_pix_delta)
    burst_cyc = (pix_bytes > 1) ? (last_pix_cyc - first_pix_cyc + min_pix_delta) : 1;
    sustained_mbs   = (pix_bytes * 48.0) / burst_cyc;
    peak_strobe_mhz = (min_wrl_cyc > 0) ? (48.0 / (2.0 * min_wrl_cyc)) : 0.0;
    rate_ok = safe_mux_mode ? (min_wrl_cyc >= 4) : (sustained_mbs >= 10.0);

    $display("TFT8080_STATS fclk=48MHz mode=%s strobes=%0d pix_bytes=%0d/32 burst_cyc=%0d delta_cyc=%0d..%0d min_wrl=%0dcyc(%.1fns) peak_strobe=%.1fMHz sustained=%.2fMB/s",
             safe_mux_mode ? "SAFE_MUX" : "TURBO",
             total_strobes, pix_bytes, burst_cyc, min_pix_delta, max_pix_delta,
             min_wrl_cyc, min_wrl_cyc*CLK_PER_NS, peak_strobe_mhz, sustained_mbs);

    if (got_aa && !got_fail && win_ok && pix_bytes == 32 && total_strobes == 43 &&
        fb_errs == 0 && setup_hold_errs == 0 && proto_errs == 0 &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0 && rate_ok) begin
      $display("RESULT T2_TFT8080 PASS fclk=48MHz mode=%s strobes=43/43 pix=32/32 win=16x2 min_wrl=%0dcyc(%.1fns) peak_strobe=%.1fMHz sustained=%.2fMB/s cyc=%0d",
               safe_mux_mode ? "SAFE_MUX" : "TURBO",
               min_wrl_cyc, min_wrl_cyc*CLK_PER_NS, peak_strobe_mhz, sustained_mbs, cyc);
    end else begin
      $display("RESULT T2_TFT8080 FAIL mode=%s got_aa=%b got_fail=%b(0x%02h) win_ok=%b pix=%0d strobes=%0d fb_errs=%0d sh_errs=%0d proto_errs=%0d min_wrl=%0d sustained=%.2fMB/s cyc=%0d",
               safe_mux_mode ? "SAFE_MUX" : "TURBO",
               got_aa, got_fail, fail_b, win_ok, pix_bytes, total_strobes, fb_errs,
               setup_hold_errs, proto_errs, min_wrl_cyc, sustained_mbs, cyc);
    end
    $finish;
  end
endmodule
