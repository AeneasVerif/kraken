`timescale 1ns/1ps
// =============================================================================
// Track 10 Deliverable 1 Testbench: Direct RGB332 VGA (320x240 @ 60 Hz)
// Strictly 8-port blackbox tt_um_tv0bio_harvard (RTL & Post-GRT Slow SDF GLS!)
//   Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort : 2'b10 (1-bit SPI Flash on uo_out[0,1,3] & ui_in[0])
//   uio[7:0] : RGB332 direct resistor DAC (R[2:0]=uio[7:5], G[2:0]=uio[4:2], B[1:0]=uio[1:0])
//   uo_out[5]: HSYNC active-low (BIO-9)
//   uo_out[7]: VSYNC active-low (native 1-cycle Pass-5D BIO-11!)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> expects 0xAA on PASS)
//
// Wire-Level Checks:
//   1. Exact HSYNC period = 1,536..1,536 cyc (32.000 us, 0-cycle jitter!)
//   2. Exact HSYNC LOW width = 184..184 cyc (3.833 us)
//   3. Exact VSYNC pulse width = 2 scanlines = 3,072 cyc, zero glitches!
//   4. Strict RGB332 == 0x00 during EVERY HSYNC, HBP, HFP, VFP, VSYNC, VBP cycle (blank_errs == 0!)
//   5. Independent cycle-exact pixel model CRC-32 match + distinct RGB332 color count (>= 16, 256!)
//   6. Zero Flash CS0# transactions (hot_flash_txns == 0) across the entire live video frame!
// =============================================================================
module tb_t10_vga;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz
  localparam real    CLK_PER_NS  = 20.833333;
  localparam integer MAX_CYC     = 200000;

  localparam integer EXP_HSYNC_PER  = 1536;
  localparam integer EXP_HSYNC_LOW  = 184;
  localparam integer EXP_HBP        = 48;
  localparam integer EXP_ACTIVE_CYC = 1280;
  localparam integer EXP_HFP        = 24;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10 (1-bit SPI Flash on uo_out[0]=CS#, uo_out[1]=SCK, uo_out[3]=MOSI, ui_in[0]=MISO)
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  // Hold ui_in[7:6]=2'b10 static across reset! ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle)
  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 3'b000, fl_sd_out[1]};
  wire [7:0] uio_in = 8'hFF;

  qspi_flash_model #(
    .FLASH_BYTES(16384),
    .ADDR_MASK  (16383)
  ) u_flash (
    .rst_n    (rst_n),
    .cs_n     (fl_cs_n),
    .sck      (fl_sck),
    .sd_in    (fl_sd_in),
    .sd_in_oe (fl_sd_in_oe),
    .sd_out   (fl_sd_out),
    .sd_out_oe(fl_sd_oe)
  );

  tt_um_tv0bio_harvard u_dut (
    .ui_in  (ui_in),
    .uo_out (uo_out),
    .uio_in (uio_in),
    .uio_out(uio_out),
    .uio_oe (uio_oe),
    .ena    (ena),
    .clk    (clk),
    .rst_n  (rst_n)
  );

`ifdef USE_SDF
  reg [8*512-1:0] sdf_file;
  initial begin
    if ($value$plusargs("SDF_FILE=%s", sdf_file)) begin
      $sdf_annotate(sdf_file, u_dut);
    end
  end
`endif

  // HW UART TX monitor on uo_out[4] (8N1, baudDiv=8)
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  // External VGA pins
  wire       hsync_pin = (uo_out[5] === 1'b1);
  wire       vsync_pin = (uo_out[7] === 1'b1);
  wire [7:0] rgb_pin   = uio_out;

  // Frame parameters (default sim: 16 active + 2 VFP + 2 VSYNC + 2 VBP = 22 lines)
  integer exp_active_lines = 16;
  integer exp_vfp_lines    = 2;
  integer exp_vsync_lines  = 2;
  integer exp_vbp_lines    = 2;
  integer exp_total_lines  = 22;

  // Monitor state
  integer cyc            = 0;
  reg     reset_done     = 1'b0;
  reg     got_aa         = 1'b0;
  reg     got_fail       = 1'b0;
  reg [7:0] fail_b       = 8'h00;

  reg     vga_armed      = 1'b0;
  reg     vga_finished   = 1'b0;
  reg     prev_hsync     = 1'b1;
  reg     prev_vsync     = 1'b1;
  reg     prev_fl_cs_n   = 1'b1;

  integer hot_flash_txns = 0;

  // HSYNC tracking
  integer hsync_pulses   = 0;
  integer line_idx       = -1; // 0..21 once first HSYNC falls
  integer line_cyc       = 0;  // 0..1535 within current scanline
  integer last_hsync_fall = -1;
  integer min_hsync_per  = 999999;
  integer max_hsync_per  = 0;
  integer hsync_low_cnt  = 0;
  integer min_hsync_low  = 999999;
  integer max_hsync_low  = 0;

  // VSYNC tracking
  integer vsync_pulses       = 0;
  integer vsync_low_start    = -1;
  integer vsync_low_cyc      = 0;
  integer vsync_fall_line    = -1;
  integer vsync_rise_line    = -1;
  integer vsync_glitch_errs  = 0;

  // Blanking & active video tracking
  integer blank_errs         = 0;
  integer active_pix_cycles  = 0;
  integer active_mismatch    = 0;
  reg [255:0] color_seen     = 256'd0;
  reg [31:0]  frame_crc      = 32'hFFFF_FFFF;

  // Independent expected RGB332 pixel generator for cycle-exact verification
  reg [7:0] smpte_exp [0:7];

  function automatic [31:0] crc32_byte(input [31:0] c_in, input [7:0] b);
    integer k;
    reg [31:0] c;
    begin
      c = c_in ^ {24'd0, b};
      for (k = 0; k < 8; k = k + 1) begin
        if (c[0]) c = (c >> 1) ^ 32'hEDB8_8320;
        else      c = (c >> 1);
      end
      crc32_byte = c;
    end
  endfunction

  function automatic [7:0] expected_rgb(input integer ln, input integer act_cyc);
    integer z0_end, z1_end, bar, px, y_mix;
    begin
      z0_end = exp_active_lines / 2;
      z1_end = (exp_active_lines * 3) / 4;
      if (ln < z0_end) begin
        bar = act_cyc / 160;
        expected_rgb = smpte_exp[bar];
      end else if (ln < z1_end) begin
        px    = act_cyc / 8;
        y_mix = (ln * 32) ^ ln;
        if (px == 0) expected_rgb = (0 ^ y_mix) & 8'hFF;
        else         expected_rgb = (((px * 2) ^ y_mix) + px) & 8'hFF;
      end else begin
        px = act_cyc / 4;
        expected_rgb = ((ln * 16) + px) & 8'hFF;
      end
    end
  endfunction

  always @(posedge clk) begin : vga_mon
    integer per, act_c;
    reg [7:0] exp_c;
    cyc <= cyc + 1;

    if (rx_v) begin
      $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail <= 1'b1;
        fail_b   <= rx_b;
      end
    end

    if (!rst_n || !reset_done) begin
      vga_armed    <= 1'b0;
      vga_finished <= 1'b0;
      prev_hsync   <= 1'b1;
      prev_vsync   <= 1'b1;
      prev_fl_cs_n <= 1'b1;
    end else begin
      if (!vga_armed && !vga_finished) begin
        if (uio_oe === 8'hFF && hsync_pin === 1'b1 && vsync_pin === 1'b1) begin
          vga_armed    <= 1'b1;
          prev_hsync   <= 1'b1;
          prev_vsync   <= 1'b1;
          prev_fl_cs_n <= fl_cs_n;
          $display("[VGA ARMED cyc=%0d] uio_oe=0xFF HSYNC=1 VSYNC=1 RGB=0x%02h", cyc, rgb_pin);
          if (rgb_pin !== 8'h00) begin
            blank_errs <= blank_errs + 1;
            $display("[VGA BLANK ERR cyc=%0d] non-zero RGB=0x%02h at arm!", cyc, rgb_pin);
          end
        end
      end else if (vga_armed) begin
        if (uio_oe !== 8'hFF) begin
          // Frame finished cleanly!
          vga_armed    <= 1'b0;
          vga_finished <= 1'b1;
          $display("[VGA DISARMED cyc=%0d] lines=%0d hot_flash_txns=%0d", cyc, hsync_pulses, hot_flash_txns);
        end else begin
          // 1. Check ZERO Flash CS0# transactions during entire live VGA frame!
          if ((prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) || (fl_cs_n === 1'b0 && prev_fl_cs_n !== 1'b0)) begin
            hot_flash_txns <= hot_flash_txns + 1;
            $display("[VGA FLASH MISS cyc=%0d line=%0d line_cyc=%0d] CS0# fell!", cyc, line_idx, line_cyc);
          end
          prev_fl_cs_n <= fl_cs_n;

          // 2. HSYNC edge & pulse-width tracking
          if (prev_hsync && !hsync_pin) begin
            // HSYNC falling edge -> start of new scanline!
            if (last_hsync_fall >= 0) begin
              per = cyc - last_hsync_fall;
              if (per < min_hsync_per) min_hsync_per = per;
              if (per > max_hsync_per) max_hsync_per = per;
            end
            last_hsync_fall <= cyc;
            hsync_pulses    <= hsync_pulses + 1;
            line_idx        <= line_idx + 1;
            line_cyc         = 0;
            hsync_low_cnt   <= 1;
          end else if (!prev_hsync && !hsync_pin) begin
            hsync_low_cnt <= hsync_low_cnt + 1;
            line_cyc       = line_cyc + 1;
          end else if (!prev_hsync && hsync_pin) begin
            // HSYNC rising edge
            if (hsync_low_cnt < min_hsync_low) min_hsync_low = hsync_low_cnt;
            if (hsync_low_cnt > max_hsync_low) max_hsync_low = hsync_low_cnt;
            hsync_low_cnt <= 0;
            line_cyc       = line_cyc + 1;
          end else begin
            if (line_idx >= 0) line_cyc = line_cyc + 1;
          end

          // 3. VSYNC edge & pulse-width tracking (glitch-free check!)
          if (prev_vsync && !vsync_pin) begin
            vsync_pulses    <= vsync_pulses + 1;
            vsync_low_start <= cyc;
            vsync_fall_line <= (prev_hsync && !hsync_pin) ? (line_idx + 1) : line_idx;
            $display("[VGA VSYNC FALL cyc=%0d line=%0d line_cyc=%0d]",
                     cyc, (prev_hsync && !hsync_pin) ? (line_idx + 1) : line_idx, line_cyc);
          end else if (!prev_vsync && vsync_pin) begin
            vsync_low_cyc   <= cyc - vsync_low_start;
            vsync_rise_line <= (prev_hsync && !hsync_pin) ? (line_idx + 1) : line_idx;
            $display("[VGA VSYNC RISE cyc=%0d line=%0d width=%0d cyc]",
                     cyc, (prev_hsync && !hsync_pin) ? (line_idx + 1) : line_idx, cyc - vsync_low_start);
          end
          if (uo_out[7] === 1'bx || uo_out[5] === 1'bx) begin
            vsync_glitch_errs <= vsync_glitch_errs + 1;
          end

          // 4. Blanking vs Active Video RGB332 verification
          if (line_idx < 0 && !(prev_hsync && !hsync_pin)) begin
            // Pre-line-0 idle before first HSYNC
            if (rgb_pin !== 8'h00) begin
              blank_errs <= blank_errs + 1;
              if (blank_errs < 8)
                $display("[VGA BLANK ERR cyc=%0d pre-frame] rgb=0x%02h != 0x00", cyc, rgb_pin);
            end
          end else begin
            // Effective current line index (account for NBA update on HSYNC fall)
            integer cur_ln;
            cur_ln = (prev_hsync && !hsync_pin) ? (line_idx + 1) : line_idx;
            if (cur_ln < exp_active_lines &&
                line_cyc >= (EXP_HSYNC_LOW + EXP_HBP) &&
                line_cyc < (EXP_HSYNC_LOW + EXP_HBP + EXP_ACTIVE_CYC)) begin
              // Active video cycle!
              act_c = line_cyc - (EXP_HSYNC_LOW + EXP_HBP);
              exp_c = expected_rgb(cur_ln, act_c);
              active_pix_cycles <= active_pix_cycles + 1;
              if (rgb_pin !== exp_c) begin
                active_mismatch <= active_mismatch + 1;
                if (active_mismatch < 12)
                  $display("[VGA PIX ERR cyc=%0d line=%0d act_c=%0d] got=0x%02h exp=0x%02h",
                           cyc, cur_ln, act_c, rgb_pin, exp_c);
              end
              if (^rgb_pin !== 1'bx) begin
                color_seen[rgb_pin] <= 1'b1;
                frame_crc <= crc32_byte(frame_crc, rgb_pin);
              end
            end else begin
              // Blanking cycle (HSYNC / HBP / HFP / VFP / VSYNC / VBP): MUST be 0x00!
              if (rgb_pin !== 8'h00) begin
                blank_errs <= blank_errs + 1;
                if (blank_errs < 12)
                  $display("[VGA BLANK ERR cyc=%0d line=%0d line_cyc=%0d] rgb=0x%02h != 0x00",
                           cyc, cur_ln, line_cyc, rgb_pin);
              end
            end
          end

          prev_hsync <= hsync_pin;
          prev_vsync <= vsync_pin;
        end
      end
    end
  end

  reg [8*512-1:0] hex_path;
  integer i, ln, ac, active_colors, hsync_jit, vsync_lines_meas, errs;
  reg [31:0] final_crc, exp_crc;

  initial begin
    smpte_exp[0] = 8'hFF; smpte_exp[1] = 8'hFC;
    smpte_exp[2] = 8'h1F; smpte_exp[3] = 8'h1C;
    smpte_exp[4] = 8'hE3; smpte_exp[5] = 8'hE0;
    smpte_exp[6] = 8'h03; smpte_exp[7] = 8'h49;

    void'($value$plusargs("ACTIVE_LINES=%d", exp_active_lines));
    void'($value$plusargs("VFP_LINES=%d",    exp_vfp_lines));
    void'($value$plusargs("VSYNC_LINES=%d",  exp_vsync_lines));
    void'($value$plusargs("VBP_LINES=%d",    exp_vbp_lines));
    exp_total_lines = exp_active_lines + exp_vfp_lines + exp_vsync_lines + exp_vbp_lines;

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Precompute independent expected CRC-32 across all active pixel cycles
    exp_crc = 32'hFFFF_FFFF;
    for (ln = 0; ln < exp_active_lines; ln = ln + 1) begin
      for (ac = 0; ac < EXP_ACTIVE_CYC; ac = ac + 1) begin
        exp_crc = crc32_byte(exp_crc, expected_rgb(ln, ac));
      end
    end
    exp_crc = exp_crc ^ 32'hFFFF_FFFF;

    // Mandatory Pass-5BC gated-FF async reset sequence (hold ui_in[7:6]=2'b10 static!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    active_colors = 0;
    for (i = 0; i < 256; i = i + 1) begin
      if (color_seen[i]) active_colors = active_colors + 1;
    end
    final_crc        = frame_crc ^ 32'hFFFF_FFFF;
    hsync_jit        = (max_hsync_per >= min_hsync_per) ? (max_hsync_per - min_hsync_per) : 999999;
    vsync_lines_meas = vsync_low_cyc / EXP_HSYNC_PER;

    $display("======================================================================");
    $display("TRACK 10 DELIVERABLE 1: DIRECT RGB332 VGA WIRE-LEVEL REPORT @ 48.0 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0xAA=%b fail=%b(0x%02h) | Flash 0x03=%0d errs=%0d/%0d hot_flash_txns=%0d",
             cyc, got_aa, got_fail, fail_b,
             u_flash.txns_03, u_flash.err_illegal_cmd, u_flash.err_r1_mode, hot_flash_txns);
    $display("Scanlines=%0d/%0d | HSYNC_per=%0d..%0d cyc (jit=%0d) | HSYNC_low=%0d..%0d cyc (%.3f us)",
             hsync_pulses, exp_total_lines, min_hsync_per, max_hsync_per, hsync_jit,
             min_hsync_low, max_hsync_low, min_hsync_low * CLK_PER_NS / 1000.0);
    $display("VSYNC pulses=%0d width=%0d cyc (%0d lines, fall_ln=%0d rise_ln=%0d) glitches=%0d",
             vsync_pulses, vsync_low_cyc, vsync_lines_meas, vsync_fall_line, vsync_rise_line,
             vsync_glitch_errs);
    $display("Blanking errs=%0d | Active pix_cyc=%0d/%0d mismatch=%0d | Distinct RGB332 colors=%0d/256",
             blank_errs, active_pix_cycles, exp_active_lines * EXP_ACTIVE_CYC, active_mismatch, active_colors);
    $display("Active Frame CRC-32: got=0x%08h exp=0x%08h", final_crc, exp_crc);

    errs = 0;
    if (!got_aa || got_fail) errs = errs + 1;
    if (!vga_finished) errs = errs + 1;
    if (u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0) errs = errs + 1;
    if (hot_flash_txns != 0) errs = errs + 1;
    if (hsync_pulses != exp_total_lines) errs = errs + 1;
    if (min_hsync_per != EXP_HSYNC_PER || max_hsync_per != EXP_HSYNC_PER || hsync_jit != 0) errs = errs + 1;
    if (min_hsync_low != EXP_HSYNC_LOW || max_hsync_low != EXP_HSYNC_LOW) errs = errs + 1;
    if (vsync_pulses != 1 || vsync_low_cyc != (exp_vsync_lines * EXP_HSYNC_PER) ||
        vsync_fall_line != (exp_active_lines + exp_vfp_lines) ||
        vsync_rise_line != (exp_active_lines + exp_vfp_lines + exp_vsync_lines) ||
        vsync_glitch_errs != 0) errs = errs + 1;
    if (blank_errs != 0) errs = errs + 1;
    if (active_pix_cycles != (exp_active_lines * EXP_ACTIVE_CYC) || active_mismatch != 0) errs = errs + 1;
    if (active_colors < 16 || final_crc !== exp_crc) errs = errs + 1;

    if (errs == 0) begin
      $display("RESULT T10_VGA_RGB332 PASS clk_mhz=48.0 lines=%0d hsync_cyc=%0d..%0d hsync_jit=%0d hsync_low=%0d vsync_lines=%0d blank_errs=%0d active_colors=%0d frame_crc32=0x%08h hot_flash_txns=%0d cyc=%0d",
               hsync_pulses, min_hsync_per, max_hsync_per, hsync_jit, min_hsync_low,
               vsync_lines_meas, blank_errs, active_colors, final_crc, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T10_VGA_RGB332 FAIL errs=%0d lines=%0d hsync=%0d..%0d low=%0d..%0d vsync_cyc=%0d blank_errs=%0d pix_err=%0d colors=%0d hot_flash=%0d cyc=%0d",
               errs, hsync_pulses, min_hsync_per, max_hsync_per, min_hsync_low, max_hsync_low,
               vsync_low_cyc, blank_errs, active_mismatch, active_colors, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
