`timescale 1ns/1ps
// =============================================================================
// Track 14 Deliverable 2 Testbench: Dual-Scan 32x8 HUB75 RGB LED Matrix (4-bit BCM)
// Strictly 8-port blackbox tt_um_tv0bio_harvard (RTL & Post-GRT SDF GLS compatible!).
//   Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort : 2'b10 (1-bit SPI Flash on uo_out[0,1,3] & ui_in[0] frees all uio[7:0]!)
//   uio[5:0] : {B2, G2, R2, B1, G1, R1} (dual-scan upper/lower RGB data)
//   uio[7:6] : Row pair address {B, A} (4 row pairs = 8 scan rows x 32 cols = 256 RGB LEDs)
//   uo_out[5]: BIO-9  = CLK (shift clock, >= 6 MHz peak, target 12.0 MHz!)
//   uo_out[6]: BIO-10 = LAT (row latch strobe, strictly while OE#=1!)
//   uo_out[7]: BIO-11 = OE# (active-low BCM display enable: exact 64/128/256/512 cyc!)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> expects 0xAA on PASS)
//
// Wire-Level Panel Model & Checks:
//   1. Full 32-column dual-scan shift register + latch + 256 RGB LED cycle integrator
//   2. Strict ghosting invariant: OE# MUST be HIGH during EVERY LAT rising edge AND
//      every row-address {B,A} transition (ghost_errs == 0!)
//   3. Exact 32 CLK rising edges before every LAT strobe (16 subframes = 512 shifts!)
//   4. Exact 1:2:4:8 BCM OE# LOW pulse durations (64, 128, 256, 512 cyc, 0-cycle jitter!)
//   5. Bit-exact integrated 4-bit (R, G, B) match for all 256/256 LEDs + IEEE 802.3 CRC-32!
//   6. Zero Flash CS0# refills during the entire live HUB75 frame (hot_flash_txns == 0!)
// =============================================================================
module tb_t14_hub75;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz
  localparam real    CLK_PER_NS  = 20.833333;
  localparam integer MAX_CYC     = 150000;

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

  // Hold ui_in[7:6] = 2'b10 static across reset! ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle)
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

  // HW UART TX Monitor on uo_out[4] (8N1, baudDiv=8)
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  // External HUB75 signals (Pass-5D BIO-9/10/11 + uio[7:0])
  wire [5:0] rgb_in   = uio_out[5:0]; // {B2, G2, R2, B1, G1, R1}
  wire [1:0] row_addr = uio_out[7:6]; // {B, A}
  wire       hub_clk  = (uo_out[5] === 1'b1);
  wire       hub_lat  = (uo_out[6] === 1'b1);
  wire       hub_oe_n = (uo_out[7] === 1'b1);

  // 32-column shift register & output latch (6 bits per col: {B2,G2,R2,B1,G1,R1})
  reg [5:0]  sr_col  [0:31];
  reg [5:0]  lat_col [0:31];

  // Integrated LED ON-cycles for all 32 x 8 = 256 RGB LEDs (768 subpixels)
  integer    acc_r [0:7][0:31];
  integer    acc_g [0:7][0:31];
  integer    acc_b [0:7][0:31];

  // Expected "TV" glyph & reference RGB frame
  reg [31:0] tv_glyph [0:7];

  // Monitor state
  integer    cyc            = 0;
  reg        got_aa         = 1'b0;
  reg        got_fail       = 1'b0;
  reg [7:0]  fail_b         = 8'h00;

  reg        hub_armed      = 1'b0;
  reg        hub_finished   = 1'b0;
  reg        prev_clk       = 1'b0;
  reg        prev_lat       = 1'b0;
  reg        prev_oe_n      = 1'b1;
  reg [1:0]  prev_row       = 2'b00;
  reg        prev_fl_cs_n   = 1'b1;

  integer    sh_since_lat   = 0;
  integer    total_shifts   = 0;
  integer    total_latches  = 0;
  integer    ghost_errs     = 0;
  integer    proto_errs     = 0;
  integer    hot_flash_txns = 0;

  // Peak CLK measurement
  integer    last_clk_cyc   = -1;
  integer    min_clk_cyc    = 999999;

  // BCM pulse width tracking (16 subframes = 4 row pairs x 4 bitplanes)
  integer    oe_low_cnt     = 0;
  integer    bcm_pulse_cnt  = 0;
  integer    bcm_widths [0:15];
  integer    bcm_rows   [0:15];

  always @(posedge clk) begin : hub75_mon
    integer c, y1, y2, dt;
    cyc <= cyc + 1;

    if (rx_v) begin
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin got_fail <= 1'b1; fail_b <= rx_b; end
    end

    if (!rst_n) begin
      hub_armed    <= 1'b0;
      hub_finished <= 1'b0;
      prev_clk     <= 1'b0;
      prev_lat     <= 1'b0;
      prev_oe_n    <= 1'b1;
      prev_row     <= 2'b00;
      prev_fl_cs_n <= 1'b1;
      oe_low_cnt   <= 0;
    end else begin
      if (!hub_armed && !hub_finished) begin
        // Arm cleanly once firmware enables uio_oe=0xFF with OE#=1 (blanked), LAT=0, CLK=0!
        if (uio_oe === 8'hFF && hub_oe_n === 1'b1 && hub_lat === 1'b0 && hub_clk === 1'b0) begin
          hub_armed    <= 1'b1;
          prev_clk     <= 1'b0;
          prev_lat     <= 1'b0;
          prev_oe_n    <= 1'b1;
          prev_row     <= row_addr;
          prev_fl_cs_n <= fl_cs_n;
        end
      end else if (hub_armed && !hub_finished) begin
        // Disarm cleanly when firmware finishes frame and sets uio_oe=0x00 (with OE#=1!)
        if (uio_oe === 8'h00) begin
          if (hub_oe_n !== 1'b1) begin
            $display("[HUB75 GHOST ERR] uio_oe dropped while OE#=0 at cyc=%0d", cyc);
            ghost_errs = ghost_errs + 1;
          end
          hub_finished <= 1'b1;
        end else begin
          // Zero Flash CS0# refills during the live HUB75 frame!
          if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
            hot_flash_txns = hot_flash_txns + 1;
          end

          // Strict ghosting invariant #1: row address {B,A} MUST NOT change while OE#=0!
          if (row_addr !== prev_row && (hub_oe_n === 1'b0 || prev_oe_n === 1'b0)) begin
            $display("[HUB75 GHOST ERR] Row addr changed %0d->%0d while OE# LOW at cyc=%0d",
                     prev_row, row_addr, cyc);
            ghost_errs = ghost_errs + 1;
          end

          // CLK rising edge: shift 6-bit RGB into 32-column shift register
          if (!prev_clk && hub_clk) begin
            if (last_clk_cyc >= 0 && sh_since_lat > 0) begin
              dt = cyc - last_clk_cyc;
              if (dt < min_clk_cyc) min_clk_cyc = dt;
            end
            last_clk_cyc <= cyc;
            for (c = 0; c < 31; c = c + 1) begin
              sr_col[c] <= sr_col[c + 1];
            end
            sr_col[31]   <= rgb_in;
            sh_since_lat <= sh_since_lat + 1;
            total_shifts <= total_shifts + 1;
          end

          // LAT rising edge: latch shift register -> output drivers (OE# MUST be HIGH!)
          if (!prev_lat && hub_lat) begin
            if (hub_oe_n !== 1'b1 || prev_oe_n !== 1'b1) begin
              $display("[HUB75 GHOST ERR] LAT rising edge while OE# LOW at cyc=%0d", cyc);
              ghost_errs = ghost_errs + 1;
            end
            if (sh_since_lat != 32) begin
              $display("[HUB75 PROTO ERR] LAT after %0d shifts (exp 32) at cyc=%0d",
                       sh_since_lat, cyc);
              proto_errs = proto_errs + 1;
            end
            for (c = 0; c < 32; c = c + 1) begin
              lat_col[c] <= sr_col[c];
            end
            sh_since_lat  <= 0;
            total_latches <= total_latches + 1;
          end

          // BCM OE# LOW window tracking & LED brightness integration
          if (hub_oe_n === 1'b0) begin
            if (hub_lat === 1'b1) begin
              $display("[HUB75 GHOST ERR] OE# LOW while LAT HIGH at cyc=%0d", cyc);
              ghost_errs = ghost_errs + 1;
            end
            oe_low_cnt <= oe_low_cnt + 1;
            y1 = row_addr;
            y2 = row_addr + 4;
            for (c = 0; c < 32; c = c + 1) begin
              if (lat_col[c][0]) acc_r[y1][c] = acc_r[y1][c] + 1;
              if (lat_col[c][1]) acc_g[y1][c] = acc_g[y1][c] + 1;
              if (lat_col[c][2]) acc_b[y1][c] = acc_b[y1][c] + 1;
              if (lat_col[c][3]) acc_r[y2][c] = acc_r[y2][c] + 1;
              if (lat_col[c][4]) acc_g[y2][c] = acc_g[y2][c] + 1;
              if (lat_col[c][5]) acc_b[y2][c] = acc_b[y2][c] + 1;
            end
          end else if (!prev_oe_n && hub_oe_n) begin
            // OE# rising edge: close BCM display window
            if (bcm_pulse_cnt < 16) begin
              bcm_widths[bcm_pulse_cnt] = oe_low_cnt;
              bcm_rows[bcm_pulse_cnt]   = prev_row;
            end
            bcm_pulse_cnt <= bcm_pulse_cnt + 1;
            oe_low_cnt    <= 0;
          end

          prev_clk     <= hub_clk;
          prev_lat     <= hub_lat;
          prev_oe_n    <= hub_oe_n;
          prev_row     <= row_addr;
          prev_fl_cs_n <= fl_cs_n;
        end
      end
    end
  end

  // IEEE 802.3 CRC-32 helper
  function [31:0] crc32_byte;
    input [31:0] crc_in;
    input [7:0]  d;
    integer b;
    reg [31:0] c;
    begin
      c = crc_in ^ {24'h0, d};
      for (b = 0; b < 8; b = b + 1) begin
        if (c[0]) c = (c >> 1) ^ 32'hEDB88320;
        else      c = (c >> 1);
      end
      crc32_byte = c;
    end
  endfunction

  reg [8*512-1:0] hex_path;
  integer x, y, k, exp_r, exp_g, exp_b, got_r, got_g, got_b;
  integer pix_ok, pix_errs, bcm_errs;
  reg [31:0] got_crc32, exp_crc32;
  real clk_mhz_peak;
  reg all_ok;

  initial begin
    tv_glyph[0] = 32'h00000000;
    tv_glyph[1] = 32'h03067F80;
    tv_glyph[2] = 32'h03060C00;
    tv_glyph[3] = 32'h018C0C00;
    tv_glyph[4] = 32'h018C0C00;
    tv_glyph[5] = 32'h00D80C00;
    tv_glyph[6] = 32'h00700C00;
    tv_glyph[7] = 32'h00000000;

    for (x = 0; x < 32; x = x + 1) begin
      sr_col[x]  = 6'h00;
      lat_col[x] = 6'h00;
    end
    for (y = 0; y < 8; y = y + 1) begin
      for (x = 0; x < 32; x = x + 1) begin
        acc_r[y][x] = 0;
        acc_g[y][x] = 0;
        acc_b[y][x] = 0;
      end
    end
    for (k = 0; k < 16; k = k + 1) begin
      bcm_widths[k] = 0;
      bcm_rows[k]   = -1;
    end

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory TV0Bio-Harvard reset sequence
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (20) @(posedge clk);

    // Verify exact 1:2:4:8 BCM windows (64, 128, 256, 512 cyc) across all 4 row pairs!
    bcm_errs = 0;
    if (bcm_pulse_cnt != 16) begin
      $display("[HUB75 BCM ERR] pulse_cnt=%0d (exp 16)", bcm_pulse_cnt);
      bcm_errs = bcm_errs + 1;
    end else begin
      for (k = 0; k < 16; k = k + 1) begin
        if (bcm_rows[k] !== (k / 4)) begin
          $display("[HUB75 BCM ERR] pulse[%0d] row=%0d exp=%0d", k, bcm_rows[k], k / 4);
          bcm_errs = bcm_errs + 1;
        end
        if (bcm_widths[k] !== (64 << (k % 4))) begin
          $display("[HUB75 BCM ERR] pulse[%0d] width=%0d exp=%0d",
                   k, bcm_widths[k], (64 << (k % 4)));
          bcm_errs = bcm_errs + 1;
        end
      end
    end

    // Verify all 32 x 8 = 256 integrated RGB LEDs & compute IEEE 802.3 frame CRC-32!
    pix_ok    = 0;
    pix_errs  = 0;
    got_crc32 = 32'hFFFFFFFF;
    exp_crc32 = 32'hFFFFFFFF;
    for (y = 0; y < 8; y = y + 1) begin
      for (x = 0; x < 32; x = x + 1) begin
        if (tv_glyph[y][x]) begin
          exp_r = 15;
          exp_g = 14;
          exp_b = 2;
        end else begin
          exp_r = (x >> 1) & 15;
          exp_g = ((y << 1) | ((x ^ y) & 1)) & 15;
          exp_b = ((15 - (x >> 1)) ^ ((y & 1) ? 3 : 0)) & 15;
        end

        got_r = acc_r[y][x] / 64;
        got_g = acc_g[y][x] / 64;
        got_b = acc_b[y][x] / 64;

        got_crc32 = crc32_byte(got_crc32, got_r[7:0]);
        got_crc32 = crc32_byte(got_crc32, got_g[7:0]);
        got_crc32 = crc32_byte(got_crc32, got_b[7:0]);

        exp_crc32 = crc32_byte(exp_crc32, exp_r[7:0]);
        exp_crc32 = crc32_byte(exp_crc32, exp_g[7:0]);
        exp_crc32 = crc32_byte(exp_crc32, exp_b[7:0]);

        if ((acc_r[y][x] == exp_r * 64) &&
            (acc_g[y][x] == exp_g * 64) &&
            (acc_b[y][x] == exp_b * 64)) begin
          pix_ok = pix_ok + 1;
        end else begin
          if (pix_errs < 8) begin
            $display("[HUB75 PIX ERR] (%0d,%0d) got_cyc=(%0d,%0d,%0d) exp=(%0d,%0d,%0d)",
                     x, y, acc_r[y][x], acc_g[y][x], acc_b[y][x],
                     exp_r * 64, exp_g * 64, exp_b * 64);
          end
          pix_errs = pix_errs + 1;
        end
      end
    end
    got_crc32 = ~got_crc32;
    exp_crc32 = ~exp_crc32;

    clk_mhz_peak = (min_clk_cyc > 0 && min_clk_cyc < 999) ? (48.0 / min_clk_cyc) : 0.0;

    $display("HUB75_STATS shifts=%0d/512 latches=%0d/16 bcm_pulses=%0d/16 w0..3=[%0d,%0d,%0d,%0d] min_clk_cyc=%0d(%.2fMHz) ghost_errs=%0d proto_errs=%0d bcm_errs=%0d pix_ok=%0d/256 crc32=0x%08h/0x%08h hot_flash_txns=%0d",
             total_shifts, total_latches, bcm_pulse_cnt,
             bcm_widths[0], bcm_widths[1], bcm_widths[2], bcm_widths[3],
             min_clk_cyc, clk_mhz_peak, ghost_errs, proto_errs, bcm_errs,
             pix_ok, got_crc32, exp_crc32, hot_flash_txns);

    all_ok = got_aa && !got_fail && hub_armed && hub_finished &&
             (total_shifts == 512) && (total_latches == 16) && (bcm_pulse_cnt == 16) &&
             (bcm_errs == 0) && (ghost_errs == 0) && (proto_errs == 0) &&
             (pix_ok == 256) && (pix_errs == 0) && (got_crc32 === exp_crc32) &&
             (clk_mhz_peak >= 6.0) && (hot_flash_txns == 0) &&
             (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (all_ok) begin
      $display("RESULT T14_HUB75_BIO11 PASS clk_mhz=48.0 panel=32x8 bcm_bits=4 bcm_ratios=1:2:4:8 clk_mhz_peak=%.1f ghost_errs=%0d pix_ok=%0d/256 frame_crc32=0x%08h hot_flash_txns=%0d cyc=%0d",
               clk_mhz_peak, ghost_errs, pix_ok, got_crc32, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T14_HUB75_BIO11 FAIL got_aa=%b got_fail=%b(0x%02h) armed=%b fin=%b shifts=%0d lat=%0d bcm=%0d bcm_err=%0d ghost=%0d proto=%0d pix=%0d/256 crc=0x%08h/0x%08h clk=%.1f hot_fl=%0d cyc=%0d",
               got_aa, got_fail, fail_b, hub_armed, hub_finished,
               total_shifts, total_latches, bcm_pulse_cnt, bcm_errs, ghost_errs, proto_errs,
               pix_ok, got_crc32, exp_crc32, clk_mhz_peak, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
