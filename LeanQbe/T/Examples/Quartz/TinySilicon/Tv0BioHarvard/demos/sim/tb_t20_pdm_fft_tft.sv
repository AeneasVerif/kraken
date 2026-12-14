`timescale 1ns/1ps
// =============================================================================
// Track 20 Deliverable 2 Testbench: Real-Time PDM Mic -> 32-pt FFT -> 8080 TFT
// Strictly 8-port Tiny Tapeout blackbox interface (Pass-5D RTL & SDF GLS ready!)
//   Clock    : 49.152 MHz (20.345052 ns/cyc, #10.172526 half-period)
//   bootPort : 2'b10 (1-bit SPI Flash on uo_out[0,1,3] & ui_in[0])
//   uio[7:0] : 8080 TFT 8-bit parallel data bus D[7:0] (uio_oe == 8'hFF)
//   uo_out[5]: BIO-9  = TFT_WR#  (active-low 8080 write strobe, latches on rise!)
//   uo_out[6]: BIO-10 = TFT_D/C# (0 = Command, 1 = Data)
//   uo_out[7]: BIO-11 = PDM_CLK  (exact 3.072 MHz = 16 cyc/period, 0 jitter!)
//   ui_in[1] : PDM_DATA (2nd-order Sigma-Delta PDM mic: dual-tone bins 4 & 11!)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0xAA PASS)
// =============================================================================
module tb_t20_pdm_fft_tft;
  localparam real    CLK_HALF_NS = 10.172526; // 49.152 MHz exact
  localparam real    TWO_PI      = 6.283185307179586;
  localparam integer EXP_PDM_CLKS = 2304;     // (4 settle + 32 FFT) * 64 OSR
  integer max_cyc = 250000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10: 1-bit SPI Flash on uo_out[0]=CS#, uo_out[1]=SCK, uo_out[3]=MOSI, ui_in[0]=MISO
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  reg pdm_data_out = 1'b0;

  // Static ui_in[7:6] = 2'b10 across reset; ui_in[1] = PDM_DATA; ui_in[0] = Flash MISO
  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 2'b00, pdm_data_out, fl_sd_out[1]};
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

  // External Pass-5D BIO-9/10/11 pins
  wire       wr_n    = (uo_out[5] === 1'b1);
  wire       dc_n    = (uo_out[6] === 1'b1);
  wire       pdm_clk = (uo_out[7] === 1'b1);
  wire [7:0] d_bus   = uio_out;

  integer cyc        = 0;
  reg     reset_done = 1'b0;
  reg     got_aa     = 1'b0;
  reg     got_fail   = 1'b0;
  reg [7:0] fail_b   = 8'h00;

  // Hot-ROI Flash CS0# monitor (covers BOTH PDM capture AND 8080 TFT GRAM blit!)
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;

  // ===========================================================================
  // Stage 1: Behavioral 2nd-Order Sigma-Delta PDM Microphone @ 3.072 MHz
  //   Dual-tone sine wave at exact FFT bins k=4 (6.0 kHz) & k=11 (16.5 kHz)
  //   Fs = 48.0 kHz, N = 32, OSR = 64 -> 2,048 PDM clks per 32-pt FFT frame!
  // ===========================================================================
  reg     prev_pdm_clk  = 1'b0;
  reg     pdm_active    = 1'b0;
  integer pdm_clk_cnt   = 0;
  integer pdm_last_rise = -1;
  integer pdm_hi_cnt    = 0;
  integer pdm_min_per   = 999999, pdm_max_per = 0;
  integer pdm_min_hi    = 999999, pdm_max_hi  = 0;
  integer pdm_per_errs  = 0;
  real    sd_i1         = 0.0;
  real    sd_i2         = 0.0;
  real    sd_y          = 1.0;

  // ===========================================================================
  // Stage 3: Wire-Level Intel 8080 16x16 RGB332 TFT GRAM Controller Model
  // ===========================================================================
  reg       bus_armed   = 1'b0;
  reg       tft_active  = 1'b0;
  reg       prev_wr_n   = 1'b1;
  reg [7:0] prev_d      = 8'h00;
  reg       prev_dc     = 1'b0;
  reg       wr_low_seen = 1'b0;
  reg [7:0] d_at_fall   = 8'h00;
  reg       dc_at_fall  = 1'b0;
  integer   wr_low_cyc  = 0;
  integer   min_wrl_cyc = 999999;

  reg [7:0] cur_cmd     = 8'h00;
  integer   param_idx   = 0;
  reg [7:0] caset_p [0:3];
  reg [7:0] paset_p [0:3];
  integer   caset_cnt   = 0, paset_cnt = 0, ramwr_cnt = 0;
  integer   pix_cnt     = 0;
  integer   sh_errs     = 0;
  integer   proto_errs  = 0;
  reg [7:0] vram [0:255];

  always @(posedge clk) begin : mon_proc
    integer per;
    real x_sig;
    reg in_hot;
    cyc <= cyc + 1;

    if (rx_v) begin
      $display("[T20-DSP cyc=%0d] UART=0x%02h", cyc, rx_b);
      $fflush;
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail <= 1'b1;
        fail_b   <= rx_b;
      end
    end

    if (!rst_n || !reset_done) begin
      prev_fl_cs_n <= 1'b1;
      prev_pdm_clk <= 1'b0;
      bus_armed    <= 1'b0;
      prev_wr_n    <= 1'b1;
      wr_low_seen  <= 1'b0;
    end else begin
      // Hot-ROI Flash miss monitor (PDM capture OR 8080 TFT GRAM blit!)
      in_hot = (pdm_active && pdm_clk_cnt < EXP_PDM_CLKS) || (tft_active && pix_cnt < 256);
      if (in_hot && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        hot_flash_txns <= hot_flash_txns + 1;
        $display("[FLASH MISS cyc=%0d] CS0# fell during hot ROI (pdm=%b/%0d tft=%b/%0d)!",
                 cyc, pdm_active, pdm_clk_cnt, tft_active, pix_cnt);
        $fflush;
      end
      prev_fl_cs_n <= fl_cs_n;

      // -----------------------------------------------------------------------
      // PDM_CLK Monitor & 2nd-Order Sigma-Delta PDM Microphone Driver
      // -----------------------------------------------------------------------
      if (bus_armed) begin
        if (!prev_pdm_clk && pdm_clk) begin
          pdm_active <= 1'b1;
          if (pdm_last_rise >= 0) begin
            per = cyc - pdm_last_rise;
            if (per < pdm_min_per) pdm_min_per = per;
            if (per > pdm_max_per) pdm_max_per = per;
            if (per != 16) begin
              if (pdm_per_errs < 8)
                $display("[PDM PER ERR cyc=%0d clk_idx=%0d] per=%0d (exp 16)", cyc, pdm_clk_cnt, per);
              pdm_per_errs <= pdm_per_errs + 1;
            end
          end
          pdm_last_rise <= cyc;
          pdm_hi_cnt    <= 1;

          // Advance 2nd-order Sigma-Delta modulator: dual-tone bins k=4 & k=11!
          x_sig = 0.35 * ($sin(TWO_PI * 4.0  * pdm_clk_cnt / 2048.0) +
                          $sin(TWO_PI * 11.0 * pdm_clk_cnt / 2048.0));
          sd_i1 = sd_i1 + (x_sig - sd_y);
          sd_i2 = sd_i2 + (sd_i1 - sd_y);
          sd_y  = (sd_i2 >= 0.0) ? 1.0 : -1.0;
          pdm_data_out <= (sd_y > 0.0) ? 1'b1 : 1'b0;
          pdm_clk_cnt  <= pdm_clk_cnt + 1;

          if (pdm_clk_cnt == 0) begin
            $display("[STAGE 1 PDM cyc=%0d] First 3.072 MHz PDM_CLK rising edge!", cyc);
            $fflush;
          end else if (pdm_clk_cnt == EXP_PDM_CLKS - 1) begin
            $display("[STAGE 1 PDM cyc=%0d] Completed %0d PDM clocks (per=%0d..%0d hi=%0d..%0d)",
                     cyc, EXP_PDM_CLKS, pdm_min_per, pdm_max_per, pdm_min_hi, pdm_max_hi);
            $fflush;
          end
        end else if (prev_pdm_clk && pdm_clk) begin
          pdm_hi_cnt <= pdm_hi_cnt + 1;
        end else if (prev_pdm_clk && !pdm_clk) begin
          if (pdm_hi_cnt < pdm_min_hi) pdm_min_hi = pdm_hi_cnt;
          if (pdm_hi_cnt > pdm_max_hi) pdm_max_hi = pdm_hi_cnt;
          pdm_hi_cnt <= 0;
        end
        prev_pdm_clk <= pdm_clk;
      end

      // -----------------------------------------------------------------------
      // 8080 Parallel TFT Bus Monitor (BIO-9 WR#, BIO-10 D/C#, uio[7:0] D)
      // -----------------------------------------------------------------------
      if (!bus_armed) begin
        if (uio_oe === 8'hFF && wr_n === 1'b1 && pdm_clk === 1'b0) begin
          bus_armed    <= 1'b1;
          prev_wr_n    <= 1'b1;
          prev_d       <= d_bus;
          prev_dc      <= dc_n;
          prev_pdm_clk <= 1'b0;
        end
      end else begin
        if (prev_wr_n && !wr_n) begin
          tft_active <= 1'b1;
          if (uio_oe !== 8'hFF) sh_errs <= sh_errs + 1;
          wr_low_seen <= 1'b1;
          wr_low_cyc  <= 1;
          d_at_fall   <= d_bus;
          dc_at_fall  <= dc_n;
        end else if (!prev_wr_n && !wr_n) begin
          if (d_bus !== d_at_fall || dc_n !== dc_at_fall) sh_errs <= sh_errs + 1;
          wr_low_cyc <= wr_low_cyc + 1;
        end else if (!prev_wr_n && wr_n) begin
          if (uio_oe !== 8'hFF || d_bus !== prev_d || dc_n !== prev_dc || !wr_low_seen)
            sh_errs <= sh_errs + 1;
          if (wr_low_cyc < min_wrl_cyc) min_wrl_cyc = wr_low_cyc;
          wr_low_seen <= 1'b0;

          if (!prev_dc) begin
            cur_cmd   <= prev_d;
            param_idx <= 0;
            if (prev_d == 8'h2A)      caset_cnt <= caset_cnt + 1;
            else if (prev_d == 8'h2B) paset_cnt <= paset_cnt + 1;
            else if (prev_d == 8'h2C) begin
              ramwr_cnt <= ramwr_cnt + 1;
              $display("[STAGE 3 TFT cyc=%0d] RAMWR (0x2C) latched -> blitting 16x16 GRAM!", cyc);
              $fflush;
            end else begin
              proto_errs <= proto_errs + 1;
            end
          end else begin
            if (cur_cmd == 8'h2A) begin
              if (param_idx < 4) caset_p[param_idx] <= prev_d;
              else proto_errs <= proto_errs + 1;
              param_idx <= param_idx + 1;
            end else if (cur_cmd == 8'h2B) begin
              if (param_idx < 4) paset_p[param_idx] <= prev_d;
              else proto_errs <= proto_errs + 1;
              param_idx <= param_idx + 1;
            end else if (cur_cmd == 8'h2C) begin
              if (pix_cnt < 256) vram[pix_cnt] <= prev_d;
              pix_cnt <= pix_cnt + 1;
              if (pix_cnt == 255) begin
                tft_active <= 1'b0;
                $display("[STAGE 3 TFT cyc=%0d] Blitted 256/256 RGB332 pixels (min_wrl=%0d cyc)!",
                         cyc, min_wrl_cyc);
                $fflush;
              end
            end else begin
              proto_errs <= proto_errs + 1;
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
  integer x, y, bar_h [0:15];
  integer top1_bin, top1_h, top2_bin, top2_h, peak_lo_b, peak_hi_b, peak_lo_h, peak_hi_h;
  integer noise_max, vram_color_errs, pdm_jit;
  reg [7:0] exp_col, px;
  reg       seen_on, win_ok, pdm_ok, fft_ok, tft_ok, flash_ok;

  initial begin
    for (x = 0; x < 256; x = x + 1) vram[x] = 8'hFF;
    for (x = 0; x < 4; x = x + 1) begin caset_p[x] = 8'hFF; paset_p[x] = 8'hFF; end

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    if (!$value$plusargs("MAX_CYC=%d", max_cyc)) max_cyc = 250000;
    $readmemh(hex_path, u_flash.mem);

    // Mandatory Pass-5D gated-FF async reset with static ui_in[7:6] = 2'b10!
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1'b1;

    while (!got_aa && !got_fail && cyc < max_cyc) @(posedge clk);
    repeat (16) @(posedge clk);

    // Reconstruct rendered bar heights directly from 8080 TFT 16x16 GRAM!
    vram_color_errs = 0;
    for (x = 0; x < 16; x = x + 1) begin
      bar_h[x] = 0;
      seen_on  = 1'b0;
      for (y = 0; y < 16; y = y + 1) begin
        px = vram[y * 16 + x];
        exp_col = (y < 4) ? 8'hE0 : ((y < 9) ? 8'hFC : 8'h1C);
        if (px == 8'h00) begin
          if (seen_on) vram_color_errs = vram_color_errs + 1; // Hole inside vertical bar!
        end else if (px == exp_col) begin
          seen_on  = 1'b1;
          bar_h[x] = bar_h[x] + 1;
        end else begin
          vram_color_errs = vram_color_errs + 1;
        end
      end
    end

    // Find top-2 tallest rendered bars across all 16 bins + non-DC noise floor
    top1_bin = -1; top1_h = -1;
    top2_bin = -1; top2_h = -1;
    noise_max = 0;
    for (x = 0; x < 16; x = x + 1) begin
      if (bar_h[x] > top1_h) begin
        top2_bin = top1_bin; top2_h = top1_h;
        top1_bin = x;        top1_h = bar_h[x];
      end else if (bar_h[x] > top2_h) begin
        top2_bin = x;        top2_h = bar_h[x];
      end
      if (x > 0 && x != 4 && x != 11) begin
        if (bar_h[x] > noise_max) noise_max = bar_h[x];
      end
    end

    // Order top-2 peak bins in ascending frequency order [bin 4, bin 11]
    if (top1_bin <= top2_bin) begin
      peak_lo_b = top1_bin; peak_lo_h = top1_h;
      peak_hi_b = top2_bin; peak_hi_h = top2_h;
    end else begin
      peak_lo_b = top2_bin; peak_lo_h = top2_h;
      peak_hi_b = top1_bin; peak_hi_h = top1_h;
    end

    $display("======================================================================");
    $display("TRACK 20 DELIVERABLE 2: RENDERED 16x16 TFT GRAM SPECTROGRAM (49.152MHz)");
    $display("======================================================================");
    for (y = 0; y < 16; y = y + 1) begin
      $write("  y=%2d | ", y);
      for (x = 0; x < 16; x = x + 1) begin
        px = vram[y * 16 + x];
        if (px == 8'hE0)      $write("R ");
        else if (px == 8'hFC) $write("Y ");
        else if (px == 8'h1C) $write("G ");
        else if (px == 8'h00) $write(". ");
        else                  $write("? ");
      end
      $write("\n");
    end
    $display("  bin  | 0 1 2 3 4 5 6 7 8 9 A B C D E F");
    $display("  top2_bins=[%0d,%0d] heights=[%0d,%0d] noise_max=%0d color_errs=%0d",
             peak_lo_b, peak_hi_b, peak_lo_h, peak_hi_h, noise_max, vram_color_errs);
    $fflush;

    pdm_jit = (pdm_max_per >= pdm_min_per) ? (pdm_max_per - pdm_min_per) : 999;
    pdm_ok  = (pdm_clk_cnt == EXP_PDM_CLKS) && (pdm_min_per == 16) && (pdm_max_per == 16) &&
              (pdm_min_hi == 8) && (pdm_max_hi == 8) && (pdm_per_errs == 0);
    win_ok  = (caset_cnt == 1) && (paset_cnt == 1) && (ramwr_cnt == 1) &&
              (caset_p[0] == 8'h00) && (caset_p[1] == 8'h00) &&
              (caset_p[2] == 8'h00) && (caset_p[3] == 8'h0F) &&
              (paset_p[0] == 8'h00) && (paset_p[1] == 8'h00) &&
              (paset_p[2] == 8'h00) && (paset_p[3] == 8'h0F);
    tft_ok  = win_ok && (pix_cnt == 256) && (sh_errs == 0) && (proto_errs == 0) &&
              (vram_color_errs == 0);
    fft_ok  = (peak_lo_b == 4) && (peak_hi_b == 11) &&
              (peak_lo_h >= 10) && (peak_hi_h >= 10) && (noise_max <= 3);
    flash_ok = (hot_flash_txns == 0) && (u_flash.txns_03 > 0) &&
               (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (got_aa && !got_fail && pdm_ok && tft_ok && fft_ok && flash_ok) begin
      $display("RESULT T20_PDM_FFT_TFT PASS clk_mhz=49.152 pdm_mhz=3.072 pdm_jit=%0d fft_pts=32 tft_pix=%0d/256 peak_bins=[%0d,%0d] peak_heights=[%0d,%0d] noise_max=%0d hot_flash_txns=%0d cyc=%0d",
               pdm_jit, pix_cnt, peak_lo_b, peak_hi_b, peak_lo_h, peak_hi_h,
               noise_max, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T20_PDM_FFT_TFT FAIL aa=%b fail=%b(0x%02h) pdm_ok=%b(clks=%0d per=%0d..%0d hi=%0d..%0d) tft_ok=%b(pix=%0d sh=%0d pr=%0d ce=%0d) fft_ok=%b(bins=[%0d,%0d] h=[%0d,%0d] n=%0d) fl_ok=%b(hot=%0d) cyc=%0d",
               got_aa, got_fail, fail_b, pdm_ok, pdm_clk_cnt, pdm_min_per, pdm_max_per,
               pdm_min_hi, pdm_max_hi, tft_ok, pix_cnt, sh_errs, proto_errs, vram_color_errs,
               fft_ok, peak_lo_b, peak_hi_b, peak_lo_h, peak_hi_h, noise_max,
               flash_ok, hot_flash_txns, cyc);
    end
    $fflush;
    $finish;
  end
endmodule
