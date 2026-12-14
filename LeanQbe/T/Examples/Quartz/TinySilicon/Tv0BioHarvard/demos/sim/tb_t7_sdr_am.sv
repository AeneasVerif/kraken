`timescale 1ns/1ps
// =============================================================================
// Track 7 Demo 1 Testbench: Direct-RF AM RX (1.500 MHz, Zbb CPOP IQ -> DAC_PWM)
//                           + Direct-RF NCO 2-FSK TX (1.500 / 2.000 MHz)
// Strictly 8-port Tiny Tapeout blackbox interface (RTL & Post-GRT SDF GLS ready!).
//   Clock:    48.0 MHz (20.833333 ns/cyc, off 50/62.5/75 MHz PDN notches)
//   bootPort: 2'b00 (Stock Quad QSPI Flash on uio[7:0], ui_in[7:6] static!)
//   ui_in[0]: 1-bit Direct-RF AM comparator + out-of-band triangle dither (1.500 MHz
//             carrier amplitude-modulated by 3.000 kHz audio sine, phi0 = 0.37 rad)
//   uo_out[0]: Direct-RF 2-FSK NCO TX output (1.500 MHz = '0', 2.000 MHz = '1')
//   uo_out[1]: RX hot-loop active ROI (asserts hot_flash_txns == 0)
//   uo_out[2]: TX hot-loop active ROI (asserts hot_flash_txns == 0)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0x71, 0xA5, 0x3C, 0xAA)
//   uo_out[7]: HW DAC_PWM (DAC_MODE_PWM1 /1 @ 46.875 kHz = 1024 cyc/period)
// =============================================================================
module tb_t7_sdr_am;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz
  localparam real    CLK_PER_NS  = 20.833333;
  localparam real    F_CLK_HZ    = 48000000.0;
  localparam real    F_CAR_HZ    = 1500000.0; // 1.500 MHz AM RF carrier
  localparam real    F_AUD_HZ    = 3000.0;    // 3.000 kHz AM audio modulation tone
  localparam real    F_DITH_HZ   = 3710000.0; // 3.71 MHz out-of-band comparator triangle dither
  localparam real    CAR_PHI0    = 0.37;      // Non-trivial arbitrary RF carrier phase (rad)
  localparam real    TWO_PI      = 6.283185307179586;
  localparam integer MAX_CYC     = 260000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI Flash on uio[7:0]
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Authentic continuous-time 1-bit Direct-RF AM comparator + triangle dither on ui_in[0]
  reg rf_cmp_bit = 1'b0;
  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 3'b000, rf_cmp_bit};
  wire [7:0] uio_in = {
    2'b11,
    fl_sd_oe ? fl_sd_out[3] : uio_out[5],
    fl_sd_oe ? fl_sd_out[2] : uio_out[4],
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : uio_out[2],
    fl_sd_oe ? fl_sd_out[0] : uio_out[1],
    1'b1
  };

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

  // External-pin monitors
  wire rf_tx_pin = uo_out[0];
  wire rx_active = (uo_out[1] === 1'b1);
  wire tx_active = (uo_out[2] === 1'b1);
  wire dac_pin   = (uo_out[7] === 1'b1);

  integer cyc = 0;
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;

  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;
  reg [7:0] uart_log [0:15];
  integer   uart_cnt  = 0;

  // --- Part A: DAC_PWM 1024-cycle period integrator ---
  reg     prev_dac      = 1'b0;
  reg     pwm_locked    = 1'b0;
  integer pwm_bin_cnt   = 0;
  integer pwm_hi_acc    = 0;
  integer pwm_bin_start = 0;
  integer pwm_periods   = 0;
  integer pwm_duty [0:127];
  integer pwm_tmid [0:127];

  // --- Part B: 2-FSK RF TX edge-time logger ---
  reg     prev_tx_act   = 1'b0;
  reg     prev_rf_tx    = 1'b0;
  integer tx_start_cyc  = -1;
  integer tx_end_cyc    = -1;
  integer tx_pa_hi_cyc  = 0;
  integer tx_pa_tot_cyc = 0;
  integer rf_rise_cyc [0:4095];
  integer rf_rise_cnt   = 0;

  // Continuous-time RF AM comparator + out-of-band triangle dither generator
  always @(posedge clk) begin : gen_rf_and_mon
    real t_s, amp, rf_v, ph_d, dith_v;
    cyc <= cyc + 1;

    if (!rst_n) begin
      rf_cmp_bit   <= 1'b0;
      prev_fl_cs_n <= 1'b1;
      prev_dac     <= 1'b0;
      prev_tx_act  <= 1'b0;
      prev_rf_tx   <= 1'b0;
    end else begin
      // 1. Update authentic 1.500 MHz AM RF + 3.71 MHz triangle-dithered comparator on ui_in[0]
      t_s    = cyc / F_CLK_HZ;
      amp    = 0.45 * (1.0 + 0.85 * $sin(TWO_PI * F_AUD_HZ * t_s));
      rf_v   = amp * $cos(TWO_PI * F_CAR_HZ * t_s + CAR_PHI0);
      ph_d   = (t_s * F_DITH_HZ) - $floor(t_s * F_DITH_HZ);
      dith_v = (ph_d < 0.5) ? (4.0 * ph_d - 1.0) : (3.0 - 4.0 * ph_d);
      rf_cmp_bit <= ((rf_v + dith_v) >= 0.0) ? 1'b1 : 1'b0;

      // 2. Hard Flash CS0# counter during hot RX/TX ROIs
      if (rx_active || tx_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 3. Part A: Integrate DAC_PWM uo_out[7] over exact 1024-cycle periods while rx_active
      if (rx_active) begin
        if (!pwm_locked) begin
          // Lock to first PWM rising edge (exact start of first live audio PWM period!)
          if (!prev_dac && dac_pin) begin
            pwm_locked    <= 1'b1;
            pwm_bin_start <= cyc;
            pwm_bin_cnt   <= 1;
            pwm_hi_acc    <= 1;
          end
        end else begin
          if (pwm_bin_cnt == 1024) begin
            if (pwm_periods < 128) begin
              pwm_duty[pwm_periods] <= pwm_hi_acc;
              pwm_tmid[pwm_periods] <= pwm_bin_start + 512;
              pwm_periods           <= pwm_periods + 1;
            end
            pwm_bin_start <= cyc;
            pwm_bin_cnt   <= 1;
            pwm_hi_acc    <= dac_pin ? 1 : 0;
          end else begin
            pwm_bin_cnt <= pwm_bin_cnt + 1;
            if (dac_pin) pwm_hi_acc <= pwm_hi_acc + 1;
          end
        end
      end else begin
        pwm_locked <= 1'b0;
      end
      prev_dac <= dac_pin;

      // 4. Part B: Capture RF rising edges & PA envelope while tx_active
      if (!prev_tx_act && tx_active) begin
        tx_start_cyc <= cyc;
      end
      if (prev_tx_act && !tx_active) begin
        tx_end_cyc <= cyc;
      end
      if (tx_active) begin
        tx_pa_tot_cyc <= tx_pa_tot_cyc + 1;
        if (dac_pin) tx_pa_hi_cyc <= tx_pa_hi_cyc + 1;
        if (!prev_rf_tx && (rf_tx_pin === 1'b1)) begin
          if (rf_rise_cnt < 4096) begin
            rf_rise_cyc[rf_rise_cnt] <= cyc;
            rf_rise_cnt              <= rf_rise_cnt + 1;
          end
        end
      end
      prev_tx_act <= tx_active;
      prev_rf_tx  <= (rf_tx_pin === 1'b1);
    end

    if (rx_v) begin
      $display("[T7-AM cyc=%0d] UART=0x%02h", cyc, rx_b);
      if (uart_cnt < 16) begin
        uart_log[uart_cnt] <= rx_b;
        uart_cnt           <= uart_cnt + 1;
      end
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail  <= 1'b1;
        fail_code <= rx_b;
      end
    end
  end

  reg [8*512-1:0] hex_path;

  // Post-run analysis variables
  integer k, s, r, f_idx;
  integer min_duty, max_duty;
  real    ref_val [0:127];
  real    mx, my, num, dx2, dy2, rx_corr;
  real    dft_re, dft_im, sig_pow, tot_pow, snr_db;
  real    c_arr [0:127], s_arr [0:127];
  real    mc, ms, cc, ss, cs, cy, sy, det, fit_a, fit_b, err_k, noise_pow;
  real    scan_f, best_f, best_p, cur_p, re_s, im_s;
  real    sym_len, w_lo, w_hi;
  integer first_r, last_r, n_r;
  real    f_sym, sum_f0, sum_f1, tx_f0_mhz, tx_f1_mhz, max_ferr_pct, ferr;
  integer cnt_f0, cnt_f1;
  reg [15:0] tx_decoded;
  real    pa_duty;
  integer rx_ok, tx_ok, uart_ok, flash_ok;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (ui_in[7:6] static 2'b00 across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    // =========================================================================
    // Analyze Part A: Demodulated AM Audio Waveform on uo_out[7] (DAC_PWM1)
    // =========================================================================
    min_duty = 9999; max_duty = -1;
    mx = 0.0; my = 0.0;
    for (k = 0; k < pwm_periods; k = k + 1) begin
      if (pwm_duty[k] < min_duty) min_duty = pwm_duty[k];
      if (pwm_duty[k] > max_duty) max_duty = pwm_duty[k];
      // Causal 1-frame (1024-cyc) demodulation pipeline delay + 2-FF uiSync2
      ref_val[k] = 0.45 * (1.0 + 0.85 * $sin(TWO_PI * F_AUD_HZ * ((pwm_tmid[k] - 1024.0) / F_CLK_HZ)));
      mx = mx + ref_val[k];
      my = my + pwm_duty[k];
    end
    if (pwm_periods > 0) begin
      mx = mx / pwm_periods;
      my = my / pwm_periods;
    end
    num = 0.0; dx2 = 0.0; dy2 = 0.0;
    for (k = 0; k < pwm_periods; k = k + 1) begin
      num = num + (ref_val[k] - mx) * (pwm_duty[k] - my);
      dx2 = dx2 + (ref_val[k] - mx) * (ref_val[k] - mx);
      dy2 = dy2 + (pwm_duty[k] - my) * (pwm_duty[k] - my);
    end
    rx_corr = (dx2 > 0.0 && dy2 > 0.0) ? (num / $sqrt(dx2 * dy2)) : 0.0;

    // Measure exact phase-invariant audio tone SNR at 3.000 kHz via centered 2-parameter OLS
    // (unbiased on non-integer-cycle windows such as 80 PWM periods = 5.12 sine cycles!)
    mc = 0.0; ms = 0.0;
    for (k = 0; k < pwm_periods; k = k + 1) begin
      c_arr[k] = $cos(TWO_PI * F_AUD_HZ * ((pwm_tmid[k] - 1024.0) / F_CLK_HZ));
      s_arr[k] = $sin(TWO_PI * F_AUD_HZ * ((pwm_tmid[k] - 1024.0) / F_CLK_HZ));
      mc = mc + c_arr[k];
      ms = ms + s_arr[k];
    end
    if (pwm_periods > 0) begin
      mc = mc / pwm_periods;
      ms = ms / pwm_periods;
    end
    cc = 0.0; ss = 0.0; cs = 0.0; cy = 0.0; sy = 0.0; tot_pow = 0.0;
    for (k = 0; k < pwm_periods; k = k + 1) begin
      c_arr[k] = c_arr[k] - mc;
      s_arr[k] = s_arr[k] - ms;
      cc = cc + c_arr[k] * c_arr[k];
      ss = ss + s_arr[k] * s_arr[k];
      cs = cs + c_arr[k] * s_arr[k];
      cy = cy + c_arr[k] * (pwm_duty[k] - my);
      sy = sy + s_arr[k] * (pwm_duty[k] - my);
      tot_pow = tot_pow + (pwm_duty[k] - my) * (pwm_duty[k] - my);
    end
    det = cc * ss - cs * cs;
    fit_a = (det > 1e-12) ? ((ss * cy - cs * sy) / det) : 0.0;
    fit_b = (det > 1e-12) ? ((cc * sy - cs * cy) / det) : 0.0;
    sig_pow = 0.0; noise_pow = 0.0;
    for (k = 0; k < pwm_periods; k = k + 1) begin
      err_k = (pwm_duty[k] - my) - (fit_a * c_arr[k] + fit_b * s_arr[k]);
      noise_pow = noise_pow + err_k * err_k;
      sig_pow   = sig_pow + (fit_a * c_arr[k] + fit_b * s_arr[k]) * (fit_a * c_arr[k] + fit_b * s_arr[k]);
    end
    snr_db = (noise_pow > 1e-12 && sig_pow > 0.0) ? (10.0 * $log10(sig_pow / noise_pow)) : 0.0;

    best_f = 0.0; best_p = -1.0;
    for (f_idx = 20; f_idx <= 240; f_idx = f_idx + 1) begin
      scan_f = f_idx * 25.0; // 500 Hz .. 6000 Hz in 25 Hz steps
      re_s = 0.0; im_s = 0.0;
      for (k = 0; k < pwm_periods; k = k + 1) begin
        re_s = re_s + (pwm_duty[k] - my) * $cos(TWO_PI * scan_f * (pwm_tmid[k] / F_CLK_HZ));
        im_s = im_s + (pwm_duty[k] - my) * $sin(TWO_PI * scan_f * (pwm_tmid[k] / F_CLK_HZ));
      end
      cur_p = re_s*re_s + im_s*im_s;
      if (cur_p > best_p) begin
        best_p = cur_p;
        best_f = scan_f;
      end
    end

    $display("[PART A AM-RX] pwm_periods=%0d duty=[%0d..%0d]/1024 rx_corr=%.4f peak_hz=%.1f (exp=3000.0) snr_db=%.2f",
             pwm_periods, min_duty, max_duty, rx_corr, best_f, snr_db);

    // =========================================================================
    // Analyze Part B: Direct-RF NCO 2-FSK TX on uo_out[0] (+ PA env uo_out[7])
    // =========================================================================
    tx_decoded   = 16'h0000;
    sum_f0       = 0.0; cnt_f0 = 0;
    sum_f1       = 0.0; cnt_f1 = 0;
    max_ferr_pct = 0.0;
    pa_duty      = (tx_pa_tot_cyc > 0) ? (100.0 * tx_pa_hi_cyc / tx_pa_tot_cyc) : 0.0;

    if (tx_start_cyc > 0 && tx_end_cyc > tx_start_cyc) begin
      sym_len = (tx_end_cyc - tx_start_cyc) / 16.0;
      for (s = 0; s < 16; s = s + 1) begin
        // Measure strictly inside [10%..90%] of symbol s to avoid boundary edges
        w_lo = tx_start_cyc + (s + 0.10) * sym_len;
        w_hi = tx_start_cyc + (s + 0.90) * sym_len;
        first_r = -1; last_r = -1; n_r = 0;
        for (r = 0; r < rf_rise_cnt; r = r + 1) begin
          if (rf_rise_cyc[r] >= w_lo && rf_rise_cyc[r] <= w_hi) begin
            if (first_r < 0) first_r = rf_rise_cyc[r];
            last_r = rf_rise_cyc[r];
            n_r    = n_r + 1;
          end
        end
        f_sym = (n_r >= 2 && last_r > first_r) ? ((n_r - 1) * 48.0 / (last_r - first_r)) : 0.0;
        if (f_sym > 1.75) begin
          tx_decoded[15 - s] = 1'b1;
          sum_f1 = sum_f1 + f_sym;
          cnt_f1 = cnt_f1 + 1;
          ferr   = ((f_sym - 2.000) >= 0.0 ? (f_sym - 2.000) : (2.000 - f_sym)) / 2.000 * 100.0;
        end else begin
          tx_decoded[15 - s] = 1'b0;
          sum_f0 = sum_f0 + f_sym;
          cnt_f0 = cnt_f0 + 1;
          ferr   = ((f_sym - 1.500) >= 0.0 ? (f_sym - 1.500) : (1.500 - f_sym)) / 1.500 * 100.0;
        end
        if (ferr > max_ferr_pct) max_ferr_pct = ferr;
        $display("[PART B FSK-SYM %2d] rises=%2d freq=%.4f MHz -> bit=%b (err=%.3f%%)",
                 s, n_r, f_sym, tx_decoded[15 - s], ferr);
      end
    end
    tx_f0_mhz = (cnt_f0 > 0) ? (sum_f0 / cnt_f0) : 0.0;
    tx_f1_mhz = (cnt_f1 > 0) ? (sum_f1 / cnt_f1) : 0.0;
    $display("[PART B FSK-TX] burst_cyc=%0d (%.1f cyc/sym) rises=%0d f0=%.4f MHz f1=%.4f MHz max_err=%.3f%% decoded=0x%04h pa_pwm=%.1f%%",
             (tx_end_cyc - tx_start_cyc), sym_len, rf_rise_cnt, tx_f0_mhz, tx_f1_mhz,
             max_ferr_pct, tx_decoded, pa_duty);

    // =========================================================================
    // Final Gate Checks
    // =========================================================================
    rx_ok    = (pwm_periods >= 75) && (rx_corr >= 0.90) && (best_f >= 2850.0 && best_f <= 3150.0) &&
               (snr_db >= 10.0) && ((max_duty - min_duty) >= 400);
    tx_ok    = (tx_decoded === 16'hA53C) && (cnt_f0 == 8) && (cnt_f1 == 8) &&
               (max_ferr_pct < 2.0) && (pa_duty >= 70.0 && pa_duty <= 80.0);
    uart_ok  = got_aa && !got_fail && (uart_cnt == 4) &&
               (uart_log[0] == 8'h71) && (uart_log[1] == 8'hA5) &&
               (uart_log[2] == 8'h3C) && (uart_log[3] == 8'hAA);
    flash_ok = (hot_flash_txns == 0) && (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (rx_ok && tx_ok && uart_ok && flash_ok) begin
      $display("RESULT T7_SDR_AM PASS clk_mhz=48.0 rx_carrier_mhz=1.500 rx_corr=%.4f rx_pwm_periods=%0d tx_f0_mhz=%.4f tx_f1_mhz=%.4f tx_decoded=0x%04h hot_flash_txns=%0d cyc=%0d",
               rx_corr, pwm_periods, tx_f0_mhz, tx_f1_mhz, tx_decoded, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T7_SDR_AM FAIL rx_ok=%0d tx_ok=%0d uart_ok=%0d flash_ok=%0d got_aa=%b fail=0x%02h rx_corr=%.4f pwm_per=%0d peak_hz=%.1f snr=%.2f tx_dec=0x%04h max_ferr=%.3f%% hot_fl=%0d fl_err=%0d/%0d cyc=%0d",
               rx_ok, tx_ok, uart_ok, flash_ok, got_aa, fail_code, rx_corr, pwm_periods,
               best_f, snr_db, tx_decoded, max_ferr_pct, hot_flash_txns,
               u_flash.err_illegal_cmd, u_flash.err_r1_mode, cyc);
    end
    $finish;
  end
endmodule
