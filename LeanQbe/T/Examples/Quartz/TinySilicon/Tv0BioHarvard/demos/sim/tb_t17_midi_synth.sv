`timescale 1ns/1ps
// =============================================================================
// Track 17 Deliverable 1 Testbench: Real-Time 4-Voice Polyphonic MIDI Synth
// Strictly 8-port Tiny Tapeout blackbox interface (Pass-5D RTL & SDF GLS ready!)
//   Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort : 2'b00 (Stock TT QSPI Flash PMOD on uio[5:0], ui_in[7:0] = 8'h00!)
//   uio[6]   : MIDI RX (8N1 via Pass-5D B uio[6] + D1 edgeSrcUio=1, 0 jumpers!)
//   uo_out[0]: Active chord synthesis hot-loop ROI (asserts hot_flash_txns == 0)
//   uo_out[1]: Release / post-Note-Off silence ROI (asserts hot_flash_txns == 0)
//   uo_out[2]: MIDI RX burst hot-loop ROI          (asserts hot_flash_txns == 0)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> sync 0x11/0x12, telemetry, 0xAA)
//   uo_out[7]: HW DAC_PWM (DAC_MODE_PWM1 /1 @ 46.875 kHz = 1024 cyc/period)
// =============================================================================
module tb_t17_midi_synth;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz exact
  localparam real    F_CLK_HZ    = 48000000.0;
  localparam real    FS_HZ       = 46875.0;   // 48.0 MHz / 1024
  localparam real    TWO_PI      = 6.283185307179586;
  localparam integer MAX_CYC     = 450000;

  // Expected C6 / E6 / G6 fundamentals at SYNTH_OCTAVE_SHIFT=2
  localparam real    EXP_F0_HZ   = 1046.5023;
  localparam real    EXP_F1_HZ   = 1318.5102;
  localparam real    EXP_F2_HZ   = 1567.9817;

  integer midi_baud_div = 96; // Default fast 500 kbps sim override (real = 1536)

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI Flash on uio[5:0]; ZERO ui_in jumpers!
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // External MIDI TX line driven onto uio_in[6] (idle HIGH = 1'b1)
  reg        midi_tx_pin = 1'b1;

  // Strictly static bootPort = 2'b00 AND ui_in[5:0] = 6'b000000 (ZERO jumpers!)
  wire [7:0] ui_in  = 8'h00;
  wire [7:0] uio_in = {
    1'b1,
    midi_tx_pin,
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

  // External-pin ROI & DAC monitors
  wire chord_active = (uo_out[0] === 1'b1);
  wire sil_active   = (uo_out[1] === 1'b1);
  wire midi_active  = (uo_out[2] === 1'b1);
  wire dac_pin      = (uo_out[7] === 1'b1);

  integer cyc = 0;
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;

  reg       got_aa      = 1'b0;
  reg       got_fail    = 1'b0;
  reg [7:0] fail_code   = 8'h00;
  reg       trig_noteon = 1'b0;
  reg       trig_noteoff= 1'b0;
  reg [7:0] uart_log [0:15];
  integer   uart_cnt    = 0;

  // --- Phase 1 Active Chord PWM Period Integrator ---
  reg     prev_dac    = 1'b0;
  reg     ch_locked   = 1'b0;
  integer ch_bin_cnt  = 0;
  integer ch_hi_acc   = 0;
  integer ch_periods  = 0;
  integer ch_duty [0:319];

  // --- Phase 2 Release + Silence PWM Period Integrator ---
  reg     sil_locked  = 1'b0;
  integer sil_bin_cnt = 0;
  integer sil_hi_acc  = 0;
  integer sil_periods = 0;
  integer sil_duty [0:63];

  // MIDI 8N1 transmitter task on uio[6]
  task send_midi_byte(input [7:0] b);
    integer bi;
    begin
      midi_tx_pin = 1'b0; // Start bit
      repeat (midi_baud_div) @(posedge clk);
      for (bi = 0; bi < 8; bi = bi + 1) begin
        midi_tx_pin = b[bi];
        repeat (midi_baud_div) @(posedge clk);
      end
      midi_tx_pin = 1'b1; // Stop bit
      repeat (midi_baud_div) @(posedge clk);
    end
  endtask

  // MIDI stimulus driver triggered by DUT sync bytes (0x11 = Note-On, 0x12 = Note-Off)
  initial begin : midi_driver
    midi_tx_pin = 1'b1;
    // Wait for Phase 1 ready marker (0x11)
    @(posedge trig_noteon);
    repeat (24) @(posedge clk);
    // 4 MIDI Note-On messages (3 bytes each = 12 bytes):
    //   1) 0x90 0x3C 0x7F -> Voice 0 Pulse (C)
    //   2) 0x90 0x40 0x7F -> Voice 1 Pulse (E)
    //   3) 0x90 0x43 0x7F -> Voice 2 Triangle (G)
    //   4) 0x99 0x24 0x60 -> Voice 3 Ch10 LFSR Noise Percussion
    $display("[MIDI-TX cyc=%0d] Sending 4 Note-On messages (12 bytes @ div=%0d)", cyc, midi_baud_div);
    send_midi_byte(8'h90); send_midi_byte(8'h3C); send_midi_byte(8'h7F);
    send_midi_byte(8'h90); send_midi_byte(8'h40); send_midi_byte(8'h7F);
    send_midi_byte(8'h90); send_midi_byte(8'h43); send_midi_byte(8'h7F);
    send_midi_byte(8'h99); send_midi_byte(8'h24); send_midi_byte(8'h60);

    // Wait for Phase 2 ready marker (0x12)
    @(posedge trig_noteoff);
    repeat (24) @(posedge clk);
    // Message 5: Authentic MIDI 1.0 Running-Status Note-Off burst (7 bytes -> 3 voices off!)
    $display("[MIDI-TX cyc=%0d] Sending Running-Status Note-Off burst (0x80 3C 00 40 00 43 00)", cyc);
    send_midi_byte(8'h80);
    send_midi_byte(8'h3C); send_midi_byte(8'h00);
    send_midi_byte(8'h40); send_midi_byte(8'h00);
    send_midi_byte(8'h43); send_midi_byte(8'h00);
  end

  always @(posedge clk) begin : mon_loop
    cyc <= cyc + 1;

    if (!rst_n) begin
      prev_fl_cs_n <= 1'b1;
      prev_dac     <= 1'b0;
      ch_locked    <= 1'b0;
      sil_locked   <= 1'b0;
    end else begin
      // 1. Hard Flash CS0# counter during hot ROIs (MUST be 0!)
      if (chord_active || sil_active || midi_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[FLASH MISS cyc=%0d] CS0# fell during hot ROI (ch=%b sil=%b midi=%b)",
                   cyc, chord_active, sil_active, midi_active);
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 2. Phase 1: Integrate 1024-cycle PWM duty while chord_active
      if (chord_active) begin
        if (!ch_locked) begin
          if (!prev_dac && dac_pin) begin
            ch_locked  <= 1'b1;
            ch_bin_cnt <= 1;
            ch_hi_acc  <= 1;
          end
        end else begin
          if (ch_bin_cnt == 1024) begin
            if (ch_periods < 320) begin
              ch_duty[ch_periods] <= ch_hi_acc;
              ch_periods          <= ch_periods + 1;
            end
            ch_bin_cnt <= 1;
            ch_hi_acc  <= dac_pin ? 1 : 0;
          end else begin
            ch_bin_cnt <= ch_bin_cnt + 1;
            if (dac_pin) ch_hi_acc <= ch_hi_acc + 1;
          end
        end
      end else begin
        ch_locked <= 1'b0;
      end

      // 3. Phase 2: Integrate 1024-cycle PWM duty while sil_active
      if (sil_active) begin
        if (!sil_locked) begin
          if (!prev_dac && dac_pin) begin
            sil_locked  <= 1'b1;
            sil_bin_cnt <= 1;
            sil_hi_acc  <= 1;
          end
        end else begin
          if (sil_bin_cnt == 1024) begin
            if (sil_periods < 64) begin
              sil_duty[sil_periods] <= sil_hi_acc;
              sil_periods           <= sil_periods + 1;
            end
            sil_bin_cnt <= 1;
            sil_hi_acc  <= dac_pin ? 1 : 0;
          end else begin
            sil_bin_cnt <= sil_bin_cnt + 1;
            if (dac_pin) sil_hi_acc <= sil_hi_acc + 1;
          end
        end
      end else begin
        sil_locked <= 1'b0;
      end
      prev_dac <= dac_pin;
    end

    if (rx_v) begin
      $display("[T17-MIDI cyc=%0d] UART=0x%02h", cyc, rx_b);
      if (uart_cnt < 16) begin
        uart_log[uart_cnt] <= rx_b;
        uart_cnt           <= uart_cnt + 1;
      end
      if (rx_b == 8'h11)      trig_noteon  <= 1'b1;
      else if (rx_b == 8'h12) trig_noteoff <= 1'b1;
      else if (rx_b == 8'hAA) got_aa       <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail  <= 1'b1;
        fail_code <= rx_b;
      end
    end
  end

  // =========================================================================
  // Post-Run Spectral DFT Analyzer, LFSR Percussion Burst Check & Silence Check
  // =========================================================================
  localparam integer N_BINS = 581; // 200 Hz .. 6000 Hz in 10 Hz steps

  reg [8*512-1:0] hex_path;
  integer k, b, i, j, gap, n_eval;
  integer min_d, max_d;
  real    mean_d, freq_hz, re_s, im_s;
  real    spec_f [0:N_BINS-1];
  real    spec_p [0:N_BINS-1];
  real    sort_p [0:N_BINS-1];
  real    tmp_r, med_p;

  // Top-3 distinct global spectral peaks
  real    pk_f [0:2];
  real    pk_p [0:2];
  real    pk_db[0:2];
  real    best_p, best_f, df_chk;
  integer pk_idx, cand_ok;

  // LFSR percussion HF energy (5.5 kHz .. 20 kHz) early vs late
  real    mu_e, mu_l, hf_early, hf_late, hf_ratio;
  integer f_hf;

  // Silence check
  integer sil_min, sil_max, sil_tail_cnt, sil_ok;
  integer peaks_ok, perc_ok, uart_ok, flash_ok, frames_ok;
  real    err0, err1, err2;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    if (!$value$plusargs("MIDI_BAUD_DIV=%d", midi_baud_div)) midi_baud_div = 96;
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (ui_in[7:6] = 2'b00 static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    // 1. Active Chord DFT across first 256 PWM frames
    n_eval = (ch_periods >= 256) ? 256 : ch_periods;
    min_d = 9999; max_d = -1; mean_d = 0.0;
    for (k = 0; k < n_eval; k = k + 1) begin
      if (ch_duty[k] < min_d) min_d = ch_duty[k];
      if (ch_duty[k] > max_d) max_d = ch_duty[k];
      mean_d = mean_d + ch_duty[k];
    end
    if (n_eval > 0) mean_d = mean_d / n_eval;

    for (b = 0; b < N_BINS; b = b + 1) begin
      freq_hz = 200.0 + b * 10.0;
      re_s = 0.0; im_s = 0.0;
      for (k = 0; k < n_eval; k = k + 1) begin
        re_s = re_s + (ch_duty[k] - mean_d) * $cos(TWO_PI * freq_hz * k / FS_HZ);
        im_s = im_s + (ch_duty[k] - mean_d) * $sin(TWO_PI * freq_hz * k / FS_HZ);
      end
      spec_f[b] = freq_hz;
      spec_p[b] = re_s * re_s + im_s * im_s;
      sort_p[b] = spec_p[b];
    end

    // Shell sort sort_p to compute exact median noise floor
    gap = N_BINS / 2;
    while (gap > 0) begin
      for (i = gap; i < N_BINS; i = i + 1) begin
        tmp_r = sort_p[i];
        j = i;
        while (j >= gap && sort_p[j - gap] > tmp_r) begin
          sort_p[j] = sort_p[j - gap];
          j = j - gap;
        end
        sort_p[j] = tmp_r;
      end
      gap = gap / 2;
    end
    med_p = sort_p[N_BINS / 2];
    if (med_p < 1e-9) med_p = 1e-9;

    // Extract global top-3 distinct local-maxima peaks (>= 120 Hz apart) in [200..6000 Hz]
    for (pk_idx = 0; pk_idx < 3; pk_idx = pk_idx + 1) begin
      best_p = -1.0; best_f = 0.0;
      for (b = 1; b < N_BINS - 1; b = b + 1) begin
        if (spec_p[b] > spec_p[b - 1] && spec_p[b] >= spec_p[b + 1]) begin
          cand_ok = 1;
          for (i = 0; i < pk_idx; i = i + 1) begin
            df_chk = spec_f[b] - pk_f[i];
            if (df_chk < 0.0) df_chk = -df_chk;
            if (df_chk < 120.0) cand_ok = 0;
          end
          if (cand_ok && spec_p[b] > best_p) begin
            best_p = spec_p[b];
            best_f = spec_f[b];
          end
        end
      end
      pk_f[pk_idx] = best_f;
      pk_p[pk_idx] = best_p;
    end

    // Sort top-3 peaks ascending by frequency
    for (i = 0; i < 3; i = i + 1) begin
      for (j = i + 1; j < 3; j = j + 1) begin
        if (pk_f[j] < pk_f[i]) begin
          tmp_r = pk_f[i]; pk_f[i] = pk_f[j]; pk_f[j] = tmp_r;
          tmp_r = pk_p[i]; pk_p[i] = pk_p[j]; pk_p[j] = tmp_r;
        end
      end
    end
    for (i = 0; i < 3; i = i + 1) begin
      pk_db[i] = (pk_p[i] > 0.0) ? (10.0 * $log10(pk_p[i] / med_p)) : 0.0;
    end

    err0 = ((pk_f[0] >= EXP_F0_HZ) ? (pk_f[0] - EXP_F0_HZ) : (EXP_F0_HZ - pk_f[0])) / EXP_F0_HZ;
    err1 = ((pk_f[1] >= EXP_F1_HZ) ? (pk_f[1] - EXP_F1_HZ) : (EXP_F1_HZ - pk_f[1])) / EXP_F1_HZ;
    err2 = ((pk_f[2] >= EXP_F2_HZ) ? (pk_f[2] - EXP_F2_HZ) : (EXP_F2_HZ - pk_f[2])) / EXP_F2_HZ;

    // 2. Verify initial LFSR percussion energy burst (frames 0..39) vs decayed tail (128..255)
    mu_e = 0.0; mu_l = 0.0; hf_early = 0.0; hf_late = 0.0;
    if (n_eval >= 256) begin
      for (k = 0; k < 40; k = k + 1) mu_e = mu_e + ch_duty[k];
      mu_e = mu_e / 40.0;
      for (k = 128; k < 256; k = k + 1) mu_l = mu_l + ch_duty[k];
      mu_l = mu_l / 128.0;
      for (f_hf = 5500; f_hf <= 20000; f_hf = f_hf + 500) begin
        re_s = 0.0; im_s = 0.0;
        for (k = 0; k < 40; k = k + 1) begin
          re_s = re_s + (ch_duty[k] - mu_e) * $cos(TWO_PI * f_hf * k / FS_HZ);
          im_s = im_s + (ch_duty[k] - mu_e) * $sin(TWO_PI * f_hf * k / FS_HZ);
        end
        hf_early = hf_early + (re_s * re_s + im_s * im_s) / (40.0 * 40.0);
        re_s = 0.0; im_s = 0.0;
        for (k = 128; k < 256; k = k + 1) begin
          re_s = re_s + (ch_duty[k] - mu_l) * $cos(TWO_PI * f_hf * k / FS_HZ);
          im_s = im_s + (ch_duty[k] - mu_l) * $sin(TWO_PI * f_hf * k / FS_HZ);
        end
        hf_late = hf_late + (re_s * re_s + im_s * im_s) / (128.0 * 128.0);
      end
    end
    hf_ratio = (hf_late > 1e-9) ? (hf_early / hf_late) : 0.0;

    // 3. Verify Post-Note-Off Release & Mid-Rail DC Silence (duty == 512 +/- 4 on tail >= 20 frames)
    sil_min = 9999; sil_max = -1; sil_tail_cnt = 0;
    for (k = 20; k < sil_periods; k = k + 1) begin
      if (sil_duty[k] < sil_min) sil_min = sil_duty[k];
      if (sil_duty[k] > sil_max) sil_max = sil_duty[k];
      sil_tail_cnt = sil_tail_cnt + 1;
    end
    sil_ok = (sil_tail_cnt >= 20) && (sil_min >= 508) && (sil_max <= 516);

    $display("[DFT CHORD] frames=%0d duty=[%0d..%0d] peaks=[%.1f(+%.1fdB), %.1f(+%.1fdB), %.1f(+%.1fdB)]",
             ch_periods, min_d, max_d, pk_f[0], pk_db[0], pk_f[1], pk_db[1], pk_f[2], pk_db[2]);
    $display("[LFSR PERC] hf_early=%.1f hf_late=%.1f ratio=%.2fx | [SILENCE] frames=%0d tail=%0d duty=[%0d..%0d] ok=%0d",
             hf_early, hf_late, hf_ratio, sil_periods, sil_tail_cnt, sil_min, sil_max, sil_ok);

    // 4. Final Gate Checks
    frames_ok = (ch_periods >= 256);
    peaks_ok  = (err0 <= 0.03) && (err1 <= 0.03) && (err2 <= 0.03) &&
                (pk_db[0] >= 10.0) && (pk_db[1] >= 10.0) && (pk_db[2] >= 10.0);
    perc_ok   = (hf_ratio >= 3.0);
    uart_ok   = got_aa && !got_fail && (uart_cnt == 6) &&
                (uart_log[0] == 8'h11) && (uart_log[1] == 8'h12) &&
                (uart_log[2] == 8'h51) && (uart_log[3] == 8'h05) &&
                (uart_log[4] == 8'h04) && (uart_log[5] == 8'hAA);
    flash_ok  = (hot_flash_txns == 0) && (u_flash.txns_eb > 0) &&
                (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (frames_ok && peaks_ok && perc_ok && sil_ok && uart_ok && flash_ok) begin
      $display("RESULT T17_MIDI_SYNTH PASS clk_mhz=48.0 boot_port=00 qspi_eb=%0d midi_msgs=5 voices=4 pwm_frames=%0d peaks_hz=[%.1f,%.1f,%.1f] silence_ok=%0d hot_flash_txns=%0d cyc=%0d",
               u_flash.txns_eb, ch_periods, pk_f[0], pk_f[1], pk_f[2], sil_ok, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T17_MIDI_SYNTH FAIL frames_ok=%0d peaks_ok=%0d perc_ok=%0d sil_ok=%0d uart_ok=%0d flash_ok=%0d got_aa=%b fail=0x%02h qspi_eb=%0d ch_per=%0d peaks=[%.1f,%.1f,%.1f] db=[%.1f,%.1f,%.1f] hf_rat=%.2f sil=[%0d..%0d] hot_fl=%0d cyc=%0d",
               frames_ok, peaks_ok, perc_ok, sil_ok, uart_ok, flash_ok, got_aa, fail_code,
               u_flash.txns_eb, ch_periods, pk_f[0], pk_f[1], pk_f[2],
               pk_db[0], pk_db[1], pk_db[2], hf_ratio, sil_min, sil_max, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
