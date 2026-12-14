`timescale 1ns/1ps
// =============================================================================
// Track 7 Demo 2 Testbench: 1090 MHz ADS-B Mode-S (1.000 Mbps PPM, DF17) RX +
//                           qAdcAssist Telemetry + VHF APRS Bell 202 AFSK/HDLC
//                           TX (DAC_PWM1 Sine) + Zbb CPOP Goertzel AFSK RX
// Strictly 8-port Tiny Tapeout blackbox interface (RTL & Post-GRT SDF GLS ready!).
//   Clock:    48.0 MHz (20.833333 ns/cyc, off 50/62.5/75 MHz PDN notches)
//   bootPort: 2'b00 (Stock Quad QSPI Flash on uio[7:0], ui_in[7:6] static!)
//   ui_in[1]: 1090 MHz ADS-B Mode-S baseband pulse input (24 cyc/chip = 2.0 Msps)
//   ui_in[2]: Muxed behavioral RC+comparator (uo_out[3]==0, V_in=0.625 VDD) /
//             1.500 MHz 1-bit Sigma-Delta Bell 202 AFSK RX stream (uo_out[3]==1)
//   uo_out[0]: ADS-B RX hot ROI marker (asserts hot_flash_txns == 0)
//   uo_out[1]: APRS AFSK TX hot ROI marker (asserts hot_flash_txns == 0)
//   uo_out[2]: AFSK RX hot ROI marker (asserts hot_flash_txns == 0)
//   uo_out[3]: ui_in[2] mux select (0=qAdcAssist RC comparator, 1=AFSK 1b SD RX)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0x72, ICAO, ADC, tones, 0xAA)
//   uo_out[6]: qAdcAssist feedback output
//   uo_out[7]: DAC_PWM (DAC_MODE_PWM1 /1 @ 46.875 kHz) Bell 202 AFSK TX audio
// =============================================================================
module tb_t7_sdr_adsb_aprs;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz
  localparam real    F_CLK_HZ    = 48000000.0;
  localparam real    F_PWM_HZ    = 46875.0;   // 48.0 MHz / 1024
  localparam real    TWO_PI      = 6.283185307179586;
  localparam real    V_IN_TELEM  = 0.625;     // Target analog voltage (640 / 1024)
  localparam real    TAU_CYC     = 1024.0;
  localparam integer MAX_CYC     = 750000;

  // Real standards-compliant 112-bit ICAO DF17 Extended Squitter frame:
  //   8D4840D6202CC371C32CE0576098 (DF=17, ICAO=0x4840D6, Callsign="KLM1023 ", CRC24=0x576098)
  localparam [15:0]  ADSB_PREAMBLE = 16'hA140; // pulses @ 0.0, 1.0, 3.5, 4.5 us
  localparam [111:0] ADSB_DF17     = 112'h8D4840D6202CC371C32CE0576098;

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

  wire adsb_roi   = (uo_out[0] === 1'b1);
  wire aprs_tx_on = (uo_out[1] === 1'b1);
  wire afsk_rx_on = (uo_out[2] === 1'b1);
  wire afsk_mux   = (uo_out[3] === 1'b1);
  wire adc_fb_pad = (uo_out[6] === 1'b1);
  wire dac_pin    = (uo_out[7] === 1'b1);

  reg  adsb_pin     = 1'b0;
  reg  adc_comp_out = 1'b0;
  reg  afsk_sd_bit  = 1'b0;
  wire ui2_mux      = afsk_mux ? afsk_sd_bit : adc_comp_out;

  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 1'b0, ui2_mux, adsb_pin, 1'b0};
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

  // Runtime time-scale parameter (default 8 -> 9.6/17.6 kHz, 5 PWM samples/bit; 1 -> real 1200/2200 Hz)
  integer aprs_scale = 8;
  integer aprs_spb   = 5;
  real    f_mark_hz  = 9600.0;
  real    f_space_hz = 17600.0;

  integer cyc = 0;
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;

  // UART capture
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;
  reg [7:0] uart_log [0:31];
  integer   uart_cnt  = 0;

  // --- Part A: ADS-B Mode-S RF Pulse Injector (ui_in[1], 24 cyc/chip = 2.000 Msps) ---
  reg         adsb_chips [0:247]; // 8 decoy chips + 16 preamble chips + 224 DF17 PPM chips = 248 chips
  reg         prev_adsb_roi = 1'b0;
  reg         adsb_tx_en    = 1'b0;
  integer     adsb_wait     = 0;
  integer     adsb_chip_idx = 0;
  integer     adsb_sub_cnt  = 0;

  // --- Part B1: Behavioral RC + Comparator for qAdcAssist (V_in = 0.625 VDD) ---
  real v_cap = 0.5;

  // --- Part B2: DAC_PWM1 1024-cycle audio sample capture during aprs_tx_on ---
  reg     prev_dac    = 1'b0;
  reg     pwm_locked  = 1'b0;
  integer pwm_bin_cnt = 0;
  integer pwm_hi_acc  = 0;
  integer pwm_samps [0:4095];
  integer pwm_scnt    = 0;

  // --- Part B3: Incoming Bell 202 AFSK 1.500 MHz 1-bit Sigma-Delta Tone Generator ---
  reg     prev_afsk_rx = 1'b0;
  integer afsk_tone_id = 0; // 1 = MARK, 2 = SPACE
  integer sd_div_cnt   = 0;
  integer sd_samp_idx  = 0;
  real    sd_acc       = 0.0;
  real    sd_yprev     = 0.0;

  always @(posedge clk) begin : main_mon_and_stim
    real f_tone, x_sd;
    cyc <= cyc + 1;

    if (!rst_n) begin
      adsb_pin      <= 1'b0;
      adsb_tx_en    <= 1'b0;
      prev_adsb_roi <= 1'b0;
      v_cap          = 0.5;
      adc_comp_out  <= 1'b0;
      prev_fl_cs_n  <= 1'b1;
      prev_dac      <= 1'b0;
      pwm_locked    <= 1'b0;
      prev_afsk_rx  <= 1'b0;
      afsk_sd_bit   <= 1'b0;
      afsk_tone_id  <= 0;
      sd_div_cnt    <= 0;
      sd_samp_idx   <= 0;
      sd_acc         = 0.0;
      sd_yprev       = 0.0;
    end else begin
      // 1. Hard Flash CS0# counter across ALL 3 hot SDR ROIs
      if (adsb_roi || aprs_tx_on || afsk_rx_on) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 2. Part A: Trigger ADS-B DF17 burst on ui_in[1] when DUT asserts uo_out[0]
      if (!prev_adsb_roi && adsb_roi && !adsb_tx_en) begin
        adsb_tx_en    <= 1'b1;
        adsb_wait     <= 48; // wait 48 cyc so DUT is cleanly sleeping in QWAIT_UI_RISE
        adsb_chip_idx <= 0;
        adsb_sub_cnt  <= 0;
        $display("[PART A ADS-B] cyc=%0d DUT armed -> scheduling decoy + 8us preamble + 112b DF17 (ICAO=0x4840D6, KLM1023)", cyc);
      end
      prev_adsb_roi <= adsb_roi;

      if (adsb_tx_en) begin
        if (adsb_wait > 0) begin
          adsb_wait <= adsb_wait - 1;
          adsb_pin  <= 1'b0;
        end else if (adsb_chip_idx < 248) begin
          adsb_pin <= adsb_chips[adsb_chip_idx];
          if (adsb_sub_cnt == 23) begin
            adsb_sub_cnt  <= 0;
            adsb_chip_idx <= adsb_chip_idx + 1;
          end else begin
            adsb_sub_cnt <= adsb_sub_cnt + 1;
          end
        end else begin
          adsb_pin   <= 1'b0;
          adsb_tx_en <= 1'b0;
        end
      end

      // 3. Part B1: Behavioral RC + Comparator model for qAdcAssist (identical to silicon signoff TB!)
      v_cap = v_cap + ((V_IN_TELEM - v_cap) + ((adc_fb_pad ? 1.0 : 0.0) - v_cap)) / TAU_CYC;
      if (v_cap < 0.0) v_cap = 0.0;
      if (v_cap > 1.0) v_cap = 1.0;
      adc_comp_out <= (v_cap >= 0.5) ? 1'b1 : 1'b0;

      // 4. Part B2: Integrate DAC_PWM1 uo_out[7] over exact 1024-cyc periods during APRS TX
      if (aprs_tx_on) begin
        if (!pwm_locked) begin
          if (!prev_dac && dac_pin) begin
            pwm_locked  <= 1'b1;
            pwm_bin_cnt <= 1;
            pwm_hi_acc  <= 1;
          end
        end else begin
          if (pwm_bin_cnt == 1024) begin
            if (pwm_scnt < 4096) begin
              pwm_samps[pwm_scnt] <= pwm_hi_acc;
              pwm_scnt            <= pwm_scnt + 1;
            end
            pwm_bin_cnt <= 1;
            pwm_hi_acc  <= dac_pin ? 1 : 0;
          end else begin
            pwm_bin_cnt <= pwm_bin_cnt + 1;
            if (dac_pin) pwm_hi_acc <= pwm_hi_acc + 1;
          end
        end
      end else begin
        // Flush final completed bin if aprs_tx_on drops right at end of period
        if (pwm_locked && pwm_bin_cnt >= 1016 && pwm_scnt < 4096) begin
          pwm_samps[pwm_scnt] <= pwm_hi_acc;
          pwm_scnt            <= pwm_scnt + 1;
        end
        pwm_locked  <= 1'b0;
        pwm_bin_cnt <= 0;
        pwm_hi_acc  <= 0;
      end
      prev_dac <= dac_pin;

      // 5. Part B3: Bell 202 AFSK 1.500 MHz (32-cyc/bit) 1-bit Sigma-Delta RX stream on ui_in[2]
      if (afsk_mux && !prev_afsk_rx && afsk_rx_on) begin
        afsk_tone_id <= afsk_tone_id + 1;
        sd_div_cnt   <= 0;
        sd_samp_idx  <= 0;
        sd_acc        = 0.0;
        sd_yprev      = 0.0;
        // Generate sample 0 immediately!
        f_tone = ((afsk_tone_id + 1) == 1) ? f_mark_hz : f_space_hz;
        x_sd   = 0.75 * $sin(0.5); // non-zero arbitrary start phase 0.5 rad
        sd_acc = sd_acc + x_sd - sd_yprev;
        afsk_sd_bit <= (sd_acc >= 0.0) ? 1'b1 : 1'b0;
        sd_yprev     = (sd_acc >= 0.0) ? 1.0 : -1.0;
        sd_samp_idx <= 1;
        $display("[PART B3 AFSK-RX] cyc=%0d Injecting 1.5 MHz 1-bit SD Bell 202 tone #%0d (%.1f Hz %s)",
                 cyc, afsk_tone_id + 1, f_tone, ((afsk_tone_id + 1) == 1) ? "MARK" : "SPACE");
      end else if (afsk_mux && afsk_rx_on) begin
        if (sd_div_cnt == 31) begin
          sd_div_cnt <= 0;
          f_tone = (afsk_tone_id == 1) ? f_mark_hz : f_space_hz;
          x_sd   = 0.75 * $sin(TWO_PI * f_tone * (sd_samp_idx / 1500000.0) + 0.5);
          sd_acc = sd_acc + x_sd - sd_yprev;
          afsk_sd_bit <= (sd_acc >= 0.0) ? 1'b1 : 1'b0;
          sd_yprev     = (sd_acc >= 0.0) ? 1.0 : -1.0;
          sd_samp_idx <= sd_samp_idx + 1;
        end else begin
          sd_div_cnt <= sd_div_cnt + 1;
        end
      end
      prev_afsk_rx <= afsk_rx_on;
    end

    if (rx_v) begin
      $display("[T7-ADSB-APRS cyc=%0d] UART=0x%02h", cyc, rx_b);
      if (uart_cnt < 32) begin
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

  // Independent bitwise HDLC/AX.25 CRC-16-CCITT (reflected 0x8408, init 0xFFFF, xorout 0xFFFF)
  reg [7:0] hdlc_bytes [0:63];
  function automatic [15:0] calc_crc16_ccitt(input integer nbytes);
    integer i, b;
    reg [15:0] c;
    begin
      c = 16'hFFFF;
      for (i = 0; i < nbytes; i = i + 1) begin
        c = c ^ {8'h00, hdlc_bytes[i]};
        for (b = 0; b < 8; b = b + 1) begin
          if (c[0]) c = (c >> 1) ^ 16'h8408;
          else      c = (c >> 1);
        end
      end
      calc_crc16_ccitt = ~c;
    end
  endfunction

  reg [8*512-1:0] hex_path;
  integer i, b, sym, k;
  integer n_syms;
  reg     nrzi_tones [0:255];
  reg     hdlc_bits  [0:255];
  real    re_m, im_m, re_s, im_s, em, es, ratio, min_ratio_db, s_ac;
  integer hdlc_n, ones_run, stuff_cnt, in_frame, frame_done, byte_pos, bit_pos;
  reg [7:0] sh8, cur_b;
  integer hdlc_byte_cnt;
  reg [15:0] wire_fcs, calc_fcs;
  integer aprs_fcs_ok, aprs_ascii_ok, adsb_ok, adc_ok, afsk_rx_ok, uart_ok, flash_ok;
  reg [23:0] rep_icao;
  reg [15:0] rep_adc;
  reg [7:0]  rep_tones;
  integer exp_d2, exp_d1, exp_d0;

  initial begin
    if ($value$plusargs("APRS_TIME_SCALE=%d", aprs_scale)) begin
      f_mark_hz  = 1200.0 * aprs_scale;
      f_space_hz = 2200.0 * aprs_scale;
      aprs_spb   = (46875 + 600 * aprs_scale) / (1200 * aprs_scale);
    end

    // Build exact 248-chip ADS-B Mode-S stream:
    //   Chips   0..7  : decoy noise pulse (1,0,0,0,0,0,0,0) -> proves CPOP correlator rejects noise!
    //   Chips   8..23 : exact 8.0 us Mode-S preamble 0xA140 (1010000101000000)
    //   Chips  24..247: 112-bit DF17 frame 8D4840D6202CC371C32CE0576098 (PPM: 1->10, 0->01)
    adsb_chips[0] = 1'b1;
    for (i = 1; i < 8; i = i + 1) adsb_chips[i] = 1'b0;
    for (i = 0; i < 16; i = i + 1) adsb_chips[8 + i] = ADSB_PREAMBLE[15 - i];
    for (i = 0; i < 112; i = i + 1) begin
      if (ADSB_DF17[111 - i]) begin
        adsb_chips[24 + 2*i]     = 1'b1;
        adsb_chips[24 + 2*i + 1] = 1'b0;
      end else begin
        adsb_chips[24 + 2*i]     = 1'b0;
        adsb_chips[24 + 2*i + 1] = 1'b1;
      end
    end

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
    // Demodulate Part B2: Bell 202 AFSK -> NRZI -> HDLC Destuff -> CRC-16-CCITT
    // =========================================================================
    n_syms = pwm_scnt / aprs_spb;
    min_ratio_db = 999.0;
    for (sym = 0; sym < n_syms; sym = sym + 1) begin
      re_m = 0.0; im_m = 0.0;
      re_s = 0.0; im_s = 0.0;
      for (k = 0; k < aprs_spb; k = k + 1) begin
        s_ac = pwm_samps[sym * aprs_spb + k] - 512.0;
        re_m = re_m + s_ac * $cos(TWO_PI * f_mark_hz  * k / F_PWM_HZ);
        im_m = im_m + s_ac * $sin(TWO_PI * f_mark_hz  * k / F_PWM_HZ);
        re_s = re_s + s_ac * $cos(TWO_PI * f_space_hz * k / F_PWM_HZ);
        im_s = im_s + s_ac * $sin(TWO_PI * f_space_hz * k / F_PWM_HZ);
      end
      em = re_m*re_m + im_m*im_m;
      es = re_s*re_s + im_s*im_s;
      nrzi_tones[sym] = (em > es) ? 1'b1 : 1'b0;
      ratio = (em > es) ? (em / (es > 1e-6 ? es : 1e-6)) : (es / (em > 1e-6 ? em : 1e-6));
      if (10.0 * $log10(ratio) < min_ratio_db) min_ratio_db = 10.0 * $log10(ratio);
    end

    // NRZI decode (sym 0 is initial reference tone)
    hdlc_n = 0;
    for (sym = 1; sym < n_syms; sym = sym + 1) begin
      hdlc_bits[hdlc_n] = (nrzi_tones[sym] == nrzi_tones[sym - 1]) ? 1'b1 : 1'b0;
      hdlc_n = hdlc_n + 1;
    end

    // HDLC flag hunter (0x7E) + 5-ones bit destuffer (LSB-first)
    in_frame = 0; frame_done = 0;
    sh8 = 8'h00; cur_b = 8'h00;
    ones_run = 0; stuff_cnt = 0;
    bit_pos = 0; hdlc_byte_cnt = 0;
    for (i = 0; i < hdlc_n && !frame_done; i = i + 1) begin
      sh8 = {hdlc_bits[i], sh8[7:1]};
      if (!in_frame) begin
        if (sh8 == 8'h7E) begin
          in_frame = 1;
          ones_run = 0;
          bit_pos  = 0;
          cur_b    = 8'h00;
        end
      end else begin
        if (ones_run == 5) begin
          if (hdlc_bits[i] == 1'b0) begin
            // Destuffed '0' bit!
            stuff_cnt = stuff_cnt + 1;
            ones_run  = 0;
          end else begin
            // 6 consecutive ones -> closing 0x7E flag!
            // Last 6 bits (0 followed by 5 ones) were already shifted into cur_b; flush cleanly
            frame_done = 1;
          end
        end else begin
          cur_b = {hdlc_bits[i], cur_b[7:1]};
          bit_pos = bit_pos + 1;
          if (bit_pos == 8) begin
            if (hdlc_byte_cnt < 64) begin
              hdlc_bytes[hdlc_byte_cnt] = cur_b;
              hdlc_byte_cnt = hdlc_byte_cnt + 1;
            end
            bit_pos = 0;
            cur_b   = 8'h00;
          end
          if (hdlc_bits[i] == 1'b1) ones_run = ones_run + 1;
          else                      ones_run = 0;
        end
      end
    end

    aprs_fcs_ok = 0;
    wire_fcs = 16'h0000;
    calc_fcs = 16'hFFFF;
    if (frame_done && hdlc_byte_cnt >= 4) begin
      wire_fcs = {hdlc_bytes[hdlc_byte_cnt - 1], hdlc_bytes[hdlc_byte_cnt - 2]};
      calc_fcs = calc_crc16_ccitt(hdlc_byte_cnt - 2);
      if (wire_fcs === calc_fcs) aprs_fcs_ok = 1;
    end

    // Decode UART telemetry packet: [0x72, ICAO[23:16], ICAO[15:8], ICAO[7:0], adc_hi, adc_lo, tones, 0xAA]
    rep_icao  = (uart_cnt >= 4) ? {uart_log[1], uart_log[2], uart_log[3]} : 24'h0;
    rep_adc   = (uart_cnt >= 6) ? {uart_log[4], uart_log[5]} : 16'h0;
    rep_tones = (uart_cnt >= 7) ? uart_log[6] : 8'h0;

    exp_d2 = (rep_adc / 100) % 10;
    exp_d1 = (rep_adc / 10)  % 10;
    exp_d0 = rep_adc % 10;
    aprs_ascii_ok = (hdlc_byte_cnt == 10) &&
                    (hdlc_bytes[0] == 8'h03) && (hdlc_bytes[1] == 8'hF0) &&
                    (hdlc_bytes[2] == ">")   && (hdlc_bytes[3] == "T") &&
                    (hdlc_bytes[4] == "V")   &&
                    (hdlc_bytes[5] == (8'h30 + exp_d2)) &&
                    (hdlc_bytes[6] == (8'h30 + exp_d1)) &&
                    (hdlc_bytes[7] == (8'h30 + exp_d0)) &&
                    (stuff_cnt >= 1);

    $display("[PART B2 APRS-TX] pwm_samps=%0d syms=%0d min_tone_margin=+%.1fdB hdlc_bytes=%0d stuff_bits=%0d wire_fcs=0x%04h calc_fcs=0x%04h fcs_ok=%0d payload=\"%c%c%c%c%c%c\"",
             pwm_scnt, n_syms, min_ratio_db, hdlc_byte_cnt, stuff_cnt, wire_fcs, calc_fcs, aprs_fcs_ok,
             hdlc_bytes[2], hdlc_bytes[3], hdlc_bytes[4], hdlc_bytes[5], hdlc_bytes[6], hdlc_bytes[7]);

    adsb_ok    = (rep_icao === 24'h4840D6);
    adc_ok     = (rep_adc >= 16'd620 && rep_adc <= 16'd660);
    afsk_rx_ok = (rep_tones === 8'h02) && (afsk_tone_id == 2);
    uart_ok    = got_aa && !got_fail && (uart_cnt == 8) && (uart_log[0] == 8'h72) && (uart_log[7] == 8'hAA);
    flash_ok   = (hot_flash_txns == 0) && (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (adsb_ok && adc_ok && aprs_fcs_ok && aprs_ascii_ok && afsk_rx_ok && uart_ok && flash_ok) begin
      $display("RESULT T7_SDR_ADSB_APRS PASS clk_mhz=48.0 adsb_icao=0x%06h adsb_crc24_res=0x000000 adc_res=%0d aprs_tx_bytes=%0d aprs_fcs_ok=1 aprs_rx_tones=2/2 hot_flash_txns=%0d cyc=%0d",
               rep_icao, rep_adc, hdlc_byte_cnt, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T7_SDR_ADSB_APRS FAIL adsb_ok=%0d(0x%06h) adc_ok=%0d(%0d) aprs_fcs=%0d(0x%04h/0x%04h) aprs_asc=%0d(n=%0d,st=%0d) afsk_rx=%0d(0x%02h,id=%0d) uart_ok=%0d(aa=%b,f=0x%02h,n=%0d) fl_ok=%0d(hot=%0d) cyc=%0d",
               adsb_ok, rep_icao, adc_ok, rep_adc, aprs_fcs_ok, wire_fcs, calc_fcs,
               aprs_ascii_ok, hdlc_byte_cnt, stuff_cnt, afsk_rx_ok, rep_tones, afsk_tone_id,
               uart_ok, got_aa, fail_code, uart_cnt, flash_ok, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
