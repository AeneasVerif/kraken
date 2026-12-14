`timescale 1ns/1ps
// =============================================================================
// Track 21 Deliverable 1 TB: Composite NTSC (RS-170) & 38.0 kHz NEC IR Remote
// Strictly 8-port blackbox tt_um_tv0bio_harvard (Pass-5D RTL & Slow SDF GLS!)
//   Clock      : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort   : 2'b00 (Stock TT QSPI Flash on uio[5:0], ui_in[7:6]=2'b00 static)
//   uo_out[1:0]: 2-Pin Composite NTSC Video DAC (00=Sync, 01=Black, 10=Gray, 11=White)
//   uo_out[2]  : NTSC hot-loop ROI (asserts hot_flash_txns == 0)
//   uo_out[3]  : IR hot-loop ROI   (asserts hot_flash_txns == 0)
//   uo_out[4]  : HW UART TX (8N1, baudDiv=8 -> 0x21, 0x64, 0x5D, 0xAA PASS)
//   uo_out[7]  : BIO-11 (Pass-5D C) 38.005 kHz 33.3% duty NEC IR Carrier TX
//   ui_in[1]   : Demodulated active-low NEC IR RX input (TSOP38238-style)
// =============================================================================
module tb_t21_ntsc_ir;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz exact
  localparam integer MAX_CYC     = 800000;

  // Exact RS-170 NTSC timing constants @ 48.0 MHz
  localparam integer EXP_HALF_LINE = 1525;
  localparam integer EXP_FULL_LINE = 3050;
  localparam integer EXP_EQ_SYNC   = 110;
  localparam integer EXP_SERR_SYNC = 1299;
  localparam integer EXP_HSYNC     = 226;
  localparam integer EXP_BP        = 226;
  localparam integer EXP_ACT_CYC   = 2526;
  localparam integer EXP_FP        = 72;

  integer ir_time_scale    = 1;
  integer exp_active_lines = 240;
  integer exp_vbp_lines    = 2;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // Stock TT QSPI Flash on uio[5:0] (bootPort = 2'b00)
  wire       fl_cs_n     = (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1;
  wire       fl_sck      = (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0;
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Demodulated IR receiver input on ui_in[1] (active-low idle HIGH = 1'b1)
  reg ir_rx_pin = 1'b1;

  // Hold ui_in[7:6] = 2'b00 static across reset! ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle)
  wire [7:0] ui_in = {2'b00, 1'b0, 1'b1, 2'b00, ir_rx_pin, 1'b0};
  wire [7:0] uio_in;
  assign #1 uio_in = {
    2'b11,
    fl_sd_oe ? fl_sd_out[3] : (uio_oe[5] ? uio_out[5] : 1'b1),
    fl_sd_oe ? fl_sd_out[2] : (uio_oe[4] ? uio_out[4] : 1'b1),
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : (uio_oe[2] ? uio_out[2] : 1'b0),
    fl_sd_oe ? fl_sd_out[0] : (uio_oe[1] ? uio_out[1] : 1'b0),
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

  // HW UART TX Monitor on uo_out[4] (8N1, baudDiv=8)
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  // External pin taps
  wire [1:0] ntsc_dac  = uo_out[1:0];
  wire       ntsc_roi  = (uo_out[2] === 1'b1);
  wire       ir_roi    = (uo_out[3] === 1'b1);
  wire       ir_tx_pin = (uo_out[7] === 1'b1);

  integer   cyc            = 0;
  reg       reset_done     = 1'b0;
  reg       prev_fl_cs_n   = 1'b1;
  integer   hot_flash_txns = 0;

  reg       got_aa         = 1'b0;
  reg       got_fail       = 1'b0;
  reg [7:0] fail_code      = 8'h00;
  reg [7:0] uart_log [0:15];
  integer   uart_cnt       = 0;

  // ===========================================================================
  // PART A1: 38.0 kHz NEC IR Carrier & Envelope Demodulator on uo_out[7]
  // ===========================================================================
  reg       prev_ir_tx       = 1'b0;
  reg       ir_in_burst      = 1'b0;
  integer   ir_burst_rise0   = -1;
  integer   ir_last_rise     = -1;
  integer   ir_last_fall     = -1;
  integer   ir_burst_pulses  = 0;
  integer   ir_mark_cnt      = 0;
  integer   ir_agc_mark_cyc  = 0;
  integer   ir_agc_space_cyc = 0;
  integer   ir_carrier_cnt   = 0;
  integer   ir_hi_cnt        = 0;
  integer   ir_per_sum       = 0;
  integer   ir_hi_sum        = 0;
  integer   ir_per_min       = 999999;
  integer   ir_per_max       = 0;
  integer   ir_hi_min        = 999999;
  integer   ir_hi_max        = 0;
  reg [31:0] ir_tx_decoded   = 32'h0;
  reg       ir_tx_done       = 1'b0;
  integer   ir_tx_errs       = 0;

  // ===========================================================================
  // PART B: Composite RS-170 NTSC Video Analyzer on uo_out[1:0]
  // ===========================================================================
  reg       ntsc_armed       = 1'b0;
  reg       ntsc_done        = 1'b0;
  reg [1:0] prev_dac         = 2'b01;
  integer   ntsc_start_cyc   = -1;
  integer   sync_fall_cyc    = -1;
  integer   prev_sync_fall   = -1;
  integer   sync_idx         = -1; // 0..8 = 9 half-lines; 9.. = full lines!
  integer   cur_sync_w       = 0;
  integer   hl_eq_ok         = 0;
  integer   vsync_serr_cnt   = 0;
  integer   hl_per_errs      = 0;
  integer   full_line_cnt    = 0;
  integer   min_line_cyc     = 999999;
  integer   max_line_cyc     = 0;
  integer   min_hsync_cyc    = 999999;
  integer   max_hsync_cyc    = 0;
  integer   blank_errs       = 0;
  integer   bar_errs         = 0;
  reg [3:0] dac_levels_seen  = 4'b0000;
  reg [7:0] ntsc_cmd_decoded = 8'h00;
  integer   ntsc_cmd_lines_ok= 0;
  reg [7:0] cur_line_cmd     = 8'h00;

  always @(posedge clk) begin : monitors
    integer per, hi_w, sp_cyc, bit_idx, line_pos, fl_idx, act_pos, bar_idx;
    integer exp_agc_m, exp_agc_s, thresh_c;
    reg [1:0] exp_bar_lvl;
    cyc <= cyc + 1;

    if (!rst_n || !reset_done) begin
      prev_fl_cs_n <= 1'b1;
      prev_ir_tx   <= 1'b0;
      prev_dac     <= 2'b01;
    end else begin
      // 1. Hot-ROI Flash CS0# Monitor (BOTH IR ROI uo_out[3] AND NTSC ROI uo_out[2]!)
      if (ir_roi || ntsc_roi) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[FLASH MISS cyc=%0d] CS0# fell during hot ROI (ir_roi=%b ntsc_roi=%b)!",
                   cyc, ir_roi, ntsc_roi);
          $fflush;
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 2. HW UART TX Monitor
      if (rx_v) begin
        $display("[T21-NTSC-IR cyc=%0d] UART=0x%02h", cyc, rx_b);
        $fflush;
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

      // 3. Part A1: 38.0 kHz NEC IR TX Carrier & Envelope Demodulator
      if (ir_roi && !ir_tx_done) begin
        if (!prev_ir_tx && ir_tx_pin) begin
          // Carrier rising edge
          if (!ir_in_burst) begin
            // New burst started! Measure space from previous burst end (if any)
            if (ir_mark_cnt > 0 && ir_last_fall >= 0) begin
              sp_cyc   = cyc - ir_last_fall;
              thresh_c = 54000 / ir_time_scale;
              if (ir_mark_cnt == 1) begin
                ir_agc_space_cyc <= sp_cyc;
              end else if (ir_mark_cnt >= 2 && ir_mark_cnt <= 33) begin
                bit_idx = ir_mark_cnt - 2;
                if (sp_cyc > thresh_c) ir_tx_decoded[bit_idx] <= 1'b1;
                else                   ir_tx_decoded[bit_idx] <= 1'b0;
              end
            end
            ir_in_burst     <= 1'b1;
            ir_burst_rise0  <= cyc;
            ir_burst_pulses <= 1;
          end else begin
            // Continuation carrier pulse inside current burst
            per = cyc - ir_last_rise;
            ir_carrier_cnt <= ir_carrier_cnt + 1;
            ir_per_sum     <= ir_per_sum + per;
            if (per < ir_per_min) ir_per_min <= per;
            if (per > ir_per_max) ir_per_max <= per;
            ir_burst_pulses <= ir_burst_pulses + 1;
          end
          ir_last_rise <= cyc;
        end else if (prev_ir_tx && !ir_tx_pin) begin
          // Carrier falling edge -> measure pulse HIGH width
          hi_w = cyc - ir_last_rise;
          ir_hi_cnt <= ir_hi_cnt + 1;
          ir_hi_sum <= ir_hi_sum + hi_w;
          if (hi_w < ir_hi_min) ir_hi_min <= hi_w;
          if (hi_w > ir_hi_max) ir_hi_max <= hi_w;
          ir_last_fall <= cyc;
        end else if (!ir_tx_pin && ir_in_burst && (cyc - ir_last_fall) > 1100) begin
          // Carrier stayed LOW > 1,100 cyc (> 842 cyc carrier LOW) -> burst ended!
          ir_in_burst <= 1'b0;
          if (ir_mark_cnt == 0) begin
            ir_agc_mark_cyc <= ir_last_fall - ir_burst_rise0;
          end
          ir_mark_cnt <= ir_mark_cnt + 1;
          if (ir_mark_cnt == 33) begin
            // Completed 1 AGC mark + 32 data marks + 1 stop mark = 34 marks!
            ir_tx_done <= 1'b1;
            $display("[PART-A1 IR-TX cyc=%0d] Decoded 32b NEC=0x%08h (Addr=0x%02h/~0x%02h Cmd=0x%02h/~0x%02h) carrier_per=%0d..%0d hi=%0d..%0d",
                     cyc, ir_tx_decoded,
                     ir_tx_decoded[7:0], ir_tx_decoded[15:8],
                     ir_tx_decoded[23:16], ir_tx_decoded[31:24],
                     ir_per_min, ir_per_max, ir_hi_min, ir_hi_max);
            $fflush;
          end
        end
      end
      prev_ir_tx <= ir_tx_pin;

      // 4. Part B: Composite RS-170 NTSC Video Analyzer on uo_out[1:0]
      if (!ntsc_armed && !ntsc_done && ntsc_roi) begin
        ntsc_armed     <= 1'b1;
        ntsc_start_cyc <= cyc;
        sync_idx       <= -1;
        prev_sync_fall <= -1;
        sync_fall_cyc  <= -1;
        $display("[PART-B NTSC ARMED cyc=%0d] dac=%b", cyc, ntsc_dac);
        $fflush;
      end

      if (ntsc_armed || (!ntsc_armed && !ntsc_done && ntsc_roi)) begin
        if (ntsc_armed && !ntsc_roi) begin
          // NTSC ROI deasserted -> verify final full line length!
          if (sync_idx >= 9 && prev_sync_fall >= 0) begin
            per = cyc - prev_sync_fall;
            if (per < min_line_cyc) min_line_cyc <= per;
            if (per > max_line_cyc) max_line_cyc <= per;
            if (cur_line_cmd == 8'h5D) begin
              ntsc_cmd_decoded  <= cur_line_cmd;
              ntsc_cmd_lines_ok <= ntsc_cmd_lines_ok + 1;
            end
          end
          ntsc_armed <= 1'b0;
          ntsc_done  <= 1'b1;
          $display("[PART-B NTSC DONE cyc=%0d] full_lines=%0d line_cyc=%0d..%0d hsync=%0d..%0d vsync_serr=%0d eq_ok=%0d/6 dac_mask=%b blank_errs=%0d bar_errs=%0d cmd_lines_ok=%0d",
                   cyc, full_line_cnt, min_line_cyc, max_line_cyc,
                   min_hsync_cyc, max_hsync_cyc, vsync_serr_cnt, hl_eq_ok,
                   dac_levels_seen, blank_errs, bar_errs, ntsc_cmd_lines_ok);
          $fflush;
        end else begin
          // Record observed 2-bit DAC voltage levels (00, 01, 10, 11)
          if (^ntsc_dac !== 1'bx) dac_levels_seen[ntsc_dac] <= 1'b1;

          // Detect Sync falling edge (transition INTO 2'b00)
          if (ntsc_dac === 2'b00 && (prev_dac !== 2'b00 || !ntsc_armed)) begin
            if (sync_idx >= 0 && prev_sync_fall >= 0) begin
              per = cyc - prev_sync_fall;
              if (sync_idx < 9) begin
                // Half-line period MUST be exact 1,525 cycles!
                if (per != EXP_HALF_LINE) begin
                  hl_per_errs <= hl_per_errs + 1;
                  $display("[NTSC HL-PER ERR cyc=%0d idx=%0d] per=%0d (exp %0d)",
                           cyc, sync_idx, per, EXP_HALF_LINE);
                end
              end else begin
                // Full scanline period MUST be exact 3,050 cycles (0-cyc jitter!)
                if (per < min_line_cyc) min_line_cyc <= per;
                if (per > max_line_cyc) max_line_cyc <= per;
                // Latch completed active line decoded IR command
                if ((sync_idx - 9) >= exp_vbp_lines && cur_line_cmd == 8'h5D) begin
                  ntsc_cmd_decoded  <= cur_line_cmd;
                  ntsc_cmd_lines_ok <= ntsc_cmd_lines_ok + 1;
                end
              end
            end
            sync_idx       <= sync_idx + 1;
            prev_sync_fall <= cyc;
            sync_fall_cyc  <= cyc;
            cur_sync_w     <= 1;
            cur_line_cmd   <= 8'h00;
            if ((sync_idx + 1) >= 9) full_line_cnt <= full_line_cnt + 1;
          end else if (ntsc_dac === 2'b00 && prev_dac === 2'b00) begin
            cur_sync_w <= cur_sync_w + 1;
          end else if (ntsc_dac !== 2'b00 && prev_dac === 2'b00) begin
            // Sync rising edge -> check exact sync pulse width!
            if (sync_idx >= 0 && sync_idx < 3) begin
              if (cur_sync_w == EXP_EQ_SYNC) hl_eq_ok <= hl_eq_ok + 1;
              else begin
                hl_per_errs <= hl_per_errs + 1;
                $display("[NTSC PRE-EQ ERR cyc=%0d idx=%0d] sync_w=%0d (exp %0d)",
                         cyc, sync_idx, cur_sync_w, EXP_EQ_SYNC);
              end
            end else if (sync_idx >= 3 && sync_idx < 6) begin
              if (cur_sync_w == EXP_SERR_SYNC) vsync_serr_cnt <= vsync_serr_cnt + 1;
              else begin
                hl_per_errs <= hl_per_errs + 1;
                $display("[NTSC SERR ERR cyc=%0d idx=%0d] sync_w=%0d (exp %0d)",
                         cyc, sync_idx, cur_sync_w, EXP_SERR_SYNC);
              end
            end else if (sync_idx >= 6 && sync_idx < 9) begin
              if (cur_sync_w == EXP_EQ_SYNC) hl_eq_ok <= hl_eq_ok + 1;
              else begin
                hl_per_errs <= hl_per_errs + 1;
                $display("[NTSC POST-EQ ERR cyc=%0d idx=%0d] sync_w=%0d (exp %0d)",
                         cyc, sync_idx, cur_sync_w, EXP_EQ_SYNC);
              end
            end else if (sync_idx >= 9) begin
              if (cur_sync_w < min_hsync_cyc) min_hsync_cyc <= cur_sync_w;
              if (cur_sync_w > max_hsync_cyc) max_hsync_cyc <= cur_sync_w;
            end
            cur_sync_w <= 0;
          end

          // Verify zero sync-level violations during blanking / active video & sample active bars!
          if (sync_idx >= 9 && prev_sync_fall >= 0 && !(ntsc_dac === 2'b00 && prev_dac !== 2'b00)) begin
            line_pos = cyc - prev_sync_fall;
            fl_idx   = sync_idx - 9;
            if (line_pos >= EXP_HSYNC && line_pos < EXP_FULL_LINE) begin
              // MUST NEVER hit Sync level 2'b00 outside HSYNC!
              if (ntsc_dac === 2'b00) begin
                blank_errs <= blank_errs + 1;
                if (blank_errs < 8)
                  $display("[NTSC SYNC VIOLATION cyc=%0d line=%0d pos=%0d]", cyc, fl_idx, line_pos);
              end
              if (fl_idx < exp_vbp_lines) begin
                // VBP blanking line: MUST stay strictly at Black/Blanking 2'b01!
                if (ntsc_dac !== 2'b01) begin
                  blank_errs <= blank_errs + 1;
                  if (blank_errs < 8)
                    $display("[NTSC VBP BLANK ERR cyc=%0d line=%0d pos=%0d dac=%b]",
                             cyc, fl_idx, line_pos, ntsc_dac);
                end
              end else begin
                // Active video line: Back Porch & Front Porch MUST be 2'b01!
                if (line_pos < (EXP_HSYNC + EXP_BP) || line_pos >= (EXP_HSYNC + EXP_BP + EXP_ACT_CYC)) begin
                  if (ntsc_dac !== 2'b01) begin
                    blank_errs <= blank_errs + 1;
                    if (blank_errs < 8)
                      $display("[NTSC PORCH ERR cyc=%0d line=%0d pos=%0d dac=%b]",
                               cyc, fl_idx, line_pos, ntsc_dac);
                  end
                end else begin
                  // Sample midpoint of each of the 12 active bars (210 cyc each)
                  act_pos = line_pos - (EXP_HSYNC + EXP_BP);
                  if (act_pos < 2520 && (act_pos % 210) == 105) begin
                    bar_idx = act_pos / 210;
                    case (bar_idx)
                      0: exp_bar_lvl = 2'b11; // Peak White ref
                      1: exp_bar_lvl = 2'b10; // Gray ref
                      2: exp_bar_lvl = 2'b01; // Black ref
                      3: exp_bar_lvl = 2'b10; // Gray ref
                      default: begin
                        // Bars 4..11 encode live decoded IR cmd 0x5D MSB-first (1=11, 0=01)
                        exp_bar_lvl = ((8'h5D >> (11 - bar_idx)) & 1'b1) ? 2'b11 : 2'b01;
                        cur_line_cmd[11 - bar_idx] <= (ntsc_dac === 2'b11) ? 1'b1 : 1'b0;
                      end
                    endcase
                    if (ntsc_dac !== exp_bar_lvl) begin
                      bar_errs <= bar_errs + 1;
                      if (bar_errs < 8)
                        $display("[NTSC BAR ERR cyc=%0d line=%0d bar=%0d got=%b exp=%b]",
                                 cyc, fl_idx, bar_idx, ntsc_dac, exp_bar_lvl);
                    end
                  end
                end
              end
            end
          end
        end
        prev_dac <= ntsc_dac;
      end
    end
  end

  // ===========================================================================
  // PART A2: Active-Low Demodulated NEC IR Injector on ui_in[1]
  //   Injects Addr=0x64, ~Addr=0x9B, Cmd=0x5D, ~Cmd=0xA2 after IR TX completes!
  // ===========================================================================
  task inject_nec_ir_rx(input [7:0] addr, input [7:0] cmd);
    reg [31:0] frm;
    integer b, agc_m, agc_s, bit_m, sp_0, sp_1;
    begin
      frm   = {~cmd, cmd, ~addr, addr};
      agc_m = 432000 / ir_time_scale;
      agc_s = 216000 / ir_time_scale;
      bit_m =  27000 / ir_time_scale;
      sp_0  =  27000 / ir_time_scale;
      sp_1  =  81000 / ir_time_scale;

      $display("[PART-A2 IR-RX cyc=%0d] Injecting active-low NEC frame Addr=0x%02h Cmd=0x%02h (0x%08h) on ui_in[1]",
               cyc, addr, cmd, frm);
      $fflush;

      // Leader AGC Mark (LOW) + Space (HIGH)
      ir_rx_pin = 1'b0;
      repeat (agc_m) @(posedge clk);
      ir_rx_pin = 1'b1;
      repeat (agc_s) @(posedge clk);

      // 32 bits LSB-first
      for (b = 0; b < 32; b = b + 1) begin
        ir_rx_pin = 1'b0;
        repeat (bit_m) @(posedge clk);
        ir_rx_pin = 1'b1;
        if (frm[b]) repeat (sp_1) @(posedge clk);
        else        repeat (sp_0) @(posedge clk);
      end

      // Final Stop Mark (LOW) -> return idle HIGH
      ir_rx_pin = 1'b0;
      repeat (bit_m) @(posedge clk);
      ir_rx_pin = 1'b1;
      $display("[PART-A2 IR-RX cyc=%0d] NEC frame injection complete!", cyc);
      $fflush;
    end
  endtask

  initial begin : ir_rx_driver
    @(posedge ir_tx_done);
    // Wait 1,200 cycles so DUT finishes its 1,800-cyc tail and parks in QWAIT_UI_EDGE!
    repeat (1200) @(posedge clk);
    inject_nec_ir_rx(8'h64, 8'h5D);
  end

  reg [8*512-1:0] hex_path;
  real    ir_carrier_khz, ir_duty_pct;
  integer exp_total_full, ntsc_jit, dac_cnt, errs;
  reg [15:0] ir_tx_16, ir_rx_16;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    void'($value$plusargs("IR_TIME_SCALE=%d", ir_time_scale));
    void'($value$plusargs("NTSC_ACTIVE_LINES=%d", exp_active_lines));
    exp_total_full = exp_vbp_lines + exp_active_lines;
    $readmemh(hex_path, u_flash.mem);

    // Mandatory Pass-5D gated-FF reset sequence (hold ui_in[7:6]=2'b00 static!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    ir_carrier_khz = (ir_carrier_cnt > 0 && ir_per_sum > 0)
                     ? (48000.0 * ir_carrier_cnt / ir_per_sum) : 0.0;
    ir_duty_pct    = (ir_per_sum > 0 && ir_carrier_cnt > 0 && ir_hi_cnt > 0)
                     ? (100.0 * (ir_hi_sum * 1.0 / ir_hi_cnt) / (ir_per_sum * 1.0 / ir_carrier_cnt))
                     : 0.0;
    ntsc_jit       = (max_line_cyc >= min_line_cyc) ? (max_line_cyc - min_line_cyc) : 999999;
    dac_cnt        = dac_levels_seen[0] + dac_levels_seen[1] + dac_levels_seen[2] + dac_levels_seen[3];
    ir_tx_16       = {ir_tx_decoded[7:0], ir_tx_decoded[23:16]};
    ir_rx_16       = (uart_cnt >= 3) ? {uart_log[1], uart_log[2]} : 16'h0000;

    $display("======================================================================");
    $display("TRACK 21 DELIVERABLE 1: COMPOSITE NTSC + 38.0 kHz NEC IR WIRE REPORT");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0xAA=%b fail=%b(0x%02h) | QSPI_EB=%0d errs=%0d/%0d hot_flash_txns=%0d",
             cyc, got_aa, got_fail, fail_code, u_flash.txns_eb,
             u_flash.err_illegal_cmd, u_flash.err_r1_mode, hot_flash_txns);
    $display("IR TX: carrier=%.3f kHz (per=%0d..%0d cyc, hi=%0d..%0d cyc, duty=%.2f%%) agc=%0d/%0d decoded=0x%08h (0x%04h)",
             ir_carrier_khz, ir_per_min, ir_per_max, ir_hi_min, ir_hi_max, ir_duty_pct,
             ir_agc_mark_cyc, ir_agc_space_cyc, ir_tx_decoded, ir_tx_16);
    $display("IR RX: uart_decoded=0x%04h | NTSC live cmd bars=0x%02h (%0d/%0d active lines OK)",
             ir_rx_16, ntsc_cmd_decoded, ntsc_cmd_lines_ok, exp_active_lines);
    $display("NTSC : full_lines=%0d/%0d line_cyc=%0d..%0d (jit=%0d) hsync=%0d..%0d vsync_serr=%0d/3 eq=%0d/6 hl_errs=%0d blank_errs=%0d bar_errs=%0d dac=%0d/4",
             full_line_cnt, exp_total_full, min_line_cyc, max_line_cyc, ntsc_jit,
             min_hsync_cyc, max_hsync_cyc, vsync_serr_cnt, hl_eq_ok, hl_per_errs,
             blank_errs, bar_errs, dac_cnt);

    errs = 0;
    if (!got_aa || got_fail) errs = errs + 1;
    if (uart_cnt != 4 || uart_log[0] != 8'h21 || uart_log[1] != 8'h64 ||
        uart_log[2] != 8'h5D || uart_log[3] != 8'hAA) errs = errs + 1;
    if (hot_flash_txns != 0 || u_flash.txns_eb == 0 ||
        u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0) errs = errs + 1;
    // IR TX checks: 37.8..38.2 kHz, 30..36% duty, exact AGC & 32-bit NEC frame + inverse checks!
    if (!ir_tx_done || ir_carrier_khz < 37.8 || ir_carrier_khz > 38.2) errs = errs + 1;
    if (ir_duty_pct < 30.0 || ir_duty_pct > 36.0) errs = errs + 1;
    if (ir_tx_decoded !== 32'hED12AB54) errs = errs + 1;
    if (ir_agc_mark_cyc < (380000 / ir_time_scale) || ir_agc_mark_cyc > (460000 / ir_time_scale)) errs = errs + 1;
    if (ir_agc_space_cyc < (190000 / ir_time_scale) || ir_agc_space_cyc > (240000 / ir_time_scale)) errs = errs + 1;
    // NTSC RS-170 checks
    if (!ntsc_done || full_line_cnt != exp_total_full) errs = errs + 1;
    if (min_line_cyc != EXP_FULL_LINE || max_line_cyc != EXP_FULL_LINE || ntsc_jit != 0) errs = errs + 1;
    if (min_hsync_cyc != EXP_HSYNC || max_hsync_cyc != EXP_HSYNC) errs = errs + 1;
    if (vsync_serr_cnt != 3 || hl_eq_ok != 6 || hl_per_errs != 0) errs = errs + 1;
    if (blank_errs != 0 || bar_errs != 0 || dac_cnt != 4) errs = errs + 1;
    if (ntsc_cmd_decoded != 8'h5D || ntsc_cmd_lines_ok != exp_active_lines) errs = errs + 1;

    if (errs == 0) begin
      $display("RESULT T21_NTSC_IR_REMOTE PASS clk_mhz=48.0 ir_carrier_khz=%.2f ir_tx=0x%04x ir_rx=0x%04x ntsc_lines=%0d ntsc_line_cyc=%0d..%0d ntsc_jit=0 vsync_serr=%0d dac_levels=4/4 hot_flash_txns=0 cyc=%0d",
               ir_carrier_khz, ir_tx_16, ir_rx_16, full_line_cnt, min_line_cyc, max_line_cyc,
               vsync_serr_cnt, cyc);
    end else begin
      $display("RESULT T21_NTSC_IR_REMOTE FAIL errs=%0d ir_khz=%.2f duty=%.2f ir_tx=0x%08h ir_rx=0x%04h ntsc_lines=%0d line_cyc=%0d..%0d hsync=%0d..%0d serr=%0d eq=%0d hl_err=%0d blk=%0d bar=%0d dac=%0d/4 hot_fl=%0d cyc=%0d",
               errs, ir_carrier_khz, ir_duty_pct, ir_tx_decoded, ir_rx_16, full_line_cnt,
               min_line_cyc, max_line_cyc, min_hsync_cyc, max_hsync_cyc, vsync_serr_cnt,
               hl_eq_ok, hl_per_errs, blank_errs, bar_errs, dac_cnt, hot_flash_txns, cyc);
    end
    $fflush;
    $finish;
  end
endmodule
