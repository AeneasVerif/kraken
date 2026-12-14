`timescale 1ns/1ps
// =============================================================================
// Track 10 Deliverable 2 Testbench: Digital Audio Suite @ 49.152 MHz
// Strictly 8-port blackbox tt_um_tv0bio_harvard (RTL & Post-GRT SDF GLS!)
//   Clock    : 49.152 MHz (20.345052 ns/cyc, #10.172526 half-period)
//   bootPort : 2'b00 (Stock TT QSPI PMOD on uio[7:0], uo_out[3:0] & ui_in[3:0] free!)
//
//   Part A (S/PDIF TX): uo_out[0] = 48.000 kHz IEC 60958 BMC (6.144 Mbaud = 8 cyc/UI)
//     - Measures exact 1T=8..8 / 2T=16..16 / 3T=24..24 cyc (0-cycle jitter!)
//     - Locks onto B (11101000) / M (11100010) / W (11100100) preambles
//     - Decodes all 8 subframes (4 stereo frames), verifies even parity & bit-exact 24b PCM!
//   Part B (PDM Mic RX): uo_out[1] = 3.072 MHz PDM_CLK (16 cyc/bit = 8H/8L), ui_in[0] = PDM_DATA
//     - Behavioral 1st-order Sigma-Delta MEMS mic injecting 75% ones (+16384) then 25% ones (-16384)
//     - Verifies exact PDM_CLK period/duty & firmware Zbb CPOP decimation via Part C loopback!
//   Part C (Stereo I2S TX): uo_out[1]=BCLK (3.072 MHz), uo_out[2]=LRCLK/WS, uo_out[3]=SDATA
//     - Behavioral Philips I2S receiver (32-bit slots, 1-BCLK WS lead, posedge BCLK sample)
//     - Verifies 2 stereo frames: Frame 0 = live PDM-decimated [+16384, -16384],
//       Frame 1 = known stereo test words [0x5A3C, 0xA5C3]!
//   Also verifies ZERO Flash CS0# transactions (hot_flash_txns == 0) during ALL 3 active bursts!
// =============================================================================
module tb_t10_audio;
  localparam real    CLK_HALF_NS = 10.172526; // 49.152 MHz exact
  localparam real    CLK_PER_NS  = 20.345052;
  localparam integer MAX_CYC     = 120000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI PMOD on uio[7:0]
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Behavioral 1st-order Sigma-Delta PDM MEMS Microphone output driven onto ui_in[0]
  reg pdm_data_out = 1'b0;

  // Hold ui_in[7:6]=2'b00 static across reset! ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle)
  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 3'b000, pdm_data_out};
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

  // Audio wire pins
  wire spdif_pin = (uo_out[0] === 1'b1);
  wire bclk_pin  = (uo_out[1] === 1'b1); // PDM_CLK in Part B, I2S BCLK in Part C
  wire lrclk_pin = (uo_out[2] === 1'b1); // I2S LRCLK/WS
  wire sdata_pin = (uo_out[3] === 1'b1); // I2S SDATA

  // Phase control (0=Part A S/PDIF, 1=Part B PDM Mic, 2=Part C Stereo I2S)
  integer phase = 0;
  integer cyc   = 0;
  reg reset_done = 1'b0;
  reg got_aa     = 1'b0;
  reg got_fail   = 1'b0;
  reg [7:0] fail_b = 8'h00;

  // External-pin Flash CS0# counter across active audio bursts
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;

  // =========================================================================
  // Part A: S/PDIF BMC Wire Monitor (6.144 Mbaud = 8 cyc/UI)
  // =========================================================================
  reg     spdif_active   = 1'b0;
  reg     spdif_done     = 1'b0;
  reg     spdif_cur      = 1'b0;
  integer spdif_seg_len  = 0;
  integer spdif_ui_cnt   = 0;
  reg     spdif_ui [0:1023];

  integer min_1t = 999999, max_1t = 0, cnt_1t = 0;
  integer min_2t = 999999, max_2t = 0, cnt_2t = 0;
  integer min_3t = 999999, max_3t = 0, cnt_3t = 0;
  integer spdif_timing_errs = 0;

  task automatic spdif_push_run(input reg level, input integer len);
    integer n_ui, k;
    begin
      if (len >= 6 && len <= 10) begin
        n_ui = 1;
        if (len < min_1t) min_1t = len;
        if (len > max_1t) max_1t = len;
        cnt_1t = cnt_1t + 1;
        if (len != 8) begin
          if (spdif_timing_errs < 8)
            $display("[SPDIF 1T ERR cyc=%0d ui=%0d] len=%0d level=%b", cyc, spdif_ui_cnt, len, level);
          spdif_timing_errs = spdif_timing_errs + 1;
        end
      end else if (len >= 14 && len <= 18) begin
        n_ui = 2;
        if (len < min_2t) min_2t = len;
        if (len > max_2t) max_2t = len;
        cnt_2t = cnt_2t + 1;
        if (len != 16) begin
          if (spdif_timing_errs < 8)
            $display("[SPDIF 2T ERR cyc=%0d ui=%0d] len=%0d level=%b", cyc, spdif_ui_cnt, len, level);
          spdif_timing_errs = spdif_timing_errs + 1;
        end
      end else if (len >= 22 && len <= 26) begin
        n_ui = 3;
        if (len < min_3t) min_3t = len;
        if (len > max_3t) max_3t = len;
        cnt_3t = cnt_3t + 1;
        if (len != 24) begin
          if (spdif_timing_errs < 8)
            $display("[SPDIF 3T ERR cyc=%0d ui=%0d] len=%0d level=%b", cyc, spdif_ui_cnt, len, level);
          spdif_timing_errs = spdif_timing_errs + 1;
        end
      end else begin
        $display("[SPDIF ERR cyc=%0d] Out-of-range pulse len=%0d level=%b ui_cnt=%0d", cyc, len, level, spdif_ui_cnt);
        spdif_timing_errs = spdif_timing_errs + 1;
        n_ui = 0;
      end
      for (k = 0; k < n_ui; k = k + 1) begin
        if (spdif_ui_cnt < 1024) begin
          spdif_ui[spdif_ui_cnt] = level;
          spdif_ui_cnt = spdif_ui_cnt + 1;
        end
      end
    end
  endtask

  // =========================================================================
  // Part B: 3.072 MHz Behavioral 1st-Order Sigma-Delta PDM MEMS Microphone
  //   Window 0 (clocks 0..63):  level=192/256 (75% ones -> +16384 signed 16b PCM)
  //   Window 1 (clocks 64..127): level= 64/256 (25% ones -> -16384 signed 16b PCM)
  // =========================================================================
  reg       prev_pdm_clk = 1'b0;
  reg       pdm_active   = 1'b0;
  integer   pdm_clk_cnt  = 0;
  integer   pdm_last_rise = -1;
  integer   pdm_hi_cnt   = 0;
  integer   pdm_min_per  = 999999, pdm_max_per = 0;
  integer   pdm_min_hi   = 999999, pdm_max_hi  = 0;
  reg [7:0] sd_acc       = 8'd0;
  integer   pdm_ones_w0  = 0, pdm_ones_w1 = 0;

  // =========================================================================
  // Part C: 48.000 kHz Stereo Philips I2S Receiver (1-BCLK delay, 32-bit slots)
  // =========================================================================
  reg        prev_i2s_bclk = 1'b0;
  reg        i2s_active    = 1'b0;
  reg        i2s_prev_ws   = 1'b1;
  reg        i2s_seen_ws_edge = 1'b0;
  integer    i2s_bclk_cnt  = 0;
  integer    i2s_last_rise = -1;
  integer    i2s_hi_cnt    = 0;
  integer    i2s_min_per   = 999999, i2s_max_per = 0;
  integer    i2s_min_hi    = 999999, i2s_max_hi  = 0;
  integer    i2s_bit_pos   = 0; // 0..31 within active slot
  reg        i2s_cur_ch    = 1'b0; // 0=Left, 1=Right
  reg [31:0] i2s_shift     = 32'd0;
  integer    i2s_slot_cnt  = 0;
  reg [31:0] i2s_rx_slots [0:7];
  reg        i2s_rx_ch    [0:7];

  always @(posedge clk) begin : audio_mon
    integer per;
    reg [8:0] sd_next;
    reg [7:0] sd_lvl;
    reg       in_hot;
    cyc <= cyc + 1;

    if (rx_v) begin
      $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if (rx_b == 8'hB1) begin
        phase        <= 1;
        prev_pdm_clk <= bclk_pin;
        pdm_active   <= 1'b0;
        sd_acc       <= 8'd0;
        $display("[PHASE B cyc=%0d] Armed 3.072 MHz Sigma-Delta PDM MEMS Microphone", cyc);
      end else if (rx_b == 8'hC1) begin
        phase         <= 2;
        pdm_active    <= 1'b0;
        prev_i2s_bclk <= bclk_pin;
        i2s_active    <= 1'b0;
        i2s_prev_ws   <= 1'b1;
        i2s_seen_ws_edge <= 1'b0;
        $display("[PHASE C cyc=%0d] Armed 48.000 kHz Stereo Philips I2S Receiver", cyc);
      end else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail <= 1'b1;
        fail_b   <= rx_b;
      end
    end

    if (rst_n && reset_done) begin
      // Track Flash CS0# during ANY active real-time audio burst (MUST be 0!)
      in_hot = (spdif_active && !spdif_done) || (phase == 1 && pdm_active && pdm_clk_cnt < 128) ||
               (phase == 2 && i2s_active && i2s_slot_cnt < 4);
      if (in_hot && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        hot_flash_txns <= hot_flash_txns + 1;
        $display("[AUDIO FLASH MISS cyc=%0d phase=%0d] CS0# fell during hot audio burst!", cyc, phase);
      end
      prev_fl_cs_n <= fl_cs_n;

      // ---------------------------------------------------------------------
      // Part A: S/PDIF BMC Monitor
      // ---------------------------------------------------------------------
      if (phase == 0 && !spdif_done) begin
        if (!spdif_active) begin
          if (spdif_pin === 1'b1) begin
            spdif_active  <= 1'b1;
            spdif_cur     <= 1'b1;
            spdif_seg_len <= 1;
            $display("[SPDIF START cyc=%0d] First rising edge detected!", cyc);
          end
        end else begin
          if (spdif_pin === spdif_cur) begin
            spdif_seg_len <= spdif_seg_len + 1;
            // End-of-stream idle detection: after >= 510 UIs, trailing LOW > 28 cyc means done!
            if (spdif_cur === 1'b0 && spdif_ui_cnt >= 509 && (spdif_seg_len + 1) >= 32) begin
              // Append remaining trailing 0 UIs up to 512 (even parity guarantees final UI = 0!)
              while (spdif_ui_cnt < 512) begin
                spdif_ui[spdif_ui_cnt] = 1'b0;
                spdif_ui_cnt = spdif_ui_cnt + 1;
              end
              spdif_active <= 1'b0;
              spdif_done   <= 1'b1;
              $display("[SPDIF DONE cyc=%0d] Captured %0d UIs (1T=%0d..%0d, 2T=%0d..%0d, 3T=%0d..%0d)",
                       cyc, spdif_ui_cnt, min_1t, max_1t, min_2t, max_2t, min_3t, max_3t);
            end
          end else begin
            spdif_push_run(spdif_cur, spdif_seg_len);
            spdif_cur     <= spdif_pin;
            spdif_seg_len <= 1;
          end
        end
      end

      // ---------------------------------------------------------------------
      // Part B: 3.072 MHz Sigma-Delta PDM MEMS Microphone Model
      // ---------------------------------------------------------------------
      if (phase == 1) begin
        if (!prev_pdm_clk && bclk_pin) begin
          // Rising edge of PDM_CLK: measure period & advance 1st-order Sigma-Delta modulator!
          pdm_active <= 1'b1;
          if (pdm_last_rise >= 0) begin
            per = cyc - pdm_last_rise;
            if (per != 16) $display("[PDM PER ERR cyc=%0d clk_idx=%0d] per=%0d", cyc, pdm_clk_cnt, per);
            if (per < pdm_min_per) pdm_min_per = per;
            if (per > pdm_max_per) pdm_max_per = per;
          end
          pdm_last_rise <= cyc;
          pdm_hi_cnt    <= 1;

          sd_lvl  = (pdm_clk_cnt < 64) ? 8'd192 : 8'd64; // 75% ones then 25% ones!
          sd_next = {1'b0, sd_acc} + {1'b0, sd_lvl};
          pdm_data_out <= sd_next[8];
          sd_acc       <= sd_next[7:0];
          if (pdm_clk_cnt < 64) begin
            if (sd_next[8]) pdm_ones_w0 <= pdm_ones_w0 + 1;
          end else if (pdm_clk_cnt < 128) begin
            if (sd_next[8]) pdm_ones_w1 <= pdm_ones_w1 + 1;
          end
          pdm_clk_cnt <= pdm_clk_cnt + 1;
        end else if (prev_pdm_clk && bclk_pin) begin
          pdm_hi_cnt <= pdm_hi_cnt + 1;
        end else if (prev_pdm_clk && !bclk_pin) begin
          if (pdm_hi_cnt < pdm_min_hi) pdm_min_hi = pdm_hi_cnt;
          if (pdm_hi_cnt > pdm_max_hi) pdm_max_hi = pdm_hi_cnt;
          pdm_hi_cnt <= 0;
        end
        prev_pdm_clk <= bclk_pin;
      end

      // ---------------------------------------------------------------------
      // Part C: 48.000 kHz Stereo Philips I2S Receiver (1-BCLK delay!)
      // ---------------------------------------------------------------------
      if (phase == 2) begin
        if (!prev_i2s_bclk && bclk_pin) begin
          // Posedge BCLK: latch SDATA & WS per Philips I2S spec!
          i2s_active <= 1'b1;
          if (i2s_last_rise >= 0) begin
            per = cyc - i2s_last_rise;
            if (per != 16) $display("[I2S PER ERR cyc=%0d bclk_idx=%0d hi_prev=%0d] per=%0d", cyc, i2s_bclk_cnt, i2s_max_hi, per);
            if (per < i2s_min_per) i2s_min_per = per;
            if (per > i2s_max_per) i2s_max_per = per;
          end
          i2s_last_rise <= cyc;
          i2s_hi_cnt    <= 1;
          i2s_bclk_cnt  <= i2s_bclk_cnt + 1;

          if (!i2s_seen_ws_edge) begin
            // Wait for priming WS=1 -> WS=0 transition (Philips 1-BCLK lead!)
            if (i2s_prev_ws === 1'b1 && lrclk_pin === 1'b0) begin
              i2s_seen_ws_edge <= 1'b1;
              i2s_cur_ch       <= 1'b0; // Left slot begins on NEXT BCLK posedge!
              i2s_bit_pos      <= 0;
              i2s_shift        <= 32'd0;
              $display("[I2S LOCK cyc=%0d] Philips 1-BCLK WS 1->0 edge detected!", cyc);
            end
          end else if (i2s_slot_cnt < 4) begin
            // Latch current bit (MSB-first) into 32-bit slot shift register
            reg [31:0] nxt_sh;
            nxt_sh = {i2s_shift[30:0], sdata_pin};
            if (i2s_bit_pos == 31) begin
              // Final LSB of 32-bit slot! WS MUST already have transitioned to next channel!
              if (lrclk_pin === i2s_cur_ch) begin
                $display("[I2S WS ERR cyc=%0d] Slot %0d LSB did not see Philips 1-BCLK WS flip!", cyc, i2s_slot_cnt);
              end
              i2s_rx_slots[i2s_slot_cnt] <= nxt_sh;
              i2s_rx_ch[i2s_slot_cnt]    <= i2s_cur_ch;
              $display("[I2S SLOT %0d cyc=%0d] ch=%s word=0x%08h (pcm16=0x%04h)",
                       i2s_slot_cnt, cyc, i2s_cur_ch ? "R" : "L", nxt_sh, nxt_sh[31:16]);
              i2s_slot_cnt <= i2s_slot_cnt + 1;
              i2s_cur_ch   <= lrclk_pin;
              i2s_bit_pos  <= 0;
              i2s_shift    <= 32'd0;
            end else begin
              i2s_shift   <= nxt_sh;
              i2s_bit_pos <= i2s_bit_pos + 1;
            end
          end
          i2s_prev_ws <= lrclk_pin;
        end else if (prev_i2s_bclk && bclk_pin) begin
          i2s_hi_cnt <= i2s_hi_cnt + 1;
        end else if (prev_i2s_bclk && !bclk_pin) begin
          if (i2s_hi_cnt < i2s_min_hi) i2s_min_hi = i2s_hi_cnt;
          if (i2s_hi_cnt > i2s_max_hi) i2s_max_hi = i2s_hi_cnt;
          i2s_hi_cnt <= 0;
        end
        prev_i2s_bclk <= bclk_pin;
      end
    end
  end

  // =========================================================================
  // Verification & Report
  // =========================================================================
  reg [8*512-1:0] hex_path;
  reg [23:0] exp_spdif_pcm [0:7];
  integer sf, bi, spdif_ok, spdif_jit, i2s_frames_ok, errs;
  reg [7:0]  pre_pat, exp_pre;
  reg [27:0] sf_bits;
  reg        bmc_err, prev_u, u0, u1, par_xor;
  reg [23:0] dec_pcm;
  integer    signed_pcm0, signed_pcm1;

  initial begin
    exp_spdif_pcm[0] = 24'h123456; exp_spdif_pcm[1] = 24'hABCDEF;
    exp_spdif_pcm[2] = 24'h55AA33; exp_spdif_pcm[3] = 24'hCC3355;
    exp_spdif_pcm[4] = 24'h00FF00; exp_spdif_pcm[5] = 24'hFF00FF;
    exp_spdif_pcm[6] = 24'h789ABC; exp_spdif_pcm[7] = 24'h13579B;

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory Pass-5BC gated-FF async reset sequence (hold ui_in[7:6]=2'b00 static!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    errs = 0;
    $display("======================================================================");
    $display("TRACK 10 DELIVERABLE 2: DIGITAL AUDIO WIRE-LEVEL REPORT @ 49.152 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0xAA=%b fail=%b(0x%02h) | Flash 0xEB=%0d errs=%0d/%0d hot_flash_txns=%0d",
             cyc, got_aa, got_fail, fail_b,
             u_flash.txns_eb, u_flash.err_illegal_cmd, u_flash.err_r1_mode, hot_flash_txns);

    if (!got_aa || got_fail) errs = errs + 1;
    if (u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0 || u_flash.txns_eb == 0) errs = errs + 1;
    if (hot_flash_txns != 0) errs = errs + 1;

    // -----------------------------------------------------------------------
    // Verify Part A: IEC 60958 S/PDIF BMC (8 subframes = 512 UIs)
    // -----------------------------------------------------------------------
    spdif_jit = 0;
    if (max_1t - min_1t > spdif_jit) spdif_jit = max_1t - min_1t;
    if (max_2t - min_2t > spdif_jit) spdif_jit = max_2t - min_2t;
    if (max_3t - min_3t > spdif_jit) spdif_jit = max_3t - min_3t;
    if (min_1t != 8 || max_1t != 8 || min_2t != 16 || max_2t != 16 || min_3t != 24 || max_3t != 24 ||
        spdif_timing_errs != 0) begin
      $display("[FAIL SPDIF TIMING] 1T=%0d..%0d 2T=%0d..%0d 3T=%0d..%0d errs=%0d",
               min_1t, max_1t, min_2t, max_2t, min_3t, max_3t, spdif_timing_errs);
      errs = errs + 1;
    end else begin
      $display("[OK SPDIF TIMING] 6.144 Mbaud exact: 1T=8..8 (n=%0d), 2T=16..16 (n=%0d), 3T=24..24 (n=%0d) -> 0-cyc jitter!",
               cnt_1t, cnt_2t, cnt_3t);
    end

    spdif_ok = 0;
    if (spdif_ui_cnt == 512) begin
      for (sf = 0; sf < 8; sf = sf + 1) begin
        // Extract 8-UI preamble in time order [MSB=earliest UI .. LSB=UI 7]
        pre_pat = {spdif_ui[sf*64+0], spdif_ui[sf*64+1], spdif_ui[sf*64+2], spdif_ui[sf*64+3],
                   spdif_ui[sf*64+4], spdif_ui[sf*64+5], spdif_ui[sf*64+6], spdif_ui[sf*64+7]};
        exp_pre = (sf == 0) ? 8'b1110_1000 : ((sf & 1) ? 8'b1110_0100 : 8'b1110_0010);

        // Decode 28 BMC bits [31:4] (UI 8..63)
        bmc_err = 1'b0;
        prev_u  = spdif_ui[sf*64 + 7]; // preamble end UI (0)
        sf_bits = 28'd0;
        par_xor = 1'b0;
        for (bi = 0; bi < 28; bi = bi + 1) begin
          u0 = spdif_ui[sf*64 + 8 + 2*bi];
          u1 = spdif_ui[sf*64 + 8 + 2*bi + 1];
          // IEC 60958 BMC rule: ALWAYS transition at cell boundary (u0 == ~prev_u)!
          if (u0 === prev_u) bmc_err = 1'b1;
          sf_bits[bi] = (u0 ^ u1); // 0 if no mid-bit edge, 1 if mid-bit edge
          par_xor     = par_xor ^ (u0 ^ u1);
          prev_u      = u1;
        end
        dec_pcm = sf_bits[23:0];

        if (pre_pat === exp_pre && !bmc_err && par_xor === 1'b0 &&
            sf_bits[26:24] === 3'b000 && dec_pcm === exp_spdif_pcm[sf]) begin
          spdif_ok = spdif_ok + 1;
          $display("  [SPDIF SF %0d] pre=%s(%08b) PCM24=0x%06h VUC=%b%b%b P=%b (even OK)",
                   sf, (sf==0) ? "B" : ((sf&1) ? "W" : "M"), pre_pat, dec_pcm,
                   sf_bits[24], sf_bits[25], sf_bits[26], sf_bits[27]);
        end else begin
          $display("  [FAIL SPDIF SF %0d] pre=%08b(exp %08b) bmc_err=%b par=%b PCM=0x%06h(exp 0x%06h)",
                   sf, pre_pat, exp_pre, bmc_err, par_xor, dec_pcm, exp_spdif_pcm[sf]);
        end
      end
    end else begin
      $display("[FAIL SPDIF] Expected 512 UIs, got %0d!", spdif_ui_cnt);
    end
    if (spdif_ok != 8) errs = errs + 1;

    // -----------------------------------------------------------------------
    // Verify Part B: 3.072 MHz PDM MEMS Mic RX
    // -----------------------------------------------------------------------
    $display("[PDM MIC] clks=%0d/128 per=%0d..%0d cyc hi=%0d..%0d cyc | injected ones=[%0d/64, %0d/64]",
             pdm_clk_cnt, pdm_min_per, pdm_max_per, pdm_min_hi, pdm_max_hi, pdm_ones_w0, pdm_ones_w1);
    if (pdm_clk_cnt != 128 || pdm_min_per != 16 || pdm_max_per != 16 ||
        pdm_min_hi != 8 || pdm_max_hi != 8) begin
      $display("[FAIL PDM CLK] Expected 128 clks @ exact 16..16 cyc (8..8 HI)!");
      errs = errs + 1;
    end

    // -----------------------------------------------------------------------
    // Verify Part C: 48.000 kHz Stereo Philips I2S TX
    // -----------------------------------------------------------------------
    $display("[I2S TX]  bclks=%0d per=%0d..%0d cyc hi=%0d..%0d cyc slots=%0d/4",
             i2s_bclk_cnt, i2s_min_per, i2s_max_per, i2s_min_hi, i2s_max_hi, i2s_slot_cnt);
    if (i2s_min_per != 16 || i2s_max_per != 16 || i2s_min_hi != 8 || i2s_max_hi != 8) begin
      $display("[FAIL I2S BCLK] Expected exact 16..16 cyc (8..8 HI = 3.072 MHz)!");
      errs = errs + 1;
    end

    signed_pcm0 = $signed(i2s_rx_slots[0][31:16]);
    signed_pcm1 = $signed(i2s_rx_slots[1][31:16]);
    i2s_frames_ok = 0;
    if (i2s_slot_cnt == 4) begin
      // Frame 0: Live PDM-decimated PCM samples (+16384 = 0x4000, -16384 = 0xC000)
      if (i2s_rx_ch[0] === 1'b0 && i2s_rx_ch[1] === 1'b1 &&
          i2s_rx_slots[0] === 32'h4000_0000 && i2s_rx_slots[1] === 32'hC000_0000) begin
        i2s_frames_ok = i2s_frames_ok + 1;
        $display("  [OK I2S Frame 0] L=%0d (0x%04h) R=%0d (0x%04h) [Live PDM->Zbb CPOP->I2S!]",
                 signed_pcm0, i2s_rx_slots[0][31:16], signed_pcm1, i2s_rx_slots[1][31:16]);
      end else begin
        $display("  [FAIL I2S Frame 0] L=0x%08h(ch=%b) R=0x%08h(ch=%b) exp=[0x40000000,0xC0000000]",
                 i2s_rx_slots[0], i2s_rx_ch[0], i2s_rx_slots[1], i2s_rx_ch[1]);
      end
      // Frame 1: Known stereo test words (0x5A3C, 0xA5C3)
      if (i2s_rx_ch[2] === 1'b0 && i2s_rx_ch[3] === 1'b1 &&
          i2s_rx_slots[2] === 32'h5A3C_0000 && i2s_rx_slots[3] === 32'hA5C3_0000) begin
        i2s_frames_ok = i2s_frames_ok + 1;
        $display("  [OK I2S Frame 1] L=0x%04h R=0x%04h [Bit-exact stereo test pattern!]",
                 i2s_rx_slots[2][31:16], i2s_rx_slots[3][31:16]);
      end else begin
        $display("  [FAIL I2S Frame 1] L=0x%08h(ch=%b) R=0x%08h(ch=%b) exp=[0x5A3C0000,0xA5C30000]",
                 i2s_rx_slots[2], i2s_rx_ch[2], i2s_rx_slots[3], i2s_rx_ch[3]);
      end
    end
    if (i2s_frames_ok != 2) errs = errs + 1;

    if (errs == 0) begin
      $display("RESULT T10_AUDIO_SPDIF_PDM_I2S PASS clk_mhz=49.152 spdif_subframes=%0d/8 spdif_jit=%0d pdm_pcm=[%0d,%0d] i2s_frames=%0d/2 hot_flash_txns=%0d cyc=%0d",
               spdif_ok, spdif_jit, signed_pcm0, signed_pcm1, i2s_frames_ok, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T10_AUDIO_SPDIF_PDM_I2S FAIL errs=%0d spdif=%0d/8 spdif_jit=%0d pdm_clks=%0d i2s=%0d/2 hot_flash_txns=%0d cyc=%0d",
               errs, spdif_ok, spdif_jit, pdm_clk_cnt, i2s_frames_ok, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
