`timescale 1ns/1ps
// =============================================================================
// Track 11 Demo 1 Testbench: MIL-STD-1553B (1.000 Mbps Bi-Phase Manchester II)
// Full Bidirectional Bus Controller (BC) + Remote Terminal (RT #5) Verifier
// Strictly 8-port Tiny Tapeout blackbox interface (RTL & Post-GRT SDF GLS ready!)
//   Clock:    48.0 MHz (20.833333 ns/cyc -> EXACT 24 cyc = 500.0 ns / half-bit!)
//   bootPort: 2'b00 (Quad QSPI Flash on uio[7:0], ui_in[7:6] held static!)
//   uo_out[0]=TX_P (+V), uo_out[1]=TX_N (-V), uo_out[4]=HW UART TX (baudDiv=8)
//   ui_in[0]=RX_P (+V),  ui_in[1]=RX_N (-V)
// =============================================================================
module tb_t11_mil1553;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz (off 50/62.5/75 MHz PDN notch)
  localparam real    CLK_PER_NS  = 20.833333; // 20.833333 ns/cyc
  localparam integer HB_CYC      = 24;        // EXACT 500.0 ns / half-bit (1.000 Mbps!)
  localparam integer MAX_CYC     = 200000;

  localparam [5:0] SYNC_CMD_STAT = 6'b111000;
  localparam [5:0] SYNC_DATA     = 6'b000111;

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

  // Differential RX stimulus driven by TB RT#5 (Phase A) & TB BC (Phase B):
  //   rx_pair = {RX_N, RX_P}: 2'b00=idle, 2'b01=+V, 2'b10=-V
  reg [1:0] rx_pair = 2'b00;

  // ui_in[7:6]=2'b00 (bootPort=00 static!), [5]=0 (no fault), [4]=1 (UART RX idle), [1:0]={RX_N, RX_P}
  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 2'b00, rx_pair};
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

  // DUT differential TX bus: TX_P=uo_out[0] (+V), TX_N=uo_out[1] (-V)
  // tx_pair = {TX_N, TX_P}: 2'b00=idle(0V), 2'b01=+V, 2'b10=-V, 2'b11=FORBIDDEN!
  wire [1:0] tx_pair = {uo_out[1], uo_out[0]};

  integer cyc = 0;
  reg     prev_fl_cs_n   = 1'b1;
  reg     hot_roi_active = 1'b0;
  integer hot_flash_txns = 0;

  // Differential, Timing, Sync, Manchester, Parity counters
  integer diff_errs    = 0;
  integer timing_errs  = 0;
  integer sync_errs    = 0;
  integer manch_errs   = 0;
  integer parity_errs  = 0;
  integer min_hb_cyc   = 999999;
  integer max_hb_cyc   = 0;
  integer min_sync_cyc = 999999;
  integer max_sync_cyc = 0;

  // Captured DUT bursts (Burst 0 = Phase A 3 words; Burst 1 = Phase B 2 words)
  integer    burst_cnt = 0;
  reg        tx_active = 1'b0;
  reg  [1:0] tx_prev   = 2'b00;
  integer    tx_t0     = 0;
  integer    seg_t0    = 0;
  reg        hb_buf [0:127];
  integer    hb_cnt    = 0;

  integer    bc_tx_words    = 0;
  integer    rt_reply_words = 0;
  reg [15:0] bc_words   [0:3];
  reg [5:0]  bc_syncs   [0:3];
  reg [15:0] rt_words   [0:3];
  reg [5:0]  rt_syncs   [0:3];
  integer    phase_b_cmd_end_cyc  = 0;
  integer    phase_b_tx_start_cyc = 0;
  real       rt_resp_gap_us       = 0.0;
  real       rt_resp_mid_us       = 0.0;

  // TB Differential TX generator (drives ui_in[1:0] for Phase A Status & Phase B Cmd)
  reg        stim_active = 1'b0;
  integer    stim_stage  = 0; // 0=idle, 1=wait Phase A gap, 2=send Status, 3=wait Phase B gap, 4=send Cmd, 5=done
  integer    stim_timer  = 0;
  reg [39:0] stim_word   = 40'h0;
  integer    stim_hb_idx = 0;
  integer    stim_sub    = 0;

  // Helper: build 40-bit MSB-first MIL-STD-1553B half-bit vector (bit 39 transmitted first!)
  function [39:0] build_1553_word;
    input [5:0]  sync6;
    input [15:0] payload;
    integer i, ones;
    reg [39:0] v;
    reg par;
    begin
      v[39:34] = sync6;
      ones = 0;
      for (i = 15; i >= 0; i = i - 1) begin
        if (payload[i]) begin
          v[2 + 2*i + 1] = 1'b1; // +V
          v[2 + 2*i]     = 1'b0; // -V
          ones = ones + 1;
        end else begin
          v[2 + 2*i + 1] = 1'b0; // -V
          v[2 + 2*i]     = 1'b1; // +V
        end
      end
      par = (ones & 1) ? 1'b0 : 1'b1; // Odd parity
      v[1] = par;
      v[0] = ~par;
      build_1553_word = v;
    end
  endfunction

  // Decode a 40-half-bit MIL-STD-1553B word captured in hb_buf[base .. base+39]
  task decode_captured_word;
    input  integer base;
    input  [5:0]   exp_sync;
    output [5:0]   got_sync;
    output [15:0]  got_data;
    output         word_ok;
    integer i, ones;
    reg h0, h1, par_bit, exp_par;
    begin
      word_ok = 1'b1;
      for (i = 0; i < 6; i = i + 1) got_sync[5 - i] = hb_buf[base + i];
      if (got_sync !== exp_sync) begin
        $display("[1553 SYNC ERR] base=%0d got_sync=%06b exp=%06b", base, got_sync, exp_sync);
        sync_errs = sync_errs + 1;
        word_ok = 1'b0;
      end
      ones = 0;
      for (i = 0; i < 16; i = i + 1) begin
        h0 = hb_buf[base + 6 + 2*i];
        h1 = hb_buf[base + 6 + 2*i + 1];
        if (h0 === h1) begin
          $display("[1553 MANCH ERR] base=%0d bit=%0d h0=%b h1=%b", base, 15 - i, h0, h1);
          manch_errs = manch_errs + 1;
          word_ok = 1'b0;
          got_data[15 - i] = h0;
        end else begin
          got_data[15 - i] = h0; // 10 -> 1, 01 -> 0
          if (h0) ones = ones + 1;
        end
      end
      h0 = hb_buf[base + 38];
      h1 = hb_buf[base + 39];
      exp_par = (ones & 1) ? 1'b0 : 1'b1;
      if (h0 === h1) begin
        $display("[1553 PAR MANCH ERR] base=%0d h0=%b h1=%b", base, h0, h1);
        parity_errs = parity_errs + 1;
        word_ok = 1'b0;
      end else begin
        par_bit = h0;
        if (par_bit !== exp_par) begin
          $display("[1553 PAR ERR] base=%0d data=0x%04h got_p=%b exp_p=%b", base, got_data, par_bit, exp_par);
          parity_errs = parity_errs + 1;
          word_ok = 1'b0;
        end
      end
    end
  endtask

  // UART capture: expect 4 telemetry bytes {st_lo, st_hi, cmd_lo, cmd_hi} then 0xAA
  reg [7:0] uart_log [0:15];
  integer   uart_cnt  = 0;
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  always @(posedge clk) begin : main_proc
    integer rel, idx_hb, phase_hb, seg_len, mult_k, rem_err, widx;
    reg [5:0]  gsync;
    reg [15:0] gdata;
    reg        wok;

    cyc <= cyc + 1;

    if (!rst_n) begin
      prev_fl_cs_n   <= 1'b1;
      hot_roi_active <= 1'b0;
      tx_active      <= 1'b0;
      tx_prev        <= 2'b00;
      rx_pair        <= 2'b00;
      stim_stage     <= 0;
      stim_timer     <= 0;
    end else begin
      // 1. Differential forbidden-state checker (11 or X/Z on TX_P/TX_N!)
      if (tx_pair === 2'b11 || (^tx_pair === 1'bx)) begin
        $display("[1553 DIFF ERR] cyc=%0d illegal tx_pair=%b", cyc, tx_pair);
        diff_errs <= diff_errs + 1;
      end

      // 2. Hard Flash CS0# counter across entire hot Phase A + Phase B window!
      if (hot_roi_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[1553 FLASH MISS] cyc=%0d CS0# fell during active 1553B ROI!", cyc);
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 3. Wire-level MIL-STD-1553B TX Capture & Exact 24-cyc/hb Grid Verifier
      if (!tx_active) begin
        if (tx_pair == 2'b01 || tx_pair == 2'b10) begin
          tx_active      <= 1'b1;
          hot_roi_active <= 1'b1;
          tx_t0          <= cyc;
          seg_t0         <= cyc;
          hb_cnt         <= 0;
          if (burst_cnt == 1) begin
            phase_b_tx_start_cyc <= cyc;
            rt_resp_gap_us = (cyc - phase_b_cmd_end_cyc) * CLK_PER_NS / 1000.0;
            // Official MIL-STD-1553B mid-parity-to-mid-sync response time:
            //   mid-parity was 24 cyc before cmd_end; mid-sync is 72 cyc after tx_start
            rt_resp_mid_us = ((cyc + 72) - (phase_b_cmd_end_cyc - 24)) * CLK_PER_NS / 1000.0;
            $display("[PHASE B RT REPLY START] cyc=%0d quiet_gap=%0d cyc (%.2f us) mid_to_mid=%.2f us",
                     cyc, cyc - phase_b_cmd_end_cyc, rt_resp_gap_us, rt_resp_mid_us);
          end
        end
      end else begin
        rel = cyc - tx_t0;

        // Check every differential transition for exact multiple of 24 cycles!
        if (tx_pair !== tx_prev) begin
          seg_len = cyc - seg_t0;
          seg_t0  <= cyc;
          mult_k  = (seg_len + (HB_CYC / 2)) / HB_CYC;
          if (mult_k < 1) mult_k = 1;
          rem_err = seg_len - (mult_k * HB_CYC);
          if (rem_err < 0) rem_err = -rem_err;
          if (mult_k == 1) begin
            if (seg_len < min_hb_cyc) min_hb_cyc = seg_len;
            if (seg_len > max_hb_cyc) max_hb_cyc = seg_len;
          end else if (mult_k == 3) begin
            if (seg_len < min_sync_cyc) min_sync_cyc = seg_len;
            if (seg_len > max_sync_cyc) max_sync_cyc = seg_len;
          end
          if (rem_err != 0) begin
            $display("[1553 TIMING ERR] burst=%0d cyc=%0d seg_len=%0d cyc (exp %0d = %0d*24)",
                     burst_cnt, cyc, seg_len, mult_k * HB_CYC, mult_k);
            timing_errs <= timing_errs + 1;
          end
        end

        if (tx_pair == 2'b00) begin
          // Burst ended! Decode all words captured in hb_buf[0 .. hb_cnt-1]
          tx_active <= 1'b0;
          if (burst_cnt == 0) begin
            // Phase A: Expect 3 contiguous words (120 half-bits): Cmd 0x2842 + Data 0xA55A + Data 0x1234
            if (hb_cnt != 120) begin
              $display("[PHASE A LEN ERR] got %0d hb (exp 120)", hb_cnt);
              timing_errs <= timing_errs + 1;
            end else begin
              for (widx = 0; widx < 3; widx = widx + 1) begin
                decode_captured_word(widx * 40, (widx == 0) ? SYNC_CMD_STAT : SYNC_DATA, gsync, gdata, wok);
                bc_syncs[widx] = gsync;
                bc_words[widx] = gdata;
                if (wok) bc_tx_words = bc_tx_words + 1;
                $display("[PHASE A BC TX WORD %0d] sync=%06b data=0x%04h ok=%b", widx, gsync, gdata, wok);
              end
            end
            // Schedule Phase A RT#5 Status Word reply after exact 6.0 us (288 cyc) gap!
            stim_stage <= 1;
            stim_timer <= 288;
          end else if (burst_cnt == 1) begin
            // Phase B: Expect 2 contiguous words (80 half-bits): Status 0x2800 + Telemetry Data 0x5A3C
            hot_roi_active <= 1'b0; // Both Phase A and Phase B complete!
            if (hb_cnt != 80) begin
              $display("[PHASE B LEN ERR] got %0d hb (exp 80)", hb_cnt);
              timing_errs <= timing_errs + 1;
            end else begin
              for (widx = 0; widx < 2; widx = widx + 1) begin
                decode_captured_word(widx * 40, (widx == 0) ? SYNC_CMD_STAT : SYNC_DATA, gsync, gdata, wok);
                rt_syncs[widx] = gsync;
                rt_words[widx] = gdata;
                if (wok) rt_reply_words = rt_reply_words + 1;
                $display("[PHASE B RT TX WORD %0d] sync=%06b data=0x%04h ok=%b", widx, gsync, gdata, wok);
              end
            end
          end
          burst_cnt <= burst_cnt + 1;
        end else begin
          // Sample dead center of each 24-cycle half-bit: rel = idx*24 + 12
          idx_hb   = rel / HB_CYC;
          phase_hb = rel % HB_CYC;
          if (phase_hb == (HB_CYC / 2) && idx_hb < 128) begin
            hb_buf[idx_hb] <= (tx_pair == 2'b01) ? 1'b1 : 1'b0; // 1=+V, 0=-V
            hb_cnt         <= idx_hb + 1;
          end
        end
      end
      tx_prev <= tx_pair;

      // 4. TB Differential Stimulus FSM (Phase A RT#5 Status + Phase B BC Command)
      case (stim_stage)
        1: begin // Wait 6.0 us (288 cyc) MIL-STD-1553B inter-message gap before RT#5 Status
          if (stim_timer <= 1) begin
            stim_word   <= build_1553_word(SYNC_CMD_STAT, 16'h2800);
            stim_hb_idx <= 0;
            stim_sub    <= 0;
            stim_stage  <= 2;
            $display("[PHASE A TB RT#5] cyc=%0d Sending Status Word 0x2800 (gap=6.00 us)", cyc);
          end else begin
            stim_timer <= stim_timer - 1;
          end
        end
        2: begin // Transmit 40 half-bits of Status Word 0x2800 at exact 24 cyc/hb
          rx_pair <= stim_word[39 - stim_hb_idx] ? 2'b01 : 2'b10;
          if (stim_sub == HB_CYC - 1) begin
            stim_sub <= 0;
            if (stim_hb_idx == 39) begin
              stim_stage <= 3;
              stim_timer <= 384; // 8.0 us idle gap before Phase B BC Command!
            end else begin
              stim_hb_idx <= stim_hb_idx + 1;
            end
          end else begin
            stim_sub <= stim_sub + 1;
          end
        end
        3: begin // Idle 00 gap between Phase A and Phase B
          rx_pair <= 2'b00;
          if (stim_timer <= 1) begin
            stim_word   <= build_1553_word(SYNC_CMD_STAT, 16'h2C61);
            stim_hb_idx <= 0;
            stim_sub    <= 0;
            stim_stage  <= 4;
            $display("[PHASE B TB BC]   cyc=%0d Sending Transmit Cmd 0x2C61 (RT=5, T/R=1, SA=3, WC=1)", cyc);
          end else begin
            stim_timer <= stim_timer - 1;
          end
        end
        4: begin // Transmit 40 half-bits of BC Command Word 0x2C61 at exact 24 cyc/hb
          rx_pair <= stim_word[39 - stim_hb_idx] ? 2'b01 : 2'b10;
          if (stim_sub == HB_CYC - 1) begin
            stim_sub <= 0;
            if (stim_hb_idx == 39) begin
              stim_stage          <= 5;
              phase_b_cmd_end_cyc <= cyc + 1;
            end else begin
              stim_hb_idx <= stim_hb_idx + 1;
            end
          end else begin
            stim_sub <= stim_sub + 1;
          end
        end
        5: begin
          rx_pair <= 2'b00;
        end
        default: rx_pair <= 2'b00;
      endcase

      // 5. HW UART TX Capture
      if (rx_v) begin
        $display("[T11-1553B cyc=%0d] UART=0x%02h", cyc, rx_b);
        if (rx_b == 8'hAA) got_aa <= 1'b1;
        else if ((rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= rx_b;
        end else if (uart_cnt < 16) begin
          uart_log[uart_cnt] <= rx_b;
          uart_cnt           <= uart_cnt + 1;
        end
      end
    end
  end

  reg [8*512-1:0] hex_path;
  reg [15:0] dut_rt_status_rx, dut_rt_cmd_rx;
  reg bc_ok, rt_ok, resp_ok, sync_ok, parity_ok, passed;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (ui_in[7:6] = 2'b00 static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (20) @(posedge clk);

    dut_rt_status_rx = (uart_cnt >= 2) ? {uart_log[1], uart_log[0]} : 16'h0000;
    dut_rt_cmd_rx    = (uart_cnt >= 4) ? {uart_log[3], uart_log[2]} : 16'h0000;

    bc_ok     = (bc_tx_words == 3) && (bc_words[0] == 16'h2842) &&
                (bc_words[1] == 16'hA55A) && (bc_words[2] == 16'h1234) &&
                (dut_rt_status_rx == 16'h2800);
    rt_ok     = (rt_reply_words == 2) && (rt_words[0] == 16'h2800) &&
                (rt_words[1] == 16'h5A3C) && (dut_rt_cmd_rx == 16'h2C61);
    resp_ok   = (rt_resp_gap_us >= 4.0 && rt_resp_gap_us <= 12.0) &&
                (rt_resp_mid_us >= 4.0 && rt_resp_mid_us <= 12.0);
    sync_ok   = (sync_errs == 0) && (min_sync_cyc == 72) && (max_sync_cyc == 72);
    parity_ok = (parity_errs == 0) && (manch_errs == 0);

    passed = got_aa && !got_fail && bc_ok && rt_ok && resp_ok && sync_ok && parity_ok &&
             (diff_errs == 0) && (timing_errs == 0) &&
             (min_hb_cyc == 24) && (max_hb_cyc == 24) &&
             (hot_flash_txns == 0) &&
             (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    $display("MIL1553B_STATS bursts=%0d bc_tx=%0d rt_reply=%0d hb=%0d..%0dcyc sync3=%0d..%0dcyc resp_gap=%.2fus resp_mid=%.2fus diff_errs=%0d timing_errs=%0d sync_errs=%0d manch_errs=%0d par_errs=%0d hot_flash=%0d",
             burst_cnt, bc_tx_words, rt_reply_words, min_hb_cyc, max_hb_cyc, min_sync_cyc, max_sync_cyc,
             rt_resp_gap_us, rt_resp_mid_us, diff_errs, timing_errs, sync_errs, manch_errs, parity_errs, hot_flash_txns);

    if (passed) begin
      $display("RESULT T11_MIL1553B PASS clk_mhz=48.0 bc_tx_words=%0d rt_status_rx=0x%04h rt_cmd_rx=0x%04h rt_reply_words=%0d rt_resp_us=%.2f hb_cyc=%0d..%0d sync_ok=%0d parity_ok=%0d diff_errs=%0d hot_flash_txns=%0d cyc=%0d",
               bc_tx_words, dut_rt_status_rx, dut_rt_cmd_rx, rt_reply_words,
               rt_resp_mid_us, min_hb_cyc, max_hb_cyc,
               sync_ok ? 1 : 0, parity_ok ? 1 : 0, diff_errs, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T11_MIL1553B FAIL got_aa=%b got_fail=%b(0x%02h) bc_ok=%b rt_ok=%b resp_ok=%b sync_ok=%b par_ok=%b hb=%0d..%0d diff=%0d timing=%0d hot_flash=%0d cyc=%0d",
               got_aa, got_fail, fail_code, bc_ok, rt_ok, resp_ok, sync_ok, parity_ok,
               min_hb_cyc, max_hb_cyc, diff_errs, timing_errs, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
