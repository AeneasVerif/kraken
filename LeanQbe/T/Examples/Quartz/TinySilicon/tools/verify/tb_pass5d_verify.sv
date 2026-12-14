`timescale 1ns/1ps
// =============================================================================
// Pass-5D Comprehensive External-Pin Silicon Verification Testbench
// (`tb_pass5d_verify.sv`) — Covers ALL 6 Pass-5D Scenarios (S1..S6):
//   Pass 1 (`bootPort=00`, `RAW_RT_DLY_NS=0.0`):
//     - S1 (A1+A2): rawCsHold=0 legacy compat; rawCsHold=1 unbroken CS2# (sb+sh+sw)
//       & CS1# CPOL=1 Mode-2 (sh+sb, 0 false clock edge, t_CSH >= 1 T_clk);
//       unexpected cold I-Cache Flash miss while CS2# & CS1# held LOW proving >=1
//       full PRE_CS dead-time cycle & continuous R7 3-way CS# mutex; S1e CS2#<->CS1#.
//     - S2 (F): RAW_SPI CPHA=0 Mode 0 & Mode 2 with slowDiv=0 (/2), rxLate=1 @ 0ns
//       + CPHA=1 Modes 1 & 3 non-regression.
//     - S3a/S3b (B): bootPort=00 BIO-Light drive/read on uio[7:6], immediate QSPI
//       CS2#/CS1# override, T4 uio[5:0] Flash lock (uio_oe[5:0]===6'b001001).
//   Pass 2 (`bootPort=00`, `RAW_RT_DLY_NS=19.0`, +6ns CS#-vs-SCK skew, +2ns t_V):
//     - Re-verifies S1 + S2 (rxLate=1 @ 50 MHz /2 + R83-H1 ±3ns CPOL=1 t_CSH) + S3.
//   Pass 3 (`bootPort=11`, Safe-Boot SRAM-Free):
//     - S3c (B): Proves Safe-Boot locks ALL uio[7:0] (uio_oe===8'hC9 at idle).
//   Pass 4 (`bootPort=10`, 1-bit SPI Flash):
//     - S4 (C): IO_CFG[27]=bioHiEn=0 compat (w/ bio9En=1), bioHiEn=1 unmasked 1-cyc
//       bioOut[10:9] toggles via x21/x22/x23 w/ bioMask=0 & uio[7:6] unchanged,
//       dacPwmEn/adcFbEn top priority over bioHiEn.
//     - S5 (D0): qwait 0xF (WAIT_UIO_HIGH) + timer deadline escape.
//     - S6 (D1): IO_CFG[26]=edgeSrcUio=0 legacy ui_in compat; edgeSrcUio=1 qwait 0x3
//       (WAIT_UIO_EDGE), qwait 0xB (WAIT_UIO_RISE), and non-vacuous deep WFI AON wake.
// =============================================================================
module tb_pass5d_verify;
  real clk_period_ns = 20.0;
  real raw_rt_dly_ns = 0.0;
  real dly_out = 0.0, dly_out_cs = 0.0, dly_in = 0.0, slave_tv = 0.0;

  reg clk = 1'b0, rst_n = 1'b0, ena = 1'b1;
  reg [1:0] tb_boot_mode = 2'b00;
  reg [7:0] ui_in_drv    = 8'h10;
  reg [7:0] uio_in_drv   = 8'hFF;
  reg [7:0] uio_in_dut   = 8'h00;
  wire [7:0] ui_in_dut;
  wire [7:0] uo_out, uio_out, uio_oe;

  always #(clk_period_ns / 2.0) clk = ~clk;

  tt_um_tv0bio_harvard u_dut (
`ifdef USE_POWER_PINS
    .VPWR   (1'b1),
    .VGND   (1'b0),
`endif
    .ui_in  (ui_in_dut),
    .uo_out (uo_out),
    .uio_in (uio_in_dut),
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
      $display("[TB-P5D] Annotating SDF: %0s", sdf_file);
      $sdf_annotate(sdf_file, u_dut);
    end
  end
`endif

  // ===========================================================================
  // Pin Muxing & Transport-Delay External Shell
  // ===========================================================================
  wire is_stock = (tb_boot_mode == 2'b00 || tb_boot_mode == 2'b11);
  wire dut_cs0_n = is_stock ? ((uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1) : uo_out[0];
  wire dut_cs1_n = is_stock ? ((uio_oe[6] === 1'b1) ? uio_out[6] : 1'b1) : 1'b1;
  wire dut_cs2_n = is_stock ? ((uio_oe[7] === 1'b1) ? uio_out[7] : 1'b1) : 1'b1;
  wire dut_sck   = is_stock ? ((uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0) : uo_out[1];
  wire [3:0] dut_sd = is_stock ? {
    (uio_oe[5] === 1'b1) ? uio_out[5] : 1'b1,
    (uio_oe[4] === 1'b1) ? uio_out[4] : 1'b1,
    (uio_oe[2] === 1'b1) ? uio_out[2] : 1'b0,
    (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b0
  } : {3'b110, uo_out[3]};

  reg ext_cs0_n = 1'b1, ext_cs1_n = 1'b1, ext_cs2_n = 1'b1, ext_sck = 1'b0;
  reg [3:0] ext_sd = 4'hC;
  // Pass 2 adds +6.0ns CS#-late vs SCK-early skew (±3ns worst-case [R83-H1] t_CSH stress!)
  always @(dut_cs0_n) ext_cs0_n <= #(dly_out_cs) dut_cs0_n;
  always @(dut_cs1_n) ext_cs1_n <= #(dly_out_cs) dut_cs1_n;
  always @(dut_cs2_n) ext_cs2_n <= #(dly_out_cs) dut_cs2_n;
  always @(dut_sck)   ext_sck   <= #(dly_out)    dut_sck;
  always @(dut_sd[0]) ext_sd[0] <= #(dly_out) dut_sd[0];
  always @(dut_sd[1]) ext_sd[1] <= #(dly_out) dut_sd[1];
  always @(dut_sd[2]) ext_sd[2] <= #(dly_out) dut_sd[2];
  always @(dut_sd[3]) ext_sd[3] <= #(dly_out) dut_sd[3];

  // ===========================================================================
  // 1. W25Q128JV Flash Model (0x03 1-bit & 0xEB Quad, works in both 00/11 and 10!)
  // ===========================================================================
  reg [7:0]  flash_mem [0:4095];
  reg [3:0]  flash_sd_out = 4'h0;
  reg        flash_sd_oe  = 1'b0;
  integer    fl_cnt = 0;
  reg [7:0]  fl_cmd = 8'h00;
  reg [23:0] fl_addr = 24'h0;

  always @(posedge ext_cs0_n or negedge rst_n) begin
    if (!rst_n || ext_cs0_n) begin
      fl_cnt <= 0; fl_cmd <= 8'h00; flash_sd_oe <= 1'b0; flash_sd_out <= 4'h0;
    end
  end

  always @(posedge ext_sck) if (rst_n && !ext_cs0_n) begin
    if (fl_cnt < 8) fl_cmd <= {fl_cmd[6:0], ext_sd[0]};
    else if (fl_cmd == 8'h03 && fl_cnt < 32) fl_addr <= {fl_addr[22:0], ext_sd[0]};
    else if (fl_cmd == 8'hEB && fl_cnt < 14) fl_addr <= {fl_addr[19:0], ext_sd};
    fl_cnt <= fl_cnt + 1;
  end

  always @(negedge ext_sck) if (rst_n && !ext_cs0_n) begin : fl_drv
    integer fbit; reg [7:0] fb;
    if (fl_cmd == 8'h03 && fl_cnt >= 32) begin
      fbit = (fl_cnt - 32) % 8;
      fb   = flash_mem[(fl_addr + (fl_cnt - 32)/8) & 12'hFFF];
      flash_sd_oe  <= #(slave_tv) 1'b1;
      flash_sd_out <= #(slave_tv) {2'b11, fb[7 - fbit], 1'b0};
    end else if (fl_cmd == 8'hEB && fl_cnt >= 20) begin
      fb = flash_mem[(fl_addr + (fl_cnt - 20)/2) & 12'hFFF];
      flash_sd_oe  <= #(slave_tv) 1'b1;
      flash_sd_out <= #(slave_tv) ((((fl_cnt - 20) % 2) == 0) ? fb[7:4] : fb[3:0]);
    end else begin
      flash_sd_oe <= 1'b0;
    end
  end

  // ===========================================================================
  // 2. Multi-Byte Programmable Raw-SPI Slave Model (CS2# & CS1#, Modes 0..3)
  // ===========================================================================
  reg        raw_en       = 1'b0;
  reg        raw_sel_cs2  = 1'b1;
  reg        raw_cpol     = 1'b0;
  reg        raw_cpha     = 1'b0;
  integer    raw_exp_len  = 0;
  reg [7:0]  raw_exp_tx [0:15];
  reg [7:0]  raw_resp_rx[0:15];
  integer    raw_byte_idx = 0;
  integer    raw_bit_idx  = 0;
  integer    raw_total_edges = 0;
  integer    raw_frames   = 0;
  reg [7:0]  raw_rx_sh    = 8'h00;
  reg [7:0]  raw_tx_sh    = 8'h00;
  reg        raw_miso_oe  = 1'b0;
  reg        raw_miso_bit = 1'b0;

  integer err_raw = 0, err_cpol = 0, err_r7_mutex = 0, err_r7_dead = 0;
  integer err_pin = 0, err_x = 0, err_fw = 0;
  integer stat_cs2_miss_clean = 0, stat_cs1_miss_clean = 0;
  integer stat_cs2_to_cs1_clean = 0, stat_cs1_to_cs2_clean = 0;
  integer stat_cpol1_tcsh_ok = 0;
  reg     cpol1_tcsh_armed = 1'b0;
  real    cpol1_cs_rise_t  = -1000.0;

  wire ext_raw_cs_n = raw_sel_cs2 ? ext_cs2_n : ext_cs1_n;

  always @(negedge ext_raw_cs_n) if (rst_n && raw_en && is_stock) begin
    if (ext_sck !== raw_cpol) begin
      $display("[FAIL CPOL-ASSERT] ext_sck=%b != raw_cpol=%b at CS# fall @ %.2fns", ext_sck, raw_cpol, $realtime);
      err_cpol = err_cpol + 1;
    end
    raw_bit_idx = 0;
    raw_rx_sh   = 8'h00;
    raw_tx_sh   = (raw_byte_idx < 16) ? raw_resp_rx[raw_byte_idx] : 8'h00;
    raw_miso_oe = 1'b1;
    raw_miso_bit <= #(slave_tv) (raw_cpha ? 1'b0 : raw_tx_sh[7]);
  end

  always @(posedge ext_sck or negedge ext_sck) if (rst_n && raw_en && is_stock && !ext_raw_cs_n) begin : raw_clk_blk
    reg lead;
    lead = (ext_sck !== raw_cpol);
    if ((raw_cpha == 1'b0 && lead) || (raw_cpha == 1'b1 && !lead)) begin
      raw_rx_sh = {raw_rx_sh[6:0], ext_sd[0]};
      raw_bit_idx = raw_bit_idx + 1;
      raw_total_edges = raw_total_edges + 1;
      if (raw_bit_idx == 8) begin
        if (raw_byte_idx >= raw_exp_len || raw_rx_sh !== raw_exp_tx[raw_byte_idx]) begin
          $display("[FAIL RAW-TX] byte[%0d] got=0x%02h exp=0x%02h (len=%0d) @ %.2fns",
                   raw_byte_idx, raw_rx_sh, (raw_byte_idx < 16) ? raw_exp_tx[raw_byte_idx] : 8'hXX,
                   raw_exp_len, $realtime);
          err_raw = err_raw + 1;
        end
        raw_byte_idx = raw_byte_idx + 1;
        raw_bit_idx  = 0;
      end
    end else begin
      if (raw_bit_idx == 0) begin
        raw_tx_sh = (raw_byte_idx < 16) ? raw_resp_rx[raw_byte_idx] : 8'h00;
        raw_miso_bit <= #(slave_tv) raw_tx_sh[7];
      end else begin
        raw_tx_sh = {raw_tx_sh[6:0], 1'b0};
        raw_miso_bit <= #(slave_tv) raw_tx_sh[7];
      end
    end
  end

  always @(posedge ext_raw_cs_n) if (rst_n && raw_en && is_stock) begin
    if (ext_sck !== raw_cpol) begin
      $display("[FAIL CPOL-DEASSERT] ext_sck=%b != raw_cpol=%b at CS# rise (skew=%.1fns) @ %.2fns",
               ext_sck, raw_cpol, dly_out_cs - dly_out, $realtime);
      err_cpol = err_cpol + 1;
    end
    if (raw_cpol == 1'b1) begin
      cpol1_cs_rise_t  = $realtime;
      cpol1_tcsh_armed = 1'b1;
    end
    if (raw_bit_idx != 0) begin
      $display("[FAIL RAW-PARTIAL] CS# rose mid-byte (bit_idx=%0d) @ %.2fns", raw_bit_idx, $realtime);
      err_raw = err_raw + 1;
    end
    raw_frames  = raw_frames + 1;
    raw_miso_oe = 1'b0;
  end

  // [R83-H1] Explicit CPOL=1 t_CSH >= 1 T_clk hold check across CS# rise (even under ±3ns skew!)
  always @(negedge ext_sck) if (rst_n && is_stock && cpol1_tcsh_armed) begin : chk_cpol1_tcsh
    real dt, min_req;
    dt = $realtime - cpol1_cs_rise_t;
    min_req = clk_period_ns - (dly_out_cs - dly_out) - 1.5;
    if (dt < min_req) begin
      $display("[FAIL CPOL1-tCSH] SCK fell only %.2fns (<%.2fns req, skew=%.1fns) after CS# rise @ %.2fns",
               dt, min_req, dly_out_cs - dly_out, $realtime);
      err_cpol = err_cpol + 1;
    end else begin
      stat_cpol1_tcsh_ok = stat_cpol1_tcsh_ok + 1;
    end
    cpol1_tcsh_armed = 1'b0;
  end

  // ===========================================================================
  // Return-Path Mux into DUT uio_in & ui_in
  // ===========================================================================
  wire [3:0] slave_sd =
    (!ext_cs0_n && flash_sd_oe) ? flash_sd_out :
    (raw_en && !ext_raw_cs_n && raw_miso_oe) ? {2'b00, raw_miso_bit, 1'b0} : 4'h0;

  reg [3:0] slave_sd_dly = 4'h0;
  always @(slave_sd[0]) slave_sd_dly[0] <= #(dly_in) slave_sd[0];
  always @(slave_sd[1]) slave_sd_dly[1] <= #(dly_in) slave_sd[1];
  always @(slave_sd[2]) slave_sd_dly[2] <= #(dly_in) slave_sd[2];
  always @(slave_sd[3]) slave_sd_dly[3] <= #(dly_in) slave_sd[3];

  always @(*) begin
    if (is_stock) begin
      uio_in_dut = {uio_in_drv[7:6], slave_sd_dly[3], slave_sd_dly[2], 1'b0, slave_sd_dly[1], slave_sd_dly[0], 1'b0};
    end else begin
      uio_in_dut = uio_in_drv;
    end
  end
  assign ui_in_dut = is_stock ? {tb_boot_mode, ui_in_drv[5:0]}
                              : {tb_boot_mode, ui_in_drv[5:1], (!ext_cs0_n && flash_sd_oe) ? slave_sd_dly[1] : 1'b0};

  // ===========================================================================
  // Continuous R7 3-Way CS# Mutex & Dead-Time (PRE_CS) + 0-X + S4b Burst Monitor
  // ===========================================================================
  function has_xz8;
    input [7:0] v;
    begin has_xz8 = (^v === 1'bx); end
  endfunction

  reg mon_en = 1'b0;
  reg [1:0] last_cs_owner = 2'd0; // 0=none, 1=CS0, 2=CS1, 3=CS2
  integer all_cs_high_cyc = 0;
  integer s1d_stage = 0;          // 1=CS2 miss armed, 2=CS1 miss armed

  // S4b 1-cycle toggle burst monitor on uo_out[7:6]
  reg s4b_mon = 1'b0;
  reg [1:0] s4b_prev = 2'b00;
  integer s4b_toggles = 0, s4b_cur_w = 0, s4b_min_w = 999;

  always @(negedge clk) if (mon_en && rst_n) begin : live_monitors
    reg a0, a1, a2;
    reg [1:0] cur_cs_owner;
    if (has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
      if (err_x < 5) $display("[FAIL 0-X] uo=%b uio_out=%b uio_oe=%b @ %.2fns", uo_out, uio_out, uio_oe, $realtime);
      err_x = err_x + 1;
    end
    if (is_stock) begin
      a0 = (dut_cs0_n === 1'b0);
      a1 = (dut_cs1_n === 1'b0) && (tb_boot_mode == 2'b11 || raw_en);
      a2 = (dut_cs2_n === 1'b0) && (tb_boot_mode == 2'b11 || raw_en);
      if ((a0 && a1) || (a0 && a2) || (a1 && a2)) begin
        if (err_r7_mutex < 5)
          $display("[FAIL R7-MUTEX] CS overlap cs0=%b cs1=%b cs2=%b @ %.2fns", dut_cs0_n, dut_cs1_n, dut_cs2_n, $realtime);
        err_r7_mutex = err_r7_mutex + 1;
      end
      if (!a0 && !a1 && !a2) begin
        all_cs_high_cyc = all_cs_high_cyc + 1;
      end else begin
        cur_cs_owner = a0 ? 2'd1 : (a1 ? 2'd2 : 2'd3);
        // Generalized R7 dead-time check on EVERY CS_a -> CS_b (a != b) owner switch!
        if (last_cs_owner != 2'd0 && cur_cs_owner != last_cs_owner) begin
          if (all_cs_high_cyc < 1) begin
            $display("[FAIL R7-DEADTIME] CS_owner %0d -> %0d with 0 dead cycles @ %.2fns",
                     last_cs_owner, cur_cs_owner, $realtime);
            err_r7_dead = err_r7_dead + 1;
          end else begin
            if (cur_cs_owner == 2'd1 && last_cs_owner == 2'd3 && s1d_stage == 1) stat_cs2_miss_clean = stat_cs2_miss_clean + 1;
            if (cur_cs_owner == 2'd1 && last_cs_owner == 2'd2 && s1d_stage == 2) stat_cs1_miss_clean = stat_cs1_miss_clean + 1;
            if (cur_cs_owner == 2'd2 && last_cs_owner == 2'd3) stat_cs2_to_cs1_clean = stat_cs2_to_cs1_clean + 1;
            if (cur_cs_owner == 2'd3 && last_cs_owner == 2'd2) stat_cs1_to_cs2_clean = stat_cs1_to_cs2_clean + 1;
          end
        end
        last_cs_owner = cur_cs_owner;
        all_cs_high_cyc = 0;
      end
    end
    if (s4b_mon) begin
      if (uo_out[7:6] !== s4b_prev) begin
        if (s4b_toggles > 0 && s4b_cur_w < s4b_min_w) s4b_min_w = s4b_cur_w;
        s4b_toggles = s4b_toggles + 1;
        s4b_prev = uo_out[7:6];
        s4b_cur_w = 1;
      end else begin
        s4b_cur_w = s4b_cur_w + 1;
      end
    end
  end

  // ===========================================================================
  // UART TX Decoder on uo_out[4] (baudDiv=8, 8N1) + Scheduled Stimulus Driver
  // ===========================================================================
  reg uart_busy = 1'b0, uart_prev = 1'b1, uart_got = 1'b0;
  integer uart_cnt = 0, uart_bit = 0;
  reg [7:0] uart_sh = 8'h00, uart_byte = 8'h00;

  reg [3:0] sched_id = 4'd0;
  integer   sched_age = 0;

  always @(negedge clk) if (mon_en && rst_n) begin
    uart_got <= 1'b0;
    if (!uart_busy) begin
      if (uart_prev === 1'b1 && uo_out[4] === 1'b0) begin
        uart_busy <= 1'b1; uart_cnt <= 1; uart_bit <= 0; uart_sh <= 8'h00;
      end
    end else begin
      if (uart_cnt == 4 && uart_bit == 0) begin
        if (uo_out[4] !== 1'b0) uart_busy <= 1'b0;
        else begin uart_cnt <= uart_cnt + 1; end
      end else if (uart_cnt == 12 + uart_bit * 8 && uart_bit < 8) begin
        uart_sh[uart_bit] <= uo_out[4];
        uart_bit <= uart_bit + 1;
        uart_cnt <= uart_cnt + 1;
      end else if (uart_bit == 8 && uart_cnt >= 12 + 8 * 8) begin
        uart_byte <= uart_sh;
        uart_got  <= 1'b1;
        uart_busy <= 1'b0;
      end else begin
        uart_cnt <= uart_cnt + 1;
      end
    end
    uart_prev <= uo_out[4];

    // Scheduled external pin stimulus for S5 / S6
    if (sched_id != 4'd0) begin
      sched_age = sched_age + 1;
      case (sched_id)
        4'd1: begin // S5a: hold uio_in[3]=0 (0xF7) for 100 cyc (well past 12-iter settle), then raise to 0xFF
          if (sched_age == 100) begin uio_in_drv <= 8'hFF; sched_id <= 4'd0; end
        end
        4'd2: begin // S6a: edgeSrcUio=0 -> toggle uio_in[3] @25..30 (ignored!), raise ui_in[3] @75!
          if (sched_age == 25) uio_in_drv[3] <= 1'b0;
          if (sched_age == 30) uio_in_drv[3] <= 1'b1;
          if (sched_age == 75) begin ui_in_drv[3] <= 1'b1; sched_id <= 4'd0; end
        end
        4'd3: begin // S6b-1: edgeSrcUio=1 qwait 0x3 -> toggle ui_in[4] @20 (ignored!), drop uio_in[4] @65!
          if (sched_age == 20) ui_in_drv[4] <= 1'b0;
          if (sched_age == 24) ui_in_drv[4] <= 1'b1;
          if (sched_age == 65) begin uio_in_drv[4] <= 1'b0; sched_id <= 4'd0; end
        end
        4'd4: begin // S6b-2: edgeSrcUio=1 qwait 0xB -> toggle ui_in[4] @20 (ignored!), raise uio_in[4] @65!
          if (sched_age == 20) ui_in_drv[4] <= 1'b0;
          if (sched_age == 24) ui_in_drv[4] <= 1'b1;
          if (sched_age == 65) begin uio_in_drv[4] <= 1'b1; sched_id <= 4'd0; end
        end
        4'd5: begin // S6c: deep WFI -> wait 60 cyc, inject SHORT 2-CYCLE HIGH pulse on uio_in[5]!
          if (sched_age == 60) uio_in_drv[5] <= 1'b1;
          if (sched_age == 62) begin uio_in_drv[5] <= 1'b0; sched_id <= 4'd0; end
        end
      endcase
    end
  end

  // ===========================================================================
  // Helper Tasks for Configuring Raw-SPI Expectations & Running Each Pass
  // ===========================================================================
  task reset_raw_slave(input sel_cs2, input cpol, input cpha, input integer elen);
    begin
      raw_en = 1'b1; raw_sel_cs2 = sel_cs2; raw_cpol = cpol; raw_cpha = cpha;
      raw_exp_len = elen; raw_byte_idx = 0; raw_bit_idx = 0; raw_total_edges = 0; raw_frames = 0;
    end
  endtask

  reg [8*512-1:0] hex_stock, hex_safe, hex_biopio;
  integer i, cyc, pass_ok_cnt = 0;
  reg s1_ok, s2_ok, s3_ok, s4_ok, s5_ok, s6_ok, run_done, run_aa;

  task run_stock_pass(input real rt_dly, input integer pass_num);
    integer prev_cs2_miss, prev_cs1_miss, prev_2to1, prev_1to2, prev_tcsh;
    integer s1e_step, s2_cpha1_step;
    begin
      raw_rt_dly_ns = rt_dly;
      dly_out    = rt_dly / 2.0;
      // Pass 2 adds +6.0ns CS#-late vs SCK-early skew (±3ns [R83-H1] t_CSH stress!)
      dly_out_cs = (rt_dly > 0.0) ? (dly_out + 6.0) : 0.0;
      dly_in     = rt_dly / 2.0;
      slave_tv   = (rt_dly > 0.0) ? 2.0 : 0.0;
      tb_boot_mode = 2'b00;
      ui_in_drv = 8'h10;
      uio_in_drv = 8'hFF;
      raw_en = 1'b0; s1d_stage = 0; s1e_step = 0; s2_cpha1_step = 0; cpol1_tcsh_armed = 1'b0;
      prev_cs2_miss = stat_cs2_miss_clean;
      prev_cs1_miss = stat_cs1_miss_clean;
      prev_2to1     = stat_cs2_to_cs1_clean;
      prev_1to2     = stat_cs1_to_cs2_clean;
      prev_tcsh     = stat_cpol1_tcsh_ok;
      for (i = 0; i < 4096; i = i + 1) flash_mem[i] = 8'h00;
      $readmemh(hex_stock, flash_mem);

      rst_n = 1'b0; mon_en = 1'b0; uart_busy = 1'b0; uart_prev = 1'b1; uart_got = 1'b0; uart_byte = 8'h00; sched_id = 4'd0; last_cs_owner = 2'd0; all_cs_high_cyc = 0;
      repeat (8) @(posedge clk);
      @(negedge clk); rst_n = 1'b1;
      repeat (2) @(posedge clk);
      mon_en = 1'b1;

      s1_ok = 0; s2_ok = 0; s3_ok = 0; run_done = 0; run_aa = 0;
      for (cyc = 1; cyc <= 250000 && !run_done; cyc = cyc + 1) begin
        @(negedge clk);
        if (uart_got) begin
          case (uart_byte)
            8'hA1: begin // S1a: legacy rawCsHold=0 (2 frames, 1B each)
              reset_raw_slave(1'b1, 1'b0, 1'b0, 2);
              raw_exp_tx[0] = 8'hA1; raw_resp_rx[0] = 8'hD1;
              raw_exp_tx[1] = 8'hB2; raw_resp_rx[1] = 8'hE2;
            end
            8'hA2: begin // Verify S1a had 2 separate CS2# frames, then arm S1b (1 unbroken 7B CS2# frame!)
              if (raw_frames != 2 || raw_byte_idx != 2) begin
                $display("[FAIL S1a] Expected 2 CS2# frames / 2 bytes, got frames=%0d bytes=%0d", raw_frames, raw_byte_idx);
                err_raw = err_raw + 1;
              end
              reset_raw_slave(1'b1, 1'b0, 1'b0, 7);
              raw_exp_tx[0] = 8'h11; raw_resp_rx[0] = 8'h91;
              raw_exp_tx[1] = 8'h22; raw_resp_rx[1] = 8'hA2;
              raw_exp_tx[2] = 8'h33; raw_resp_rx[2] = 8'hB3;
              raw_exp_tx[3] = 8'h44; raw_resp_rx[3] = 8'hC4;
              raw_exp_tx[4] = 8'h55; raw_resp_rx[4] = 8'hD5;
              raw_exp_tx[5] = 8'h66; raw_resp_rx[5] = 8'hE6;
              raw_exp_tx[6] = 8'h77; raw_resp_rx[6] = 8'hF7;
            end
            8'hA3: begin // Verify S1b had EXACTLY 1 unbroken CS2# frame (56 edges!), arm S1c (CS1# CPOL=1, 3B!)
              if (raw_frames != 1 || raw_byte_idx != 7 || raw_total_edges != 56) begin
                $display("[FAIL S1b] Expected 1 unbroken CS2# frame (7B/56 edges), got frames=%0d bytes=%0d edges=%0d",
                         raw_frames, raw_byte_idx, raw_total_edges);
                err_raw = err_raw + 1;
              end
              reset_raw_slave(1'b0, 1'b1, 1'b0, 3);
              raw_exp_tx[0] = 8'hFE; raw_resp_rx[0] = 8'h3E;
              raw_exp_tx[1] = 8'hCA; raw_resp_rx[1] = 8'h5A;
              raw_exp_tx[2] = 8'h55; raw_resp_rx[2] = 8'hAA;
            end
            8'hA4: begin // Verify S1c (1 CS1# CPOL=1 frame, 24 edges), arm S1d-1 (CS2# miss!)
              if (raw_frames != 1 || raw_byte_idx != 3 || raw_total_edges != 24) begin
                $display("[FAIL S1c] Expected 1 CS1# CPOL=1 frame (3B/24 edges), got frames=%0d bytes=%0d edges=%0d",
                         raw_frames, raw_byte_idx, raw_total_edges);
                err_raw = err_raw + 1;
              end
              s1d_stage = 1;
              reset_raw_slave(1'b1, 1'b0, 1'b0, 1);
              raw_exp_tx[0] = 8'h88; raw_resp_rx[0] = 8'h77;
            end
            8'hA5: begin // Arm S1d-2 (CS1# miss!)
              s1d_stage = 2;
              reset_raw_slave(1'b0, 1'b0, 1'b0, 1);
              raw_exp_tx[0] = 8'h99; raw_resp_rx[0] = 8'h66;
            end
            8'hA8: begin // S1e: CS2# -> CS1# -> CS2# switch under rawCsHold=1!
              s1d_stage = 0; s1e_step = 1;
              reset_raw_slave(1'b1, 1'b0, 1'b0, 1);
              raw_exp_tx[0] = 8'h42; raw_resp_rx[0] = 8'hBD;
            end
            8'h01: begin s1d_stage = 0; s1e_step = 0; raw_en = 1'b0; s1_ok = 1'b1; end
            8'hA6: begin // S2 Mode 0 (/2, rxLate=1, 3B)
              reset_raw_slave(1'b1, 1'b0, 1'b0, 3);
              raw_exp_tx[0] = 8'h3C; raw_resp_rx[0] = 8'hC3;
              raw_exp_tx[1] = 8'h5A; raw_resp_rx[1] = 8'hA5;
              raw_exp_tx[2] = 8'h96; raw_resp_rx[2] = 8'h69;
            end
            8'hA7: begin // S2 Mode 2 (CPOL=1, /2, rxLate=1, 5B)
              if (raw_frames != 1 || raw_byte_idx != 3) begin err_raw = err_raw + 1; end
              reset_raw_slave(1'b1, 1'b1, 1'b0, 5);
              raw_exp_tx[0] = 8'hA5; raw_resp_rx[0] = 8'h5A;
              raw_exp_tx[1] = 8'h78; raw_resp_rx[1] = 8'h21;
              raw_exp_tx[2] = 8'h56; raw_resp_rx[2] = 8'h43;
              raw_exp_tx[3] = 8'h34; raw_resp_rx[3] = 8'h65;
              raw_exp_tx[4] = 8'h12; raw_resp_rx[4] = 8'h87;
            end
            8'hA9: begin // S2 CPHA=1 + rxLate=1 (Mode 1 then Mode 3) non-regression!
              if (raw_frames != 1 || raw_byte_idx != 5) begin err_raw = err_raw + 1; end
              s2_cpha1_step = 1;
              reset_raw_slave(1'b1, 1'b0, 1'b1, 1);
              raw_exp_tx[0] = 8'hB4; raw_resp_rx[0] = 8'h4B;
            end
            8'h02: begin
              if (raw_frames != 1 || raw_byte_idx != 1 || s2_cpha1_step != 2) begin err_raw = err_raw + 1; end
              s2_cpha1_step = 0; raw_en = 1'b0; s2_ok = 1'b1;
            end
            8'hB1: begin
              if (uio_oe[7:6] !== 2'b11 || uio_out[7:6] !== 2'b10 || uio_oe[5:0] !== 6'b001001) begin
                $display("[FAIL S3a-B1] uio_oe=%b uio_out[7:6]=%b (exp oe=11_001001 out=10)", uio_oe, uio_out[7:6]);
                err_pin = err_pin + 1;
              end
            end
            8'hB2: begin
              if (uio_oe[7:6] !== 2'b11 || uio_out[7:6] !== 2'b01 || uio_oe[5:0] !== 6'b001001) begin
                $display("[FAIL S3a-B2] uio_oe=%b uio_out[7:6]=%b (exp oe=11_001001 out=01)", uio_oe, uio_out[7:6]);
                err_pin = err_pin + 1;
              end
            end
            8'hB3: begin
              if (uio_oe[7:6] !== 2'b00) begin
                $display("[FAIL S3a-B3] uio_oe[7:6]=%b (exp 00 Hi-Z)", uio_oe[7:6]);
                err_pin = err_pin + 1;
              end
              uio_in_drv[7:6] <= 2'b01;
            end
            8'hB4: begin uio_in_drv[7:6] <= 2'b10; end
            8'hB5: begin // S3b: QSPI CS2# then CS1# override while BIO drives 2'b11 HIGH!
              reset_raw_slave(1'b1, 1'b0, 1'b0, 1);
              raw_exp_tx[0] = 8'h55; raw_resp_rx[0] = 8'hAA;
            end
            8'h03: begin raw_en = 1'b0; s3_ok = 1'b1; end
            8'hAA: begin run_aa = 1'b1; run_done = 1'b1; end
            default: if (uart_byte[7:4] == 4'hF) begin
              $display("[FAIL FW-STOCK pass=%0d] code=0x%02h @ cyc=%0d", pass_num, uart_byte, cyc);
              err_fw = err_fw + 1; run_done = 1'b1;
            end
          endcase
        end
        // Auto-advance S1e (CS2# -> CS1# -> CS2# under rawCsHold=1)
        if (s1e_step == 1 && raw_frames == 1) begin
          s1e_step = 2;
          reset_raw_slave(1'b0, 1'b0, 1'b0, 1);
          raw_exp_tx[0] = 8'h24; raw_resp_rx[0] = 8'hDB;
        end else if (s1e_step == 2 && raw_frames == 1) begin
          s1e_step = 3;
          reset_raw_slave(1'b1, 1'b0, 1'b0, 1);
          raw_exp_tx[0] = 8'h33; raw_resp_rx[0] = 8'hCC;
        end
        // Auto-advance S2 CPHA=1 (Mode 1 -> Mode 3)
        if (s2_cpha1_step == 1 && raw_frames == 1) begin
          s2_cpha1_step = 2;
          reset_raw_slave(1'b1, 1'b1, 1'b1, 1);
          raw_exp_tx[0] = 8'hD2; raw_resp_rx[0] = 8'h2D;
        end
        // Auto-advance S3b slave from CS2# (done) -> CS1# after CS2# completes!
        if (raw_en && raw_sel_cs2 && raw_exp_len == 1 && raw_exp_tx[0] == 8'h55 && raw_frames == 1) begin
          reset_raw_slave(1'b0, 1'b0, 1'b0, 1);
          raw_exp_tx[0] = 8'h69; raw_resp_rx[0] = 8'h96;
        end
      end
      mon_en = 1'b0; raw_en = 1'b0;
      if (stat_cs2_miss_clean <= prev_cs2_miss || stat_cs1_miss_clean <= prev_cs1_miss ||
          stat_cs2_to_cs1_clean <= prev_2to1 || stat_cs1_to_cs2_clean <= prev_1to2) begin
        $display("[FAIL S1d/e pass=%0d] Missing clean CS switches (cs2m=%0d cs1m=%0d 2->1=%0d 1->2=%0d)",
                 pass_num, stat_cs2_miss_clean - prev_cs2_miss, stat_cs1_miss_clean - prev_cs1_miss,
                 stat_cs2_to_cs1_clean - prev_2to1, stat_cs1_to_cs2_clean - prev_1to2);
        err_r7_dead = err_r7_dead + 1;
      end
      if (stat_cpol1_tcsh_ok < prev_tcsh + 3) begin
        $display("[FAIL R83-H1 pass=%0d] Expected >=3 verified CPOL=1 t_CSH releases (S1c + S2m2 + S2m3), got %0d",
                 pass_num, stat_cpol1_tcsh_ok - prev_tcsh);
        err_cpol = err_cpol + 1;
      end
      $display("[PASS%0d STOCK rt_dly=%.1fns skew=%.1fns] aa=%b s1=%b s2=%b s3=%b cyc=%0d cs2m=%0d cs1m=%0d 2to1=%0d 1to2=%0d tcsh=%0d",
               pass_num, rt_dly, dly_out_cs - dly_out, run_aa, s1_ok, s2_ok, s3_ok, cyc,
               stat_cs2_miss_clean - prev_cs2_miss, stat_cs1_miss_clean - prev_cs1_miss,
               stat_cs2_to_cs1_clean - prev_2to1, stat_cs1_to_cs2_clean - prev_1to2,
               stat_cpol1_tcsh_ok - prev_tcsh);
      if (run_aa && s1_ok && s2_ok && s3_ok) pass_ok_cnt = pass_ok_cnt + 1;
    end
  endtask

  task run_safeboot_pass;
    reg b9_seen;
    begin
      dly_out = 0.0; dly_out_cs = 0.0; dly_in = 0.0; slave_tv = 0.0;
      tb_boot_mode = 2'b11; ui_in_drv = 8'h10; uio_in_drv = 8'hFF; raw_en = 1'b0; cpol1_tcsh_armed = 1'b0;
      for (i = 0; i < 4096; i = i + 1) flash_mem[i] = 8'h00;
      $readmemh(hex_safe, flash_mem);

      rst_n = 1'b0; mon_en = 1'b0; uart_busy = 1'b0; uart_prev = 1'b1; uart_got = 1'b0; uart_byte = 8'h00; sched_id = 4'd0;
      repeat (8) @(posedge clk);
      @(negedge clk); rst_n = 1'b1;
      repeat (2) @(posedge clk);
      mon_en = 1'b1;

      b9_seen = 0; run_done = 0; run_aa = 0;
      for (cyc = 1; cyc <= 40000 && !run_done; cyc = cyc + 1) begin
        @(negedge clk);
        if (uart_got) begin
          if (uart_byte == 8'hB9) begin
            b9_seen = 1'b1;
            // Under Safe-Boot icFreeze=1, Flash CS0# may be active (0xFB/0xF9) or idle (0xC9);
            // uio[7:6] MUST stay 2'b11 (idle CS# HIGH) and uio_oe[7:6] MUST be 2'b11!
            if (uio_out[7:6] !== 2'b11 || uio_oe[7:6] !== 2'b11) begin
              $display("[FAIL S3c SAFEBOOT-B9] uio_out[7:6]=%b uio_oe=0x%02h (exp 11 / QSPI-only)", uio_out[7:6], uio_oe);
              err_pin = err_pin + 1;
            end
          end else if (uart_byte == 8'hAA) begin
            run_aa = 1'b1; run_done = 1'b1;
          end else if (uart_byte[7:4] == 4'hF) begin
            $display("[FAIL FW-SAFEBOOT] code=0x%02h @ cyc=%0d", uart_byte, cyc);
            err_fw = err_fw + 1; run_done = 1'b1;
          end
        end
      end
      // After illegal_halt() settles Flash to IDLE (icFreeze=1 takes ~550 cyc to fetch halt),
      // assert exact uio_oe === 8'hC9 & uio_out[7:6] === 2'b11!
      if (run_aa) begin
        repeat (900) @(negedge clk);
        if (dut_cs0_n !== 1'b1 || uio_oe !== 8'hC9 || uio_out[7:6] !== 2'b11) begin
          $display("[FAIL S3c SAFEBOOT-IDLE] cs0_n=%b uio_oe=0x%02h uio_out[7:6]=%b (exp 1 / 0xC9 / 11)",
                   dut_cs0_n, uio_oe, uio_out[7:6]);
          err_pin = err_pin + 1;
        end
      end
      mon_en = 1'b0;
      $display("[PASS3 SAFEBOOT 2'b11] aa=%b b9=%b idle_oe=0x%02h cyc=%0d", run_aa, b9_seen, uio_oe, cyc);
      if (run_aa && b9_seen) pass_ok_cnt = pass_ok_cnt + 1;
    end
  endtask

  task run_biopio_pass;
    begin
      dly_out = 0.0; dly_out_cs = 0.0; dly_in = 0.0; slave_tv = 0.0;
      tb_boot_mode = 2'b10; ui_in_drv = 8'h10; uio_in_drv = 8'hFF; raw_en = 1'b0; cpol1_tcsh_armed = 1'b0;
      s4b_mon = 1'b0; s4b_toggles = 0; s4b_min_w = 999; sched_id = 4'd0;
      for (i = 0; i < 4096; i = i + 1) flash_mem[i] = 8'h00;
      $readmemh(hex_biopio, flash_mem);

      rst_n = 1'b0; mon_en = 1'b0; uart_busy = 1'b0; uart_prev = 1'b1; uart_got = 1'b0; uart_byte = 8'h00; sched_id = 4'd0;
      repeat (8) @(posedge clk);
      @(negedge clk); rst_n = 1'b1;
      repeat (2) @(posedge clk);
      mon_en = 1'b1;

      s4_ok = 0; s5_ok = 0; s6_ok = 0; run_done = 0; run_aa = 0;
      for (cyc = 1; cyc <= 150000 && !run_done; cyc = cyc + 1) begin
        @(negedge clk);
        if (uart_got) begin
          case (uart_byte)
            8'hC1: if (uo_out[7:5] !== 3'b101) begin $display("[FAIL S4a-C1] uo[7:5]=%b exp 101", uo_out[7:5]); err_pin = err_pin + 1; end
            8'hC2: if (uo_out[7:5] !== 3'b010 || uio_out[7:6] !== 2'b10) begin $display("[FAIL S4b-C2] uo[7:5]=%b uio[7:6]=%b", uo_out[7:5], uio_out[7:6]); err_pin = err_pin + 1; end
            8'hC3: if (uo_out[7:5] !== 3'b110 || uio_out[7:6] !== 2'b10) begin $display("[FAIL S4b-C3] uo[7:5]=%b uio[7:6]=%b", uo_out[7:5], uio_out[7:6]); err_pin = err_pin + 1; end
            8'hC4: if (uo_out[7:5] !== 3'b100 || uio_out[7:6] !== 2'b10) begin $display("[FAIL S4b-C4] uo[7:5]=%b uio[7:6]=%b", uo_out[7:5], uio_out[7:6]); err_pin = err_pin + 1; end
            8'hC5: begin s4b_mon = 1'b1; s4b_prev = uo_out[7:6]; s4b_toggles = 0; s4b_cur_w = 0; s4b_min_w = 999; end
            8'hC6: begin
              s4b_mon = 1'b0;
              if (s4b_toggles < 5 || s4b_min_w != 1) begin
                $display("[FAIL S4b-BURST] toggles=%0d min_w=%0d (exp >=5, min_w==1)", s4b_toggles, s4b_min_w);
                err_pin = err_pin + 1;
              end
              if (uo_out[7:6] !== 2'b11) begin
                $display("[FAIL S4c-C6] dacPwmEn/adcFbEn priority uo[7:6]=%b (exp 11)", uo_out[7:6]);
                err_pin = err_pin + 1;
              end
            end
            8'hC7: if (uo_out[7:6] !== 2'b00) begin $display("[FAIL S4c-C7] revert uo[7:6]=%b (exp 00)", uo_out[7:6]); err_pin = err_pin + 1; end
            8'h04: s4_ok = 1'b1;
            8'hD1: begin uio_in_drv <= 8'hF7; sched_id <= 4'd1; sched_age <= 0; end
            8'hD2: begin uio_in_drv <= 8'hF7; sched_id <= 4'd0; end
            8'hD3: begin uio_in_drv <= 8'hFF; end
            8'h05: s5_ok = 1'b1;
            8'hE1: begin ui_in_drv[3] <= 1'b0; uio_in_drv <= 8'hFF; sched_id <= 4'd2; sched_age <= 0; end
            8'hE2: begin ui_in_drv[4] <= 1'b1; uio_in_drv[4] <= 1'b1; sched_id <= 4'd3; sched_age <= 0; end
            8'hE3: begin ui_in_drv[4] <= 1'b1; uio_in_drv[4] <= 1'b0; sched_id <= 4'd4; sched_age <= 0; end
            8'hE4: begin uio_in_drv[5] <= 1'b0; end
            8'hE5: begin sched_id <= 4'd5; sched_age <= 0; end
            8'h06: s6_ok = 1'b1;
            8'hAA: begin run_aa = 1'b1; run_done = 1'b1; end
            default: if (uart_byte[7:4] == 4'hF) begin
              $display("[FAIL FW-BIOPIO] code=0x%02h @ cyc=%0d", uart_byte, cyc);
              err_fw = err_fw + 1; run_done = 1'b1;
            end
          endcase
        end
      end
      mon_en = 1'b0;
      $display("[PASS4 BIOPIO 2'b10] aa=%b s4=%b (toggles=%0d min_w=%0d) s5=%b s6=%b cyc=%0d",
               run_aa, s4_ok, s4b_toggles, s4b_min_w, s5_ok, s6_ok, cyc);
      if (run_aa && s4_ok && s5_ok && s6_ok) pass_ok_cnt = pass_ok_cnt + 1;
    end
  endtask

  initial begin
    if (!$value$plusargs("CLK_PERIOD_NS=%f", clk_period_ns)) clk_period_ns = 20.0;
    if (!$value$plusargs("HEX_STOCK=%s", hex_stock))   hex_stock  = "pass5d_stock.hex";
    if (!$value$plusargs("HEX_SAFE=%s", hex_safe))     hex_safe   = "pass5d_safeboot.hex";
    if (!$value$plusargs("HEX_BIOPIO=%s", hex_biopio)) hex_biopio = "pass5d_biopio.hex";

    run_stock_pass(0.0, 1);
    run_stock_pass(19.0, 2);
    run_safeboot_pass();
    run_biopio_pass();

    if (pass_ok_cnt == 4 && err_raw == 0 && err_cpol == 0 && err_r7_mutex == 0 &&
        err_r7_dead == 0 && err_pin == 0 && err_x == 0 && err_fw == 0) begin
      $display("=== ALL_PASS5D_TESTS_PASSED (4/4 passes, 6/6 scenarios S1..S6, 0ns & 19ns RT + 6ns skew, cs2m=%0d cs1m=%0d 2to1=%0d 1to2=%0d tcsh_ok=%0d, errs=0, 0-X) ===",
               stat_cs2_miss_clean, stat_cs1_miss_clean, stat_cs2_to_cs1_clean, stat_cs1_to_cs2_clean, stat_cpol1_tcsh_ok);
    end else begin
      $display("=== PASS5D_TESTS_FAILED (passes=%0d/4 raw=%0d cpol=%0d r7_mut=%0d r7_dead=%0d pin=%0d x=%0d fw=%0d) ===",
               pass_ok_cnt, err_raw, err_cpol, err_r7_mutex, err_r7_dead, err_pin, err_x, err_fw);
      $fatal(1, "Pass-5D verification failed");
    end
    $finish;
  end
endmodule
