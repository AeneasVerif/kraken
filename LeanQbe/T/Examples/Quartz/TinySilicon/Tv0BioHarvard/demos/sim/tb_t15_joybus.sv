`timescale 1ns/1ps
// =============================================================================
// Track 15 Deliverable 2 TB: Bidirectional N64 / GameCube Joybus (250 kbps)
// Single-Wire Open-Drain on uio[6] under Stock-PMOD Quad-XIP (bootPort = 2'b00)
//   - Clock:    48.000 MHz (1.000 us = 48 cyc, 3.000 us = 144 cyc, 4.000 us = 192 cyc)
//   - bootPort: 2'b00 (Stock TT QSPI Flash PMOD on uio[5:0], Quad 0xEB XIP!)
//   - ui_in:    8'h00 strictly (bootPort=2'b00 static, ZERO ui_in jumpers!)
//   - uio[6]:   Single-wire open-drain Joybus line (external pull-up HIGH;
//               strictly verifies od_errs == 0: ZERO push-pull HIGH & ZERO contention!)
//   - uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0x55 ready, 0x52 Part B, 0x53 done, 0xAA PASS)
//   - Strictly 8-port blackbox tt_um_tv0bio_harvard (ZERO internal peeks!)
// =============================================================================
module tb_t15_joybus;
  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;

  // 48.000 MHz -> half-period = 10.416667 ns
  always #10.416667 clk = ~clk;

  // Exact Joybus wire timings @ 48.0 MHz
  localparam integer T1L_EXP   = 48;   // 1.000 us
  localparam integer T0L_EXP   = 144;  // 3.000 us
  localparam integer TBIT_EXP  = 192;  // 4.000 us
  localparam integer HSTOP_EXP = 48;   // 1.000 us Console Stop bit
  localparam integer CSTOP_EXP = 96;   // 2.000 us Controller Stop bit
  localparam integer MAX_TURN  = 120;  // 2.500 us max Controller turnaround

  // DUT ports
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // Stock TT QSPI Flash PMOD on uio[5:0] (bootPort = 2'b00!)
  wire       fl_cs_n     = (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1;
  wire       fl_sck      = (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0;
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Single-wire open-drain Joybus on uio[6] (external pull-up HIGH)
  reg  tb_pull_low  = 1'b0;
  wire dut_pull_low = (uio_oe[6] === 1'b1) && (uio_out[6] === 1'b0);
  wire dut_drive_hi = (uio_oe[6] === 1'b1) && (uio_out[6] === 1'b1);
  wire joy_bus      = ~(dut_pull_low | tb_pull_low);

  // Strictly tie ui_in[7:6] = 2'b00 (bootPort=00) AND ui_in[5:0] = 6'b000000 (ZERO jumpers!)
  wire [7:0] ui_in  = 8'h00;
  wire [7:0] uio_in = {
    1'b1,
    joy_bus,
    fl_sd_oe ? fl_sd_out[3] : (uio_oe[5] ? uio_out[5] : 1'b1),
    fl_sd_oe ? fl_sd_out[2] : (uio_oe[4] ? uio_out[4] : 1'b1),
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : (uio_oe[2] ? uio_out[2] : 1'b0),
    fl_sd_oe ? fl_sd_out[0] : (uio_oe[1] ? uio_out[1] : 1'b0),
    1'b1
  };

  qspi_flash_model u_flash (
    .rst_n(rst_n), .cs_n(fl_cs_n), .sck(fl_sck),
    .sd_in(fl_sd_in), .sd_in_oe(fl_sd_in_oe),
    .sd_out(fl_sd_out), .sd_out_oe(fl_sd_oe)
  );

  tt_um_tv0bio_harvard u_dut (
    .ui_in(ui_in), .uo_out(uo_out),
    .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk), .rst_n(rst_n)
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
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  integer   cyc = 0;
  reg       got_ready_55 = 1'b0;
  reg       got_partb_52 = 1'b0;
  reg       got_done_53  = 1'b0;
  reg       got_pass_aa  = 1'b0;
  reg       got_fail     = 1'b0;
  reg [7:0] fail_code    = 8'h00;

  // Hard open-drain & hot-ROI Flash monitors
  reg     in_hot_roi     = 1'b0;
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;
  integer fl_at_55       = 0;
  integer fl_at_53       = 0;
  integer od_errs        = 0;
  integer timing_errs    = 0;
  integer proto_errs     = 0;

  // Pulse-width & turnaround statistics
  integer t0l_min = 9999, t0l_max = 0, t0l_cnt = 0;
  integer t1l_min = 9999, t1l_max = 0, t1l_cnt = 0;
  integer hstop_min = 9999, hstop_max = 0;
  integer cstop_min = 9999, cstop_max = 0;
  integer tbit_min = 9999, tbit_max = 0;
  integer dev_turn_id = 0, dev_turn_poll = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (rst_n) begin
      if (in_hot_roi && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        hot_flash_txns <= hot_flash_txns + 1;
        $display("[ERR HOT-FLASH-MISS cyc=%0d] Flash CS0# asserted during active Joybus ROI!", cyc);
      end
      prev_fl_cs_n <= fl_cs_n;

      if (got_ready_55 && !got_pass_aa) begin
        if (dut_drive_hi) begin
          od_errs <= od_errs + 1;
          $display("[ERR OPEN-DRAIN cyc=%0d] DUT pushed uio[6] HIGH (push-pull violation)!", cyc);
        end
        if (dut_pull_low && tb_pull_low) begin
          od_errs <= od_errs + 1;
          $display("[ERR CONTENTION cyc=%0d] DUT and TB pulled uio[6] LOW simultaneously!", cyc);
        end
      end

      if (rx_v) begin
        $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
        if (rx_b == 8'h55) begin
          got_ready_55 <= 1'b1;
          in_hot_roi   <= 1'b1;
          fl_at_55     <= u_flash.txns_eb + u_flash.txns_03;
        end else if (rx_b == 8'h52) begin
          got_partb_52 <= 1'b1;
        end else if (rx_b == 8'h53) begin
          got_done_53  <= 1'b1;
          in_hot_roi   <= 1'b0;
          fl_at_53     <= u_flash.txns_eb + u_flash.txns_03;
        end else if (rx_b == 8'hAA) begin
          got_pass_aa  <= 1'b1;
        end else if ((rx_b & 8'hF0) == 8'hF0) begin
          got_fail     <= 1'b1;
          fail_code    <= rx_b;
        end
      end
    end
  end

  // ===========================================================================
  // TB Joybus Wire-Level Open-Drain Transmitter (Exact 48/96/144/192 cyc!)
  // ===========================================================================
  task tb_joy_send;
    input [31:0]  data_msb; // bits in [31 : 32-nbits]
    input integer nbits;
    input integer stop_cyc; // 48 = Console Stop, 96 = Controller Stop
    output integer t_stop_rise;
    integer i, low_c, hi_c;
    reg b;
    begin
      for (i = 0; i < nbits; i = i + 1) begin
        b     = data_msb[31 - i];
        low_c = b ? T1L_EXP : T0L_EXP;
        hi_c  = TBIT_EXP - low_c;
        @(negedge clk);
        tb_pull_low = 1'b1;
        repeat (low_c) @(posedge clk);
        @(negedge clk);
        tb_pull_low = 1'b0;
        repeat (hi_c) @(posedge clk);
      end
      // Stop bit
      @(negedge clk);
      tb_pull_low = 1'b1;
      repeat (stop_cyc) @(posedge clk);
      @(negedge clk);
      tb_pull_low = 1'b0;
      t_stop_rise = cyc;
      @(posedge clk);
    end
  endtask

  // ===========================================================================
  // TB Joybus Wire-Level Receiver & Strict <2% Pulse-Width Checker!
  // ===========================================================================
  task tb_joy_recv;
    input  integer nbits;
    input  integer exp_stop_cyc; // 48 = Console Stop, 96 = Controller Stop
    input  integer timeout_cyc;
    output [31:0]  rx_val;
    output integer t_first_fall;
    output integer t_stop_rise;
    output reg     ok;
    integer i, w, t_fall, t_prev_fall, t_rise, low_dur, bit_per, err_abs;
    reg bit_val;
    begin
      rx_val       = 32'h0;
      t_first_fall = 0;
      t_stop_rise  = 0;
      t_prev_fall  = 0;
      ok           = 1'b1;

      for (i = 0; i <= nbits; i = i + 1) begin
        // Wait for falling edge on joy_bus
        w = 0;
        while (joy_bus !== 1'b0 && w < timeout_cyc) begin
          @(posedge clk);
          w = w + 1;
        end
        if (joy_bus !== 1'b0) begin
          $display("[ERR JOY-RX TIMEOUT cyc=%0d] Timeout waiting for bit %0d/%0d fall!", cyc, i, nbits);
          proto_errs = proto_errs + 1;
          ok = 1'b0;
          disable tb_joy_recv;
        end
        t_fall = cyc;
        if (i == 0) begin
          t_first_fall = t_fall;
        end else begin
          bit_per = t_fall - t_prev_fall;
          if (bit_per < tbit_min) tbit_min = bit_per;
          if (bit_per > tbit_max) tbit_max = bit_per;
          err_abs = (bit_per >= TBIT_EXP) ? (bit_per - TBIT_EXP) : (TBIT_EXP - bit_per);
          if (err_abs * 100 >= 2 * TBIT_EXP) begin
            $display("[ERR JOY-TBIT cyc=%0d] bit %0d period=%0d cyc (exp %0d, >=2%% err!)",
                     cyc, i - 1, bit_per, TBIT_EXP);
            timing_errs = timing_errs + 1;
            ok = 1'b0;
          end
        end
        t_prev_fall = t_fall;

        // Wait for rising edge on joy_bus
        w = 0;
        while (joy_bus !== 1'b1 && w < 400) begin
          @(posedge clk);
          w = w + 1;
        end
        if (joy_bus !== 1'b1) begin
          $display("[ERR JOY-RX STUCK-LOW cyc=%0d] Line stuck LOW on bit %0d!", cyc, i);
          proto_errs = proto_errs + 1;
          ok = 1'b0;
          disable tb_joy_recv;
        end
        t_rise  = cyc;
        low_dur = t_rise - t_fall;

        if (i < nbits) begin
          bit_val = (low_dur < 96) ? 1'b1 : 1'b0;
          rx_val  = (rx_val << 1) | {31'd0, bit_val};
          if (bit_val) begin
            t1l_cnt = t1l_cnt + 1;
            if (low_dur < t1l_min) t1l_min = low_dur;
            if (low_dur > t1l_max) t1l_max = low_dur;
            err_abs = (low_dur >= T1L_EXP) ? (low_dur - T1L_EXP) : (T1L_EXP - low_dur);
            if (err_abs * 100 >= 2 * T1L_EXP) begin
              $display("[ERR JOY-T1L cyc=%0d] bit %0d T1L=%0d cyc (exp %0d = 1.000us, >=2%% err!)",
                       cyc, i, low_dur, T1L_EXP);
              timing_errs = timing_errs + 1;
              ok = 1'b0;
            end
          end else begin
            t0l_cnt = t0l_cnt + 1;
            if (low_dur < t0l_min) t0l_min = low_dur;
            if (low_dur > t0l_max) t0l_max = low_dur;
            err_abs = (low_dur >= T0L_EXP) ? (low_dur - T0L_EXP) : (T0L_EXP - low_dur);
            if (err_abs * 100 >= 2 * T0L_EXP) begin
              $display("[ERR JOY-T0L cyc=%0d] bit %0d T0L=%0d cyc (exp %0d = 3.000us, >=2%% err!)",
                       cyc, i, low_dur, T0L_EXP);
              timing_errs = timing_errs + 1;
              ok = 1'b0;
            end
          end
        end else begin
          // Verify Stop bit pulse width!
          t_stop_rise = t_rise;
          if (exp_stop_cyc == HSTOP_EXP) begin
            if (low_dur < hstop_min) hstop_min = low_dur;
            if (low_dur > hstop_max) hstop_max = low_dur;
          end else begin
            if (low_dur < cstop_min) cstop_min = low_dur;
            if (low_dur > cstop_max) cstop_max = low_dur;
          end
          err_abs = (low_dur >= exp_stop_cyc) ? (low_dur - exp_stop_cyc) : (exp_stop_cyc - low_dur);
          if (err_abs * 100 >= 2 * exp_stop_cyc) begin
            $display("[ERR JOY-STOP cyc=%0d] Stop LOW=%0d cyc (exp %0d, >=2%% err!)",
                     cyc, low_dur, exp_stop_cyc);
            timing_errs = timing_errs + 1;
            ok = 1'b0;
          end
        end
      end
    end
  endtask

  // ===========================================================================
  // Main Bidirectional N64 / GameCube Joybus Test Sequence
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  reg [31:0] cmd_rx, dev_id_rx, dev_poll_rx;
  reg [23:0] host_id_val   = 24'h000000;
  reg [31:0] host_poll_val = 32'h00000000;
  integer    t_fall0, t_srise, t_send_rise, w;
  reg        rx_ok;
  reg        parta_id_ok = 1'b0, parta_poll_ok = 1'b0;
  reg        partb_id_ok = 1'b0, partb_poll_ok = 1'b0;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: Pass +HEX_FILE=<path>");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory clean gated-FF reset pulse with ui_in[7:6] = 2'b00 static!
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // Wait for firmware ready byte 0x55 (post I-Cache warmup -> hot ROI starts!)
    while (!got_ready_55 && !got_fail && cyc < 100000) @(posedge clk);
    if (!got_ready_55) begin
      $display("RESULT T15_JOYBUS FAIL reason=no_ready_55 cyc=%0d fail=0x%02h", cyc, fail_code);
      $finish;
    end

    // -------------------------------------------------------------------------
    // PART A: DUT as N64/GameCube Console Host -> TB Controller Model
    // -------------------------------------------------------------------------
    // A1: Receive DUT Identify cmd 0x00 + 48-cyc Console Stop -> reply 0x050002!
    tb_joy_recv(8, HSTOP_EXP, 20000, cmd_rx, t_fall0, t_srise, rx_ok);
    if (rx_ok && cmd_rx[7:0] == 8'h00) begin
      $display("[PART-A1 cyc=%0d] DUT Host sent Identify 0x%02h -> TB Controller replying 0x050002 in 1.50us",
               cyc, cmd_rx[7:0]);
      repeat (72) @(posedge clk); // 1.500 us turnaround (< 2.0 us spec!)
      tb_joy_send(32'h05000200, 24, CSTOP_EXP, t_send_rise);
      host_id_val = 24'h050002;
      parta_id_ok = 1'b1;
    end else begin
      $display("[ERR PART-A1] Expected cmd 0x00, got ok=%b cmd=0x%02h", rx_ok, cmd_rx[7:0]);
      proto_errs = proto_errs + 1;
    end

    // A2: Receive DUT Poll State cmd 0x01 + 48-cyc Console Stop -> reply 0x80102AE6!
    tb_joy_recv(8, HSTOP_EXP, 20000, cmd_rx, t_fall0, t_srise, rx_ok);
    if (rx_ok && cmd_rx[7:0] == 8'h01) begin
      $display("[PART-A2 cyc=%0d] DUT Host sent Poll 0x%02h -> TB Controller replying 0x80102AE6 in 1.50us",
               cyc, cmd_rx[7:0]);
      repeat (72) @(posedge clk); // 1.500 us turnaround (< 2.0 us spec!)
      tb_joy_send(32'h80102AE6, 32, CSTOP_EXP, t_send_rise);
      host_poll_val = 32'h80102AE6;
      parta_poll_ok = 1'b1;
    end else begin
      $display("[ERR PART-A2] Expected cmd 0x01, got ok=%b cmd=0x%02h", rx_ok, cmd_rx[7:0]);
      proto_errs = proto_errs + 1;
    end

    // Wait for UART 0x52 indicating DUT has transitioned into Part B Controller mode
    w = 0;
    while (!got_partb_52 && !got_fail && w < 20000) begin
      @(posedge clk);
      w = w + 1;
    end
    if (!got_partb_52) begin
      $display("[ERR PART-B] Never received UART 0x52 ready marker! cyc=%0d", cyc);
      proto_errs = proto_errs + 1;
    end
    repeat (128) @(posedge clk); // Ensure bus idle HIGH & DUT armed in QWAIT_UI_EDGE!

    // -------------------------------------------------------------------------
    // PART B: DUT as Emulated GameCube/N64 Controller <- TB Console Host
    // -------------------------------------------------------------------------
    // B1: TB Console sends 0x00 Identify + 48-cyc Console Stop -> DUT replies 0x050002 (<=2.5us!)
    tb_joy_send(32'h00000000, 8, HSTOP_EXP, t_send_rise);
    tb_joy_recv(24, CSTOP_EXP, 500, dev_id_rx, t_fall0, t_srise, rx_ok);
    dev_turn_id = t_fall0 - t_send_rise;
    if (rx_ok && dev_id_rx[23:0] == 24'h050002 && dev_turn_id >= 16 && dev_turn_id <= MAX_TURN) begin
      partb_id_ok = 1'b1;
      $display("[PART-B1 cyc=%0d] TB Host sent 0x00 -> DUT Controller replied 0x%06x (turn=%0d cyc = %.2f us <= 2.50 us)",
               cyc, dev_id_rx[23:0], dev_turn_id, dev_turn_id / 48.0);
    end else begin
      $display("[ERR PART-B1] ok=%b id=0x%06x turn=%0d cyc (%.2f us)",
               rx_ok, dev_id_rx[23:0], dev_turn_id, dev_turn_id / 48.0);
      proto_errs = proto_errs + 1;
    end

    repeat (384) @(posedge clk); // 8.0 us inter-frame gap

    // B2: TB Console sends 0x01 Poll + 48-cyc Console Stop -> DUT replies 0xA0003FC1 (<=2.5us!)
    tb_joy_send(32'h01000000, 8, HSTOP_EXP, t_send_rise);
    tb_joy_recv(32, CSTOP_EXP, 500, dev_poll_rx, t_fall0, t_srise, rx_ok);
    dev_turn_poll = t_fall0 - t_send_rise;
    if (rx_ok && dev_poll_rx == 32'hA0003FC1 && dev_turn_poll >= 16 && dev_turn_poll <= MAX_TURN) begin
      partb_poll_ok = 1'b1;
      $display("[PART-B2 cyc=%0d] TB Host sent 0x01 -> DUT Controller replied 0x%08x (turn=%0d cyc = %.2f us <= 2.50 us)",
               cyc, dev_poll_rx, dev_turn_poll, dev_turn_poll / 48.0);
    end else begin
      $display("[ERR PART-B2] ok=%b poll=0x%08x turn=%0d cyc (%.2f us)",
               rx_ok, dev_poll_rx, dev_turn_poll, dev_turn_poll / 48.0);
      proto_errs = proto_errs + 1;
    end

    // Wait for UART 0x53 (hot ROI end) and 0xAA (firmware self-verification PASS!)
    w = 0;
    while (!got_pass_aa && !got_fail && w < 30000) begin
      @(posedge clk);
      w = w + 1;
    end
    repeat (16) @(posedge clk);

    $display("[JOYBUS TIMING] T0L=[%0d..%0d]cyc(cnt=%0d,exp=144) T1L=[%0d..%0d]cyc(cnt=%0d,exp=48) TBIT=[%0d..%0d]cyc(exp=192) HSTOP=[%0d..%0d](exp=48) CSTOP=[%0d..%0d](exp=96) turn=[%0d,%0d]cyc fl_delta=%0d",
             t0l_min, t0l_max, t0l_cnt, t1l_min, t1l_max, t1l_cnt,
             tbit_min, tbit_max, hstop_min, hstop_max, cstop_min, cstop_max,
             dev_turn_id, dev_turn_poll, fl_at_53 - fl_at_55);

    if (got_ready_55 && got_partb_52 && got_done_53 && got_pass_aa && !got_fail &&
        parta_id_ok && parta_poll_ok && partb_id_ok && partb_poll_ok &&
        od_errs == 0 && timing_errs == 0 && proto_errs == 0 &&
        hot_flash_txns == 0 && (fl_at_53 == fl_at_55) &&
        u_flash.txns_eb > 0 && u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0 &&
        ui_in === 8'h00) begin
      $display("=========================================================================");
      $display("RESULT T15_JOYBUS PASS clk_mhz=48.0 boot_port=00 qspi_eb=%0d jumpers=0 host_id=0x%06x host_poll=0x%08x dev_id=0x%06x dev_poll=0x%08x od_errs=%0d hot_flash_txns=%0d cyc=%0d",
               u_flash.txns_eb, host_id_val, host_poll_val, dev_id_rx[23:0], dev_poll_rx,
               od_errs, hot_flash_txns, cyc);
      $display("=========================================================================");
    end else begin
      $display("=========================================================================");
      $display("RESULT T15_JOYBUS FAIL rdy55=%b pb52=%b dn53=%b aa=%b fail=%b(0x%02h) parts=%b%b%b%b od=%0d tim=%0d proto=%0d hot_fl=%0d fl_d=%0d qspi_eb=%0d cyc=%0d",
               got_ready_55, got_partb_52, got_done_53, got_pass_aa, got_fail, fail_code,
               parta_id_ok, parta_poll_ok, partb_id_ok, partb_poll_ok,
               od_errs, timing_errs, proto_errs, hot_flash_txns, fl_at_53 - fl_at_55,
               u_flash.txns_eb, cyc);
      $display("=========================================================================");
    end
    $finish;
  end
endmodule
