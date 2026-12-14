`timescale 1ns/1ps
// =============================================================================
// Track 20 Deliverable 1 Testbench: SAE J2716 SENT + LIN 2.2 Automotive Bus
// Strictly 8-port Tiny Tapeout blackbox interface (Pass-5D RTL & SDF GLS ready!)
//   Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort : 2'b00 (Stock TT QSPI Flash PMOD on uio[5:0], ui_in = 8'h00!)
//   uio[6]   : SAE J2716 SENT bidirectional sensor line
//              Part A1: DUT TX @ 3.000 us/tick (144 cyc/tick, <0.2% error!)
//              Part A2: TB TX @ 148 cyc/tick (+2.78% drift) -> DUT D1 RX!
//   uio[7]   : LIN 2.2 single-wire open-drain bus (od_errs == 0!)
//   uo_out[0]: SENT hot-loop ROI (hot_flash_txns == 0!)
//   uo_out[1]: LIN  hot-loop ROI (hot_flash_txns == 0!)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0xA2, ch1/ch2, 0xAA PASS)
// =============================================================================
module tb_t20_sent_lin;
  localparam real    CLK_HALF_NS    = 10.416667; // 48.0 MHz exact
  localparam integer SENT_TX_TCYC   = 144;       // 3.000 us/tick @ 48.0 MHz
  localparam integer SENT_RX_TCYC   = 148;       // +2.78% drifted sensor clock!
  localparam integer SENT_LOW_TKS   = 5;
  localparam integer SENT_SYNC_TKS  = 56;
  localparam integer SENT_PAUSE_TKS = 24;

  integer lin_bit_cyc = 2500; // Default 19.2 kbps (fast sim override: +LIN_BIT_CYC=96)
  integer max_cyc     = 600000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI Flash PMOD on uio[5:0]; ZERO ui_in jumpers!
  wire       fl_cs_n     = (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1;
  wire       fl_sck      = (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0;
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Single-wire open-drain SENT (uio[6]) and LIN 2.2 (uio[7]) with pull-ups HIGH
  reg  tb_sent_low  = 1'b0;
  reg  tb_lin_low   = 1'b0;

  wire dut_sent_low = (uio_oe[6] === 1'b1) && (uio_out[6] === 1'b0);
  wire dut_sent_hi  = (uio_oe[6] === 1'b1) && (uio_out[6] === 1'b1);
  wire dut_lin_low  = (uio_oe[7] === 1'b1) && (uio_out[7] === 1'b0);
  wire dut_lin_hi   = (uio_oe[7] === 1'b1) && (uio_out[7] === 1'b1);

  wire sent_bus     = ~(dut_sent_low | tb_sent_low);
  wire lin_bus      = ~(dut_lin_low  | tb_lin_low);

  // Strictly static ui_in = 8'h00 (bootPort = 2'b00, ZERO external jumpers!)
  // #1 (1 ns) bus delay on uio_in prevents any #0 combinational feedback loops!
  wire [7:0] ui_in = 8'h00;
  wire [7:0] uio_in;
  assign #1 uio_in = {
    lin_bus,
    sent_bus,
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

  wire sent_roi = (uo_out[0] === 1'b1);
  wire lin_roi  = (uo_out[1] === 1'b1);

  integer cyc            = 0;
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;
  integer od_errs        = 0;
  reg     seen_boot_oe   = 1'b0;
  reg     od_armed       = 1'b0;

  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;
  reg [7:0] uart_log [0:15];
  integer   uart_cnt  = 0;

  // Cycle counter, Hot-ROI Flash monitor, Open-Drain monitor, UART logger
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (!rst_n) begin
      prev_fl_cs_n <= 1'b1;
      seen_boot_oe <= 1'b0;
      od_armed     <= 1'b0;
    end else begin
      if (sent_roi || lin_roi) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[FLASH MISS cyc=%0d] CS0# fell during hot ROI (sent=%b lin=%b)",
                   cyc, sent_roi, lin_roi);
          $fflush;
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // Arm open-drain monitor once DUT unlocks uio[7:6] from QSPI CS2#/CS1# via IO_CFG!
      if (!od_armed) begin
        if (uio_oe[7] === 1'b1 && uio_oe[6] === 1'b1) seen_boot_oe <= 1'b1;
        else if (seen_boot_oe && uio_oe[7] === 1'b0 && uio_oe[6] === 1'b0) od_armed <= 1'b1;
      end else if (!got_aa) begin
        if (dut_lin_hi) begin
          if (od_errs < 8)
            $display("[OD ERR cyc=%0d] DUT pushed LIN uio[7] HIGH (push-pull violation)!", cyc);
          od_errs <= od_errs + 1;
        end
        if (dut_lin_low && tb_lin_low) begin
          if (od_errs < 8)
            $display("[OD ERR cyc=%0d] LIN uio[7] simultaneous pull-low contention!", cyc);
          od_errs <= od_errs + 1;
        end
        if (dut_sent_hi || (dut_sent_low && tb_sent_low)) begin
          if (od_errs < 8)
            $display("[OD ERR cyc=%0d] SENT uio[6] push-pull or contention error!", cyc);
          od_errs <= od_errs + 1;
        end
      end
    end

    if (rx_v) begin
      $display("[T20-AUTO cyc=%0d] UART=0x%02h", cyc, rx_b);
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
  end

  // ===========================================================================
  // SAE J2716 (2010 Recommended) CRC-4 Reference Function (poly 0x1D, seed 0x5)
  // ===========================================================================
  function [3:0] sae_sent_crc4;
    input [3:0] n0, n1, n2, n3, n4, n5;
    reg [3:0] tbl [0:15];
    reg [3:0] c;
    begin
      tbl[0]  = 4'd0;  tbl[1]  = 4'd13; tbl[2]  = 4'd7;  tbl[3]  = 4'd10;
      tbl[4]  = 4'd14; tbl[5]  = 4'd3;  tbl[6]  = 4'd9;  tbl[7]  = 4'd4;
      tbl[8]  = 4'd1;  tbl[9]  = 4'd12; tbl[10] = 4'd6;  tbl[11] = 4'd11;
      tbl[12] = 4'd15; tbl[13] = 4'd2;  tbl[14] = 4'd8;  tbl[15] = 4'd5;
      c = 4'd5;
      c = tbl[c] ^ n0;
      c = tbl[c] ^ n1;
      c = tbl[c] ^ n2;
      c = tbl[c] ^ n3;
      c = tbl[c] ^ n4;
      c = tbl[c] ^ n5;
      c = tbl[c]; // Extra trailing 0 nibble (SAE J2716 2010)
      sae_sent_crc4 = c;
    end
  endfunction

  // LIN 2.2 Protected Identifier P0/P1 parity check & builder
  function [7:0] lin_calc_pid;
    input [5:0] id;
    reg p0, p1;
    begin
      p0 = id[0] ^ id[1] ^ id[2] ^ id[4];
      p1 = ~(id[1] ^ id[3] ^ id[4] ^ id[5]);
      lin_calc_pid = {p1, p0, id};
    end
  endfunction

  // LIN 2.2 Enhanced Checksum over PID + 4 data bytes
  function [7:0] lin_calc_csum4;
    input [7:0] pid, d0, d1, d2, d3;
    integer s;
    begin
      s = pid;
      s = s + d0; if (s >= 256) s = s - 255;
      s = s + d1; if (s >= 256) s = s - 255;
      s = s + d2; if (s >= 256) s = s - 255;
      s = s + d3; if (s >= 256) s = s - 255;
      lin_calc_csum4 = (~s) & 8'hFF;
    end
  endfunction

  // ===========================================================================
  // Task: Drive one SENT pulse on uio[6] (5 ticks LOW + (ticks-5) ticks HIGH)
  // ===========================================================================
  task tb_sent_pulse;
    input integer ticks;
    input integer t_cyc;
    begin
      @(negedge clk);
      tb_sent_low = 1'b1;
      repeat (SENT_LOW_TKS * t_cyc) @(posedge clk);
      @(negedge clk);
      tb_sent_low = 1'b0;
      repeat ((ticks - SENT_LOW_TKS) * t_cyc) @(posedge clk);
    end
  endtask

  // ===========================================================================
  // Task: Receive one LIN 8N1 byte on lin_bus
  // ===========================================================================
  task tb_lin_recv_byte;
    input  integer b_cyc;
    output [7:0]   val_out;
    output reg     err_out;
    integer bi, w;
    reg [7:0] sh;
    begin
      err_out = 1'b0;
      w = 0;
      while (lin_bus === 1'b1 && w < (20 * b_cyc)) begin
        @(posedge clk);
        w = w + 1;
      end
      if (lin_bus !== 1'b0) begin
        $display("[LIN-RX ERR cyc=%0d] Timeout waiting for Start bit!", cyc);
        err_out = 1'b1;
        val_out = 8'h00;
        disable tb_lin_recv_byte;
      end
      repeat (b_cyc / 2) @(posedge clk);
      if (lin_bus !== 1'b0) begin
        $display("[LIN-RX ERR cyc=%0d] False Start bit!", cyc);
        err_out = 1'b1;
      end
      sh = 8'h00;
      for (bi = 0; bi < 8; bi = bi + 1) begin
        repeat (b_cyc) @(posedge clk);
        sh[bi] = lin_bus;
      end
      repeat (b_cyc) @(posedge clk);
      if (lin_bus !== 1'b1) begin
        $display("[LIN-RX ERR cyc=%0d] Framing error (Stop bit LOW, byte=0x%02h)!", cyc, sh);
        err_out = 1'b1;
      end
      val_out = sh;
    end
  endtask

  // ===========================================================================
  // Task: Transmit one LIN 8N1 byte on open-drain uio[7]
  // ===========================================================================
  task tb_lin_send_byte;
    input [7:0]   val;
    input integer b_cyc;
    integer bi;
    begin
      // Start bit LOW
      @(negedge clk);
      tb_lin_low = 1'b1;
      repeat (b_cyc) @(posedge clk);
      // 8 Data bits LSB-first
      for (bi = 0; bi < 8; bi = bi + 1) begin
        @(negedge clk);
        tb_lin_low = ~val[bi];
        repeat (b_cyc) @(posedge clk);
      end
      // Stop bit HIGH (release open-drain)
      @(negedge clk);
      tb_lin_low = 1'b0;
      repeat (b_cyc) @(posedge clk);
    end
  endtask

  // ===========================================================================
  // Main Protocol Verification Actor (Parts A1, A2, B1, B2)
  // ===========================================================================
  reg sent_tx_ok  = 1'b0;
  reg sent_crc_ok = 1'b0;
  reg lin_rx_ok   = 1'b0;
  reg lin_tx_ok   = 1'b0;
  reg proto_done  = 1'b0;

  real max_sent_err_pct = 0.0;

  initial begin : auto_bus_actor
    integer i, t_fall, t_prev, t_rise, low_d, per_d, exp_d, dec_tks;
    integer brk_t0, brk_t1, brk_d, delim_d;
    reg [3:0] tx_nibs [0:7]; // [0]=Stat, [1..6]=Data0..5, [7]=CRC
    reg [3:0] exp_crc_a1, rx_crc_a2;
    reg [11:0] a1_ch1, a1_ch2;
    reg [7:0] b_sync, b_pid, b_d [0:4];
    reg [7:0] resp_cs, exp_cs2;
    reg b_err, a1_ok, t1_ok, t2_ok;
    real err_pct;
    integer exp_tks [0:8];

    exp_tks[0] = 56;
    exp_tks[1] = 12 + 3;    // Status = 0x3
    exp_tks[2] = 12 + 10;   // Ch1 MSN = 0xA
    exp_tks[3] = 12 + 5;    // Ch1 MID = 0x5
    exp_tks[4] = 12 + 12;   // Ch1 LSN = 0xC
    exp_tks[5] = 12 + 14;   // Ch2 LSN = 0xE
    exp_tks[6] = 12 + 7;    // Ch2 MID = 0x7
    exp_tks[7] = 12 + 3;    // Ch2 MSN = 0x3
    exp_crc_a1 = sae_sent_crc4(4'hA, 4'h5, 4'hC, 4'hE, 4'h7, 4'h3);
    exp_tks[8] = 12 + exp_crc_a1;

    @(posedge od_armed);

    // =========================================================================
    // PART A1: Measure & Decode DUT SAE J2716 SENT TX on uio[6] (144 cyc/tick)
    // =========================================================================
    while (!sent_roi) @(posedge clk);
    a1_ok  = 1'b1;
    t_prev = 0;

    for (i = 0; i < 10; i = i + 1) begin
      while (sent_bus === 1'b1) @(posedge clk);
      t_fall = cyc;
      if (i > 0) begin
        per_d = t_fall - t_prev;
        exp_d = exp_tks[i - 1] * SENT_TX_TCYC;
        err_pct = ((per_d >= exp_d) ? (per_d - exp_d) : (exp_d - per_d)) * 100.0 / exp_d;
        if (err_pct > max_sent_err_pct) max_sent_err_pct = err_pct;
        if (err_pct >= 0.2) begin
          $display("[SENT-A1 ERR] interval %0d per=%0d cyc exp=%0d cyc (err=%.3f%% >= 0.2%%!)",
                   i - 1, per_d, exp_d, err_pct);
          a1_ok = 1'b0;
        end
        dec_tks = (per_d + (SENT_TX_TCYC / 2)) / SENT_TX_TCYC;
        if (i == 1) begin
          if (dec_tks != SENT_SYNC_TKS) a1_ok = 1'b0;
        end else begin
          tx_nibs[i - 2] = dec_tks - 12;
        end
      end
      t_prev = t_fall;

      while (sent_bus === 1'b0) @(posedge clk);
      t_rise = cyc;
      low_d  = t_rise - t_fall;
      err_pct = ((low_d >= 720) ? (low_d - 720) : (720 - low_d)) * 100.0 / 720.0;
      if (err_pct > max_sent_err_pct) max_sent_err_pct = err_pct;
      if (err_pct >= 0.2) begin
        $display("[SENT-A1 LOW ERR] pulse %0d low=%0d cyc exp=720 cyc (err=%.3f%%)",
                 i, low_d, err_pct);
        a1_ok = 1'b0;
      end
    end

    a1_ch1 = {tx_nibs[1], tx_nibs[2], tx_nibs[3]};
    a1_ch2 = {tx_nibs[6], tx_nibs[5], tx_nibs[4]};
    sent_crc_ok = (tx_nibs[7] === exp_crc_a1) &&
                  (tx_nibs[7] === sae_sent_crc4(tx_nibs[1], tx_nibs[2], tx_nibs[3],
                                                tx_nibs[4], tx_nibs[5], tx_nibs[6]));
    sent_tx_ok  = a1_ok && sent_crc_ok && (tx_nibs[0] === 4'h3) &&
                  (a1_ch1 === 12'hA5C) && (a1_ch2 === 12'h37E);

    $display("[PART A1 SENT-TX cyc=%0d] stat=0x%h ch1=0x%03h ch2=0x%03h crc=0x%h(exp=0x%h) max_err=%.4f%% ok=%0d",
             cyc, tx_nibs[0], a1_ch1, a1_ch2, tx_nibs[7], exp_crc_a1, max_sent_err_pct, sent_tx_ok);
    $fflush;

    while (sent_roi) @(posedge clk);

    // =========================================================================
    // PART A2: Inject +2.78% Drifted SENT Frame (148 cyc/tick) on uio[6]
    //   Status = 0x5, Ch1 = 0x7B4 ([7,B,4]), Ch2 = 0x91D (LSN [D,1,9])
    // =========================================================================
    while (!sent_roi) @(posedge clk);
    repeat (128) @(posedge clk); // DUT parked in Pass-5D D1 QWAIT_UI_EDGE!

    rx_crc_a2 = sae_sent_crc4(4'h7, 4'hB, 4'h4, 4'hD, 4'h1, 4'h9);
    $display("[PART A2 SENT-RX cyc=%0d] Injecting SENT @ 148 cyc/tick (+2.78%%): Ch1=0x7B4 Ch2=0x91D CRC=0x%h",
             cyc, rx_crc_a2);
    $fflush;

    tb_sent_pulse(SENT_SYNC_TKS, SENT_RX_TCYC);  // 56-tick Cal/Sync
    tb_sent_pulse(12 + 4'h5,     SENT_RX_TCYC);  // Status = 0x5
    tb_sent_pulse(12 + 4'h7,     SENT_RX_TCYC);  // Ch1 MSN = 0x7
    tb_sent_pulse(12 + 4'hB,     SENT_RX_TCYC);  // Ch1 MID = 0xB
    tb_sent_pulse(12 + 4'h4,     SENT_RX_TCYC);  // Ch1 LSN = 0x4
    tb_sent_pulse(12 + 4'hD,     SENT_RX_TCYC);  // Ch2 LSN = 0xD
    tb_sent_pulse(12 + 4'h1,     SENT_RX_TCYC);  // Ch2 MID = 0x1
    tb_sent_pulse(12 + 4'h9,     SENT_RX_TCYC);  // Ch2 MSN = 0x9
    tb_sent_pulse(12 + rx_crc_a2,SENT_RX_TCYC);  // SAE J2716 2010 CRC-4
    tb_sent_pulse(SENT_PAUSE_TKS,SENT_RX_TCYC);  // Pause pulse

    while (sent_roi) @(posedge clk);

    // =========================================================================
    // PART B1: LIN 2.2 Master Header (ID=0x15, PID=0x55) -> TB Slave Response
    // =========================================================================
    while (!lin_roi) @(posedge clk);
    while (lin_bus === 1'b1) @(posedge clk);
    brk_t0 = cyc;
    while (lin_bus === 1'b0) @(posedge clk);
    brk_t1 = cyc;
    brk_d  = brk_t1 - brk_t0;

    // Wait for Sync 0x55 Start bit to measure Break Delimiter
    while (lin_bus === 1'b1) @(posedge clk);
    delim_d = cyc - brk_t1;

    // Sample Sync byte (we are already at Start falling edge!)
    begin : rx_sync1
      integer bi;
      reg [7:0] sh;
      b_err = 1'b0;
      repeat (lin_bit_cyc / 2) @(posedge clk);
      if (lin_bus !== 1'b0) b_err = 1'b1;
      sh = 8'h00;
      for (bi = 0; bi < 8; bi = bi + 1) begin
        repeat (lin_bit_cyc) @(posedge clk);
        sh[bi] = lin_bus;
      end
      repeat (lin_bit_cyc) @(posedge clk);
      if (lin_bus !== 1'b1) b_err = 1'b1;
      b_sync = sh;
    end
    tb_lin_recv_byte(lin_bit_cyc, b_pid, t1_ok);
    b_err = b_err | t1_ok;

    t1_ok = !b_err && (brk_d >= (13 * lin_bit_cyc - 8)) && (delim_d >= (lin_bit_cyc - 4)) &&
            (b_sync === 8'h55) && (b_pid === lin_calc_pid(6'h15)) && (b_pid === 8'h55);

    $display("[PART B1 LIN-HDR cyc=%0d] brk=%0d cyc delim=%0d cyc sync=0x%02h pid=0x%02h(exp=0x%02h) ok=%0d",
             cyc, brk_d, delim_d, b_sync, b_pid, lin_calc_pid(6'h15), t1_ok);
    $fflush;

    // Response space (4 bit times), then TB Slave drives [0x12, 0x64, 0x54, 0x56] + EnhCS!
    repeat (4 * lin_bit_cyc) @(posedge clk);
    resp_cs = lin_calc_csum4(b_pid, 8'h12, 8'h64, 8'h54, 8'h56);
    $display("[PART B1 LIN-SLAVE cyc=%0d] Replying [12 64 54 56] EnhCS=0x%02h on open-drain uio[7]",
             cyc, resp_cs);
    $fflush;
    tb_lin_send_byte(8'h12,   lin_bit_cyc);
    tb_lin_send_byte(8'h64,   lin_bit_cyc);
    tb_lin_send_byte(8'h54,   lin_bit_cyc);
    tb_lin_send_byte(8'h56,   lin_bit_cyc);
    tb_lin_send_byte(resp_cs, lin_bit_cyc);
    lin_rx_ok = t1_ok;

    while (lin_roi) @(posedge clk);

    // =========================================================================
    // PART B2: LIN 2.2 Master Write Frame (ID=0x2A, PID=0x6A + [CA FE BA BE] + EnhCS)
    // =========================================================================
    while (!lin_roi) @(posedge clk);
    while (lin_bus === 1'b1) @(posedge clk);
    brk_t0 = cyc;
    while (lin_bus === 1'b0) @(posedge clk);
    brk_t1 = cyc;
    brk_d  = brk_t1 - brk_t0;

    while (lin_bus === 1'b1) @(posedge clk);
    delim_d = cyc - brk_t1;

    begin : rx_sync2
      integer bi;
      reg [7:0] sh;
      b_err = 1'b0;
      repeat (lin_bit_cyc / 2) @(posedge clk);
      if (lin_bus !== 1'b0) b_err = 1'b1;
      sh = 8'h00;
      for (bi = 0; bi < 8; bi = bi + 1) begin
        repeat (lin_bit_cyc) @(posedge clk);
        sh[bi] = lin_bus;
      end
      repeat (lin_bit_cyc) @(posedge clk);
      if (lin_bus !== 1'b1) b_err = 1'b1;
      b_sync = sh;
    end
    tb_lin_recv_byte(lin_bit_cyc, b_pid, t2_ok); b_err = b_err | t2_ok;
    for (i = 0; i < 5; i = i + 1) begin
      tb_lin_recv_byte(lin_bit_cyc, b_d[i], t2_ok);
      b_err = b_err | t2_ok;
    end

    exp_cs2 = lin_calc_csum4(lin_calc_pid(6'h2A), 8'hCA, 8'hFE, 8'hBA, 8'hBE);
    lin_tx_ok = !b_err && (brk_d >= (13 * lin_bit_cyc - 8)) && (delim_d >= (lin_bit_cyc - 4)) &&
                (b_sync === 8'h55) && (b_pid === lin_calc_pid(6'h2A)) &&
                (b_d[0] === 8'hCA) && (b_d[1] === 8'hFE) &&
                (b_d[2] === 8'hBA) && (b_d[3] === 8'hBE) &&
                (b_d[4] === exp_cs2);

    $display("[PART B2 LIN-WRITE cyc=%0d] brk=%0d delim=%0d sync=0x%02h pid=0x%02h data=[%02h %02h %02h %02h] cs=0x%02h(exp=0x%02h) ok=%0d",
             cyc, brk_d, delim_d, b_sync, b_pid, b_d[0], b_d[1], b_d[2], b_d[3], b_d[4], exp_cs2, lin_tx_ok);
    $fflush;

    proto_done = 1'b1;
  end

  reg [8*512-1:0] hex_path;
  reg [11:0]      dut_rx_ch1, dut_rx_ch2;
  reg             uart_ok, flash_ok;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    if (!$value$plusargs("LIN_BIT_CYC=%d", lin_bit_cyc)) lin_bit_cyc = 2500;
    if (!$value$plusargs("MAX_CYC=%d", max_cyc)) max_cyc = 600000;
    $readmemh(hex_path, u_flash.mem);

    // Mandatory Pass-5D gated-FF async reset with static ui_in[7:6] = 2'b00!
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < max_cyc) @(posedge clk);
    repeat (16) @(posedge clk);

    dut_rx_ch1 = (uart_cnt >= 4) ? {uart_log[1], uart_log[2][7:4]} : 12'h000;
    dut_rx_ch2 = (uart_cnt >= 4) ? {uart_log[2][3:0], uart_log[3]} : 12'h000;

    uart_ok  = got_aa && !got_fail && (uart_cnt == 5) &&
               (uart_log[0] == 8'hA2) && (uart_log[4] == 8'hAA) &&
               (dut_rx_ch1 == 12'h7B4) && (dut_rx_ch2 == 12'h91D);
    flash_ok = (hot_flash_txns == 0) && (u_flash.txns_eb > 0) &&
               (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (proto_done && sent_tx_ok && sent_crc_ok && lin_rx_ok && lin_tx_ok &&
        uart_ok && flash_ok && (od_errs == 0) && (ui_in === 8'h00)) begin
      $display("RESULT T20_SENT_LIN_AUTO PASS clk_mhz=48.0 boot_port=00 qspi_eb=%0d jumpers=0 sent_tx_ok=1 sent_rx_ch=[0x%03x,0x%03x] sent_crc_ok=1 lin_rx_ok=1 lin_tx_ok=1 od_errs=0 hot_flash_txns=0 cyc=%0d",
               u_flash.txns_eb, dut_rx_ch1, dut_rx_ch2, cyc);
    end else begin
      $display("RESULT T20_SENT_LIN_AUTO FAIL done=%b sent_tx=%b sent_crc=%b rx_ch=[0x%03x,0x%03x] lin_rx=%b lin_tx=%b uart=%b aa=%b fail=0x%02h od_errs=%0d hot_fl=%0d qspi_eb=%0d cyc=%0d",
               proto_done, sent_tx_ok, sent_crc_ok, dut_rx_ch1, dut_rx_ch2,
               lin_rx_ok, lin_tx_ok, uart_ok, got_aa, fail_code, od_errs,
               hot_flash_txns, u_flash.txns_eb, cyc);
    end
    $fflush;
    $finish;
  end
endmodule
