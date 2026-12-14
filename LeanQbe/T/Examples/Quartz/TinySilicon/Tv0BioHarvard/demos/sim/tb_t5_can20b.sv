`timescale 1ns/1ps
// =============================================================================
// Track 5 Testbench: Full 1.000 Mbps CAN 2.0B Multi-Node Bus Verification
//   - 48.0 MHz clock (20.833333 ns period, off 50/62.5/75 MHz PDN notches)
//     -> EXACT 48 cycles / 1.000 Mbps CAN bit (12 TQ x 4 cyc/TQ, sample @ 34 = 70.8%)
//   - Physical open-drain wired-AND bus with 10 ns RC pull-up rise time
//   - Strict 8-port Tiny Tapeout interface on u_dut (RTL & SDF GLS identical!)
//   - Hard Flash CS0# (uo_out[0]) activity counter during active CAN frame ROIs
//     asserting hot_flash_txns == 0 (ZERO mid-frame I-Cache refills!)
//   - Scenario 1: Simultaneous Multi-Node Arbitration WIN (DUT 0x0ABC1234 vs
//                 Peer 0x0ABC123F) -> Peer loses arb, switches to RX, unstuffs,
//                 checks CRC-15, drives ACK slot!
//   - Scenario 2: Simultaneous Multi-Node Arbitration LOSS (DUT 0x12345678 vs
//                 Peer 0x12345600) -> DUT loses arb at ExtID bit 6, transitions
//                 mid-frame to RX, unstuffs, checks CLMUL CRC-15, drives ACK
//                 slot -> DUT automatically retries 0x12345678 -> Peer ACKs!
// =============================================================================
module tb_t5_can20b;
  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #10.416667 clk = ~clk; // 48.0 MHz (EXACT 48 cycles / 1.000 Mbps CAN bit!)

  // DUT 8-port Tiny Tapeout signals
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10 (1-bit SPI Flash on uo_out[3:0] + ui_in[0], frees all uio[7:0])
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;
  // Realistic PCB pull-up on Flash MISO when CS0# is deasserted (fl_sd_oe == 0)!
  wire       fl_miso     = fl_sd_oe ? fl_sd_out[1] : 1'b1;

  // Physical open-drain wired-AND CAN bus with 10 ns RC pull-up rise delay
  reg  peer_dom = 1'b0;
  wire dut_dom  = (uio_oe[0] === 1'b1) && (uio_out[0] === 1'b0);
  wire can_bus_ideal = ~(dut_dom | peer_dom);
  wire can_bus;
  assign #(10.0, 0.0) can_bus = can_bus_ideal;

  // Tap can_bus onto uio_in[0] AND ui_in[1] (for QWAIT_UI_EDGE / QWAIT_UIO_LOW!)
  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 2'b00, can_bus, fl_miso};
  wire [7:0] uio_in = {7'b1111111, can_bus};

  qspi_flash_model #(
    .FLASH_BYTES(16384),
    .ADDR_MASK(16383)
  ) u_flash (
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
  initial begin
    $sdf_annotate(`SDF_FILE, u_dut);
  end
`endif

  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  // Cycle counter, open-drain checker, HARD Flash CS0# ROI activity counter & UART monitor
  integer cyc = 0;
  integer err_od_drive = 0;
  integer debug_en = 0;
  reg     in_can_roi = 1'b0;
  reg     prev_cs_n  = 1'b1;
  reg     prev_can   = 1'b1;
  integer hot_flash_txns = 0;
  integer roi_cs_low_cycles = 0;
  reg     got_51 = 1'b0, got_52 = 1'b0, got_53 = 1'b0, got_aa = 1'b0, got_fail = 1'b0;
  reg [7:0] fail_code = 8'h00;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (rst_n) begin
      if (debug_en && (can_bus !== prev_can)) begin
        $display("[DBG cyc=%0d] can_bus=%b dut_dom=%b peer_dom=%b uio_oe0=%b uio_out0=%b fl_cs_n=%b txns03=%0d",
          cyc, can_bus, dut_dom, peer_dom, uio_oe[0], uio_out[0], fl_cs_n, u_flash.txns_03);
      end
      if (debug_en && (cyc % 10000 == 0)) begin
        $display("[DBG HEARTBEAT cyc=%0d] can_bus=%b dut_dom=%b uio_oe=%02h fl_cs_n=%b txns03=%0d",
          cyc, can_bus, dut_dom, uio_oe, fl_cs_n, u_flash.txns_03);
      end
      prev_can <= can_bus;
      if ((uio_oe[0] === 1'b1) && (uio_out[0] === 1'b1)) begin
        err_od_drive <= err_od_drive + 1;
      end
      if (in_can_roi) begin
        if (prev_cs_n === 1'b1 && fl_cs_n === 1'b0) hot_flash_txns <= hot_flash_txns + 1;
        if (fl_cs_n === 1'b0) roi_cs_low_cycles <= roi_cs_low_cycles + 1;
      end
      prev_cs_n <= fl_cs_n;
    end else begin
      prev_cs_n <= 1'b1;
      prev_can  <= 1'b1;
    end
    if (rx_v) begin
      $display("[T5-CAN cyc=%0d] UART=0x%02h", cyc, rx_b);
      if (rx_b == 8'h51) got_51 <= 1'b1;
      else if (rx_b == 8'h52) got_52 <= 1'b1;
      else if (rx_b == 8'h53) got_53 <= 1'b1;
      else if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail  <= 1'b1;
        fail_code <= rx_b;
      end
    end
  end

  // ===========================================================================
  // Independent Behavioral CAN 2.0B Peer Node B (1.000 Mbps = 48 cycles/bit @ 48 MHz)
  //   - Supports Simultaneous TX + Wired-AND Arbitration -> Seamless RX + ACK
  //   - Supports Pure RX -> Bit-Unstuffing + Bitwise CRC-15 + ACK Drive
  // ===========================================================================
  localparam integer BIT_CYC  = 48; // 48 cycles @ 48.0 MHz = 1.000 us = 1.000 Mbps
  localparam integer SAMP_CYC = 34; // 70.8% sample point (34 / 48)
  localparam integer POST_CYC = BIT_CYC - SAMP_CYC; // 14 cycles

  reg [0:127] peer_tx_bits;
  reg [0:127] peer_rx_bits;
  integer     peer_tx_len;

  // Bitwise reference CAN CRC-15 (poly 0x4599, 15-bit MSB-first, init 0)
  function [14:0] can_crc15_ref;
    input [0:127] bits;
    input integer nbits;
    integer i;
    reg [14:0] c;
    reg msb;
    begin
      c = 15'h0000;
      for (i = 0; i < nbits; i = i + 1) begin
        msb = c[14];
        c = {c[13:0], 1'b0};
        if (bits[i] ^ msb) c = c ^ 15'h4599;
      end
      can_crc15_ref = c;
    end
  endfunction

  task automatic peer_build_frame;
    input [28:0] ext_id;
    input [3:0]  dlc;
    input [31:0] payload32;
    integer k, i, dlc_bits;
    reg [14:0] crc;
    begin
      for (i = 0; i < 128; i = i + 1) peer_tx_bits[i] = 1'b1;
      k = 0;
      peer_tx_bits[k] = 1'b0; k = k + 1; // SOF
      for (i = 28; i >= 18; i = i - 1) begin peer_tx_bits[k] = ext_id[i]; k = k + 1; end // Base ID
      peer_tx_bits[k] = 1'b1; k = k + 1; // SRR
      peer_tx_bits[k] = 1'b1; k = k + 1; // IDE
      for (i = 17; i >= 0; i = i - 1) begin peer_tx_bits[k] = ext_id[i]; k = k + 1; end // Ext ID
      peer_tx_bits[k] = 1'b0; k = k + 1; // RTR
      peer_tx_bits[k] = 1'b0; k = k + 1; // r1
      peer_tx_bits[k] = 1'b0; k = k + 1; // r0
      for (i = 3; i >= 0; i = i - 1) begin peer_tx_bits[k] = dlc[i]; k = k + 1; end // DLC
      dlc_bits = dlc * 8;
      for (i = 0; i < dlc_bits; i = i + 1) begin peer_tx_bits[k] = payload32[31 - i]; k = k + 1; end // Data
      crc = can_crc15_ref(peer_tx_bits, k);
      for (i = 14; i >= 0; i = i - 1) begin peer_tx_bits[k] = crc[i]; k = k + 1; end // CRC-15
      peer_tx_len = k;
    end
  endtask

  task automatic peer_run_frame;
    input         tx_enable;
    input  [28:0] tx_id;
    input  [3:0]  tx_dlc;
    input  [31:0] tx_data32;
    output        out_lost_arb;
    output integer out_arb_bit;
    output integer out_arb_wire_bit;
    output integer out_stuff_bits;
    output        out_stuff_err;
    output        out_crc15_ok;
    output [14:0] out_rx_crc;
    output [14:0] out_calc_crc;
    output [28:0] out_rx_id;
    output [3:0]  out_rx_dlc;
    output [31:0] out_rx_data32;
    output        out_dut_acked;
    output integer out_cs_txns;
    output integer out_frame_cycles;

    reg     is_rx;
    integer k, tot, wire_bit, run_len, last_b, i;
    reg     is_st, tx_b, s, crc_ok;
    reg [14:0] rx_crc_v, calc_crc_v;
    integer cs_start, cyc_start;
    reg [3:0] dec_dlc;
    integer timeout_c;
    begin
      out_lost_arb     = 1'b0;
      out_arb_bit      = -1;
      out_arb_wire_bit = -1;
      out_stuff_bits   = 0;
      out_stuff_err    = 1'b0;
      out_crc15_ok     = 1'b0;
      out_rx_crc       = 15'h0;
      out_calc_crc     = 15'h0;
      out_rx_id        = 29'h0;
      out_rx_dlc       = 4'h0;
      out_rx_data32    = 32'h0;
      out_dut_acked    = 1'b0;
      out_cs_txns      = 0;
      out_frame_cycles = 0;

      for (i = 0; i < 128; i = i + 1) peer_rx_bits[i] = 1'b0;
      if (tx_enable) peer_build_frame(tx_id, tx_dlc, tx_data32);

      peer_dom = 1'b0;
      timeout_c = 0;
      while (can_bus !== 1'b1 && timeout_c < 20000) begin @(posedge clk); timeout_c = timeout_c + 1; end
      timeout_c = 0;
      while (can_bus !== 1'b0 && timeout_c < 80000) begin @(posedge clk); timeout_c = timeout_c + 1; end
      if (timeout_c >= 80000) begin
        $display("[T5-CAN ERROR] Timeout waiting for SOF!");
        disable peer_run_frame;
      end

      // Enter active CAN frame ROI: hard-monitor Flash CS0# pin!
      in_can_roi = 1'b1;
      cs_start   = hot_flash_txns;
      cyc_start  = cyc;

      is_rx    = !tx_enable;
      k        = 0;
      tot      = tx_enable ? peer_tx_len : 86;
      wire_bit = 0;
      run_len  = 0;
      last_b   = 2;

      // Stuffed body: SOF .. end of CRC-15 (plus any trailing stuff bit!)
      while (k < tot || run_len == 5) begin
        is_st = (run_len == 5);
        tx_b  = is_st ? (~last_b[0]) : peer_tx_bits[k];

        if (!is_rx) peer_dom = (tx_b == 1'b0);
        else        peer_dom = 1'b0;

        repeat (SAMP_CYC) @(posedge clk);
        s = can_bus;

        // Live wired-AND arbitration check (Peer TX bits 0..32)
        if (!is_rx && !is_st && k <= 32 && (tx_b == 1'b1) && (s == 1'b0)) begin
          peer_dom         = 1'b0;
          is_rx            = 1'b1;
          out_lost_arb     = 1'b1;
          out_arb_bit      = k;
          out_arb_wire_bit = wire_bit;
        end

        if (s == last_b[0] && last_b != 2) run_len = run_len + 1;
        else begin last_b = {31'd0, s}; run_len = 1; end

        if (is_st) begin
          out_stuff_bits = out_stuff_bits + 1;
          if (run_len > 5) out_stuff_err = 1'b1;
        end else begin
          peer_rx_bits[k] = s;
          if (k == 38 && is_rx) begin
            dec_dlc = {peer_rx_bits[35], peer_rx_bits[36], peer_rx_bits[37], peer_rx_bits[38]};
            if (dec_dlc > 4'd8) dec_dlc = 4'd8;
            tot = 54 + dec_dlc * 8;
          end
          k = k + 1;
        end

        wire_bit = wire_bit + 1;
        repeat (POST_CYC) @(posedge clk);
      end

      // Independent bitwise CAN CRC-15 verification over SOF..Data
      calc_crc_v = can_crc15_ref(peer_rx_bits, tot - 15);
      for (i = 0; i < 15; i = i + 1) rx_crc_v[14 - i] = peer_rx_bits[tot - 15 + i];
      crc_ok = (rx_crc_v === calc_crc_v) && !out_stuff_err;

      out_crc15_ok = crc_ok;
      out_rx_crc   = rx_crc_v;
      out_calc_crc = calc_crc_v;
      out_rx_id    = {peer_rx_bits[1:11], peer_rx_bits[14:31]};
      out_rx_dlc   = {peer_rx_bits[35], peer_rx_bits[36], peer_rx_bits[37], peer_rx_bits[38]};
      for (i = 0; i < 32; i = i + 1) out_rx_data32[31 - i] = peer_rx_bits[39 + i];

      // CRC Delimiter (1 recessive bit = 48 cycles)
      peer_dom = 1'b0;
      repeat (SAMP_CYC) @(posedge clk);
      if (can_bus !== 1'b1) $display("[T5-CAN WARN] CRC Delimiter not recessive at cyc=%0d!", cyc);
      repeat (POST_CYC) @(posedge clk);

      // ACK Slot (1 bit = 48 cycles)
      if (is_rx && crc_ok) peer_dom = 1'b1;
      else                 peer_dom = 1'b0;

      repeat (SAMP_CYC) @(posedge clk);
      if (!is_rx) begin
        out_dut_acked = (can_bus === 1'b0) && (dut_dom === 1'b1);
      end
      repeat (POST_CYC) @(posedge clk);

      // Release ACK -> End of active SOF..CRC-15..ACK-Slot ROI!
      // (Cold can_run_frame() handles ACK Delimiter + EOF + IFS wait after return)
      peer_dom   = 1'b0;
      in_can_roi = 1'b0;

      // Verify ACK Delimiter is Recessive (1), then wait EOF (7) + IFS (3)
      repeat (SAMP_CYC) @(posedge clk);
      if (can_bus !== 1'b1) $display("[T5-CAN WARN] ACK Delimiter not recessive at cyc=%0d!", cyc);
      repeat (POST_CYC + 10 * BIT_CYC) @(posedge clk);

      out_cs_txns      = hot_flash_txns - cs_start;
      out_frame_cycles = cyc - cyc_start;
    end
  endtask

  // Build 11-bit CAN 2.0A Standard Frame (IDE=0) & actively transmit to passive idle DUT!
  task automatic peer_tx_std_frame;
    input  [10:0] std_id;
    input  [3:0]  dlc;
    input  [31:0] payload32; // MSB-aligned (e.g. {16'hCAFE, 16'h0000} for DLC=2)
    output integer out_stuff_bits;
    output [14:0] out_crc;
    output        out_dut_acked;
    output integer out_cs_txns;
    output integer out_frame_cycles;

    integer k, i, dlc_bits, run_len, last_b;
    reg [14:0] crc;
    reg is_st, tx_b;
    integer cs_start, cyc_start;
    begin
      out_stuff_bits   = 0;
      out_dut_acked    = 1'b0;
      out_cs_txns      = 0;
      out_frame_cycles = 0;

      for (i = 0; i < 128; i = i + 1) peer_tx_bits[i] = 1'b1;
      k = 0;
      peer_tx_bits[k] = 1'b0; k = k + 1; // SOF
      for (i = 10; i >= 0; i = i - 1) begin peer_tx_bits[k] = std_id[i]; k = k + 1; end // 11-bit Std ID
      peer_tx_bits[k] = 1'b0; k = k + 1; // RTR=0 (data)
      peer_tx_bits[k] = 1'b0; k = k + 1; // IDE=0 (Standard CAN 2.0A!)
      peer_tx_bits[k] = 1'b0; k = k + 1; // r0=0
      for (i = 3; i >= 0; i = i - 1) begin peer_tx_bits[k] = dlc[i]; k = k + 1; end // DLC
      dlc_bits = dlc * 8;
      for (i = 0; i < dlc_bits; i = i + 1) begin peer_tx_bits[k] = payload32[31 - i]; k = k + 1; end
      crc = can_crc15_ref(peer_tx_bits, k);
      out_crc = crc;
      for (i = 14; i >= 0; i = i - 1) begin peer_tx_bits[k] = crc[i]; k = k + 1; end
      peer_tx_len = k;

      in_can_roi = 1'b1;
      cs_start   = hot_flash_txns;
      cyc_start  = cyc;

      k = 0; run_len = 0; last_b = 2;
      while (k < peer_tx_len || run_len == 5) begin
        is_st = (run_len == 5);
        tx_b  = is_st ? (~last_b[0]) : peer_tx_bits[k];
        peer_dom = (tx_b == 1'b0);

        repeat (SAMP_CYC) @(posedge clk);
        if (tx_b == last_b[0] && last_b != 2) run_len = run_len + 1;
        else begin last_b = {31'd0, tx_b}; run_len = 1; end
        if (is_st) out_stuff_bits = out_stuff_bits + 1;
        else       k = k + 1;
        repeat (POST_CYC) @(posedge clk);
      end

      // CRC Delimiter (recessive 1)
      peer_dom = 1'b0;
      repeat (SAMP_CYC) @(posedge clk);
      if (can_bus !== 1'b1) $display("[T5-CAN WARN S3] CRC Delimiter not recessive at cyc=%0d!", cyc);
      repeat (POST_CYC) @(posedge clk);

      // ACK Slot: passive DUT MUST drive Dominant 0!
      peer_dom = 1'b0;
      repeat (SAMP_CYC) @(posedge clk);
      out_dut_acked = (can_bus === 1'b0) && (dut_dom === 1'b1);
      repeat (POST_CYC) @(posedge clk);

      in_can_roi = 1'b0;
      // ACK Delimiter + EOF (7) + IFS (3)
      repeat (SAMP_CYC) @(posedge clk);
      if (can_bus !== 1'b1) $display("[T5-CAN WARN S3] ACK Delimiter not recessive at cyc=%0d!", cyc);
      repeat (POST_CYC + 10 * BIT_CYC) @(posedge clk);

      out_cs_txns      = hot_flash_txns - cs_start;
      out_frame_cycles = cyc - cyc_start;
    end
  endtask

  reg [8*512-1:0] hex_path;

  reg        s1_peer_lost_arb, s1_stuff_err, s1_crc_ok, s1_dut_acked;
  integer    s1_arb_bit, s1_arb_wbit, s1_stuff_cnt, s1_cs_txns, s1_cycles;
  reg [14:0] s1_rx_crc, s1_calc_crc;
  reg [28:0] s1_id;
  reg [3:0]  s1_dlc;
  reg [31:0] s1_data;

  reg        s2a_peer_lost_arb, s2a_stuff_err, s2a_crc_ok, s2a_dut_acked;
  integer    s2a_arb_bit, s2a_arb_wbit, s2a_stuff_cnt, s2a_cs_txns, s2a_cycles;
  reg [14:0] s2a_rx_crc, s2a_calc_crc;
  reg [28:0] s2a_id;
  reg [3:0]  s2a_dlc;
  reg [31:0] s2a_data;

  reg        s2b_peer_lost_arb, s2b_stuff_err, s2b_crc_ok, s2b_dut_acked;
  integer    s2b_arb_bit, s2b_arb_wbit, s2b_stuff_cnt, s2b_cs_txns, s2b_cycles;
  reg [14:0] s2b_rx_crc, s2b_calc_crc;
  reg [28:0] s2b_id;
  reg [3:0]  s2b_dlc;
  reg [31:0] s2b_data;

  integer    s3_stuff_cnt, s3_cs_txns, s3_cycles;
  reg [14:0] s3_crc;
  reg        s3_dut_acked;

  integer errs = 0;

  initial begin
    if (!$value$plusargs("DEBUG=%d", debug_en)) debug_en = 0;
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: Missing +HEX_FILE=<path>");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset pulse for gated FF bank
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // Wait for DUT pre-warmed & ready for Scenario 1 (UART 0x51)
    while (!got_51 && !got_fail && cyc < 150000) @(posedge clk);
    if (!got_51) begin
      $display("T5_CAN20B_FAIL stage=wait_51 cyc=%0d fail=%b code=0x%02h", cyc, got_fail, fail_code);
      $finish;
    end

    // =========================================================================
    // Scenario 1: Simultaneous Multi-Node Arbitration WIN
    //   DUT TX:  0x0ABC1234 (DLC=4, DE AD BE EF)
    //   Peer TX: 0x0ABC123F (DLC=4, AA BB CC DD) -> loses arb -> RX + CRC15 + ACK!
    // =========================================================================
    peer_run_frame(
      1'b1, 29'h0ABC123F, 4'd4, 32'hAABBCCDD,
      s1_peer_lost_arb, s1_arb_bit, s1_arb_wbit, s1_stuff_cnt, s1_stuff_err,
      s1_crc_ok, s1_rx_crc, s1_calc_crc, s1_id, s1_dlc, s1_data,
      s1_dut_acked, s1_cs_txns, s1_cycles
    );
    $display("[S1 ARB-WIN] peer_lost_arb=%b arb_bit=%0d(wire=%0d) id=0x%08h dlc=%0d data=0x%08h crc=0x%04h(calc=0x%04h,ok=%b) stuff=%0d hot_cs_txns=%0d cyc=%0d",
      s1_peer_lost_arb, s1_arb_bit, s1_arb_wbit, s1_id, s1_dlc, s1_data,
      s1_rx_crc, s1_calc_crc, s1_crc_ok, s1_stuff_cnt, s1_cs_txns, s1_cycles);

    if (!s1_peer_lost_arb)         begin $display("FAIL S1: peer_lost_arb != 1"); errs = errs + 1; end
    if (s1_arb_bit != 28)          begin $display("FAIL S1: arb_bit=%0d != 28 (ExtID bit 3)", s1_arb_bit); errs = errs + 1; end
    if (s1_stuff_cnt < 2)          begin $display("FAIL S1: dut_tx_stuff_bits=%0d < 2", s1_stuff_cnt); errs = errs + 1; end
    if (s1_stuff_err)              begin $display("FAIL S1: stuff_err=1"); errs = errs + 1; end
    if (!s1_crc_ok)                begin $display("FAIL S1: crc15_ok != 1"); errs = errs + 1; end
    if (s1_id !== 29'h0ABC1234)    begin $display("FAIL S1: id=0x%08h != 0x0ABC1234", s1_id); errs = errs + 1; end
    if (s1_dlc !== 4'd4)           begin $display("FAIL S1: dlc=%0d != 4", s1_dlc); errs = errs + 1; end
    if (s1_data !== 32'hDEADBEEF)  begin $display("FAIL S1: data=0x%08h != 0xDEADBEEF", s1_data); errs = errs + 1; end
    if (s1_cs_txns != 0)           begin $display("FAIL S1: hot_flash_txns=%0d != 0", s1_cs_txns); errs = errs + 1; end

    // Wait for DUT ready for Scenario 2 (UART 0x52)
    while (!got_52 && !got_fail && cyc < 300000) @(posedge clk);
    if (!got_52) begin
      $display("T5_CAN20B_FAIL stage=wait_52 cyc=%0d fail=%b code=0x%02h", cyc, got_fail, fail_code);
      $finish;
    end

    // =========================================================================
    // Scenario 2A: Simultaneous Multi-Node Arbitration LOSS -> DUT Mid-Frame RX
    //   DUT TX:  0x12345678 (DLC=4, 11 22 33 44) -> loses arb at ExtID bit 6!
    //   Peer TX: 0x12345600 (DLC=4, CA FE BA BE) -> wins arb -> DUT checks CLMUL CRC-15 & ACKs!
    // =========================================================================
    peer_run_frame(
      1'b1, 29'h12345600, 4'd4, 32'hCAFEBABE,
      s2a_peer_lost_arb, s2a_arb_bit, s2a_arb_wbit, s2a_stuff_cnt, s2a_stuff_err,
      s2a_crc_ok, s2a_rx_crc, s2a_calc_crc, s2a_id, s2a_dlc, s2a_data,
      s2a_dut_acked, s2a_cs_txns, s2a_cycles
    );
    $display("[S2A ARB-LOSS->RX] peer_lost_arb=%b dut_acked_peer=%b peer_id=0x%08h data=0x%08h crc=0x%04h stuff=%0d hot_cs_txns=%0d cyc=%0d",
      s2a_peer_lost_arb, s2a_dut_acked, s2a_id, s2a_data, s2a_rx_crc, s2a_stuff_cnt, s2a_cs_txns, s2a_cycles);

    if (s2a_peer_lost_arb)         begin $display("FAIL S2A: peer unexpectedly lost arb!"); errs = errs + 1; end
    if (!s2a_dut_acked)            begin $display("FAIL S2A: dut_acked_peer != 1 (DUT did not drive Dominant 0 in ACK slot!)"); errs = errs + 1; end
    if (s2a_stuff_cnt < 2)         begin $display("FAIL S2A: peer_stuff_bits=%0d < 2", s2a_stuff_cnt); errs = errs + 1; end
    if (s2a_cs_txns != 0)          begin $display("FAIL S2A: hot_flash_txns=%0d != 0", s2a_cs_txns); errs = errs + 1; end

    // =========================================================================
    // Scenario 2B: Automatic Retry WIN after EOF + IFS
    //   DUT retries 0x12345678 (DLC=4, 11 22 33 44) -> Peer RX, CRC-15, ACK!
    // =========================================================================
    peer_run_frame(
      1'b0, 29'h0, 4'd0, 32'h0,
      s2b_peer_lost_arb, s2b_arb_bit, s2b_arb_wbit, s2b_stuff_cnt, s2b_stuff_err,
      s2b_crc_ok, s2b_rx_crc, s2b_calc_crc, s2b_id, s2b_dlc, s2b_data,
      s2b_dut_acked, s2b_cs_txns, s2b_cycles
    );
    $display("[S2B RETRY-WIN] id=0x%08h dlc=%0d data=0x%08h crc=0x%04h(calc=0x%04h,ok=%b) stuff=%0d hot_cs_txns=%0d cyc=%0d",
      s2b_id, s2b_dlc, s2b_data, s2b_rx_crc, s2b_calc_crc, s2b_crc_ok,
      s2b_stuff_cnt, s2b_cs_txns, s2b_cycles);

    if (!s2b_crc_ok)               begin $display("FAIL S2B: retry crc15_ok != 1"); errs = errs + 1; end
    if (s2b_stuff_err)             begin $display("FAIL S2B: retry stuff_err=1"); errs = errs + 1; end
    if (s2b_stuff_cnt < 2)         begin $display("FAIL S2B: retry stuff_cnt=%0d < 2", s2b_stuff_cnt); errs = errs + 1; end
    if (s2b_id !== 29'h12345678)   begin $display("FAIL S2B: retry id=0x%08h != 0x12345678", s2b_id); errs = errs + 1; end
    if (s2b_dlc !== 4'd4)          begin $display("FAIL S2B: retry dlc=%0d != 4", s2b_dlc); errs = errs + 1; end
    if (s2b_data !== 32'h11223344) begin $display("FAIL S2B: retry data=0x%08h != 0x11223344", s2b_data); errs = errs + 1; end
    if (s2b_cs_txns != 0)          begin $display("FAIL S2B: retry hot_flash_txns=%0d != 0", s2b_cs_txns); errs = errs + 1; end

    // =========================================================================
    // Scenario 3: Passive Idle RX via QWAIT_UIO_LOW + 11-bit CAN 2.0A Standard Frame!
    //   Wait for DUT UART 0x53 -> wait 1200 cyc so DUT is pre-warmed & parked idle ->
    //   Peer sends Standard IDE=0, ID=0x321, DLC=2, data=0xCAFE -> DUT ACKs & checks CRC-15!
    // =========================================================================
    while (!got_53 && !got_fail && cyc < 420000) @(posedge clk);
    if (!got_53) begin
      $display("T5_CAN20B_FAIL stage=wait_53 cyc=%0d fail=%b code=0x%02h", cyc, got_fail, fail_code);
      $finish;
    end
    // Let DUT finish Pass 0 warm-up (4x128B 1-bit SPI lines) & park silently in QWAIT_UIO_LOW!
    // Wait until Flash CS0# has been continuously idle HIGH for 2500 cycles (100% deterministic).
    begin : wait_s3_warm
      integer idle_cs, wait_tot;
      idle_cs = 0;
      wait_tot = 0;
      repeat (2000) @(posedge clk);
      while (idle_cs < 2500 && wait_tot < 60000) begin
        @(posedge clk);
        wait_tot = wait_tot + 1;
        if (fl_cs_n === 1'b1) idle_cs = idle_cs + 1;
        else                  idle_cs = 0;
      end
    end
    if (dut_dom !== 1'b0) begin
      $display("FAIL S3: DUT not passive idle before SOF (dut_dom=%b)!", dut_dom);
      errs = errs + 1;
    end

    peer_tx_std_frame(
      11'h321, 4'd2, 32'hCAFE0000,
      s3_stuff_cnt, s3_crc, s3_dut_acked, s3_cs_txns, s3_cycles
    );
    $display("[S3 PASSIVE-RX CAN2.0A] std_id=0x321 dlc=2 data=0xcafe crc=0x%04h stuff=%0d dut_acked=%b hot_cs_txns=%0d cyc=%0d",
      s3_crc, s3_stuff_cnt, s3_dut_acked, s3_cs_txns, s3_cycles);

    if (!s3_dut_acked)             begin $display("FAIL S3: dut_acked != 1 on passive CAN 2.0A RX!"); errs = errs + 1; end
    if (s3_cs_txns != 0)           begin $display("FAIL S3: passive RX hot_flash_txns=%0d != 0", s3_cs_txns); errs = errs + 1; end

    // Wait for DUT main()==0 -> crt0.S emits UART 0xAA!
    while (!got_aa && !got_fail && cyc < 500000) @(posedge clk);
    repeat (20) @(posedge clk);

    if (!got_aa || got_fail)       begin $display("FAIL FINAL: got_aa=%b got_fail=%b code=0x%02h", got_aa, got_fail, fail_code); errs = errs + 1; end
    if (err_od_drive != 0)         begin $display("FAIL FINAL: err_od_drive=%0d (open-drain violated!)", err_od_drive); errs = errs + 1; end
    if (hot_flash_txns != 0 || roi_cs_low_cycles != 0) begin
      $display("FAIL FINAL: hot_flash_txns=%0d roi_cs_low_cycles=%0d (must be 0!)", hot_flash_txns, roi_cs_low_cycles);
      errs = errs + 1;
    end
    if (u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0) begin
      $display("FAIL FINAL: flash err_illegal_cmd=%0d err_r1_mode=%0d", u_flash.err_illegal_cmd, u_flash.err_r1_mode);
      errs = errs + 1;
    end

    if (errs == 0) begin
      $display("T5_CAN20B_PASS clk=48.0MHz bitrate=1.000Mbps s1_id=0x%08h s1_data=0x%08h s1_stuff=%0d s1_peer_arb_bit=%0d s2_rx_id=0x%08h s2_rx_data=0x%08h s2_dut_ack=%b s2_rx_stuff=%0d s2_retry_id=0x%08h s2_retry_data=0x%08h s2_retry_stuff=%0d hot_flash_txns=%0d total_cyc=%0d s3_std_id=0x321 s3_std_data=0xcafe s3_dut_ack=%b",
        s1_id, s1_data, s1_stuff_cnt, s1_arb_bit,
        s2a_id, s2a_data, s2a_dut_acked, s2a_stuff_cnt,
        s2b_id, s2b_data, s2b_stuff_cnt,
        hot_flash_txns, cyc, s3_dut_acked);
    end else begin
      $display("T5_CAN20B_FAIL errs=%0d cyc=%0d got_aa=%b fail_code=0x%02h hot_flash_txns=%0d", errs, cyc, got_aa, fail_code, hot_flash_txns);
    end
    $finish;
  end
endmodule
