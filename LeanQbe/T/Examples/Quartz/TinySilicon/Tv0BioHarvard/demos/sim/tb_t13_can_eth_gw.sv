`timescale 1ns/1ps
// =============================================================================
// Track 13 — Flagship Jane Street Competition Gateway Wire-Level Protocol TB:
//   Wire-to-Wire 1.000 Mbps CAN 2.0B Extended (29-bit ID) ->
//   10.000 Mbps 10BASE-T Ethernet II / IPv4 / UDP / ITCH Market Tick Translator
//
// Operating Point & Pinout:
//   - Clock: exact 80.000000 MHz (12.500 ns/cyc, #6.250 half-period):
//       * CAN 2.0B:  EXACT 80 cyc/bit = 1.000 us (1.000 Mbps)
//       * 10BASE-T:  EXACT 4 cyc/half-bit = 50.000 ns (10.000 Mbps)
//   - bootPort = 2'b00 (Stock TT QSPI PMOD on uio[7:0], ui_in[7:6]=2'b00 static!)
//       * uo_out[0] = ETH TD+
//       * uo_out[1] = ETH TD-
//       * uo_out[2] = CAN_TXD (idle recessive 1, dominant 0 in CAN ACK slot)
//       * uo_out[4] = HW UART TX (baudDiv=8, 8N1: 0x51/0x52 ready + 0xAA PASS)
//       * ui_in[0]  = CAN_RXD (wired-AND can_bus = peer_txd & uo_out[2], 10 ns RC rise)
//   - Interacts STRICTLY via the 8 Tiny Tapeout ports (RTL & Post-GRT SDF GLS!)
//
// End-to-End Wire-to-Wire Verification:
//   1. Frame 1 (Corrupted-CRC CAN 2.0B Extended: ID=0x1BAD0001, DLC=8,
//      0xDEADBEEFCAFEBABE): verifies DUT refuses to ACK (can_dut_ack==0),
//      can_cs0==0, and emits ZERO Ethernet activity on TD+/TD-!
//   2. Frame 2 (Valid CAN 2.0B Extended Market Order: ID=0x0A1B2C3D, DLC=8,
//      Stock="TV0B", Shares=1500 [0x05DC], Price=$125.90 [0x04EB]):
//      verifies DUT drives Dominant 0 ACK cleanly inside exact 1.000 us CAN ACK
//      slot (can_dut_ack==1), can_cs0==0, zero crosstalk on CAN_TXD outside ACK!
//   3. Ethernet Reply: captures live 10.000 Mbps differential Manchester frame on
//      TD+/TD- and independently verifies:
//        - 0 differential glitches (zero 2'b11 / X states)
//        - STRICT 50.000..50.000 ns (0.000 ns jitter across ALL 1,152 half-bits!)
//        - TP_IDL >= 250.000 ns
//        - Exact 7x 0x55 Preamble + 0xD5 SFD
//        - Independent L2 Eth II, RFC 791 IPv4 checksum (==0x0000), RFC 768 UDP
//          checksum (==0x0000), IEEE 802.3 CRC-32 FCS & residue 0x2144DF1C
//        - L7 ITCH Market Tick dynamically carrying CAN Frame 2 ID (0x0A1B2C3D),
//          Stock="TV0B", Shares=1500, Price=$125.90 (1259), Tag="GW"
//        - Wire-to-wire latency (gw_lat_us) measured from CAN EOF to Eth Preamble
//        - Hard Flash CS0# counters: can_cs0 == 0 AND eth_cs0 == 0
//        - Final HW UART 0xAA + zero Flash protocol errors
// =============================================================================
module tb_t13_can_eth_gw;
  localparam real    CLK_PER_NS   = 12.5;
  localparam integer CAN_BIT_CYC  = 80; // 80 * 12.5 ns = 1.000 us = 1.000 Mbps exact!
  localparam integer CAN_SAMP_CYC = 56; // 70.0% sample point (56 / 80)
  localparam integer CAN_POST_CYC = CAN_BIT_CYC - CAN_SAMP_CYC; // 24 cycles
  localparam integer HB_EXP_CYC   = 4;  // 4 * 12.5 ns = 50.000 ns = 10.000 Mbps exact!
  localparam integer TP_IDL_MIN_C = 20; // 20 * 12.5 ns = 250.000 ns (IEEE 802.3 TP_IDL!)

  reg clk = 1'b0;
  always #6.250 clk = ~clk; // Exact 80.000000 MHz

  reg rst_n = 1'b1;
  reg ena   = 1'b1;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI PMOD on uio[7:0]
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // External CAN transceiver wired-AND with realistic 10 ns RC pull-up rise delay
  reg  peer_txd     = 1'b1; // 1=recessive, 0=dominant
  wire dut_can_txd  = uo_out[2];
  wire can_bus_ideal = peer_txd & dut_can_txd;
  wire can_bus;
  assign #(10.0, 0.0) can_bus = can_bus_ideal;

  // ui_in[7:6]=2'b00 (bootPort=00 held static across reset!),
  // ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle), ui_in[0]=can_bus (CAN_RXD)
  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 3'b000, can_bus};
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
`ifndef SDF_MTM_STR
`define SDF_MTM_STR "MAXIMUM"
`endif
  reg [8*512-1:0] sdf_file;
  initial begin
    if ($value$plusargs("SDF_FILE=%s", sdf_file)) begin
      $display("[TB] Annotating SDF timing (%s): %0s", `SDF_MTM_STR, sdf_file);
      $sdf_annotate(sdf_file, u_dut);
    end
  end
`endif

  // HW UART TX monitor on uo_out[4] (baudDiv=8, 8N1)
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  // Differential 10BASE-T TX pins from DUT: uo_out[0]=TD+, uo_out[1]=TD-
  wire       td_p    = uo_out[0];
  wire       td_n    = uo_out[1];
  wire [1:0] td_pair = {td_n, td_p}; // 2'b00=idle, 2'b01=+V, 2'b10=-V, 2'b11=ILLEGAL

  // Plusargs & run control
  reg [8*512-1:0] hex_path;
  integer max_cyc    = 250000;
  integer cyc        = 0;
  integer reset_done = 0;

  reg       got_51    = 1'b0;
  reg       got_52    = 1'b0;
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  // Hard Flash CS0# counters for active CAN RX and active Ethernet TX windows
  reg     in_can_roi    = 1'b0;
  reg     prev_fl_cs_n  = 1'b1;
  integer can_cs0_txns  = 0;
  integer can_cs0_cycs  = 0;
  integer eth_cs0_txns  = 0;

  // Crosstalk & early-TX guards
  reg     allow_dut_eth       = 1'b0;
  reg     allow_dut_can_ack   = 1'b0;
  reg     can_mon_armed       = 1'b0;
  integer early_eth_glitches  = 0;
  integer err_can_txd_glitch  = 0;

  // Wire-level 10BASE-T Ethernet TX monitor state machine
  localparam [1:0] ST_IDLE     = 2'd0;
  localparam [1:0] ST_POS_INIT = 2'd1;
  localparam [1:0] ST_FRAME    = 2'd2;

  reg [1:0] eth_state  = ST_IDLE;
  reg [1:0] cur_sym    = 2'b00;
  integer   seg_start  = 0;
  integer   seg_len    = 0;

  integer err_diff_glitch  = 0;
  integer err_manch_timing = 0;
  integer err_manch_code   = 0;
  integer eth_frame_cnt    = 0;
  integer eth_start_cyc    = 0;
  integer eth_end_cyc      = 0;

  integer min_1t_cyc = 999999;
  integer max_1t_cyc = 0;
  integer cnt_1t     = 0;
  integer min_2t_cyc = 999999;
  integer max_2t_cyc = 0;
  integer cnt_2t     = 0;
  real    min_hb_ns  = 999999.0;
  real    max_hb_ns  = 0.0;

  integer tp_idl_after_bit_cyc = 0;
  integer tp_idl_total_hi_cyc  = 0;

  reg       hb_buf     [0:2047];
  integer   hb_cnt     = 0;
  reg [7:0] wire_bytes [0:127];
  integer   wire_byte_cnt = 0;

  // Record 1T / 2T Manchester segment from DUT TD+/TD-
  task automatic record_segment(input [1:0] sym, input integer len_cyc);
    real hb_ns;
    begin
      if (len_cyc >= 2 && len_cyc <= 5) begin
        if (len_cyc < min_1t_cyc) min_1t_cyc = len_cyc;
        if (len_cyc > max_1t_cyc) max_1t_cyc = len_cyc;
        cnt_1t = cnt_1t + 1;
        hb_ns = len_cyc * CLK_PER_NS;
        if (hb_ns < min_hb_ns) min_hb_ns = hb_ns;
        if (hb_ns > max_hb_ns) max_hb_ns = hb_ns;
        if (len_cyc != HB_EXP_CYC) begin
          $display("[WARN TIMING] 1T segment @ cyc=%0d sym=%b len=%0d cyc (%.3f ns) != %0d cyc (hb_idx=%0d)",
                   cyc, sym, len_cyc, hb_ns, HB_EXP_CYC, hb_cnt);
          err_manch_timing = err_manch_timing + 1;
        end
        if (hb_cnt < 2048) begin
          hb_buf[hb_cnt] = (sym == 2'b01) ? 1'b1 : 1'b0;
          hb_cnt = hb_cnt + 1;
        end
      end else if (len_cyc >= 6 && len_cyc <= 10) begin
        if (len_cyc < min_2t_cyc) min_2t_cyc = len_cyc;
        if (len_cyc > max_2t_cyc) max_2t_cyc = len_cyc;
        cnt_2t = cnt_2t + 1;
        hb_ns = (len_cyc / 2.0) * CLK_PER_NS;
        if (hb_ns < min_hb_ns) min_hb_ns = hb_ns;
        if (hb_ns > max_hb_ns) max_hb_ns = hb_ns;
        if (len_cyc != (2 * HB_EXP_CYC)) begin
          $display("[WARN TIMING] 2T segment @ cyc=%0d sym=%b len=%0d cyc (%.3f ns/hb) != %0d cyc (hb_idx=%0d)",
                   cyc, sym, len_cyc, hb_ns, 2 * HB_EXP_CYC, hb_cnt);
          err_manch_timing = err_manch_timing + 1;
        end
        if (hb_cnt + 1 < 2048) begin
          hb_buf[hb_cnt]     = (sym == 2'b01) ? 1'b1 : 1'b0;
          hb_buf[hb_cnt + 1] = (sym == 2'b01) ? 1'b1 : 1'b0;
          hb_cnt = hb_cnt + 2;
        end
      end else begin
        $display("[ERR TIMING] Out-of-range Manchester segment @ cyc=%0d sym=%b len=%0d cyc (hb_idx=%0d)",
                 cyc, sym, len_cyc, hb_cnt);
        err_manch_timing = err_manch_timing + 1;
      end
    end
  endtask

  // Independent bitwise CAN CRC-15 reference (poly 0x4599, 15-bit MSB-first, init 0)
  function automatic [14:0] can_crc15_ref(input [0:127] bits, input integer nbits);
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

  // Independent IEEE 802.3 CRC-32 reference (reflected poly 0xEDB88320)
  function automatic [31:0] calc_ieee_crc32(input integer start_idx, input integer nbytes);
    integer i, b;
    reg [31:0] c;
    begin
      c = 32'hFFFF_FFFF;
      for (i = 0; i < nbytes; i = i + 1) begin
        c = c ^ {24'd0, wire_bytes[start_idx + i]};
        for (b = 0; b < 8; b = b + 1) begin
          if (c[0]) c = (c >> 1) ^ 32'hEDB8_8320;
          else      c = (c >> 1);
        end
      end
      calc_ieee_crc32 = c ^ 32'hFFFF_FFFF;
    end
  endfunction

  // Independent RFC 791 / RFC 768 ones'-complement 16-bit checksum verification
  function automatic [15:0] ones_comp_verify(input integer start_idx, input integer nbytes, input [31:0] init_sum);
    integer i;
    reg [31:0] s;
    begin
      s = init_sum;
      for (i = 0; i < nbytes; i = i + 2) begin
        s = s + {16'd0, wire_bytes[start_idx + i], wire_bytes[start_idx + i + 1]};
      end
      while (s[31:16] != 16'd0) begin
        s = {16'd0, s[15:0]} + {16'd0, s[31:16]};
      end
      ones_comp_verify = ~s[15:0];
    end
  endfunction

  // Continuous cycle-by-cycle monitor for UART, Flash CS0#, CAN_TXD crosstalk, and 10BASE-T TX
  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (rx_v) begin
      $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
      if (rx_b == 8'h51)      got_51 <= 1'b1;
      else if (rx_b == 8'h52) got_52 <= 1'b1;
      else if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail  <= 1'b1;
        fail_code <= rx_b;
      end
    end

    if (rst_n && reset_done) begin
      // 0. Hard Flash CS0# counters during active CAN RX and active Ethernet TX
      if (in_can_roi) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) can_cs0_txns <= can_cs0_txns + 1;
        if (fl_cs_n === 1'b0) can_cs0_cycs <= can_cs0_cycs + 1;
      end
      if (eth_state == ST_FRAME) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) eth_cs0_txns <= eth_cs0_txns + 1;
      end
      prev_fl_cs_n <= fl_cs_n;

      // 1. CAN_TXD (uo_out[2]) crosstalk guard: must stay recessive 1 outside Frame 2 ACK slot!
      if (can_mon_armed && !allow_dut_can_ack && (dut_can_txd !== 1'b1)) begin
        $display("[ERR CAN_TXD] Unexpected CAN_TXD=%b outside valid ACK slot @ cyc=%0d!", dut_can_txd, cyc);
        err_can_txd_glitch <= err_can_txd_glitch + 1;
      end

      // 2. Differential TD+/TD- complementarity & early-TX check
      if (td_pair === 2'b11 || td_pair === 2'bxx || ^td_pair === 1'bx) begin
        $display("[ERR DIFF] Illegal TD pair %b @ cyc=%0d", td_pair, cyc);
        err_diff_glitch <= err_diff_glitch + 1;
      end
      if (!allow_dut_eth && td_pair != 2'b00) begin
        $display("[ERR EARLY ETH] Unexpected TD pair %b before valid CAN Frame 2 @ cyc=%0d!", td_pair, cyc);
        early_eth_glitches <= early_eth_glitches + 1;
      end

      // 3. Wire-level 10BASE-T Manchester decoder on TD+/TD-
      case (eth_state)
        ST_IDLE: begin
          if (td_pair == 2'b01) begin
            eth_state <= ST_POS_INIT;
            cur_sym   <= 2'b01;
            seg_start <= cyc;
            seg_len   <= 1;
          end else if (td_pair == 2'b10) begin
            // Frame starting with -V (preamble 0x55 bit 0 = '1' -> -V then +V!)
            eth_state     <= ST_FRAME;
            cur_sym       <= 2'b10;
            seg_start     <= cyc;
            seg_len       <= 1;
            eth_start_cyc <= cyc;
            hb_cnt        <= 0;
            if (fl_cs_n === 1'b0) eth_cs0_txns <= eth_cs0_txns + 1;
          end
        end

        ST_POS_INIT: begin
          if (td_pair == 2'b01) begin
            seg_len <= seg_len + 1;
          end else if (td_pair == 2'b00) begin
            eth_state <= ST_IDLE;
            cur_sym   <= 2'b00;
            seg_len   <= 0;
          end else if (td_pair == 2'b10) begin
            eth_start_cyc <= seg_start;
            hb_cnt        <= 0;
            record_segment(2'b01, seg_len);
            eth_state <= ST_FRAME;
            cur_sym   <= 2'b10;
            seg_len   <= 1;
            if (fl_cs_n === 1'b0) eth_cs0_txns <= eth_cs0_txns + 1;
          end
        end

        ST_FRAME: begin
          if (td_pair == cur_sym) begin
            seg_len <= seg_len + 1;
          end else if (td_pair == 2'b01 || td_pair == 2'b10) begin
            record_segment(cur_sym, seg_len);
            cur_sym <= td_pair;
            seg_len <= 1;
          end else if (td_pair == 2'b00) begin
            eth_end_cyc <= cyc;
            if (cur_sym != 2'b01) begin
              $display("[ERR TP_IDL] Frame ended from sym=%b (expected 2'b01 +V HIGH!)", cur_sym);
              err_manch_code <= err_manch_code + 1;
            end else begin
              tp_idl_total_hi_cyc <= seg_len;
              if ((hb_cnt & 1) == 1) begin
                if (hb_cnt < 2048) begin
                  hb_buf[hb_cnt] = 1'b1;
                  hb_cnt = hb_cnt + 1;
                end
                tp_idl_after_bit_cyc <= seg_len - HB_EXP_CYC;
              end else begin
                tp_idl_after_bit_cyc <= seg_len;
              end
            end
            eth_frame_cnt <= eth_frame_cnt + 1;
            eth_state     <= ST_IDLE;
            cur_sym       <= 2'b00;
            seg_len       <= 0;
          end
        end
        default: eth_state <= ST_IDLE;
      endcase
    end else begin
      prev_fl_cs_n <= 1'b1;
    end
  end

  // ===========================================================================
  // Behavioral 1.000 Mbps CAN 2.0B Extended Peer Transmitter (80 cyc/bit @ 80 MHz)
  // ===========================================================================
  task automatic peer_send_can_ext8(
    input  [28:0]  ext_id,
    input  [63:0]  payload64,
    input          corrupt_crc,
    input          wait_ifs,
    output integer out_stuff_bits,
    output [14:0]  out_crc_sent,
    output         out_dut_acked,
    output integer out_ack_low_cycs,
    output integer out_ack_first_off,
    output integer out_cs_txns,
    output integer out_eof_cyc
  );
    reg [0:127] bits;
    reg [14:0]  crc;
    integer     k, i, tot, run_len, last_b, wire_bit;
    integer     cs_start, bcyc;
    reg         is_st, tx_b;
    integer     ack_low, ack_first;
    begin
      for (i = 0; i < 128; i = i + 1) bits[i] = 1'b1;
      k = 0;
      bits[k] = 1'b0; k = k + 1; // SOF
      for (i = 28; i >= 18; i = i - 1) begin bits[k] = ext_id[i]; k = k + 1; end // Base ID (11b)
      bits[k] = 1'b1; k = k + 1; // SRR
      bits[k] = 1'b1; k = k + 1; // IDE (Extended)
      for (i = 17; i >= 0; i = i - 1) begin bits[k] = ext_id[i]; k = k + 1; end  // Ext ID (18b)
      bits[k] = 1'b0; k = k + 1; // RTR (Data frame)
      bits[k] = 1'b0; k = k + 1; // r1
      bits[k] = 1'b0; k = k + 1; // r0
      // DLC = 8 (4'b1000)
      bits[k] = 1'b1; k = k + 1;
      bits[k] = 1'b0; k = k + 1;
      bits[k] = 1'b0; k = k + 1;
      bits[k] = 1'b0; k = k + 1;
      // 64-bit Data (8 bytes, MSB-first)
      for (i = 63; i >= 0; i = i - 1) begin bits[k] = payload64[i]; k = k + 1; end
      // CAN CRC-15 (optionally corrupted for negative test)
      crc = can_crc15_ref(bits, k);
      if (corrupt_crc) crc = crc ^ 15'h0001;
      out_crc_sent = crc;
      for (i = 14; i >= 0; i = i - 1) begin bits[k] = crc[i]; k = k + 1; end
      tot = k; // 118 unstuffed bits

      out_stuff_bits    = 0;
      out_dut_acked     = 1'b0;
      out_ack_low_cycs  = 0;
      out_ack_first_off = -1;
      cs_start          = can_cs0_txns;

      // Ensure bus is cleanly recessive before SOF
      peer_txd = 1'b1;
      @(posedge clk);

      // Enter active CAN RX ROI: hard-monitor Flash CS0#!
      in_can_roi = 1'b1;

      k        = 0;
      run_len  = 0;
      last_b   = 2;
      wire_bit = 0;

      // Stuffed body: SOF .. CRC-15 (including any trailing stuff bit!)
      while (k < tot || run_len == 5) begin
        is_st = (run_len == 5);
        tx_b  = is_st ? (~last_b[0]) : bits[k];
        peer_txd = tx_b;

        if (tx_b == last_b[0] && last_b != 2) run_len = run_len + 1;
        else begin last_b = {31'd0, tx_b}; run_len = 1; end

        if (is_st) out_stuff_bits = out_stuff_bits + 1;
        else       k = k + 1;

        repeat (CAN_BIT_CYC) @(posedge clk);
        wire_bit = wire_bit + 1;
      end

      // CRC Delimiter (1 recessive bit = 80 cyc)
      peer_txd = 1'b1;
      repeat (CAN_SAMP_CYC) @(posedge clk);
      if (can_bus !== 1'b1) begin
        $display("[ERR CAN] CRC Delimiter not recessive @ cyc=%0d (can_bus=%b dut_can_txd=%b)",
                 cyc, can_bus, dut_can_txd);
        err_can_txd_glitch = err_can_txd_glitch + 1;
      end
      repeat (CAN_POST_CYC) @(posedge clk);

      // ACK Slot (1 bit = 80 cyc): Peer stays recessive, DUT drives Dominant 0 if valid!
      peer_txd = 1'b1;
      if (!corrupt_crc) allow_dut_can_ack = 1'b1;
      ack_low   = 0;
      ack_first = -1;
      for (bcyc = 0; bcyc < CAN_BIT_CYC; bcyc = bcyc + 1) begin
        @(posedge clk);
        if (dut_can_txd === 1'b0) begin
          ack_low = ack_low + 1;
          if (ack_first < 0) ack_first = bcyc;
        end
        if (bcyc == CAN_SAMP_CYC - 1) begin
          out_dut_acked = (can_bus === 1'b0) && (dut_can_txd === 1'b0);
        end
      end
      allow_dut_can_ack = 1'b0;
      in_can_roi        = 1'b0;
      out_ack_low_cycs  = ack_low;
      out_ack_first_off = ack_first;
      out_cs_txns       = can_cs0_txns - cs_start;

      // ACK Delimiter (1 recessive bit = 80 cyc)
      repeat (CAN_SAMP_CYC) @(posedge clk);
      if (can_bus !== 1'b1) begin
        $display("[ERR CAN] ACK Delimiter not recessive @ cyc=%0d (can_bus=%b dut_can_txd=%b)",
                 cyc, can_bus, dut_can_txd);
        err_can_txd_glitch = err_can_txd_glitch + 1;
      end
      repeat (CAN_POST_CYC) @(posedge clk);

      // CAN EOF (7 recessive bits = 560 cyc)
      repeat (7 * CAN_BIT_CYC) @(posedge clk);
      out_eof_cyc = cyc;

      // Optional Inter-Frame Space (3 recessive bits = 240 cyc)
      if (wait_ifs) begin
        repeat (3 * CAN_BIT_CYC) @(posedge clk);
      end
    end
  endtask

  // Frame 1 & Frame 2 capture variables
  integer    f1_stuff, f1_ack_low, f1_ack_off, f1_cs0, f1_eof_cyc;
  reg [14:0] f1_crc;
  reg        f1_dut_acked;

  integer    f2_stuff, f2_ack_low, f2_ack_off, f2_cs0, f2_eof_cyc;
  reg [14:0] f2_crc;
  reg        f2_dut_acked;

  // Protocol validation variables
  integer    k, bi, total_bits, errs;
  integer    can_bad_nacked;
  integer    gw_lat_cyc;
  real       gw_lat_us;
  reg [7:0]  cur_byte;
  reg [31:0] wire_fcs, calc_fcs, ieee_res;
  reg [15:0] eth_type, ip_totlen, ip_id, ip_csum_chk;
  reg [15:0] udp_sport, udp_dport, udp_len, udp_csum_chk;
  reg [31:0] pseudo_sum;
  reg [7:0]  itch_type, itch_side;
  reg [31:0] itch_order_id, itch_stock, itch_shares;
  reg [15:0] itch_price, itch_tag;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("[ERROR] Missing +HEX_FILE=...");
      $finish;
    end
    void'($value$plusargs("MAX_CYC=%d", max_cyc));

    $readmemh(hex_path, u_flash.mem);

    // Mandatory Pass-5BC gated-FF async reset sequence (negedge rst_n, ui_in[7:6]=2'b00 static!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1;

    // =========================================================================
    // Frame 1: Corrupted-CRC CAN 2.0B Extended Frame @ 1.000 Mbps
    //   ID=0x1BAD0001, DLC=8, Payload=0xDEADBEEFCAFEBABE (corrupted CRC-15!)
    //   Expect: dut_acked == 0, can_cs0 == 0, ZERO Ethernet activity!
    // =========================================================================
    while (!got_51 && !got_fail && cyc < max_cyc) @(posedge clk);
    if (got_51 && !got_fail) begin
      can_mon_armed = 1'b1;
      // Wait 4,000 cycles (50 us) so can_rx_frame_hot Pass 0 warms all I$ lines & parks on QWAIT_UI_EDGE!
      repeat (4000) @(posedge clk);
      if (fl_cs_n !== 1'b1) begin
        while (fl_cs_n !== 1'b1 && cyc < max_cyc) @(posedge clk);
        repeat (64) @(posedge clk);
      end
      peer_send_can_ext8(
        29'h1BAD0001, 64'hDEADBEEFCAFEBABE, 1'b1, 1'b1,
        f1_stuff, f1_crc, f1_dut_acked, f1_ack_low, f1_ack_off, f1_cs0, f1_eof_cyc
      );
      $display("[CAN F1 BAD-CRC] id=0x1bad0001 crc_sent=0x%04h stuff=%0d dut_acked=%b ack_low_cyc=%0d can_cs0=%0d eth_frames=%0d",
               f1_crc, f1_stuff, f1_dut_acked, f1_ack_low, f1_cs0, eth_frame_cnt);
    end

    // =========================================================================
    // Frame 2: Valid CAN 2.0B Extended Market Order Frame @ 1.000 Mbps
    //   ID=0x0A1B2C3D, DLC=8, Payload="TV0B" + Shares=1500 (0x05DC) + Price=$125.90 (0x04EB)
    //   Expect: dut_acked == 1 in exact 1.000 us ACK slot, can_cs0 == 0,
    //           immediate live 10BASE-T Ethernet/IPv4/UDP/ITCH reply!
    // =========================================================================
    while (!got_52 && !got_fail && cyc < max_cyc) @(posedge clk);
    if (got_52 && !got_fail) begin
      repeat (4000) @(posedge clk);
      if (fl_cs_n !== 1'b1) begin
        while (fl_cs_n !== 1'b1 && cyc < max_cyc) @(posedge clk);
        repeat (64) @(posedge clk);
      end
      allow_dut_eth = 1'b1;
      peer_send_can_ext8(
        29'h0A1B2C3D, 64'h5456_3042_05DC_04EB, 1'b0, 1'b0,
        f2_stuff, f2_crc, f2_dut_acked, f2_ack_low, f2_ack_off, f2_cs0, f2_eof_cyc
      );
      $display("[CAN F2 VALID]   id=0x0a1b2c3d crc_sent=0x%04h stuff=%0d dut_acked=%b ack_off=%0d cyc ack_w=%0d cyc (%.3f ns) can_cs0=%0d eof_cyc=%0d",
               f2_crc, f2_stuff, f2_dut_acked, f2_ack_off, f2_ack_low, f2_ack_low * CLK_PER_NS, f2_cs0, f2_eof_cyc);
    end

    // Wait for DUT to finish Ethernet TX and emit final HW UART 0xAA
    while (!got_aa && !got_fail && cyc < max_cyc) @(posedge clk);
    repeat (20) @(posedge clk);

    // =========================================================================
    // Comprehensive End-to-End Protocol & Timing Audit
    // =========================================================================
    errs           = 0;
    can_bad_nacked = (got_52 && !f1_dut_acked && f1_ack_low == 0 && early_eth_glitches == 0) ? 1 : 0;
    wire_fcs       = 32'h0;
    itch_order_id  = 32'h0;
    gw_lat_cyc     = (eth_frame_cnt >= 1) ? (eth_start_cyc - f2_eof_cyc) : -1;
    gw_lat_us      = (eth_frame_cnt >= 1) ? (gw_lat_cyc * CLK_PER_NS / 1000.0) : -1.0;

    $display("======================================================================");
    $display("TRACK 13: CAN 2.0B (1 Mbps) -> 10BASE-T ETH/IPv4/UDP/ITCH GATEWAY @ 80.0 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0x51=%b 0x52=%b 0xAA=%b fail=%b(0x%02h) | Flash 0x03=%0d 0xEB=%0d errs=%0d/%0d can_cs0=%0d eth_cs0=%0d",
             cyc, got_51, got_52, got_aa, got_fail, fail_code,
             u_flash.txns_03, u_flash.txns_eb, u_flash.err_illegal_cmd, u_flash.err_r1_mode,
             can_cs0_txns, eth_cs0_txns);

    if (!got_51 || !got_52 || !got_aa || got_fail) begin
      $display("[FAIL] Firmware did not complete full F1->F2->Eth->0xAA sequence (fail=0x%02h)!", fail_code);
      errs = errs + 1;
    end
    if (u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0 || u_flash.txns_eb == 0) begin
      $display("[FAIL] QSPI Flash protocol error!");
      errs = errs + 1;
    end
    if (can_cs0_txns != 0 || can_cs0_cycs != 0) begin
      $display("[FAIL] Flash CS0# active during CAN RX ROI (txns=%0d cycs=%0d, expected 0)!", can_cs0_txns, can_cs0_cycs);
      errs = errs + 1;
    end else begin
      $display("[OK] Flash CS0# during BOTH active CAN 2.0B RX frames: 0 txns (100%% I-Cache resident!)");
    end
    if (eth_cs0_txns != 0) begin
      $display("[FAIL] Flash CS0# toggled %0d times during active 10BASE-T TX frame (expected 0)!", eth_cs0_txns);
      errs = errs + 1;
    end else begin
      $display("[OK] Flash CS0# during active 10BASE-T Ethernet TX: 0 txns (100%% I-Cache resident!)");
    end
    if (err_can_txd_glitch != 0) begin
      $display("[FAIL] CAN_TXD (uo_out[2]) glitched %0d times outside valid ACK slot!", err_can_txd_glitch);
      errs = errs + 1;
    end else begin
      $display("[OK] CAN_TXD (uo_out[2]) pin isolation: 0 glitches (undisturbed recessive 1 during Eth TX!)");
    end
    if (err_diff_glitch != 0) begin
      $display("[FAIL] Differential TD+/TD- complementarity violated (%0d glitches)!", err_diff_glitch);
      errs = errs + 1;
    end else begin
      $display("[OK] Differential TD+/TD- complementarity: 0 glitches (zero 2'b11 states)");
    end

    // Verify CAN Frame 1 (Bad CRC -> NACKed & dropped with 0 Ethernet frames)
    if (!can_bad_nacked) begin
      $display("[FAIL] CAN Frame 1 (bad CRC) was NOT properly NACKed/dropped (dut_acked=%b ack_low=%0d early_eth=%0d)!",
               f1_dut_acked, f1_ack_low, early_eth_glitches);
      errs = errs + 1;
    end else begin
      $display("[OK] CAN Frame 1 (ID=0x1BAD0001, corrupted CRC-15): NACKed cleanly (dut_acked=0, 0 Eth frames)!");
    end

    // Verify CAN Frame 2 (Valid -> ACKed cleanly inside exact 1.000 us ACK slot)
    if (!f2_dut_acked || f2_ack_low < 40 || f2_ack_low > CAN_BIT_CYC) begin
      $display("[FAIL] CAN Frame 2 ACK invalid (dut_acked=%b ack_off=%0d ack_low=%0d cyc)!",
               f2_dut_acked, f2_ack_off, f2_ack_low);
      errs = errs + 1;
    end else begin
      $display("[OK] CAN Frame 2 (ID=0x0A1B2C3D, valid CRC-15, stuff=%0d): Dominant ACK @ +%0d cyc, width=%0d cyc (%.3f ns)!",
               f2_stuff, f2_ack_off, f2_ack_low, f2_ack_low * CLK_PER_NS);
    end

    // Verify Ethernet / IPv4 / UDP / ITCH Reply
    if (eth_frame_cnt != 1) begin
      $display("[FAIL] Expected 1 Ethernet frame, observed %0d!", eth_frame_cnt);
      errs = errs + 1;
    end else begin
      $display("[OK] 10BASE-T Frame captured: start_cyc=%0d end_cyc=%0d half_bits=%0d | GW Latency=%0d cyc (%.3f us from CAN EOF)",
               eth_start_cyc, eth_end_cyc, hb_cnt, gw_lat_cyc, gw_lat_us);
      $display("     Manchester Timing: 1T=%0d..%0d cyc (n=%0d), 2T=%0d..%0d cyc (n=%0d) -> half-bit=%.3f..%.3f ns (jitter=%.3f ns)",
               min_1t_cyc, max_1t_cyc, cnt_1t, min_2t_cyc, max_2t_cyc, cnt_2t,
               min_hb_ns, max_hb_ns, max_hb_ns - min_hb_ns);
      $display("     TP_IDL: post-bit575=%0d cyc (%.3f ns), total final +V=%0d cyc (%.3f ns)",
               tp_idl_after_bit_cyc, tp_idl_after_bit_cyc * CLK_PER_NS,
               tp_idl_total_hi_cyc, tp_idl_total_hi_cyc * CLK_PER_NS);

      if (gw_lat_cyc <= 0) begin
        $display("[FAIL] Ethernet frame started before CAN EOF completed (gw_lat_cyc=%0d)!", gw_lat_cyc);
        errs = errs + 1;
      end
      if (err_manch_timing != 0 || min_1t_cyc != HB_EXP_CYC || max_1t_cyc != HB_EXP_CYC ||
          min_2t_cyc != (2 * HB_EXP_CYC) || max_2t_cyc != (2 * HB_EXP_CYC)) begin
        $display("[FAIL] Ethernet Manchester half-bit timing jitter detected (errs=%0d)!", err_manch_timing);
        errs = errs + 1;
      end else begin
        $display("[OK] Ethernet Manchester Timing: STRICT 50.000..50.000 ns (0.000 ns jitter across all 1,152 half-bits!)");
      end
      if (tp_idl_after_bit_cyc < TP_IDL_MIN_C) begin
        $display("[FAIL] TP_IDL too short: %0d cyc (%.3f ns < 250.000 ns)!",
                 tp_idl_after_bit_cyc, tp_idl_after_bit_cyc * CLK_PER_NS);
        errs = errs + 1;
      end
      if (hb_cnt != 1152) begin
        $display("[FAIL] Expected 1152 Manchester half-bits (72B), got %0d!", hb_cnt);
        errs = errs + 1;
      end else begin
        // Decode 576 bits -> 72 bytes LSB-first
        total_bits    = hb_cnt / 2;
        wire_byte_cnt = total_bits / 8;
        for (k = 0; k < wire_byte_cnt; k = k + 1) begin
          cur_byte = 8'h00;
          for (bi = 0; bi < 8; bi = bi + 1) begin
            if (hb_buf[2*(k*8 + bi)] == 1'b1 && hb_buf[2*(k*8 + bi) + 1] == 1'b0) begin
              cur_byte[bi] = 1'b0;
            end else if (hb_buf[2*(k*8 + bi)] == 1'b0 && hb_buf[2*(k*8 + bi) + 1] == 1'b1) begin
              cur_byte[bi] = 1'b1;
            end else begin
              $display("[ERR MANCH] Mid-bit violation at byte=%0d bit=%0d (%b,%b)",
                       k, bi, hb_buf[2*(k*8 + bi)], hb_buf[2*(k*8 + bi) + 1]);
              err_manch_code = err_manch_code + 1;
            end
          end
          wire_bytes[k] = cur_byte;
        end

        if (err_manch_code != 0) begin
          $display("[FAIL] %0d Ethernet Manchester coding violations!", err_manch_code);
          errs = errs + 1;
        end

        // 1. Preamble (7x 0x55) + SFD (0xD5)
        for (k = 0; k < 7; k = k + 1) begin
          if (wire_bytes[k] !== 8'h55) begin
            $display("[FAIL] Preamble byte[%0d]=0x%02h != 0x55", k, wire_bytes[k]);
            errs = errs + 1;
          end
        end
        if (wire_bytes[7] !== 8'hD5) begin
          $display("[FAIL] SFD byte[7]=0x%02h != 0xD5", wire_bytes[7]);
          errs = errs + 1;
        end else begin
          $display("[OK] IEEE 802.3 Preamble (7x 0x55) + SFD (0xD5) locked!");
        end

        // 2. Ethernet II Header [8..21]
        eth_type = {wire_bytes[8+12], wire_bytes[8+13]};
        $display("[L2 ETH II] Dst=%02h:%02h:%02h:%02h:%02h:%02h Src=%02h:%02h:%02h:%02h:%02h:%02h Type=0x%04h",
                 wire_bytes[8], wire_bytes[9], wire_bytes[10], wire_bytes[11], wire_bytes[12], wire_bytes[13],
                 wire_bytes[14], wire_bytes[15], wire_bytes[16], wire_bytes[17], wire_bytes[18], wire_bytes[19],
                 eth_type);
        if (eth_type !== 16'h0800) begin
          $display("[FAIL] EtherType 0x%04h != 0x0800", eth_type);
          errs = errs + 1;
        end

        // 3. IEEE 802.3 CRC-32 FCS + residue 0x2144DF1C
        wire_fcs = {wire_bytes[71], wire_bytes[70], wire_bytes[69], wire_bytes[68]};
        calc_fcs = calc_ieee_crc32(8, 60);
        ieee_res = calc_ieee_crc32(8, 64);
        $display("[L2 CRC-32] Wire FCS=0x%08h Calc FCS=0x%08h IEEE-802.3 Residue=0x%08h (expect 0x2144df1c)",
                 wire_fcs, calc_fcs, ieee_res);
        if (wire_fcs !== calc_fcs || ieee_res !== 32'h2144_DF1C) begin
          $display("[FAIL] IEEE 802.3 CRC-32 FCS mismatch!");
          errs = errs + 1;
        end else begin
          $display("[OK] IEEE 802.3 CRC-32 FCS + residue 0x2144DF1C bit-exact!");
        end

        // 4. L3 IPv4 Header [22..41] + RFC 791 Checksum
        ip_totlen   = {wire_bytes[24], wire_bytes[25]};
        ip_id       = {wire_bytes[26], wire_bytes[27]};
        ip_csum_chk = ones_comp_verify(22, 20, 32'd0);
        $display("[L3 IPv4]   VerIHL=0x%02h Len=%0d ID=0x%04h TTL=%0d Proto=%0d Src=%0d.%0d.%0d.%0d Dst=%0d.%0d.%0d.%0d CsumChk=0x%04h",
                 wire_bytes[22], ip_totlen, ip_id, wire_bytes[30], wire_bytes[31],
                 wire_bytes[34], wire_bytes[35], wire_bytes[36], wire_bytes[37],
                 wire_bytes[38], wire_bytes[39], wire_bytes[40], wire_bytes[41],
                 ip_csum_chk);
        if (wire_bytes[22] !== 8'h45 || ip_totlen != 46 || wire_bytes[31] != 17 || ip_csum_chk !== 16'h0000) begin
          $display("[FAIL] IPv4 header / RFC 791 checksum invalid!");
          errs = errs + 1;
        end else begin
          $display("[OK] RFC 791 IPv4 Header Checksum == 0x0000!");
        end

        // 5. L4 UDP Header [42..49] + RFC 768 Checksum
        udp_sport = {wire_bytes[42], wire_bytes[43]};
        udp_dport = {wire_bytes[44], wire_bytes[45]};
        udp_len   = {wire_bytes[46], wire_bytes[47]};
        pseudo_sum = {16'd0, wire_bytes[34], wire_bytes[35]} +
                     {16'd0, wire_bytes[36], wire_bytes[37]} +
                     {16'd0, wire_bytes[38], wire_bytes[39]} +
                     {16'd0, wire_bytes[40], wire_bytes[41]} +
                     32'd17 + {16'd0, udp_len};
        udp_csum_chk = ones_comp_verify(42, 26, pseudo_sum);
        $display("[L4 UDP]    SrcPort=%0d DstPort=%0d Len=%0d WireCsum=0x%02h%02h CsumChk=0x%04h",
                 udp_sport, udp_dport, udp_len, wire_bytes[48], wire_bytes[49], udp_csum_chk);
        if (udp_sport != 9000 || udp_dport != 9001 || udp_len != 26 || udp_csum_chk !== 16'h0000) begin
          $display("[FAIL] UDP header / RFC 768 checksum invalid!");
          errs = errs + 1;
        end else begin
          $display("[OK] RFC 768 UDP Checksum == 0x0000!");
        end

        // 6. L7 ITCH Market Tick Payload [50..67] (18B dynamically translated from CAN Frame 2!)
        itch_type     = wire_bytes[50];
        itch_side     = wire_bytes[51];
        itch_order_id = {wire_bytes[52], wire_bytes[53], wire_bytes[54], wire_bytes[55]};
        itch_stock    = {wire_bytes[56], wire_bytes[57], wire_bytes[58], wire_bytes[59]};
        itch_shares   = {wire_bytes[60], wire_bytes[61], wire_bytes[62], wire_bytes[63]};
        itch_price    = {wire_bytes[64], wire_bytes[65]};
        itch_tag      = {wire_bytes[66], wire_bytes[67]};
        $display("[L7 ITCH]   Msg='%c' Side='%c' CanID=0x%08h Stock=\"%c%c%c%c\" Shares=%0d Price=$%0d.%02d (raw=%0d) Tag=\"%c%c\"",
                 itch_type, itch_side, itch_order_id,
                 wire_bytes[56], wire_bytes[57], wire_bytes[58], wire_bytes[59],
                 itch_shares, itch_price / 10, (itch_price % 10) * 10, itch_price,
                 wire_bytes[66], wire_bytes[67]);
        if (itch_type !== "A" || itch_side !== "B" || itch_order_id !== 32'h0A1B_2C3D ||
            itch_stock !== "TV0B" || itch_shares !== 32'd1500 || itch_price !== 16'd1259 ||
            itch_tag !== "GW") begin
          $display("[FAIL] L7 ITCH Market Tick payload does not match CAN Frame 2 order data!");
          errs = errs + 1;
        end else begin
          $display("[OK] L7 ITCH Market Tick dynamically translated bit-exact from CAN 2.0B Frame 2!");
        end
      end
    end

    $display("======================================================================");
    if (errs == 0) begin
      $display("RESULT T13_CAN_ETH_GW PASS clk_mhz=80.0 can_bad_nacked=%0d can_rx_id=0x%08h can_dut_ack=%0d can_stuff=%0d eth_hb_min_ns=%.3f eth_hb_max_ns=%.3f eth_fcs=0x%08h gw_lat_us=%.3f can_cs0=%0d eth_cs0=%0d cyc=%0d",
               can_bad_nacked, itch_order_id, f2_dut_acked ? 1 : 0, f2_stuff,
               min_hb_ns, max_hb_ns, wire_fcs, gw_lat_us,
               can_cs0_txns, eth_cs0_txns, cyc);
    end else begin
      $display("RESULT T13_CAN_ETH_GW FAIL errs=%0d cyc=%0d", errs, cyc);
    end
    $display("======================================================================");
    $finish;
  end
endmodule
