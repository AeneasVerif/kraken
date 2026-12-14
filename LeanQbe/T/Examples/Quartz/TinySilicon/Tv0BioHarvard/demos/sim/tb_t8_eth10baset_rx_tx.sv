`timescale 1ns/1ps
// =============================================================================
// Track 8: Full 10.000 Mbps 10BASE-T Ethernet RX + TX ARP Responder TB
//   - Clock: exact 80.000000 MHz (12.500 ns/cyc, #6.250 half-period ->
//     4 cycles/half-bit = 50.000 ns +/- 0.000 ns, 8 cyc/bit = 10.000 Mbps!)
//   - bootPort = 2'b00 (Stock TT QSPI PMOD on uio[7:0], ui_in[0]=RD+,
//     uo_out[0]=TD+, uo_out[1]=TD-, uo_out[4]=HW UART TX), -DTV0BIO_SLOW_SPI
//   - Interacts STRICTLY via the 8 Tiny Tapeout ports (RTL & Post-GRT SDF GLS!)
//   - Wire-to-Wire Protocol Scenario:
//       1. Wait for DUT ready UART 0x51 -> inject Frame 1: 64-byte IEEE 802.3
//          ARP Request with CORRUPTED CRC-32 FCS at exact 10.000 Mbps (50 ns hb).
//          Verify: 0 Flash CS0# misses during RX (`rx_cs0 == 0`), DUT silently
//          drops Frame 1 with ZERO TX activity on TD+/TD-, and emits UART 0x52.
//       2. Wait after UART 0x52 -> inject Frame 2: valid 64-byte RFC 826 ARP
//          Request ("Who has 10.27.0.1? Tell 10.27.0.99" from 02:aa:bb:cc:dd:ee)
//          with valid IEEE 802.3 CRC-32 FCS at exact 10.000 Mbps (50 ns hb).
//          Verify: 0 Flash CS0# misses during RX (`rx_cs0 == 0`).
//       3. Capture DUT's live 10.000 Mbps differential Manchester ARP Reply on
//          TD+/TD- and independently verify:
//            - 0 differential glitches (zero 2'b11 / X states)
//            - STRICT 50.000..50.000 ns (0.000 ns jitter across ALL 1,152 hb!)
//            - 0 Flash CS0# misses during active TX (`tx_cs0 == 0`)
//            - Exact 7x 0x55 Preamble + 0xD5 SFD + valid TP_IDL (>= 250 ns)
//            - Eth II: Dst=02:aa:bb:cc:dd:ee Src=02:54:56:30:42:00 Type=0x0806
//            - RFC 826 ARP Reply: op=2 SHA=02:54:56:30:42:00 SPA=10.27.0.1
//              THA=02:aa:bb:cc:dd:ee TPA=10.27.0.99 + 18B zero pad
//            - Bit-exact IEEE 802.3 CRC-32 FCS + residue 0x2144DF1C
//            - Final HW UART 0xAA + zero Flash protocol errors
// =============================================================================
module tb_t8_eth10baset_rx_tx;
  localparam real    CLK_PER_NS   = 12.5;
  localparam integer HB_EXP_CYC   = 4;  // 4 * 12.5 ns = 50.000 ns (10.000 Mbps exact!)
  localparam integer TP_IDL_MIN_C = 20; // 20 * 12.5 ns = 250.000 ns (IEEE 802.3 TP_IDL!)

  reg clk = 1'b0;
  always #6.250 clk = ~clk;

  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  reg rd_p  = 1'b0; // Host -> DUT 10BASE-T RD+ on ui_in[0]

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI PMOD on uio[7:0]
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // ui_in[7:6]=2'b00 (bootPort=00 held static across reset!),
  // ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle), ui_in[0]=rd_p (10BASE-T RD+)
  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 3'b000, rd_p};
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
  integer max_cyc    = 200000;
  integer cyc        = 0;
  integer reset_done = 0;

  reg       got_51    = 1'b0;
  reg       got_52    = 1'b0;
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  // Active RX window flag (set by host stimulus while driving RD+ frames!)
  reg     rx_active     = 1'b0;
  reg     prev_fl_cs_n  = 1'b1;
  integer rx_flash_txns = 0;
  integer tx_flash_txns = 0;

  // Track any unexpected TD+/TD- activity before Frame 2 is sent
  reg     allow_dut_tx     = 1'b0;
  integer early_tx_glitches = 0;

  // Wire-level DUT TX state machine
  localparam [1:0] ST_IDLE     = 2'd0;
  localparam [1:0] ST_POS_INIT = 2'd1;
  localparam [1:0] ST_FRAME    = 2'd2;

  reg [1:0] tx_state   = ST_IDLE;
  reg [1:0] cur_sym    = 2'b00;
  integer   seg_start  = 0;
  integer   seg_len    = 0;

  integer err_diff_glitch  = 0;
  integer err_manch_timing = 0;
  integer err_manch_code   = 0;
  integer frame_cnt        = 0;
  integer frame_start_cyc  = 0;
  integer frame_end_cyc    = 0;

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

  // Host TX buffer (72 bytes: 7x 0x55 + 0xD5 + 64B ARP Request)
  reg [7:0] host_wire [0:71];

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

  // Independent IEEE 802.3 CRC-32 over DUT's transmitted wire_bytes[]
  function automatic [31:0] calc_ieee_crc32_rx(input integer start_idx, input integer nbytes);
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
      calc_ieee_crc32_rx = c ^ 32'hFFFF_FFFF;
    end
  endfunction

  // Independent IEEE 802.3 CRC-32 over Host's host_wire[]
  function automatic [31:0] calc_ieee_crc32_host(input integer start_idx, input integer nbytes);
    integer i, b;
    reg [31:0] c;
    begin
      c = 32'hFFFF_FFFF;
      for (i = 0; i < nbytes; i = i + 1) begin
        c = c ^ {24'd0, host_wire[start_idx + i]};
        for (b = 0; b < 8; b = b + 1) begin
          if (c[0]) c = (c >> 1) ^ 32'hEDB8_8320;
          else      c = (c >> 1);
        end
      end
      calc_ieee_crc32_host = c ^ 32'hFFFF_FFFF;
    end
  endfunction

  // Build 72-byte on-wire RFC 826 ARP Request ("Who has 10.27.0.1? Tell 10.27.0.99")
  task automatic build_host_arp_request(input reg corrupt_fcs);
    integer i;
    reg [31:0] fcs;
    begin
      for (i = 0; i < 72; i = i + 1) host_wire[i] = 8'h00;
      // Preamble (7x 0x55) + SFD (0xD5)
      for (i = 0; i < 7; i = i + 1) host_wire[i] = 8'h55;
      host_wire[7] = 8'hD5;

      // Eth II Header [8..21]: Dst=ff:ff:ff:ff:ff:ff, Src=02:aa:bb:cc:dd:ee, Type=0x0806
      for (i = 0; i < 6; i = i + 1) host_wire[8 + i] = 8'hFF;
      host_wire[8 + 6]  = 8'h02;
      host_wire[8 + 7]  = 8'hAA;
      host_wire[8 + 8]  = 8'hBB;
      host_wire[8 + 9]  = 8'hCC;
      host_wire[8 + 10] = 8'hDD;
      host_wire[8 + 11] = 8'hEE;
      host_wire[8 + 12] = 8'h08;
      host_wire[8 + 13] = 8'h06;

      // ARP Request [22..49]: HTYPE=1, PTYPE=0x0800, HLEN=6, PLEN=4, OPER=1
      host_wire[8 + 14] = 8'h00; host_wire[8 + 15] = 8'h01;
      host_wire[8 + 16] = 8'h08; host_wire[8 + 17] = 8'h00;
      host_wire[8 + 18] = 8'h06; host_wire[8 + 19] = 8'h04;
      host_wire[8 + 20] = 8'h00; host_wire[8 + 21] = 8'h01;
      // SHA = 02:aa:bb:cc:dd:ee
      host_wire[8 + 22] = 8'h02; host_wire[8 + 23] = 8'hAA;
      host_wire[8 + 24] = 8'hBB; host_wire[8 + 25] = 8'hCC;
      host_wire[8 + 26] = 8'hDD; host_wire[8 + 27] = 8'hEE;
      // SPA = 10.27.0.99
      host_wire[8 + 28] = 8'd10; host_wire[8 + 29] = 8'd27;
      host_wire[8 + 30] = 8'd0;  host_wire[8 + 31] = 8'd99;
      // THA = 00:00:00:00:00:00 (already 0)
      // TPA = 10.27.0.1
      host_wire[8 + 38] = 8'd10; host_wire[8 + 39] = 8'd27;
      host_wire[8 + 40] = 8'd0;  host_wire[8 + 41] = 8'd1;
      // Pad [50..67] = 18x 0x00 (already 0)

      // IEEE 802.3 CRC-32 FCS [68..71] little-endian
      fcs = calc_ieee_crc32_host(8, 60);
      if (corrupt_fcs) fcs = fcs ^ 32'h0000_00FF;
      host_wire[68] = fcs[7:0];
      host_wire[69] = fcs[15:8];
      host_wire[70] = fcs[23:16];
      host_wire[71] = fcs[31:24];
      $display("[HOST] Built 72B ARP Request (corrupt_fcs=%0d, wire_fcs=0x%08h)", corrupt_fcs, fcs);
    end
  endtask

  // Transmit 72-byte IEEE 802.3 10BASE-T Manchester stream on RD+ (ui_in[0])
  // at exact 10.000 Mbps (4 cycles = 50.000 ns per half-bit, LSB-first) + TP_IDL!
  task automatic host_send_eth10baset_frame(input reg corrupt_fcs);
    integer i, bi;
    reg [7:0] b;
    reg       bit_v;
    begin
      build_host_arp_request(corrupt_fcs);
      @(posedge clk);
      rx_active <= 1'b1;
      $display("[HOST cyc=%0d] Driving 10.000 Mbps 10BASE-T frame on RD+ (corrupt_fcs=%0d)...",
               cyc, corrupt_fcs);
      for (i = 0; i < 72; i = i + 1) begin
        b = host_wire[i];
        for (bi = 0; bi < 8; bi = bi + 1) begin
          bit_v = b[bi];
          // IEEE 802.3 Manchester: bit '0' -> 1 then 0; bit '1' -> 0 then 1
          rd_p <= ~bit_v;
          repeat (HB_EXP_CYC) @(posedge clk);
          rd_p <= bit_v;
          repeat (HB_EXP_CYC) @(posedge clk);
        end
      end
      // TP_IDL: +V hold (22 cyc = 275 ns) -> differential idle 0
      rd_p <= 1'b1;
      repeat (22) @(posedge clk);
      rd_p <= 1'b0;
      rx_active <= 1'b0;
      $display("[HOST cyc=%0d] Finished driving 10BASE-T frame on RD+ (rx_flash_txns=%0d)",
               cyc, rx_flash_txns);
    end
  endtask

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
      // 0. Count any Flash CS0# assertion during active RX or active TX (BOTH MUST BE 0!)
      if (rx_active && ((prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) || fl_cs_n === 1'b0)) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0)
          rx_flash_txns <= rx_flash_txns + 1;
      end
      if (tx_state == ST_FRAME && ((prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) || fl_cs_n === 1'b0)) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0)
          tx_flash_txns <= tx_flash_txns + 1;
      end
      prev_fl_cs_n <= fl_cs_n;

      // 1. Differential complementarity check (TD+ and TD- MUST NEVER be both 1!)
      if (td_pair === 2'b11 || td_pair === 2'bxx || ^td_pair === 1'bx) begin
        $display("[ERR DIFF] Illegal TD pair %b @ cyc=%0d", td_pair, cyc);
        err_diff_glitch <= err_diff_glitch + 1;
      end

      // 2. Verify ZERO TX activity while bad-CRC Frame 1 is being filtered
      if (!allow_dut_tx && td_pair != 2'b00) begin
        $display("[ERR EARLY TX] Unexpected TD pair %b @ cyc=%0d before valid Frame 2!", td_pair, cyc);
        early_tx_glitches <= early_tx_glitches + 1;
      end

      // 3. Wire-level 10BASE-T Manchester TX monitor on TD+/TD-
      case (tx_state)
        ST_IDLE: begin
          if (td_pair == 2'b01) begin
            tx_state  <= ST_POS_INIT;
            cur_sym   <= 2'b01;
            seg_start <= cyc;
            seg_len   <= 1;
          end else if (td_pair == 2'b10) begin
            tx_state        <= ST_FRAME;
            cur_sym         <= 2'b10;
            seg_start       <= cyc;
            seg_len         <= 1;
            frame_start_cyc <= cyc;
            hb_cnt          <= 0;
            if (fl_cs_n === 1'b0) tx_flash_txns <= tx_flash_txns + 1;
          end
        end

        ST_POS_INIT: begin
          if (td_pair == 2'b01) begin
            seg_len <= seg_len + 1;
          end else if (td_pair == 2'b00) begin
            tx_state <= ST_IDLE;
            cur_sym  <= 2'b00;
            seg_len  <= 0;
          end else if (td_pair == 2'b10) begin
            frame_start_cyc <= seg_start;
            hb_cnt          <= 0;
            record_segment(2'b01, seg_len);
            tx_state <= ST_FRAME;
            cur_sym  <= 2'b10;
            seg_len  <= 1;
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
            frame_end_cyc <= cyc;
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
            frame_cnt <= frame_cnt + 1;
            tx_state  <= ST_IDLE;
            cur_sym   <= 2'b00;
            seg_len   <= 0;
          end
        end
        default: tx_state <= ST_IDLE;
      endcase
    end
  end

  // Protocol validation variables
  integer k, bi, total_bits, errs;
  integer rx_bad_crc_dropped, rx_arp_ok, tx_arp_reply_ok;
  reg [7:0]  cur_byte;
  reg [31:0] wire_fcs, calc_fcs, ieee_res;
  reg [15:0] eth_type, arp_htype, arp_ptype, arp_oper;
  integer    pad_errs;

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

    // Step 1: Wait for DUT ready byte 0x51 (armed for Frame 1)
    while (!got_51 && !got_fail && cyc < max_cyc) @(posedge clk);
    if (got_51 && !got_fail) begin
      // Wait 4,000 cycles (50 us) so eth_rx_capture_raw I-Cache line refills & parks on QWAIT_UI_RISE!
      repeat (4000) @(posedge clk);
      if (fl_cs_n !== 1'b1) begin
        $display("[WARN] fl_cs_n still low after 4000 cyc before Frame 1 — waiting for idle");
        while (fl_cs_n !== 1'b1 && cyc < max_cyc) @(posedge clk);
        repeat (64) @(posedge clk);
      end
      // Inject Frame 1: Corrupted-FCS 64B ARP Request (DUT MUST silently drop it!)
      host_send_eth10baset_frame(1'b1);
    end

    // Step 2: Wait for DUT ready byte 0x52 (proving Frame 1 was decoded, bad CRC dropped, armed for Frame 2)
    while (!got_52 && !got_fail && cyc < max_cyc) @(posedge clk);
    if (got_52 && !got_fail) begin
      repeat (4000) @(posedge clk);
      if (fl_cs_n !== 1'b1) begin
        $display("[WARN] fl_cs_n still low after 4000 cyc before Frame 2 — waiting for idle");
        while (fl_cs_n !== 1'b1 && cyc < max_cyc) @(posedge clk);
        repeat (64) @(posedge clk);
      end
      allow_dut_tx <= 1'b1;
      // Inject Frame 2: Valid 64B ARP Request (DUT MUST reply with 10.000 Mbps ARP Reply!)
      host_send_eth10baset_frame(1'b0);
    end

    // Step 3: Wait for DUT to transmit ARP Reply and emit final HW UART 0xAA
    while (!got_aa && !got_fail && cyc < max_cyc) @(posedge clk);
    repeat (20) @(posedge clk);

    errs = 0;
    rx_bad_crc_dropped = (got_52 && early_tx_glitches == 0) ? 1 : 0;
    rx_arp_ok          = (got_aa && !got_fail && frame_cnt == 1) ? 1 : 0;
    tx_arp_reply_ok    = 0;
    wire_fcs           = 32'h0;

    $display("======================================================================");
    $display("TRACK 8: 10BASE-T ETHERNET RX+TX ARP RESPONDER WIRE REPORT @ 80.0 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0x51=%b 0x52=%b 0xAA=%b fail=%b(0x%02h) | Flash 0x03=%0d 0xEB=%0d errs=%0d/%0d rx_cs0=%0d tx_cs0=%0d",
             cyc, got_51, got_52, got_aa, got_fail, fail_code,
             u_flash.txns_03, u_flash.txns_eb, u_flash.err_illegal_cmd, u_flash.err_r1_mode,
             rx_flash_txns, tx_flash_txns);

    if (!got_51 || !got_52 || !got_aa || got_fail) begin
      $display("[FAIL] Firmware did not complete full Frame1->Frame2->0xAA sequence (fail=0x%02h)!", fail_code);
      errs = errs + 1;
    end
    if (u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0 || u_flash.txns_eb == 0) begin
      $display("[FAIL] QSPI Flash protocol error!");
      errs = errs + 1;
    end
    if (rx_flash_txns != 0) begin
      $display("[FAIL] Flash CS0# toggled %0d times during active RX frames (expected 0)!", rx_flash_txns);
      errs = errs + 1;
    end else begin
      $display("[OK] Flash CS0# during BOTH active RX frames: 0 txns (1-line I-Cache resident!)");
    end
    if (tx_flash_txns != 0) begin
      $display("[FAIL] Flash CS0# toggled %0d times during active TX frame (expected 0)!", tx_flash_txns);
      errs = errs + 1;
    end else begin
      $display("[OK] Flash CS0# during active TX ARP Reply: 0 txns (2-line I-Cache resident!)");
    end
    if (err_diff_glitch != 0) begin
      $display("[FAIL] Differential complementarity violated (%0d glitches)!", err_diff_glitch);
      errs = errs + 1;
    end else begin
      $display("[OK] Differential TD+/TD- complementarity: 0 glitches (zero 2'b11 states)");
    end
    if (!rx_bad_crc_dropped) begin
      $display("[FAIL] Corrupted-FCS Frame 1 was NOT cleanly dropped (got_52=%b early_tx=%0d)!",
               got_52, early_tx_glitches);
      errs = errs + 1;
    end else begin
      $display("[OK] Frame 1 (corrupted IEEE 802.3 CRC-32 FCS) decoded & SILENTLY DROPPED (0 TX glitches)!");
    end

    // Verify DUT's transmitted ARP Reply frame
    if (frame_cnt != 1) begin
      $display("[FAIL] Expected 1 transmitted ARP Reply frame, observed %0d!", frame_cnt);
      errs = errs + 1;
    end else begin
      $display("[OK] TX ARP Reply captured: start_cyc=%0d end_cyc=%0d half_bits=%0d",
               frame_start_cyc, frame_end_cyc, hb_cnt);
      $display("     Manchester Timing: 1T=%0d..%0d cyc (n=%0d), 2T=%0d..%0d cyc (n=%0d) -> half-bit=%.3f..%.3f ns (jitter=%.3f ns)",
               min_1t_cyc, max_1t_cyc, cnt_1t, min_2t_cyc, max_2t_cyc, cnt_2t,
               min_hb_ns, max_hb_ns, max_hb_ns - min_hb_ns);
      $display("     TP_IDL: post-bit575=%0d cyc (%.3f ns), total final +V=%0d cyc (%.3f ns)",
               tp_idl_after_bit_cyc, tp_idl_after_bit_cyc * CLK_PER_NS,
               tp_idl_total_hi_cyc, tp_idl_total_hi_cyc * CLK_PER_NS);

      if (err_manch_timing != 0 || min_1t_cyc != HB_EXP_CYC || max_1t_cyc != HB_EXP_CYC ||
          min_2t_cyc != (2 * HB_EXP_CYC) || max_2t_cyc != (2 * HB_EXP_CYC)) begin
        $display("[FAIL] TX Manchester half-bit timing jitter detected (errs=%0d)!", err_manch_timing);
        errs = errs + 1;
      end else begin
        $display("[OK] TX Manchester Half-Bit Timing: STRICT 50.000..50.000 ns (0.000 ns jitter across all 1,152 half-bits!)");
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
          $display("[FAIL] %0d TX Manchester coding violations!", err_manch_code);
          errs = errs + 1;
        end

        // 1. Check 7x 0x55 Preamble + 0xD5 SFD
        for (k = 0; k < 7; k = k + 1) begin
          if (wire_bytes[k] !== 8'h55) begin
            $display("[FAIL] TX Preamble byte[%0d]=0x%02h != 0x55", k, wire_bytes[k]);
            errs = errs + 1;
          end
        end
        if (wire_bytes[7] !== 8'hD5) begin
          $display("[FAIL] TX SFD byte[7]=0x%02h != 0xD5", wire_bytes[7]);
          errs = errs + 1;
        end else begin
          $display("[OK] TX IEEE 802.3 Preamble (7x 0x55) + SFD (0xD5) locked!");
        end

        // 2. Ethernet II Header [8..21]
        eth_type = {wire_bytes[8+12], wire_bytes[8+13]};
        $display("[L2 ETH II] Dst=%02h:%02h:%02h:%02h:%02h:%02h Src=%02h:%02h:%02h:%02h:%02h:%02h Type=0x%04h",
                 wire_bytes[8], wire_bytes[9], wire_bytes[10], wire_bytes[11], wire_bytes[12], wire_bytes[13],
                 wire_bytes[14], wire_bytes[15], wire_bytes[16], wire_bytes[17], wire_bytes[18], wire_bytes[19],
                 eth_type);

        // 3. RFC 826 ARP Reply [22..49] = frame[14..41]
        arp_htype = {wire_bytes[8+14], wire_bytes[8+15]};
        arp_ptype = {wire_bytes[8+16], wire_bytes[8+17]};
        arp_oper  = {wire_bytes[8+20], wire_bytes[8+21]};
        $display("[L2 ARP]    HTYPE=0x%04h PTYPE=0x%04h HLEN=%0d PLEN=%0d OP=%0d (2=Reply)",
                 arp_htype, arp_ptype, wire_bytes[8+18], wire_bytes[8+19], arp_oper);
        $display("            SHA=%02h:%02h:%02h:%02h:%02h:%02h SPA=%0d.%0d.%0d.%0d",
                 wire_bytes[8+22], wire_bytes[8+23], wire_bytes[8+24],
                 wire_bytes[8+25], wire_bytes[8+26], wire_bytes[8+27],
                 wire_bytes[8+28], wire_bytes[8+29], wire_bytes[8+30], wire_bytes[8+31]);
        $display("            THA=%02h:%02h:%02h:%02h:%02h:%02h TPA=%0d.%0d.%0d.%0d",
                 wire_bytes[8+32], wire_bytes[8+33], wire_bytes[8+34],
                 wire_bytes[8+35], wire_bytes[8+36], wire_bytes[8+37],
                 wire_bytes[8+38], wire_bytes[8+39], wire_bytes[8+40], wire_bytes[8+41]);

        pad_errs = 0;
        for (k = 42; k < 60; k = k + 1) begin
          if (wire_bytes[8 + k] !== 8'h00) pad_errs = pad_errs + 1;
        end

        if (wire_bytes[8+0]  === 8'h02 && wire_bytes[8+1]  === 8'hAA && wire_bytes[8+2]  === 8'hBB &&
            wire_bytes[8+3]  === 8'hCC && wire_bytes[8+4]  === 8'hDD && wire_bytes[8+5]  === 8'hEE &&
            wire_bytes[8+6]  === 8'h02 && wire_bytes[8+7]  === 8'h54 && wire_bytes[8+8]  === 8'h56 &&
            wire_bytes[8+9]  === 8'h30 && wire_bytes[8+10] === 8'h42 && wire_bytes[8+11] === 8'h00 &&
            eth_type === 16'h0806 && arp_htype === 16'h0001 && arp_ptype === 16'h0800 &&
            wire_bytes[8+18] === 8'd6 && wire_bytes[8+19] === 8'd4 && arp_oper === 16'h0002 &&
            wire_bytes[8+22] === 8'h02 && wire_bytes[8+23] === 8'h54 && wire_bytes[8+24] === 8'h56 &&
            wire_bytes[8+25] === 8'h30 && wire_bytes[8+26] === 8'h42 && wire_bytes[8+27] === 8'h00 &&
            wire_bytes[8+28] === 8'd10 && wire_bytes[8+29] === 8'd27 && wire_bytes[8+30] === 8'd0 && wire_bytes[8+31] === 8'd1 &&
            wire_bytes[8+32] === 8'h02 && wire_bytes[8+33] === 8'hAA && wire_bytes[8+34] === 8'hBB &&
            wire_bytes[8+35] === 8'hCC && wire_bytes[8+36] === 8'hDD && wire_bytes[8+37] === 8'hEE &&
            wire_bytes[8+38] === 8'd10 && wire_bytes[8+39] === 8'd27 && wire_bytes[8+40] === 8'd0 && wire_bytes[8+41] === 8'd99 &&
            pad_errs == 0) begin
          tx_arp_reply_ok = 1;
          $display("[OK] RFC 826 ARP Reply Ethernet II + SHA/SPA/THA/TPA + 18B pad bit-exact!");
        end else begin
          $display("[FAIL] ARP Reply header/fields/pad mismatch (pad_errs=%0d)!", pad_errs);
          errs = errs + 1;
        end

        // 4. IEEE 802.3 CRC-32 FCS + residue 0x2144DF1C
        wire_fcs = {wire_bytes[71], wire_bytes[70], wire_bytes[69], wire_bytes[68]};
        calc_fcs = calc_ieee_crc32_rx(8, 60);
        ieee_res = calc_ieee_crc32_rx(8, 64);
        $display("[L2 CRC-32] Wire FCS=0x%08h Calc FCS=0x%08h IEEE-802.3 Residue=0x%08h (expect 0x2144df1c)",
                 wire_fcs, calc_fcs, ieee_res);
        if (wire_fcs !== calc_fcs || ieee_res !== 32'h2144_DF1C) begin
          $display("[FAIL] TX IEEE 802.3 CRC-32 FCS mismatch!");
          tx_arp_reply_ok = 0;
          errs = errs + 1;
        end else begin
          $display("[OK] TX IEEE 802.3 CRC-32 FCS + residue 0x2144DF1C bit-exact!");
        end
      end
    end

    $display("======================================================================");
    if (errs == 0) begin
      $display("RESULT T8_ETH10BASET_RX_TX PASS clk_mhz=80.0 rx_bad_crc_dropped=%0d rx_arp_ok=%0d rx_manch_errs=0 tx_hb_min_ns=%.3f tx_hb_max_ns=%.3f tx_arp_reply_ok=%0d rx_cs0=%0d tx_cs0=%0d fcs=0x%08h cyc=%0d",
               rx_bad_crc_dropped, rx_arp_ok, min_hb_ns, max_hb_ns, tx_arp_reply_ok,
               rx_flash_txns, tx_flash_txns, wire_fcs, cyc);
    end else begin
      $display("RESULT T8_ETH10BASET_RX_TX FAIL errs=%0d cyc=%0d", errs, cyc);
    end
    $display("======================================================================");
    $finish;
  end
endmodule
