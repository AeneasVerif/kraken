`timescale 1ns/1ps
// =============================================================================
// Track 4: Real-Time 10.000 Mbps 10BASE-T Ethernet TX Wire-Level Protocol TB
//   - Clock: exact 80.000000 MHz (12.500 ns/cyc, #6.250 half-period ->
//     4 cycles/half-bit = 50.000 ns +/- 0.000 ns, 8 cyc/bit = 10.000 Mbps!)
//     Off 50 / 62.5 / 75 MHz LC PDN notches; targets ihp-sg13g2 all corners
//     (81.0 MHz Slow) and TTIHP27a Nominal (1.20 V 25 C, 102.35 MHz Typ),
//     built with -DTV0BIO_SLOW_SPI (/4 = 20 MHz QSPI SCK + rxLate=1).
//   - bootPort = 2'b00 (Stock TT QSPI PMOD on uio[7:0], uo_out[0]=TD+,
//     uo_out[1]=TD-, uo_out[4]=HW UART TX)
//   - Interacts STRICTLY via the 8 Tiny Tapeout ports (RTL & SDF-GLS identical!)
//   - Verifies:
//       1. Differential complementarity on TD+/TD- (zero 2'b11 glitches!)
//       2. 2x IEEE 802.3 Normal Link Pulses (100.000 ns = 8 cyc width @ 80 MHz,
//          exact hardware deadlinewait period spacing with 0-cycle jitter!)
//       3. Live 10.000 Mbps Manchester decode across all 1,152 half-bits (72B),
//          measuring min/max half-bit duration in cycles & ns (50.000 ns exact!)
//       4. ZERO Flash CS0# transactions (`frame_flash_txns == 0`) during active
//          Ethernet frame (proving 100% 4-line I-Cache residency!)
//       5. Exact 7x 0x55 Preamble + 0xD5 SFD framing & TP_IDL (>= 250 ns HIGH)
//       6. Independent IEEE 802.3 CRC-32 FCS + residue 0x2144DF1C check
//       7. Independent Ethernet II, RFC 791 IPv4 checksum, RFC 768 UDP checksum,
//          and ITCH Market Tick decode ("TV0B", 1000 shares, $125.90 [1259])
//       8. Final HW UART 0xAA + zero Flash protocol errors
// =============================================================================
module tb_t4_eth10baset;
  // Exact 80.000000 MHz clock (12.500 ns period, 6.250 ns half-period)
  localparam real    CLK_PER_NS   = 12.5;
  localparam integer HB_EXP_CYC   = 4;  // 4 * 12.5 ns = 50.000 ns (10.000 Mbps exact!)
  localparam integer NLP_EXP_W    = 8;  // 8 * 12.5 ns = 100.000 ns (IEEE 802.3 NLP!)
  localparam integer TP_IDL_MIN_C = 20; // 20 * 12.5 ns = 250.000 ns (IEEE 802.3 TP_IDL!)

  reg clk = 1'b0;
  always #6.250 clk = ~clk;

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

  // ui_in[7:6]=2'b00 (bootPort=00), ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle)
  wire [7:0] ui_in  = 8'b00_0_1_0000;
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

  // Differential 10BASE-T TX pins: uo_out[0]=TD+, uo_out[1]=TD-
  wire       td_p    = uo_out[0];
  wire       td_n    = uo_out[1];
  wire [1:0] td_pair = {td_n, td_p}; // 2'b00=idle, 2'b01=+V(HIGH), 2'b10=-V(LOW), 2'b11=ILLEGAL

  // Plusargs & run control
  reg [8*512-1:0] hex_path;
  integer exp_nlp_period = 1200;
  integer max_cyc        = 150000;
  integer cyc            = 0;
  integer reset_done     = 0;

  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  // Wire-level state machine
  localparam [1:0] ST_IDLE     = 2'd0;
  localparam [1:0] ST_POS_INIT = 2'd1; // saw 00->01: either NLP pulse or frame starting with '0'
  localparam [1:0] ST_FRAME    = 2'd2;

  reg [1:0] rx_state   = ST_IDLE;
  reg [1:0] cur_sym    = 2'b00;
  integer   seg_start  = 0;
  integer   seg_len    = 0;

  // External-pin Flash CS0# monitor during active Ethernet frame
  reg     prev_fl_cs_n     = 1'b1;
  integer frame_flash_txns = 0;

  // NLP measurements
  integer nlp_cnt = 0;
  integer nlp_start_cyc [0:7];
  integer nlp_width_cyc [0:7];
  integer nlp_period_measured = 0;
  integer nlp_jitter_cyc      = 0;

  // Frame & Manchester measurements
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

  // Helper task: push 1T (4 cyc = 50.0 ns) or 2T (8 cyc = 100.0 ns) Manchester segment
  task automatic record_segment(input [1:0] sym, input integer len_cyc);
    real hb_ns;
    begin
      if (len_cyc >= 2 && len_cyc <= 5) begin
        // 1T half-bit (expected 4 cyc = 50.000 ns @ 80 MHz)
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
        // 2T double half-bit (expected 8 cyc = 100.000 ns @ 80 MHz)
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

  // Independent IEEE 802.3 CRC-32 function (reflected poly 0xEDB88320)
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

  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (rx_v) begin
      $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail  <= 1'b1;
        fail_code <= rx_b;
      end
    end

    if (rst_n && reset_done) begin
      // 0. Count any Flash CS0# assertion during active Ethernet frame (MUST be 0!)
      if (rx_state == ST_FRAME && ((prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) || fl_cs_n === 1'b0)) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0)
          frame_flash_txns <= frame_flash_txns + 1;
      end
      prev_fl_cs_n <= fl_cs_n;

      // 1. Differential complementarity check (TD+ and TD- MUST NEVER be both 1!)
      if (td_pair === 2'b11 || td_pair === 2'bxx || ^td_pair === 1'bx) begin
        $display("[ERR DIFF] Illegal TD pair %b @ cyc=%0d", td_pair, cyc);
        err_diff_glitch <= err_diff_glitch + 1;
      end

      // 2. Wire-level NLP & 10BASE-T Manchester state machine
      case (rx_state)
        ST_IDLE: begin
          if (td_pair == 2'b01) begin
            rx_state  <= ST_POS_INIT;
            cur_sym   <= 2'b01;
            seg_start <= cyc;
            seg_len   <= 1;
          end else if (td_pair == 2'b10) begin
            // Frame starting with -V (preamble 0x55 bit 0 = '1' -> -V then +V!)
            rx_state        <= ST_FRAME;
            cur_sym         <= 2'b10;
            seg_start       <= cyc;
            seg_len         <= 1;
            frame_start_cyc <= cyc;
            hb_cnt          <= 0;
            if (fl_cs_n === 1'b0) frame_flash_txns <= frame_flash_txns + 1;
          end
        end

        ST_POS_INIT: begin
          if (td_pair == 2'b01) begin
            seg_len <= seg_len + 1;
          end else if (td_pair == 2'b00) begin
            // Completed a positive link pulse (NLP)!
            if (nlp_cnt < 8) begin
              nlp_start_cyc[nlp_cnt] <= seg_start;
              nlp_width_cyc[nlp_cnt] <= seg_len;
            end
            $display("[NLP #%0d] start_cyc=%0d width=%0d cyc (%.3f ns)",
                     nlp_cnt + 1, seg_start, seg_len, seg_len * CLK_PER_NS);
            if (nlp_cnt >= 1) begin
              nlp_period_measured <= seg_start - nlp_start_cyc[nlp_cnt - 1];
              nlp_jitter_cyc      <= (seg_start - nlp_start_cyc[nlp_cnt - 1]) - exp_nlp_period;
              $display("[NLP PERIOD] delta=%0d cyc (%.6f ms) expected=%0d cyc jitter=%0d cyc",
                       seg_start - nlp_start_cyc[nlp_cnt - 1],
                       (seg_start - nlp_start_cyc[nlp_cnt - 1]) * CLK_PER_NS / 1.0e6,
                       exp_nlp_period,
                       (seg_start - nlp_start_cyc[nlp_cnt - 1]) - exp_nlp_period);
            end
            nlp_cnt  <= nlp_cnt + 1;
            rx_state <= ST_IDLE;
            cur_sym  <= 2'b00;
            seg_len  <= 0;
          end else if (td_pair == 2'b10) begin
            // Frame starting with +V -> -V (bit '0')
            frame_start_cyc <= seg_start;
            hb_cnt          <= 0;
            record_segment(2'b01, seg_len);
            rx_state <= ST_FRAME;
            cur_sym  <= 2'b10;
            seg_len  <= 1;
          end
        end

        ST_FRAME: begin
          if (td_pair == cur_sym) begin
            seg_len <= seg_len + 1;
          end else if (td_pair == 2'b01 || td_pair == 2'b10) begin
            // Polarity flip inside Manchester stream
            record_segment(cur_sym, seg_len);
            cur_sym <= td_pair;
            seg_len <= 1;
          end else if (td_pair == 2'b00) begin
            // End-of-Frame TP_IDL returned to differential idle 00!
            frame_end_cyc <= cyc;
            if (cur_sym != 2'b01) begin
              $display("[ERR TP_IDL] Frame ended from sym=%b (expected 2'b01 +V HIGH!)", cur_sym);
              err_manch_code <= err_manch_code + 1;
            end else begin
              tp_idl_total_hi_cyc <= seg_len;
              if ((hb_cnt & 1) == 1) begin
                // Last bit was '1': its second half-bit (+V, 4 cyc) merged seamlessly into TP_IDL!
                if (hb_cnt < 2048) begin
                  hb_buf[hb_cnt] = 1'b1;
                  hb_cnt = hb_cnt + 1;
                end
                tp_idl_after_bit_cyc <= seg_len - HB_EXP_CYC;
              end else begin
                // Last bit was '0': TP_IDL started cleanly at bit boundary!
                tp_idl_after_bit_cyc <= seg_len;
              end
            end
            frame_cnt <= frame_cnt + 1;
            rx_state  <= ST_IDLE;
            cur_sym   <= 2'b00;
            seg_len   <= 0;
          end
        end
        default: rx_state <= ST_IDLE;
      endcase
    end
  end

  // Protocol validation variables
  integer k, bi, total_bits, errs;
  reg [7:0]  cur_byte;
  reg [31:0] wire_fcs, calc_fcs, ieee_res;
  reg [15:0] eth_type, ip_totlen, ip_id, ip_csum_chk;
  reg [15:0] udp_sport, udp_dport, udp_len, udp_csum_chk;
  reg [31:0] pseudo_sum;
  reg [7:0]  itch_type, itch_side;
  reg [15:0] itch_seq, itch_price;
  reg [31:0] itch_shares;
  reg [31:0] itch_stock, itch_tag;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("[ERROR] Missing +HEX_FILE=...");
      $finish;
    end
    void'($value$plusargs("NLP_PERIOD_CYC=%d", exp_nlp_period));
    void'($value$plusargs("MAX_CYC=%d", max_cyc));

    $readmemh(hex_path, u_flash.mem);

    // Mandatory Pass-5BC gated-FF async reset sequence (negedge rst_n!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1;

    while (!got_aa && !got_fail && cyc < max_cyc) @(posedge clk);
    repeat (20) @(posedge clk);

    errs = 0;
    $display("======================================================================");
    $display("TRACK 4: 10BASE-T ETHERNET TX WIRE-LEVEL VERIFICATION REPORT @ 80.0 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0xAA=%b fail=%b(0x%02h) | Flash 0x03=%0d 0xEB=%0d errs=%0d/%0d frame_cs0=%0d",
             cyc, got_aa, got_fail, fail_code,
             u_flash.txns_03, u_flash.txns_eb, u_flash.err_illegal_cmd, u_flash.err_r1_mode,
             frame_flash_txns);

    if (!got_aa || got_fail) begin
      $display("[FAIL] Firmware did not complete with UART 0xAA!");
      errs = errs + 1;
    end
    if (u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0 || u_flash.txns_eb == 0) begin
      $display("[FAIL] QSPI Flash protocol error!");
      errs = errs + 1;
    end
    if (frame_flash_txns != 0) begin
      $display("[FAIL] Flash CS0# toggled %0d times during active Ethernet frame (expected 0)!", frame_flash_txns);
      errs = errs + 1;
    end else begin
      $display("[OK] Flash CS0# during active Ethernet frame: 0 txns (100%% 4-line I-Cache resident!)");
    end
    if (err_diff_glitch != 0) begin
      $display("[FAIL] Differential complementarity violated (%0d glitches)!", err_diff_glitch);
      errs = errs + 1;
    end else begin
      $display("[OK] Differential TD+/TD- complementarity: 0 glitches (zero 2'b11 states)");
    end

    // Verify 2x NLP link pulses
    if (nlp_cnt != 2) begin
      $display("[FAIL] Expected 2 NLP link pulses, observed %0d!", nlp_cnt);
      errs = errs + 1;
    end else begin
      if (nlp_width_cyc[0] != NLP_EXP_W || nlp_width_cyc[1] != NLP_EXP_W) begin
        $display("[FAIL] NLP pulse width mismatch: #1=%0d cyc, #2=%0d cyc (expected %0d cyc = 100.000 ns)",
                 nlp_width_cyc[0], nlp_width_cyc[1], NLP_EXP_W);
        errs = errs + 1;
      end
      if (nlp_period_measured != exp_nlp_period) begin
        $display("[FAIL] NLP period mismatch: measured=%0d cyc, expected=%0d cyc (jitter=%0d cyc)",
                 nlp_period_measured, exp_nlp_period, nlp_jitter_cyc);
        errs = errs + 1;
      end else begin
        $display("[OK] 2x NLP Link Pulses: width=%0d/%0d cyc (100.000 ns), period=%0d cyc (%.6f ms), jitter=%0d cyc (0.000 ns)!",
                 nlp_width_cyc[0], nlp_width_cyc[1], nlp_period_measured,
                 nlp_period_measured * CLK_PER_NS / 1.0e6, nlp_jitter_cyc);
      end
    end

    // Verify Manchester frame
    if (frame_cnt != 1) begin
      $display("[FAIL] Expected 1 Ethernet frame, observed %0d!", frame_cnt);
      errs = errs + 1;
    end else begin
      $display("[OK] Frame captured: start_cyc=%0d end_cyc=%0d half_bits=%0d",
               frame_start_cyc, frame_end_cyc, hb_cnt);
      $display("     Manchester Timing: 1T=%0d..%0d cyc (n=%0d), 2T=%0d..%0d cyc (n=%0d) -> half-bit=%.3f..%.3f ns (jitter=%.3f ns)",
               min_1t_cyc, max_1t_cyc, cnt_1t, min_2t_cyc, max_2t_cyc, cnt_2t,
               min_hb_ns, max_hb_ns, max_hb_ns - min_hb_ns);
      $display("     TP_IDL: post-bit575=%0d cyc (%.3f ns), total final +V=%0d cyc (%.3f ns)",
               tp_idl_after_bit_cyc, tp_idl_after_bit_cyc * CLK_PER_NS,
               tp_idl_total_hi_cyc, tp_idl_total_hi_cyc * CLK_PER_NS);

      if (err_manch_timing != 0 || min_1t_cyc != HB_EXP_CYC || max_1t_cyc != HB_EXP_CYC ||
          min_2t_cyc != (2 * HB_EXP_CYC) || max_2t_cyc != (2 * HB_EXP_CYC)) begin
        $display("[FAIL] Manchester half-bit timing jitter detected (errs=%0d)!", err_manch_timing);
        errs = errs + 1;
      end else begin
        $display("[OK] Manchester Half-Bit Timing: STRICT 50.000..50.000 ns (0.000 ns jitter across all 1,152 half-bits!)");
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
        total_bits = hb_cnt / 2;
        wire_byte_cnt = total_bits / 8;
        for (k = 0; k < wire_byte_cnt; k = k + 1) begin
          cur_byte = 8'h00;
          for (bi = 0; bi < 8; bi = bi + 1) begin
            if (hb_buf[2*(k*8 + bi)] == 1'b1 && hb_buf[2*(k*8 + bi) + 1] == 1'b0) begin
              cur_byte[bi] = 1'b0; // falling mid-bit = '0'
            end else if (hb_buf[2*(k*8 + bi)] == 1'b0 && hb_buf[2*(k*8 + bi) + 1] == 1'b1) begin
              cur_byte[bi] = 1'b1; // rising mid-bit = '1'
            end else begin
              $display("[ERR MANCH] Mid-bit violation at byte=%0d bit=%0d (%b,%b)",
                       k, bi, hb_buf[2*(k*8 + bi)], hb_buf[2*(k*8 + bi) + 1]);
              err_manch_code = err_manch_code + 1;
            end
          end
          wire_bytes[k] = cur_byte;
        end

        if (err_manch_code != 0) begin
          $display("[FAIL] %0d Manchester coding violations!", err_manch_code);
          errs = errs + 1;
        end

        // Check 7x 0x55 Preamble + 0xD5 SFD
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

        // Ethernet II Header (offset 8..21)
        eth_type = {wire_bytes[8+12], wire_bytes[8+13]};
        $display("[L2 ETH II] Dst=%02h:%02h:%02h:%02h:%02h:%02h Src=%02h:%02h:%02h:%02h:%02h:%02h Type=0x%04h",
                 wire_bytes[8], wire_bytes[9], wire_bytes[10], wire_bytes[11], wire_bytes[12], wire_bytes[13],
                 wire_bytes[14], wire_bytes[15], wire_bytes[16], wire_bytes[17], wire_bytes[18], wire_bytes[19],
                 eth_type);
        if (eth_type !== 16'h0800) begin
          $display("[FAIL] EtherType 0x%04h != 0x0800", eth_type);
          errs = errs + 1;
        end

        // IEEE 802.3 CRC-32 FCS (bytes 8..67 -> FCS at 68..71 little-endian)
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

        // IPv4 Header (offset 22..41 = frame[14..33])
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

        // UDP Header (offset 42..49 = frame[34..41]) + ITCH payload (50..67 = frame[42..59])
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

        // ITCH Market Tick Payload (offset 50..67 = 18B)
        itch_type   = wire_bytes[50];
        itch_side   = wire_bytes[51];
        itch_seq    = {wire_bytes[52], wire_bytes[53]};
        itch_stock  = {wire_bytes[54], wire_bytes[55], wire_bytes[56], wire_bytes[57]};
        itch_shares = {wire_bytes[58], wire_bytes[59], wire_bytes[60], wire_bytes[61]};
        itch_price  = {wire_bytes[62], wire_bytes[63]};
        itch_tag    = {wire_bytes[64], wire_bytes[65], wire_bytes[66], wire_bytes[67]};
        $display("[L7 ITCH]   Msg='%c' Side='%c' Seq=%0d Stock=\"%c%c%c%c\" Shares=%0d Price=$%0d.%02d (raw=%0d) Tag=\"%c%c%c%c\"",
                 itch_type, itch_side, itch_seq,
                 wire_bytes[54], wire_bytes[55], wire_bytes[56], wire_bytes[57],
                 itch_shares, itch_price / 10, (itch_price % 10) * 10, itch_price,
                 wire_bytes[64], wire_bytes[65], wire_bytes[66], wire_bytes[67]);
        if (itch_type !== "A" || itch_side !== "B" || itch_seq != 1 ||
            itch_stock !== "TV0B" || itch_shares != 1000 || itch_price != 1259 ||
            itch_tag !== "10BT") begin
          $display("[FAIL] ITCH Market Tick payload mismatch!");
          errs = errs + 1;
        end else begin
          $display("[OK] ITCH Market Tick payload decoded bit-exact!");
        end
      end
    end

    $display("======================================================================");
    if (errs == 0) begin
      $display("T4_ETH10BASET_PASS cyc=%0d clk_mhz=80.0 nlp=%0d nlp_per=%0d nlp_jit=%0d hb_min_ns=%.3f hb_max_ns=%.3f frame_cs0=%0d fcs=0x%08h",
               cyc, nlp_cnt, nlp_period_measured, nlp_jitter_cyc, min_hb_ns, max_hb_ns, frame_flash_txns, wire_fcs);
    end else begin
      $display("T4_ETH10BASET_FAIL errs=%0d cyc=%0d", errs, cyc);
    end
    $display("======================================================================");
    $finish;
  end
endmodule
