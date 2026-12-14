`timescale 1ns/1ps
// =============================================================================
// Track 2 Demo 2 Testbench: 1-Wire DS18B20 Slave + Wire-Level IEEE 802.3
// Manchester Decoder (TX on uo_out[2]) & Responder (RX reply 0x3CC3 on ui_in[2])
// External Tiny Tapeout pins ONLY (RTL & Post-GRT SDF GLS compatible!).
//   bootPort = 2'b00 (Quad QSPI Flash), 48.0 MHz off-notch clock (20.833 ns/cyc)
// =============================================================================
module tb_t2_onewire_manch;
  localparam real CLK_HALF_NS = 10.416667; // 48.0 MHz (off 50 MHz LC PDN notch!)
  localparam real CLK_PER_NS  = 20.833333; // 20.8333 ns/cyc
  localparam integer MAX_CYC  = 160000;
  localparam integer HALF_BIT = 20;        // 20 cyc/half-bit = 416.7 ns = 1.20 Mbps @ 48 MHz

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort=00 Stock QSPI Flash pin wiring
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // 1-Wire Open-Drain Bus: uo_out[0]=DQ_out, uo_out[1]=DQ_oe -> ui_in[0]=DQ_bus
  reg slave_dq = 1'b1;
  wire m_dq_out = (uo_out[0] === 1'b1);
  wire m_dq_oe  = (uo_out[1] === 1'b1);
  wire ow_bus   = (m_dq_oe ? m_dq_out : 1'b1) && slave_dq;

  // Manchester RX stimulus on ui_in[2] (idle LOW)
  reg manch_rx_pin = 1'b0;

  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 1'b0, manch_rx_pin, 1'b0, ow_bus};
  wire [7:0] uio_in = {
    2'b11,
    fl_sd_oe ? fl_sd_out[3] : uio_out[5],
    fl_sd_oe ? fl_sd_out[2] : uio_out[4],
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : uio_out[2],
    fl_sd_oe ? fl_sd_out[0] : uio_out[1],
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
  initial begin
  `ifdef SDF_FILE
    $sdf_annotate(`SDF_FILE, u_dut);
  `endif
  end
`endif

  // HW UART TX Monitor on uo_out[4]
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  integer cyc = 0;

  // =========================================================================
  // Wire-Level DS18B20 1-Wire Slave Model
  // Enforces: Reset -> Presence -> 0xCC (Skip ROM) -> 0xBE (Read Scratchpad)
  //           -> Drives 2-byte temperature payload {0x5A, 0xA5} LSB-first!
  // =========================================================================
  localparam [1:0] OW_IDLE = 2'd0, OW_ROM_CMD = 2'd1, OW_FUNC_CMD = 2'd2, OW_TX_DATA = 2'd3;
  reg [1:0] ow_st = OW_IDLE;
  wire      master_low = m_dq_oe && !m_dq_out;
  reg       ow_prev_mlow = 1'b0;
  reg       ow_pend_pres = 1'b0;
  integer   ow_pres_at = 0;
  integer   ow_low_start = 0;
  integer   ow_drive_until = 0;
  reg [7:0] ow_rx_byte = 8'h00;
  integer   ow_rx_bit = 0;
  reg [7:0] ow_tx_mem [0:8];
  integer   ow_tx_idx = 0, ow_tx_bit = 0;

  // Independent bitwise Dallas/Maxim 1-Wire CRC-8 reference (poly 0x8C reflected)
  function [7:0] ow_crc8_step(input [7:0] crc_in, input [7:0] data_b);
    integer b;
    reg [7:0] c;
    begin
      c = crc_in ^ data_b;
      for (b = 0; b < 8; b = b + 1) begin
        if (c[0]) c = (c >> 1) ^ 8'h8C;
        else      c = (c >> 1);
      end
      ow_crc8_step = c;
    end
  endfunction

  integer ow_resets = 0;
  integer ow_reset_dur = 0;
  reg [7:0] ow_got_rom_cmd = 8'h00;
  reg [7:0] ow_got_func_cmd = 8'h00;
  integer ow_tx_bytes_sent = 0;

  always @(posedge clk) begin : ow_slave_proc
    integer dur;
    reg b;

    if (!rst_n) begin
      slave_dq <= 1'b1;
      ow_prev_mlow <= 1'b0;
      ow_st <= OW_IDLE;
      ow_pend_pres <= 1'b0;
    end else begin
      if (ow_pend_pres && cyc >= ow_pres_at) begin
        slave_dq <= 1'b0;
        ow_drive_until <= cyc + 360;
        ow_pend_pres <= 1'b0;
      end else if (!slave_dq && cyc >= ow_drive_until) begin
        slave_dq <= 1'b1;
      end

      if (!ow_prev_mlow && master_low) begin
        // Master pulled open-drain DQ bus low
        ow_low_start <= cyc;
        if (ow_st == OW_TX_DATA) begin
          b = (ow_tx_mem[ow_tx_idx] >> ow_tx_bit) & 1'b1;
          if (b == 1'b0) begin
            slave_dq <= 1'b0;
            ow_drive_until <= cyc + 120;
          end
          if (ow_tx_bit == 7) begin
            ow_tx_bit <= 0;
            ow_tx_bytes_sent <= ow_tx_bytes_sent + 1;
            if (ow_tx_idx == 8) ow_st <= OW_IDLE;
            else                ow_tx_idx <= ow_tx_idx + 1;
          end else begin
            ow_tx_bit <= ow_tx_bit + 1;
          end
        end
      end else if (ow_prev_mlow && !master_low) begin
        // Master released open-drain DQ bus
        dur = cyc - ow_low_start;
        if (dur >= 450) begin
          ow_resets <= ow_resets + 1;
          ow_reset_dur <= dur;
          ow_pend_pres <= 1'b1;
          ow_pres_at <= cyc + 80;
          ow_rx_byte <= 8'h00;
          ow_rx_bit <= 0;
          ow_st <= OW_ROM_CMD;
        end else if ((ow_st == OW_ROM_CMD || ow_st == OW_FUNC_CMD) && dur >= 10) begin
          b = (dur < 90) ? 1'b1 : 1'b0;
          ow_rx_byte[ow_rx_bit] <= b;
          if (ow_rx_bit == 7) begin
            if (ow_st == OW_ROM_CMD) begin
              ow_got_rom_cmd <= {b, ow_rx_byte[6:0]};
              if ({b, ow_rx_byte[6:0]} == 8'hCC) ow_st <= OW_FUNC_CMD;
              else                               ow_st <= OW_IDLE;
            end else begin
              ow_got_func_cmd <= {b, ow_rx_byte[6:0]};
              if ({b, ow_rx_byte[6:0]} == 8'hBE) begin
                ow_st <= OW_TX_DATA;
                ow_tx_idx <= 0;
                ow_tx_bit <= 0;
              end else begin
                ow_st <= OW_IDLE;
              end
            end
            ow_rx_byte <= 8'h00;
            ow_rx_bit <= 0;
          end else begin
            ow_rx_bit <= ow_rx_bit + 1;
          end
        end
      end
      ow_prev_mlow <= master_low;
    end
  end

  // =========================================================================
  // Wire-Level IEEE 802.3 Manchester TX Monitor (uo_out[2]) + RX Driver (ui_in[2])
  // IEEE 802.3: bit 0 -> 1 then 0 (mid-bit 1->0), bit 1 -> 0 then 1 (mid-bit 0->1)
  // =========================================================================
  wire manch_tx_pin = (uo_out[2] === 1'b1);
  reg  manch_tx_prev = 1'b0;
  reg  manch_tx_active = 1'b0;
  reg  manch_tx_done = 1'b0;
  integer manch_tx_t0 = 0;
  integer manch_hb_idx = 0;
  reg [31:0] manch_tx_raw = 32'h0;
  reg [15:0] manch_tx_decoded = 16'h0;
  integer manch_mid_ok = 0;
  integer manch_mid_errs = 0;
  integer manch_edge_err_max = 0;
  integer manch_last_edge_cyc = 0;
  integer manch_min_hb = 999999, manch_max_hb = 0;

  // Manchester RX generator state (drives 2-hb sync {1,0} + 32-hb 0x3CC3 on ui_in[2])
  localparam [15:0] REPLY_WORD = 16'h3CC3;
  reg [33:0] manch_rx_stream; // [0]=1, [1]=0, [2..33]=IEEE 802.3 encoded 0x3CC3
  reg        manch_rx_armed = 1'b0;
  reg        manch_rx_done  = 1'b0;
  integer    manch_rx_start_cyc = 0;

  integer k_bit;
  initial begin
    manch_rx_stream[0] = 1'b1; // sync half-bit 0
    manch_rx_stream[1] = 1'b0; // sync half-bit 1
    for (k_bit = 0; k_bit < 16; k_bit = k_bit + 1) begin
      manch_rx_stream[2 + 2*k_bit]     = ~REPLY_WORD[k_bit]; // 1st half-bit
      manch_rx_stream[2 + 2*k_bit + 1] =  REPLY_WORD[k_bit]; // 2nd half-bit
    end
  end

  always @(posedge clk) begin : manch_proc
    integer rel, idx_hb, phase_in_hb, b_idx, d_edge, abs_err;
    integer rx_rel, rx_idx;

    if (!rst_n) begin
      manch_tx_prev <= 1'b0;
      manch_tx_active <= 1'b0;
      manch_tx_done <= 1'b0;
      manch_rx_pin <= 1'b0;
      manch_rx_armed <= 1'b0;
      manch_rx_done <= 1'b0;
    end else begin
      // 1. Live Manchester TX monitor on uo_out[2]
      if (!manch_tx_active && !manch_tx_done) begin
        if (!manch_tx_prev && manch_tx_pin) begin
          manch_tx_active <= 1'b1;
          manch_tx_t0 <= cyc;
          manch_last_edge_cyc <= cyc;
          manch_hb_idx <= 0;
        end
      end else if (manch_tx_active) begin
        rel = cyc - manch_tx_t0;

        // Track every edge timing relative to HALF_BIT (20 cyc) grid!
        if (manch_tx_pin !== manch_tx_prev) begin
          d_edge = cyc - manch_last_edge_cyc;
          manch_last_edge_cyc <= cyc;
          if (d_edge <= 30) begin
            // Single half-bit run (20 cyc)
            if (d_edge < manch_min_hb) manch_min_hb = d_edge;
            if (d_edge > manch_max_hb) manch_max_hb = d_edge;
            abs_err = (d_edge >= HALF_BIT) ? (d_edge - HALF_BIT) : (HALF_BIT - d_edge);
          end else begin
            // Double half-bit run (40 cyc)
            abs_err = (d_edge >= 2*HALF_BIT) ? (d_edge - 2*HALF_BIT) : (2*HALF_BIT - d_edge);
          end
          if (abs_err > manch_edge_err_max) manch_edge_err_max = abs_err;
        end

        // Sample dead-center of each of the 32 half-bits: rel = idx*20 + 10
        idx_hb = rel / HALF_BIT;
        phase_in_hb = rel % HALF_BIT;
        if (idx_hb < 32 && phase_in_hb == (HALF_BIT / 2)) begin
          manch_tx_raw[idx_hb] <= manch_tx_pin;
          if ((idx_hb & 1) == 1) begin
            b_idx = idx_hb >> 1;
            // Verify mandatory IEEE 802.3 mid-bit transition (first_hb != second_hb)!
            if (manch_tx_raw[idx_hb - 1] !== manch_tx_pin) begin
              manch_mid_ok <= manch_mid_ok + 1;
              manch_tx_decoded[b_idx] <= manch_tx_pin; // 1->0 => 0, 0->1 => 1
            end else begin
              $display("[MANCH TX ERR] bit=%0d missing mid-bit transition (hb0=%b hb1=%b)",
                       b_idx, manch_tx_raw[idx_hb - 1], manch_tx_pin);
              manch_mid_errs <= manch_mid_errs + 1;
            end
          end
        end

        if (rel >= 32 * HALF_BIT + 5) begin
          manch_tx_active <= 1'b0;
          manch_tx_done <= 1'b1;
          manch_rx_armed <= 1'b1;
          // Give firmware ample time (~1800 cyc) to warm manchester_rx_32 & drain prefetch
          manch_rx_start_cyc <= cyc + 1800;
        end
      end
      manch_tx_prev <= manch_tx_pin;

      // 2. Live Manchester RX reply generator on ui_in[2] (0x3CC3 at 20 cyc/half-bit)
      if (manch_rx_armed && !manch_rx_done) begin
        if (cyc >= manch_rx_start_cyc) begin
          rx_rel = cyc - manch_rx_start_cyc;
          rx_idx = rx_rel / HALF_BIT;
          if (rx_idx < 34) begin
            manch_rx_pin <= manch_rx_stream[rx_idx];
          end else begin
            manch_rx_pin <= 1'b0;
            manch_rx_done <= 1'b1;
          end
        end
      end
    end
  end

  // UART telemetry capture: expect 5 bytes {0x5A, 0xA5, 0xC3, 0x3C, crc8} then 0xAA
  reg [7:0] uart_log [0:7];
  integer   uart_cnt = 0;
  reg       got_aa = 1'b0, got_fail = 1'b0;
  reg [7:0] fail_b = 8'h00;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (rx_v) begin
      if (rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin got_fail <= 1'b1; fail_b <= rx_b; end
      else if (uart_cnt < 8) begin
        uart_log[uart_cnt] <= rx_b;
        uart_cnt <= uart_cnt + 1;
      end
    end
  end

  reg [8*512-1:0] hex_path;
  reg ow_ok, tx_ok, rx_ok;
  reg [7:0] exp_crc8;
  integer ci;

  initial begin
    // Standard 9-byte DS18B20 scratchpad: Temp={0x5A,0xA5}, TH=0x4B, TL=0x46,
    // Config=0x7F (12-bit), Res=0xFF, 0x0C, 0x10, Byte 8 = exact Dallas CRC-8!
    ow_tx_mem[0] = 8'h5A;
    ow_tx_mem[1] = 8'hA5;
    ow_tx_mem[2] = 8'h4B;
    ow_tx_mem[3] = 8'h46;
    ow_tx_mem[4] = 8'h7F;
    ow_tx_mem[5] = 8'hFF;
    ow_tx_mem[6] = 8'h0C;
    ow_tx_mem[7] = 8'h10;
    exp_crc8 = 8'h00;
    for (ci = 0; ci < 8; ci = ci + 1) exp_crc8 = ow_crc8_step(exp_crc8, ow_tx_mem[ci]);
    ow_tx_mem[8] = exp_crc8;

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (10) @(posedge clk);

    ow_ok = (ow_resets == 1) && (ow_got_rom_cmd == 8'hCC) && (ow_got_func_cmd == 8'hBE) &&
            (ow_tx_bytes_sent == 9) && (uart_cnt >= 5) &&
            (uart_log[0] == 8'h5A) && (uart_log[1] == 8'hA5) && (uart_log[4] == exp_crc8);
    tx_ok = manch_tx_done && (manch_tx_decoded == 16'hA55A) &&
            (manch_mid_ok == 16) && (manch_mid_errs == 0) &&
            (manch_min_hb >= 19) && (manch_max_hb <= 21);
    rx_ok = manch_rx_done && (uart_cnt == 5) &&
            (uart_log[2] == 8'hC3) && (uart_log[3] == 8'h3C);

    $display("ONEWIRE_STATS resets=%0d reset_dur=%0dcyc rom_cmd=0x%02h func_cmd=0x%02h read=0x%02h,0x%02h scratch=%0d/9B crc8=0x%02h(exp=0x%02h)",
             ow_resets, ow_reset_dur, ow_got_rom_cmd, ow_got_func_cmd, uart_log[0], uart_log[1],
             ow_tx_bytes_sent, uart_log[4], exp_crc8);
    $display("MANCH_STATS tx_dec=0x%04h mid_ok=%0d/16 hb_cyc=%0d..%0d(max_err=%0dcyc) rx_reply=0x%02h%02h",
             manch_tx_decoded, manch_mid_ok, manch_min_hb, manch_max_hb, manch_edge_err_max,
             uart_log[3], uart_log[2]);

    if (got_aa && !got_fail && ow_ok && tx_ok && rx_ok &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT T2_ONEWIRE_MANCH PASS fclk=48MHz ow_cmds=0x%02h/0x%02h ow_temp=0x%02h%02h manch_tx=0x%04h(%0d..%0dcyc/hb,1.20Mbps,16/16_mid) manch_rx=0x%02h%02h cyc=%0d ow_crc8=0x%02h(9/9B)",
               ow_got_rom_cmd, ow_got_func_cmd, uart_log[1], uart_log[0],
               manch_tx_decoded, manch_min_hb, manch_max_hb, uart_log[3], uart_log[2], cyc, exp_crc8);
    end else begin
      $display("RESULT T2_ONEWIRE_MANCH FAIL got_aa=%b got_fail=%b(0x%02h) ow_ok=%b tx_ok=%b rx_ok=%b uart_cnt=%0d ow_tx=%0d crc8=0x%02h(exp=0x%02h) cyc=%0d",
               got_aa, got_fail, fail_b, ow_ok, tx_ok, rx_ok, uart_cnt, ow_tx_bytes_sent, uart_log[4], exp_crc8, cyc);
    end
    $finish;
  end
endmodule
