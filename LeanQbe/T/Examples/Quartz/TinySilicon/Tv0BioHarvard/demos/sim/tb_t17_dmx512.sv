`timescale 1ns/1ps
// =============================================================================
// Track 17 Deliverable 2 Testbench: 250.000 kbps RS-485 DMX512-A + RDM (E1.20)
// Strictly 8-port Tiny Tapeout blackbox interface (Pass-5D RTL & SDF GLS ready!)
//   Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort : 2'b00 (Stock TT QSPI Flash PMOD on uio[5:0], ui_in[7:0] = 8'h00!)
//   uio[7]   : RS-485 DI/RO (half-duplex 250.000 kbps 8N2 = 192 cyc/bit exact!)
//   uio[6]   : RS-485 DE/RE# (1 = DUT TX, 0 = DUT RX; authentic MAX485 model!)
//   uo_out[0]: DMX/RDM TX hot-loop ROI (asserts hot_flash_txns == 0)
//   uo_out[1]: RDM RX hot-loop ROI     (asserts hot_flash_txns == 0)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0xD1, 0x12, 0x64, 0xAA)
// =============================================================================
module tb_t17_dmx512;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz exact
  localparam integer DMX_BIT_CYC = 192;       // Exact 48.0 MHz / 250,000 bps
  localparam integer DMX_MAB_CYC = 576;       // Exact 12.0 us MAB
  localparam integer TURNAROUND  = 1536;      // Exact 32.0 us RDM responder delay
  localparam integer MAX_CYC     = 320000;

  integer exp_break_cyc = 4416; // Exact 92.0 us ANSI E1.11 BREAK (override +DMX_BREAK_CYC=960)

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI Flash on uio[5:0]; ZERO ui_in jumpers!
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Authentic RS-485 Transceiver (DE/RE# = uio[6], DI/RO = uio[7]) + Lighting Fixture
  wire de_pin     = (uio_oe[6] === 1'b1) ? (uio_out[6] === 1'b1) : 1'b0;
  wire dut_di_oe  = (uio_oe[7] === 1'b1);
  wire dut_di_val = (uio_out[7] === 1'b1);

  reg  fix_tx_en  = 1'b0;
  reg  fix_tx_bit = 1'b1;

  // External transceiver RO drives uio_in[7] when DE/RE# == 0; bus has fail-safe pull-up (1)
  wire ro_oe      = !de_pin;
  wire rs485_bus  = de_pin ? (dut_di_oe ? dut_di_val : 1'b1)
                           : (fix_tx_en ? fix_tx_bit : 1'b1);

  // Strictly static bootPort = 2'b00 AND ui_in[5:0] = 6'b000000 (ZERO jumpers!)
  // #1 (1ps) transceiver propagation delay breaks #0 delta feedback loops in iverilog.
  wire [7:0] ui_in = 8'h00;
  wire [7:0] uio_in;
  assign #1 uio_in = {
    rs485_bus,
    de_pin,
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

  wire tx_active = (uo_out[0] === 1'b1);
  wire rx_active = (uo_out[1] === 1'b1);

  integer cyc = 0;
  reg     prev_fl_cs_n    = 1'b1;
  integer hot_flash_txns  = 0;
  integer rs485_cont_errs = 0;
  reg     mon_armed       = 1'b0;

  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;
  reg [7:0] uart_log [0:15];
  integer   uart_cnt  = 0;

  // Expected DMX512-A frame (Start Code 0x00 + 16 RGBW fixture slots)
  reg [7:0] exp_dmx [0:16];
  // Captured DMX512-A and RDM Request frames
  reg [7:0] cap_dmx [0:16];
  reg [7:0] cap_rdm [0:31];
  integer   dmx_slots_ok = 0;
  integer   dmx_brk_cyc  = 0;
  integer   dmx_mab_cyc  = 0;
  integer   rdm_brk_cyc  = 0;
  integer   rdm_mab_cyc  = 0;
  integer   frame_err_cnt= 0;
  real      max_baud_err_pct = 0.0;
  integer   rdm_req_ok   = 0;
  reg       part_a_done  = 1'b0;
  reg       part_b_done  = 1'b0;

  // Pre-built ANSI E1.20 RDM GET_COMMAND_RESPONSE DEVICE_INFO (45 bytes, Model=0x1264)
  reg [7:0] rdm_resp [0:44];

  initial begin
    exp_dmx[0]  = 8'h00;
    exp_dmx[1]  = 8'hFF; exp_dmx[2]  = 8'h80; exp_dmx[3]  = 8'h10; exp_dmx[4]  = 8'h40;
    exp_dmx[5]  = 8'h00; exp_dmx[6]  = 8'hCC; exp_dmx[7]  = 8'hFF; exp_dmx[8]  = 8'h20;
    exp_dmx[9]  = 8'hA5; exp_dmx[10] = 8'h01; exp_dmx[11] = 8'h5A; exp_dmx[12] = 8'hAA;
    exp_dmx[13] = 8'h55; exp_dmx[14] = 8'h3C; exp_dmx[15] = 8'hC3; exp_dmx[16] = 8'hFE;

    rdm_resp[0]  = 8'hCC; rdm_resp[1]  = 8'h01; rdm_resp[2]  = 8'h2B;
    rdm_resp[3]  = 8'h54; rdm_resp[4]  = 8'h56; rdm_resp[5]  = 8'h00;
    rdm_resp[6]  = 8'h00; rdm_resp[7]  = 8'h00; rdm_resp[8]  = 8'h00;
    rdm_resp[9]  = 8'h54; rdm_resp[10] = 8'h56; rdm_resp[11] = 8'h00;
    rdm_resp[12] = 8'h00; rdm_resp[13] = 8'h00; rdm_resp[14] = 8'h01;
    rdm_resp[15] = 8'h01; rdm_resp[16] = 8'h00; rdm_resp[17] = 8'h00;
    rdm_resp[18] = 8'h00; rdm_resp[19] = 8'h00; rdm_resp[20] = 8'h21;
    rdm_resp[21] = 8'h00; rdm_resp[22] = 8'h60; rdm_resp[23] = 8'h13;
    // 19-byte ANSI E1.20 DEVICE_INFO Parameter Data:
    rdm_resp[24] = 8'h01; rdm_resp[25] = 8'h00; // Protocol v1.0
    rdm_resp[26] = 8'h12; rdm_resp[27] = 8'h64; // Model ID = 0x1264 (Pass-5D FFs!)
    rdm_resp[28] = 8'h01; rdm_resp[29] = 8'h01; // Product Category = FIXTURE_FIXED
    rdm_resp[30] = 8'h00; rdm_resp[31] = 8'h05; rdm_resp[32] = 8'h00; rdm_resp[33] = 8'h0D;
    rdm_resp[34] = 8'h00; rdm_resp[35] = 8'h10; // DMX512 Footprint = 16
    rdm_resp[36] = 8'h01; rdm_resp[37] = 8'h01; // Personality 1 of 1
    rdm_resp[38] = 8'h00; rdm_resp[39] = 8'h01; // Start Address = 1
    rdm_resp[40] = 8'h00; rdm_resp[41] = 8'h00; // Sub-Device Count = 0
    rdm_resp[42] = 8'h00;                       // Sensor Count = 0
    // 16-bit Big-Endian RDM Additive Checksum over [0..42] = 0x0380
    rdm_resp[43] = 8'h03; rdm_resp[44] = 8'h80;
  end

  // Cycle counter, Flash CS0# hot-ROI monitor, RS-485 contention checker, UART log
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (!rst_n) begin
      prev_fl_cs_n <= 1'b1;
    end else begin
      if (tx_active || rx_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[FLASH MISS cyc=%0d] CS0# fell during hot ROI (tx=%b rx=%b)",
                   cyc, tx_active, rx_active);
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // Enforce 0 RS-485 driver contention (both local DI/RO pin AND differential bus!)
      if (mon_armed) begin
        if ((ro_oe && dut_di_oe) || (de_pin && fix_tx_en)) begin
          if (rs485_cont_errs < 8)
            $display("[RS485 CONTENTION cyc=%0d] de=%b dut_di_oe=%b ro_oe=%b fix_tx_en=%b",
                     cyc, de_pin, dut_di_oe, ro_oe, fix_tx_en);
          rs485_cont_errs <= rs485_cont_errs + 1;
        end
      end
    end

    if (rx_v) begin
      $display("[T17-DMX cyc=%0d] UART=0x%02h", cyc, rx_b);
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

  // Task: receive one complete 8N2 slot on rs485_bus starting from idle/stop HIGH
  task recv_8n2_slot(output [7:0] val_out, output integer start_cyc_out);
    integer bi;
    reg [7:0] sh;
    begin
      // Wait for start-bit falling edge (1 -> 0)
      while (rs485_bus === 1'b1) @(posedge clk);
      start_cyc_out = cyc;
      // Mid-start bit check (+96 cyc)
      repeat (DMX_BIT_CYC / 2) @(posedge clk);
      if (rs485_bus !== 1'b0) begin
        $display("[DMX-RX ERR cyc=%0d] False start bit!", cyc);
        frame_err_cnt = frame_err_cnt + 1;
      end
      // Sample 8 data bits LSB-first every 192 cyc
      sh = 8'h00;
      for (bi = 0; bi < 8; bi = bi + 1) begin
        repeat (DMX_BIT_CYC) @(posedge clk);
        sh[bi] = rs485_bus;
      end
      // Verify BOTH Stop Bit 1 (+9.5 bit) and Stop Bit 2 (+10.5 bit) HIGH!
      repeat (DMX_BIT_CYC) @(posedge clk);
      if (rs485_bus !== 1'b1) begin
        $display("[DMX-RX ERR cyc=%0d] Stop bit 1 LOW (byte=0x%02h)!", cyc, sh);
        frame_err_cnt = frame_err_cnt + 1;
      end
      repeat (DMX_BIT_CYC) @(posedge clk);
      if (rs485_bus !== 1'b1) begin
        $display("[DMX-RX ERR cyc=%0d] Stop bit 2 LOW (byte=0x%02h)!", cyc, sh);
        frame_err_cnt = frame_err_cnt + 1;
      end
      val_out = sh;
    end
  endtask

  // Task: transmit one 8N2 slot from TB RDM Responder fixture at exact 192 cyc/bit
  task send_8n2_slot(input [7:0] b);
    integer bi;
    begin
      fix_tx_bit = 1'b0; // Start bit
      repeat (DMX_BIT_CYC) @(posedge clk);
      for (bi = 0; bi < 8; bi = bi + 1) begin
        fix_tx_bit = b[bi];
        repeat (DMX_BIT_CYC) @(posedge clk);
      end
      fix_tx_bit = 1'b1; // 2 Stop bits HIGH
      repeat (2 * DMX_BIT_CYC) @(posedge clk);
    end
  endtask

  // Authentic DMX512-A Receiver + Bidirectional RDM Lighting Fixture Responder
  initial begin : dmx_rdm_fixture
    integer t0, t1, s, st_cyc, prev_st_cyc, slot_dt, csum_acc, rdm_len;
    reg [7:0] rx_val;
    real err_pct;

    @(posedge mon_armed);
    // Ensure bus is idle HIGH before waiting for Part A BREAK
    while (rs485_bus !== 1'b1 || !tx_active) @(posedge clk);

    // =========================================================================
    // PART A: Receive ANSI E1.11 DMX512-A Frame (BREAK + MAB + 0x00 + 16 slots)
    // =========================================================================
    while (rs485_bus === 1'b1) @(posedge clk);
    t0 = cyc;
    while (rs485_bus === 1'b0) @(posedge clk);
    t1 = cyc;
    dmx_brk_cyc = t1 - t0;

    prev_st_cyc = -1;
    for (s = 0; s < 17; s = s + 1) begin
      recv_8n2_slot(rx_val, st_cyc);
      if (s == 0) begin
        dmx_mab_cyc = st_cyc - t1;
      end else begin
        slot_dt = st_cyc - prev_st_cyc;
        err_pct = ((slot_dt >= 2112) ? (slot_dt - 2112) : (2112 - slot_dt)) / 2112.0 * 100.0;
        if (err_pct > max_baud_err_pct) max_baud_err_pct = err_pct;
      end
      prev_st_cyc = st_cyc;
      cap_dmx[s] = rx_val;
    end
    dmx_slots_ok = 0;
    for (s = 1; s <= 16; s = s + 1) begin
      if (cap_dmx[s] === exp_dmx[s]) dmx_slots_ok = dmx_slots_ok + 1;
      else $display("[DMX SLOT MISMATCH] slot=%0d got=0x%02h exp=0x%02h", s, cap_dmx[s], exp_dmx[s]);
    end
    $display("[PART A DMX512-A] brk=%0d cyc (%.1fus) mab=%0d cyc (%.1fus) sc=0x%02h slots=%0d/16 max_baud_err=%.3f%%",
             dmx_brk_cyc, dmx_brk_cyc / 48.0, dmx_mab_cyc, dmx_mab_cyc / 48.0,
             cap_dmx[0], dmx_slots_ok, max_baud_err_pct);
    $fflush;
    part_a_done = 1'b1;

    // =========================================================================
    // PART B: Receive ANSI E1.20 RDM GET DEVICE_INFO Request -> Send Reply!
    // =========================================================================
    while (rs485_bus === 1'b1) @(posedge clk);
    t0 = cyc;
    while (rs485_bus === 1'b0) @(posedge clk);
    t1 = cyc;
    rdm_brk_cyc = t1 - t0;

    rdm_len = 26;
    prev_st_cyc = -1;
    for (s = 0; s < rdm_len; s = s + 1) begin
      recv_8n2_slot(rx_val, st_cyc);
      if (s == 0) rdm_mab_cyc = st_cyc - t1;
      else begin
        slot_dt = st_cyc - prev_st_cyc;
        err_pct = ((slot_dt >= 2112) ? (slot_dt - 2112) : (2112 - slot_dt)) / 2112.0 * 100.0;
        if (err_pct > max_baud_err_pct) max_baud_err_pct = err_pct;
      end
      prev_st_cyc = st_cyc;
      cap_rdm[s] = rx_val;
      if (s == 2 && rx_val >= 24 && rx_val <= 30) rdm_len = rx_val + 2;
    end

    csum_acc = 0;
    for (s = 0; s < 24; s = s + 1) csum_acc = (csum_acc + cap_rdm[s]) & 16'hFFFF;

    rdm_req_ok = (cap_rdm[0] == 8'hCC) && (cap_rdm[1] == 8'h01) && (cap_rdm[2] == 8'h18) &&
                 (cap_rdm[3] == 8'h54) && (cap_rdm[4] == 8'h56) && (cap_rdm[8] == 8'h01) &&
                 (cap_rdm[9] == 8'h54) && (cap_rdm[10] == 8'h56) && (cap_rdm[14] == 8'h00) &&
                 (cap_rdm[15] == 8'h01) && (cap_rdm[20] == 8'h20) &&
                 (cap_rdm[21] == 8'h00) && (cap_rdm[22] == 8'h60) && (cap_rdm[23] == 8'h00) &&
                 (cap_rdm[24] == csum_acc[15:8]) && (cap_rdm[25] == csum_acc[7:0]);

    $display("[PART B RDM-REQ] brk=%0d cyc mab=%0d cyc sc=0x%02h pid=0x%02h%02h csum=0x%02h%02h (calc=0x%04h) ok=%0d",
             rdm_brk_cyc, rdm_mab_cyc, cap_rdm[0], cap_rdm[21], cap_rdm[22],
             cap_rdm[24], cap_rdm[25], csum_acc, rdm_req_ok);
    $fflush;

    // Wait 32.0 us turnaround (1,536 cycles) before Responder drives RS-485 bus!
    repeat (TURNAROUND) @(posedge clk);
    if (de_pin !== 1'b0) begin
      $display("[RS485 WARN cyc=%0d] DUT DE still HIGH after 32us turnaround!", cyc);
    end

    // Drive ANSI E1.20 RDM GET_COMMAND_RESPONSE DEVICE_INFO (45 bytes, Model=0x1264!)
    $display("[PART B RDM-RESP cyc=%0d] Driving 45-byte RDM Reply (Model=0x1264, csum=0x0380)", cyc);
    $fflush;
    fix_tx_bit = 1'b1;
    fix_tx_en  = 1'b1;
    repeat (64) @(posedge clk);
    fix_tx_bit = 1'b0; // BREAK
    repeat (exp_break_cyc) @(posedge clk);
    fix_tx_bit = 1'b1; // MAB
    repeat (DMX_MAB_CYC) @(posedge clk);
    for (s = 0; s < 45; s = s + 1) begin
      send_8n2_slot(rdm_resp[s]);
    end
    repeat (64) @(posedge clk);
    fix_tx_en = 1'b0;
    part_b_done = 1'b1;
  end

  reg [8*512-1:0] hex_path;
  reg [15:0]      rx_model;
  integer         dmx_ok, rdm_ok, uart_ok, flash_ok, cont_ok;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    if (!$value$plusargs("DMX_BREAK_CYC=%d", exp_break_cyc)) exp_break_cyc = 4416;
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (ui_in[7:6] = 2'b00 static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (4) @(posedge clk);
    mon_armed = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    rx_model = (uart_cnt >= 3) ? {uart_log[1], uart_log[2]} : 16'h0000;

    dmx_ok   = part_a_done && (cap_dmx[0] == 8'h00) && (dmx_slots_ok == 16) &&
               (dmx_brk_cyc >= (exp_break_cyc - 16)) && (dmx_mab_cyc >= 560 && dmx_mab_cyc <= 592) &&
               (frame_err_cnt == 0) && (max_baud_err_pct <= 0.5);
    rdm_ok   = part_b_done && (rdm_req_ok == 1) && (rdm_brk_cyc >= (exp_break_cyc - 16)) &&
               (rdm_mab_cyc >= 560 && rdm_mab_cyc <= 592) && (rx_model == 16'h1264);
    uart_ok  = got_aa && !got_fail && (uart_cnt == 4) &&
               (uart_log[0] == 8'hD1) && (uart_log[1] == 8'h12) &&
               (uart_log[2] == 8'h64) && (uart_log[3] == 8'hAA);
    cont_ok  = (rs485_cont_errs == 0);
    flash_ok = (hot_flash_txns == 0) && (u_flash.txns_eb > 0) &&
               (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (dmx_ok && rdm_ok && uart_ok && cont_ok && flash_ok) begin
      $display("RESULT T17_DMX512_RDM PASS clk_mhz=48.0 boot_port=00 qspi_eb=%0d jumpers=0 dmx_slots=%0d/16 baud_err_pct=%.3f rdm_req_ok=%0d rdm_model=0x%04h rs485_cont_errs=%0d hot_flash_txns=%0d cyc=%0d",
               u_flash.txns_eb, dmx_slots_ok, max_baud_err_pct, rdm_req_ok, rx_model,
               rs485_cont_errs, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T17_DMX512_RDM FAIL dmx_ok=%0d rdm_ok=%0d uart_ok=%0d cont_ok=%0d flash_ok=%0d got_aa=%b fail=0x%02h qspi_eb=%0d slots=%0d/16 ferr=%0d berr=%.3f rdm_req=%0d model=0x%04h cont=%0d hot_fl=%0d cyc=%0d",
               dmx_ok, rdm_ok, uart_ok, cont_ok, flash_ok, got_aa, fail_code,
               u_flash.txns_eb, dmx_slots_ok, frame_err_cnt, max_baud_err_pct,
               rdm_req_ok, rx_model, rs485_cont_errs, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
