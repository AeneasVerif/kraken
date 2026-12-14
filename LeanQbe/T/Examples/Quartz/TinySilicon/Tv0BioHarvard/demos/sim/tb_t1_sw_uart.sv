`timescale 1ns/1ps
// =============================================================================
// Track 1 Demo 1 TB: Pure-Firmware SW UART TX + Auto-Baud SW UART RX @ 48.0 MHz
// Tests TWO distinct baud rates back-to-back in ONE simulation run:
//   Phase 1: 500,000 bps (96 cycles/bit @ 48.0 MHz, off LC PDN resonance notches)
//   Phase 2: 1,000,000 bps (48 cycles/bit @ 48.0 MHz)
// Verifies bit-exact "OK:BIO!" decode, timing <= +-3%, and 0 mid-phase Flash misses!
// =============================================================================
module tb_t1_sw_uart;
  reg clk = 1'b0, rst_n = 1'b1, ena = 1'b1;
  always #10.416667 clk = ~clk; // 48.0 MHz (off 50/62.5/75 MHz PDN notches)

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10 (1-bit SPI Flash on uo_out[3:0] + ui_in[0], HW UART TX on uo_out[4])
  wire fl_cs_n     = uo_out[0];
  wire fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  reg        sw_rx_drv = 1'b1; // Host -> DUT SW UART RX on ui_in[1]
  wire       sw_tx_pin = uio_oe[0] ? uio_out[0] : 1'b1; // Pull-up idle HIGH

  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 2'b00, sw_rx_drv, fl_sd_out[1]};
  wire [7:0] uio_in = {7'h7F, sw_tx_pin};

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
  `ifndef SDF_FILE
    `define SDF_FILE "dut.sdf"
  `endif
  initial $sdf_annotate(`SDF_FILE, u_dut);
`endif

  // HW UART TX monitor (uo_out[4], baudDiv=8) for phase sync & final 0xAA/0xFx
  wire       hw_rx_v;
  wire [7:0] hw_rx_b;
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(hw_rx_v), .rx_byte(hw_rx_b)
  );

  integer cyc = 0;
  reg got_p1_sync = 0, got_p2_sync = 0, got_p3a_sync = 0, got_p3b_sync = 0, got_aa = 0, got_fail = 0;
  reg [7:0] fail_code = 0;

  // Mid-phase Flash CS0# refill monitor (must be 0 during active RX and active TX!)
  reg     phase_active = 1'b0;
  reg     prev_fl_cs_n = 1'b1;
  integer mid_phase_flash_misses = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (!rst_n) begin
      prev_fl_cs_n <= 1'b1;
    end else begin
      if (phase_active && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        $display("ERROR [T1_SW_UART cyc=%0d]: Mid-phase Flash CS0# refill detected!", cyc);
        mid_phase_flash_misses <= mid_phase_flash_misses + 1;
      end
      prev_fl_cs_n <= fl_cs_n;
    end

    if (hw_rx_v) begin
      $display("[T1_SW_UART cyc=%0d] HW_UART=0x%02h", cyc, hw_rx_b);
      if (hw_rx_b == 8'h11) got_p1_sync <= 1'b1;
      else if (hw_rx_b == 8'h12) got_p2_sync <= 1'b1;
      else if (hw_rx_b == 8'h13) got_p3a_sync <= 1'b1;
      else if (hw_rx_b == 8'h14) got_p3b_sync <= 1'b1;
      else if (hw_rx_b == 8'hAA) got_aa <= 1'b1;
      else if ((hw_rx_b & 8'hF0) == 8'hF0) begin
        got_fail  <= 1'b1;
        fail_code <= hw_rx_b;
      end
    end
  end

  // Host SW UART TX task (8N1 at bit_cyc cycles/bit)
  task automatic host_send_byte(input [7:0] b, input integer bit_cyc);
    integer k;
    begin
      sw_rx_drv = 1'b0; // Start bit
      repeat (bit_cyc) @(posedge clk);
      for (k = 0; k < 8; k = k + 1) begin
        sw_rx_drv = b[k];
        repeat (bit_cyc) @(posedge clk);
      end
      sw_rx_drv = 1'b1; // Stop bit
      repeat (bit_cyc) @(posedge clk);
    end
  endtask

  // Host SW UART TX with bad (LOW) stop bit for framing-error verification
  task automatic host_send_bad_stop(input [7:0] b, input integer bit_cyc);
    integer k;
    begin
      sw_rx_drv = 1'b0; // Start bit
      repeat (bit_cyc) @(posedge clk);
      for (k = 0; k < 8; k = k + 1) begin
        sw_rx_drv = b[k];
        repeat (bit_cyc) @(posedge clk);
      end
      sw_rx_drv = 1'b0; // Intentional framing error (stop bit == 0!)
      repeat (bit_cyc / 4 - 4) @(posedge clk);
      phase_active = 1'b0; // DUT detects framing fault @ 9.25 bits & returns cleanly to main()
      repeat (bit_cyc - (bit_cyc / 4 - 4)) @(posedge clk);
      sw_rx_drv = 1'b1; // Return line to idle HIGH
      repeat (bit_cyc) @(posedge clk);
    end
  endtask

  // Wire-level SW UART RX checker with strict +-3% timing verification
  integer err_cnt = 0;
  real    p1_err_pct = 0.0, p2_err_pct = 0.0;
  real    p1_max_bit_err_pct = 0.0, p2_max_bit_err_pct = 0.0;

  task automatic check_sw_tx_response(
    input integer phase_id,
    input integer exp_bit_cyc,
    output real   avg_err_pct,
    output real   max_edge_err_pct
  );
    reg [7:0] exp_str [0:6];
    reg [7:0] rx_str  [0:6];
    integer   i, k, t_start, t_first_start, t_last_stop, t_edge_prev;
    integer   timeout;
    reg       prev_lvl;
    integer   edge_bits, delta;
    real      ideal_span, actual_span, bit_e;
    begin
      exp_str[0] = "O"; exp_str[1] = "K"; exp_str[2] = ":";
      exp_str[3] = "B"; exp_str[4] = "I"; exp_str[5] = "O"; exp_str[6] = "!";
      max_edge_err_pct = 0.0;
      t_first_start    = 0;
      t_last_stop      = 0;

      for (i = 0; i < 7; i = i + 1) begin
        timeout = 0;
        while (sw_tx_pin !== 1'b1 && timeout < 10000) begin @(posedge clk); timeout = timeout + 1; end
        while (sw_tx_pin !== 1'b0 && timeout < 20000) begin @(posedge clk); timeout = timeout + 1; end
        if (timeout >= 20000) begin
          $display("ERROR: Phase %0d byte %0d timeout waiting for SW UART TX start bit!", phase_id, i);
          err_cnt = err_cnt + 1;
          avg_err_pct = 99.0;
          phase_active = 1'b0;
          disable check_sw_tx_response;
        end

        if (i == 0) begin
          t_first_start = cyc;
          phase_active  = 1'b1; // Assert 0 Flash CS0# refills during entire 7-byte SW TX!
        end
        t_start     = cyc;
        t_edge_prev = t_start;
        prev_lvl    = 1'b0;

        rx_str[i] = 8'h00;
        for (k = 1; k <= 9 * exp_bit_cyc + (exp_bit_cyc / 2); k = k + 1) begin
          @(posedge clk);
          if (sw_tx_pin !== prev_lvl) begin
            delta = cyc - t_edge_prev;
            edge_bits = (delta + (exp_bit_cyc / 2)) / exp_bit_cyc;
            if (edge_bits < 1) edge_bits = 1;
            bit_e = (delta - edge_bits * exp_bit_cyc) * 100.0 / (edge_bits * exp_bit_cyc);
            if (bit_e < 0.0) bit_e = -bit_e;
            if (bit_e > max_edge_err_pct) max_edge_err_pct = bit_e;
            t_edge_prev = cyc;
            prev_lvl    = sw_tx_pin;
            if (k >= 8 * exp_bit_cyc && sw_tx_pin === 1'b1) t_last_stop = cyc;
          end

          if (k == (exp_bit_cyc / 2)) begin
            if (sw_tx_pin !== 1'b0) begin
              $display("ERROR: Phase %0d byte %0d bad start bit!", phase_id, i);
              err_cnt = err_cnt + 1;
            end
          end
          if (k >= exp_bit_cyc + (exp_bit_cyc / 2) &&
              k <= 8 * exp_bit_cyc + (exp_bit_cyc / 2) &&
              ((k - (exp_bit_cyc / 2)) % exp_bit_cyc == 0)) begin
            rx_str[i][(k - (exp_bit_cyc / 2)) / exp_bit_cyc - 1] = sw_tx_pin;
          end
          if (k == 9 * exp_bit_cyc + (exp_bit_cyc / 2)) begin
            if (sw_tx_pin !== 1'b1) begin
              $display("ERROR: Phase %0d byte %0d framing error (stop bit=0)!", phase_id, i);
              err_cnt = err_cnt + 1;
            end
          end
        end

        if (rx_str[i] !== exp_str[i]) begin
          $display("ERROR: Phase %0d byte %0d mismatch: got 0x%02h ('%c'), exp 0x%02h ('%c')",
                   phase_id, i, rx_str[i], rx_str[i], exp_str[i], exp_str[i]);
          err_cnt = err_cnt + 1;
        end
      end
      phase_active = 1'b0;

      // Byte 6 is '!' = 0x21 (bit7=0 -> Stop bit rising edge is exact at 69 * bit_cyc!)
      ideal_span  = 69.0 * exp_bit_cyc;
      actual_span = (t_last_stop - t_first_start) * 1.0;
      avg_err_pct = (actual_span - ideal_span) * 100.0 / ideal_span;
      if (avg_err_pct < 0.0) avg_err_pct = -avg_err_pct;

      $display("[T1_SW_UART] Phase %0d @ 48MHz (%0d cyc/bit = %0d bps): RX=\"%c%c%c%c%c%c%c\" avg_err=%.3f%% max_edge_err=%.3f%%",
               phase_id, exp_bit_cyc, 48000000 / exp_bit_cyc,
               rx_str[0], rx_str[1], rx_str[2], rx_str[3], rx_str[4], rx_str[5], rx_str[6],
               avg_err_pct, max_edge_err_pct);

      if (avg_err_pct > 3.0 || max_edge_err_pct > 3.0) begin
        $display("ERROR: Phase %0d timing tolerance exceeded (> 3.0%%)!", phase_id);
        err_cnt = err_cnt + 1;
      end
    end
  endtask

  reg [8*512-1:0] hex_path;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: +HEX_FILE=<path> required");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset pulse for gated FF bank
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // -------------------------------------------------------------------------
    // Phase 1 @ 48.0 MHz: 500,000 bps (96 cycles/bit)
    // -------------------------------------------------------------------------
    while (!got_p1_sync && !got_fail && cyc < 30000) @(posedge clk);
    if (!got_p1_sync) begin
      $display("ERROR: Timeout waiting for Phase 1 sync (0x11)!");
      err_cnt = err_cnt + 1;
    end else begin
      repeat (800) @(posedge clk);
      phase_active = 1'b1; // Assert 0 Flash CS0# refills during live auto-baud RX!
      host_send_byte(8'h55, 96);
      repeat (48) @(posedge clk);
      host_send_byte("B",   96);
      host_send_byte("I",   96);
      host_send_byte("O",   96);
      host_send_byte("!",   96);
      phase_active = 1'b0;
      check_sw_tx_response(1, 96, p1_err_pct, p1_max_bit_err_pct);
    end

    // -------------------------------------------------------------------------
    // Phase 2 @ 48.0 MHz: 1,000,000 bps (48 cycles/bit)
    // -------------------------------------------------------------------------
    while (!got_p2_sync && !got_fail && cyc < 60000) @(posedge clk);
    if (!got_p2_sync) begin
      $display("ERROR: Timeout waiting for Phase 2 sync (0x12)!");
      err_cnt = err_cnt + 1;
    end else begin
      repeat (800) @(posedge clk);
      phase_active = 1'b1;
      host_send_byte(8'h55, 48);
      repeat (48) @(posedge clk);
      host_send_byte("B",   48);
      host_send_byte("I",   48);
      host_send_byte("O",   48);
      host_send_byte("!",   48);
      phase_active = 1'b0;
      check_sw_tx_response(2, 48, p2_err_pct, p2_max_bit_err_pct);
    end

    // -------------------------------------------------------------------------
    // Phase 3A: Stop-Bit Framing Error Detection (0x13)
    // -------------------------------------------------------------------------
    while (!got_p3a_sync && !got_fail && cyc < 80000) @(posedge clk);
    if (!got_p3a_sync) begin
      $display("ERROR: Timeout waiting for Phase 3A framing-error sync (0x13)!");
      err_cnt = err_cnt + 1;
    end else begin
      repeat (800) @(posedge clk);
      phase_active = 1'b1;
      host_send_byte(8'h55, 48);
      repeat (48) @(posedge clk);
      host_send_bad_stop(8'hA5, 48); // Stop bit == 0 -> DUT MUST detect framing error!
      phase_active = 1'b0;
      $display("[T1_SW_UART cyc=%0d] Phase 3A: Injected stop-bit=0 framing fault @ 1 Mbps", cyc);
    end

    // -------------------------------------------------------------------------
    // Phase 3B: Disconnected Idle UART Timeout Escape (0x14)
    //   Keep sw_rx_drv = 1 (silent) — DUT MUST wake via wfe_arm_pin_wait_timeout!
    // -------------------------------------------------------------------------
    while (!got_p3b_sync && !got_fail && cyc < 105000) @(posedge clk);
    if (!got_p3b_sync) begin
      $display("ERROR: Timeout waiting for Phase 3B idle-timeout sync (0x14)!");
      err_cnt = err_cnt + 1;
    end else begin
      $display("[T1_SW_UART cyc=%0d] Phase 3B: Holding RX line idle HIGH to verify WFE timeout escape...", cyc);
    end

    // Wait for firmware completion (0xAA on HW UART)
    while (!got_aa && !got_fail && cyc < 125000) @(posedge clk);
    repeat (20) @(posedge clk);

    if (got_aa && !got_fail && got_p3a_sync && got_p3b_sync && err_cnt == 0 && mid_phase_flash_misses == 0 &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT: T1_SW_UART PASS clk_mhz=48.0 cyc=%0d p1_500kbps_err=%.3f%% p1_edge=%.3f%% p2_1mbps_err=%.3f%% p2_edge=%.3f%% mid_misses=%0d txns03=%0d frame_err=OK idle_to=OK",
               cyc, p1_err_pct, p1_max_bit_err_pct, p2_err_pct, p2_max_bit_err_pct, mid_phase_flash_misses, u_flash.txns_03);
    end else begin
      $display("RESULT: T1_SW_UART FAIL clk_mhz=48.0 cyc=%0d got_aa=%b got_fail=%b fail_code=0x%02h p3a=%b p3b=%b err_cnt=%0d mid_misses=%0d flash_err=%0d",
               cyc, got_aa, got_fail, fail_code, got_p3a_sync, got_p3b_sync, err_cnt, mid_phase_flash_misses, u_flash.err_illegal_cmd + u_flash.err_r1_mode);
    end
    $finish;
  end
endmodule
