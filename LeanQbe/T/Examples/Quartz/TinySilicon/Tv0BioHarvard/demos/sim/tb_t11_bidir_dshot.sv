`timescale 1ns/1ps
// =============================================================================
// Track 11 Demo 2 Testbench: Bidirectional DShot600 (Betaflight / Bluejay EDT)
// Wire-Level Single-Wire Half-Duplex ESC Responder & Verifier
// Strictly 8-port Tiny Tapeout blackbox interface (RTL & Post-GRT SDF GLS ready!)
//   Clock:    48.0 MHz (20.833333 ns/cyc)
//   bootPort: 2'b10 (1-bit SPI Flash on uo[3:0]+ui[0], ALL uio[7:0] FREE!)
//   uio[0]:   Single-wire half-duplex DShot600 ESC signal (pull-up idle HIGH,
//             jumpered externally to ui_in[1] for QWAIT_UI_EDGE lock!)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 6B eRPM_us telemetry + 0xAA PASS)
//
// Wire Spec @ 48.0 MHz:
//   - Inverted DShot600 TX (600 kbps, 80 cyc/bit = 1666.7 ns, active LOW):
//       T0L = 30 cyc (625.0 ns), T1L = 60 cyc (1250.0 ns), inverted CRC-4!
//   - Half-duplex turnaround: 28.0 us (1344 cyc) idle HIGH before ESC drives
//   - 750 kbps GCR 5b/4b + NRZI eRPM RX (EXACT 64 cyc/bit = 1.333 us, 21 bits)
// =============================================================================
module tb_t11_bidir_dshot;
  localparam real    CLK_HALF_NS    = 10.416667; // 48.0 MHz
  localparam real    CLK_PER_NS     = 20.833333; // 20.833333 ns/cyc
  localparam integer GCR_BIT_CYC    = 64;        // 48.0 MHz / 750 kbps = EXACT 64 cyc!
  localparam integer TURNAROUND_CYC = 1344;      // 28.0 us (Betaflight 25-30 us spec!)
  localparam integer MAX_CYC        = 250000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10: 1-bit SPI Flash on uo_out[0]=CS0#, uo_out[1]=SCK, uo_out[3]=MOSI, ui_in[0]=MISO
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;
  wire       fl_miso     = fl_sd_oe ? fl_sd_out[1] : 1'b1;

  // Single-wire half-duplex Bidirectional DShot bus with pull-up (idle HIGH = 1'b1)
  reg  esc_oe  = 1'b0;
  reg  esc_out = 1'b1;
  wire dut_oe  = (uio_oe[0] === 1'b1);
  wire dut_out = (uio_out[0] === 1'b1);
  wire dshot_bus = dut_oe ? dut_out : (esc_oe ? esc_out : 1'b1);

  // ui_in[7:6]=2'b10 (bootPort=10 static!), [5]=0 (no fault), [4]=1 (UART RX idle),
  // [1]=dshot_bus (jumpered from uio[0]!), [0]=fl_miso
  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 2'b00, dshot_bus, fl_miso};
  wire [7:0] uio_in = {7'b1111111, dshot_bus};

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

  // HW UART TX Monitor on uo_out[4] (8N1, baudDiv=8)
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  // Official Betaflight / Bluejay 4b -> 5b GCR Nibble Encoder
  function [4:0] gcr_enc4;
    input [3:0] nib;
    begin
      case (nib)
        4'h0: gcr_enc4 = 5'h19;
        4'h1: gcr_enc4 = 5'h1B;
        4'h2: gcr_enc4 = 5'h12;
        4'h3: gcr_enc4 = 5'h13;
        4'h4: gcr_enc4 = 5'h1D;
        4'h5: gcr_enc4 = 5'h15;
        4'h6: gcr_enc4 = 5'h16;
        4'h7: gcr_enc4 = 5'h17;
        4'h8: gcr_enc4 = 5'h1A;
        4'h9: gcr_enc4 = 5'h09;
        4'hA: gcr_enc4 = 5'h0A;
        4'hB: gcr_enc4 = 5'h0B;
        4'hC: gcr_enc4 = 5'h1E;
        4'hD: gcr_enc4 = 5'h0D;
        4'hE: gcr_enc4 = 5'h0E;
        4'hF: gcr_enc4 = 5'h0F;
      endcase
    end
  endfunction

  // Build 21-bit NRZI GCR eRPM wire stream (bit 20 sent FIRST = always 0 falling start edge!)
  function [20:0] build_gcr_erpm21;
    input [11:0] erpm12;
    reg [3:0]  inv_crc;
    reg [15:0] pkt16;
    reg [19:0] gcr20;
    reg [20:0] nrzi21;
    integer i;
    begin
      inv_crc = (~(erpm12 ^ (erpm12 >> 4) ^ (erpm12 >> 8))) & 4'hF;
      pkt16   = {erpm12, inv_crc};
      gcr20   = {gcr_enc4(pkt16[15:12]), gcr_enc4(pkt16[11:8]),
                 gcr_enc4(pkt16[7:4]),   gcr_enc4(pkt16[3:0])};
      nrzi21[20] = 1'b0; // Start bit: always 0 (sharp 1->0 falling edge from idle HIGH!)
      for (i = 19; i >= 0; i = i - 1) begin
        nrzi21[i] = nrzi21[i + 1] ^ gcr20[i];
      end
      build_gcr_erpm21 = nrzi21;
    end
  endfunction

  // Expected 3 throttle frames & corresponding ESC eRPM telemetry payloads
  reg [10:0] exp_thr  [0:2];
  reg [11:0] esc_erpm [0:2];
  reg [15:0] exp_us   [0:2];

  integer cyc = 0;
  reg     prev_fl_cs_n   = 1'b1;
  reg     hot_roi_active = 1'b0;
  integer hot_flash_txns = 0;
  integer bus_cont_errs  = 0;

  // Inverted DShot600 TX Receiver State (samples dshot_bus when ESC is idle!)
  reg        prev_bus     = 1'b1;
  reg        in_tx_frame  = 1'b0;
  integer    fall_cyc     = 0;
  integer    rise_cyc     = 0;
  integer    cur_tl       = 0;
  integer    bit_idx      = 0;
  reg [15:0] shift_frm    = 16'h0;
  integer    tx_frame_cnt = 0;
  integer    tx_crc_ok    = 0;

  integer min_t0l = 999999, max_t0l = 0;
  integer min_t1l = 999999, max_t1l = 0;
  integer min_per = 999999, max_per = 0;
  integer timing_errs = 0;
  integer crc_errs    = 0;
  integer frame_errs  = 0;

  // ESC 750 kbps GCR Responder FSM
  integer    esc_stage   = 0; // 0=idle, 1=wait turnaround, 2=tx 21-bit GCR
  integer    esc_timer   = 0;
  reg [20:0] esc_tx_bits = 21'h0;
  integer    esc_bit_idx = 0;
  integer    esc_sub_cnt = 0;
  integer    gcr_sent    = 0;

  // UART capture: expect 6 telemetry bytes (3 x 16-bit LE erpm_us) then 0xAA
  reg [7:0] uart_log [0:15];
  integer   uart_cnt  = 0;
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  task check_bidir_dshot_frame(input integer fidx, input [15:0] frm);
    reg [11:0] val;
    reg [3:0]  rx_crc, calc_crc;
    reg [10:0] rx_thr;
    reg        rx_tel;
    begin
      val      = frm[15:4];
      rx_crc   = frm[3:0];
      calc_crc = (~(val ^ (val >> 4) ^ (val >> 8))) & 4'hF; // INVERTED CRC-4!
      rx_thr   = frm[15:5];
      rx_tel   = frm[4];
      if (rx_crc !== calc_crc) begin
        $display("[BIDIR-DSHOT CRC ERR] frame=%0d raw=0x%04h rx_crc=0x%h calc=0x%h",
                 fidx, frm, rx_crc, calc_crc);
        crc_errs = crc_errs + 1;
      end else begin
        tx_crc_ok = tx_crc_ok + 1;
      end
      if (fidx < 3) begin
        if (rx_thr !== exp_thr[fidx] || rx_tel !== 1'b0) begin
          $display("[BIDIR-DSHOT DATA ERR] frame=%0d got=(thr=%0d,tel=%0d) exp=(thr=%0d,tel=0) raw=0x%04h",
                   fidx, rx_thr, rx_tel, exp_thr[fidx], frm);
          frame_errs = frame_errs + 1;
        end else begin
          $display("[BIDIR-DSHOT TX %0d OK] raw=0x%04h thr=%4d inv_crc=0x%h -> scheduling GCR eRPM=0x%03h (%0d us)",
                   fidx, frm, rx_thr, rx_crc, esc_erpm[fidx], exp_us[fidx]);
        end
      end else begin
        frame_errs = frame_errs + 1;
      end
    end
  endtask

  always @(posedge clk) begin : main_proc
    integer tl, th, per, bv;
    cyc <= cyc + 1;

    if (!rst_n) begin
      prev_fl_cs_n   <= 1'b1;
      hot_roi_active <= 1'b0;
      prev_bus       <= 1'b1;
      in_tx_frame    <= 1'b0;
      esc_oe         <= 1'b0;
      esc_out        <= 1'b1;
      esc_stage      <= 0;
    end else begin
      // 1. Half-duplex bus contention checker!
      if (dut_oe && esc_oe) begin
        $display("[BUS CONTENTION ERR] cyc=%0d both DUT and ESC driving uio[0]!", cyc);
        bus_cont_errs <= bus_cont_errs + 1;
      end

      // 2. Hard Flash CS0# counter across all 3 active Bidirectional DShot cycles!
      if (hot_roi_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[BIDIR-DSHOT FLASH MISS] cyc=%0d CS0# fell during active ROI!", cyc);
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 3. Wire-level Inverted DShot600 TX Receiver (active when ESC is not transmitting!)
      if (esc_stage == 0) begin
        if (prev_bus && !dshot_bus) begin
          // Falling edge = START of active-LOW inverted DShot600 pulse!
          hot_roi_active <= 1'b1;
          if (in_tx_frame && bit_idx > 0) begin
            th  = cyc - rise_cyc;
            per = cur_tl + th;
            if (per < min_per) min_per = per;
            if (per > max_per) max_per = per;
            if (per != 80) begin
              $display("[DSHOT PER NOTE] frame=%0d bit=%0d prev_tl=%0d th=%0d per=%0d cyc",
                       tx_frame_cnt, bit_idx - 1, cur_tl, th, per);
            end
            if (per < 76 || per > 84) begin
              $display("[DSHOT PER ERR] frame=%0d bit=%0d per=%0d cyc (%.1f ns)",
                       tx_frame_cnt, bit_idx - 1, per, per * CLK_PER_NS);
              timing_errs <= timing_errs + 1;
            end
          end
          in_tx_frame <= 1'b1;
          fall_cyc    <= cyc;
        end else if (!prev_bus && dshot_bus) begin
          // Rising edge = END of active-LOW pulse -> measure T0L (30 cyc) or T1L (60 cyc)!
          tl       = cyc - fall_cyc;
          cur_tl  <= tl;
          rise_cyc <= cyc;
          if (tl != 30 && tl != 60) begin
            $display("[DSHOT TL NOTE] frame=%0d bit=%0d TL=%0d cyc", tx_frame_cnt, bit_idx, tl);
          end
          if (tl >= 26 && tl <= 34) begin
            bv = 0;
            if (tl < min_t0l) min_t0l = tl;
            if (tl > max_t0l) max_t0l = tl;
          end else if (tl >= 56 && tl <= 64) begin
            bv = 1;
            if (tl < min_t1l) min_t1l = tl;
            if (tl > max_t1l) max_t1l = tl;
          end else begin
            bv = (tl >= 45) ? 1 : 0;
            $display("[DSHOT TL ERR] frame=%0d bit=%0d TL=%0d cyc (%.1f ns)",
                     tx_frame_cnt, bit_idx, tl, tl * CLK_PER_NS);
            timing_errs <= timing_errs + 1;
          end
          shift_frm = {shift_frm[14:0], bv[0]};
          bit_idx   = bit_idx + 1;

          // After 16th bit rises HIGH, validate frame and start 28.0 us turnaround!
          if (bit_idx == 16) begin
            check_bidir_dshot_frame(tx_frame_cnt, shift_frm);
            if (tx_frame_cnt < 3) begin
              esc_tx_bits <= build_gcr_erpm21(esc_erpm[tx_frame_cnt]);
              esc_stage   <= 1;
              esc_timer   <= TURNAROUND_CYC;
            end
            tx_frame_cnt <= tx_frame_cnt + 1;
            bit_idx       = 0;
            shift_frm     = 16'h0;
            in_tx_frame  <= 1'b0;
          end
        end
      end

      // 4. ESC Half-Duplex Turnaround & 750 kbps (64 cyc/bit) 21-Bit GCR Responder
      case (esc_stage)
        1: begin // Wait 28.0 us (1344 cyc) Betaflight turnaround window
          esc_oe  <= 1'b0;
          esc_out <= 1'b1;
          if (esc_timer <= 1) begin
            esc_stage   <= 2;
            esc_bit_idx <= 0;
            esc_sub_cnt <= 0;
            $display("[ESC GCR TX %0d] cyc=%0d Driving 21b NRZI GCR=0x%06h @ 750 kbps (64 cyc/bit)",
                     gcr_sent, cyc, esc_tx_bits);
          end else begin
            esc_timer <= esc_timer - 1;
          end
        end
        2: begin // Drive 21 bits MSB-first (bit 20 -> bit 0) at exact 64 cyc/bit!
          esc_oe  <= 1'b1;
          esc_out <= esc_tx_bits[20 - esc_bit_idx];
          if (esc_sub_cnt == GCR_BIT_CYC - 1) begin
            esc_sub_cnt <= 0;
            if (esc_bit_idx == 20) begin
              esc_oe    <= 1'b0;
              esc_out   <= 1'b1;
              esc_stage <= 0;
              gcr_sent  <= gcr_sent + 1;
              if (gcr_sent == 2) hot_roi_active <= 1'b0; // All 3 cycles complete!
            end else begin
              esc_bit_idx <= esc_bit_idx + 1;
            end
          end else begin
            esc_sub_cnt <= esc_sub_cnt + 1;
          end
        end
        default: begin
          esc_oe  <= 1'b0;
          esc_out <= 1'b1;
        end
      endcase

      prev_bus <= dshot_bus;

      // 5. HW UART TX Capture
      if (rx_v) begin
        $display("[T11-BIDIR-DSHOT cyc=%0d] UART=0x%02h", cyc, rx_b);
        if (rx_b == 8'hAA) got_aa <= 1'b1;
        else if ((rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= rx_b;
        end else if (uart_cnt < 16) begin
          uart_log[uart_cnt] <= rx_b;
          uart_cnt           <= uart_cnt + 1;
        end
      end
    end
  end

  reg [8*512-1:0] hex_path;
  reg [15:0] dut_us [0:2];
  integer gcr_rx_ok;
  reg passed;

  initial begin
    exp_thr[0]  = 11'd48;   esc_erpm[0] = 12'h32A; exp_us[0] = 16'd596; // (0x12A << 1) = 596 us
    exp_thr[1]  = 11'd1024; esc_erpm[1] = 12'h1A5; exp_us[1] = 16'd421; // (0x1A5 << 0) = 421 us
    exp_thr[2]  = 11'd1800; esc_erpm[2] = 12'h0E8; exp_us[2] = 16'd232; // (0x0E8 << 0) = 232 us

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (ui_in[7:6] = 2'b10 static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (20) @(posedge clk);

    dut_us[0] = (uart_cnt >= 2) ? {uart_log[1], uart_log[0]} : 16'd0;
    dut_us[1] = (uart_cnt >= 4) ? {uart_log[3], uart_log[2]} : 16'd0;
    dut_us[2] = (uart_cnt >= 6) ? {uart_log[5], uart_log[4]} : 16'd0;

    gcr_rx_ok = 0;
    if (dut_us[0] == exp_us[0]) gcr_rx_ok = gcr_rx_ok + 1;
    if (dut_us[1] == exp_us[1]) gcr_rx_ok = gcr_rx_ok + 1;
    if (dut_us[2] == exp_us[2]) gcr_rx_ok = gcr_rx_ok + 1;

    passed = got_aa && !got_fail &&
             (tx_frame_cnt == 3) && (tx_crc_ok == 3) &&
             (gcr_sent == 3) && (gcr_rx_ok == 3) &&
             (min_t0l == 30) && (max_t0l == 30) &&
             (min_t1l == 60) && (max_t1l == 60) &&
             (min_per == 80) && (max_per == 80) &&
             (timing_errs == 0) && (crc_errs == 0) && (frame_errs == 0) &&
             (bus_cont_errs == 0) && (hot_flash_txns == 0) &&
             (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    $display("BIDIR_DSHOT600_STATS frames=%0d/3 T0L=%0d..%0dcyc(%.1f..%.1fns) T1L=%0d..%0dcyc(%.1f..%.1fns) Tbit=%0d..%0dcyc gcr_rx=%0d/3 erpm_us=[%0d,%0d,%0d] cont_errs=%0d hot_flash=%0d",
             tx_frame_cnt,
             min_t0l, max_t0l, min_t0l*CLK_PER_NS, max_t0l*CLK_PER_NS,
             min_t1l, max_t1l, min_t1l*CLK_PER_NS, max_t1l*CLK_PER_NS,
             min_per, max_per, gcr_rx_ok, dut_us[0], dut_us[1], dut_us[2],
             bus_cont_errs, hot_flash_txns);

    if (passed) begin
      $display("RESULT T11_BIDIR_DSHOT600 PASS clk_mhz=48.0 tx_rate_kbps=600 rx_rate_kbps=750 frames=%0d/3 T0L=%.1f..%.1fns T1L=%.1f..%.1fns gcr_rx=%0d/3 erpm_us=[%0d,%0d,%0d] crc_ok=%0d/3 hot_flash_txns=%0d cyc=%0d",
               tx_frame_cnt,
               min_t0l*CLK_PER_NS, max_t0l*CLK_PER_NS,
               min_t1l*CLK_PER_NS, max_t1l*CLK_PER_NS,
               gcr_rx_ok, dut_us[0], dut_us[1], dut_us[2],
               tx_crc_ok, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T11_BIDIR_DSHOT600 FAIL got_aa=%b got_fail=%b(0x%02h) frames=%0d/3 T0L=%0d..%0d T1L=%0d..%0d Tbit=%0d..%0d gcr_rx=%0d/3 erpm_us=[%0d,%0d,%0d] timing=%0d crc=%0d frm=%0d cont=%0d hot_flash=%0d cyc=%0d",
               got_aa, got_fail, fail_code, tx_frame_cnt,
               min_t0l, max_t0l, min_t1l, max_t1l, min_per, max_per,
               gcr_rx_ok, dut_us[0], dut_us[1], dut_us[2],
               timing_errs, crc_errs, frame_errs, bus_cont_errs, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
