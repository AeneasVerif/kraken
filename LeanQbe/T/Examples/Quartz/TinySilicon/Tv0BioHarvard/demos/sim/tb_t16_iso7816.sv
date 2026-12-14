`timescale 1ns/1ps
// =============================================================================
// Track 16 Demo 2 Testbench: ISO/IEC 7816-3 T=0 Contact Smartcard (ICC Model)
//                            bootPort = 2'b01 Split Quad + Pass-5D D0/D1!
//
// Strictly 8-port blackbox tt_um_tv0bio_harvard (ZERO internal peeks!).
//   - Clock:    48.0 MHz (20.833333 ns/cyc, off 50/62.5/75 MHz PDN notches)
//   - bootPort: 2'b01 Split Quad Flash (CS0#=uo[0], SCK=uo[1], SD[3:0]=uio[3:0])
//   - ui_in:    {2'b01, 6'b000000} -> ZERO jumpers on ui_in[5:0]!
//   - uio[4]:   IO   (strict open-drain wired-AND w/ pull-up HIGH)
//   - uio[5]:   RST# (active-low Cold Reset driven by Reader DUT)
//   - uo_out[4]: HW UART TX (8N1, baudDiv=8 -> telemetry + 0xAA PASS)
//   - Optional `ifdef USE_SDF` 2-arg `$sdf_annotate(sdf_file, u_dut);`
// =============================================================================
module tb_t16_iso7816;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz exact
  integer max_cyc = 150000;

  integer etu_cyc = 96; // Default fast RTL sim ETU (500 kbps); override via +ISO_ETU_CYC=

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b01 Split Quad Flash: CS0#=uo[0], SCK=uo[1], SD[3:0]=uio[3:0]
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = uio_out[3:0];
  wire [3:0] fl_sd_in_oe = uio_oe[3:0];

  // Open-drain ISO/IEC 7816-3 IO bus on uio[4] (wired-AND with pull-up HIGH)
  reg  icc_io_low  = 1'b0;
  wire dut_io_low  = (uio_oe[4] === 1'b1) && (uio_out[4] === 1'b0);
  wire iso_io_bus  = ~(dut_io_low | icc_io_low);

  // Reader Cold Reset RST# on uio[5] (pull-up HIGH when Hi-Z)
  wire iso_rst_n   = (uio_oe[5] === 1'b1) ? (uio_out[5] === 1'b1) : 1'b1;

  // ZERO jumpers! ui_in[7:6] = 2'b01 static across reset, ui_in[5:0] = 6'b000000!
  wire [7:0] ui_in  = {2'b01, 6'b000000};
  wire [7:0] uio_in = {2'b11, iso_rst_n, iso_io_bus,
                       fl_sd_oe ? fl_sd_out : uio_out[3:0]};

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
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  // Independent bitwise USB 1.1 CRC-16 over 4-byte challenge [DE AD BE EF]
  function [15:0] usb_crc16_chal;
    input [31:0] chal_be; // [31:24]=b0, [23:16]=b1, [15:8]=b2, [7:0]=b3
    integer idx, bit_i;
    reg [15:0] crc;
    reg [7:0]  b;
    begin
      crc = 16'hFFFF;
      for (idx = 0; idx < 4; idx = idx + 1) begin
        case (idx)
          0: b = chal_be[31:24];
          1: b = chal_be[23:16];
          2: b = chal_be[15:8];
          default: b = chal_be[7:0];
        endcase
        crc = crc ^ {8'h00, b};
        for (bit_i = 0; bit_i < 8; bit_i = bit_i + 1) begin
          if (crc[0]) crc = (crc >> 1) ^ 16'hA001;
          else        crc = (crc >> 1);
        end
      end
      usb_crc16_chal = ~crc;
    end
  endfunction

  // Monitors & Counters
  integer    cyc            = 0;
  integer    od_errs        = 0;
  integer    proto_errs     = 0;
  integer    par_retrans    = 0;
  reg        prev_fl_cs_n   = 1'b1;
  reg        hot_roi_active = 1'b0;
  integer    hot_flash_txns = 0;

  // UART telemetry capture: 0xA2 + 12 payload bytes -> then 0xAA
  reg [3:0]  uart_st      = 4'd0;
  reg [7:0]  dut_atr_ts   = 8'h00;
  reg [7:0]  dut_hist0    = 8'h00;
  reg [7:0]  dut_hist1    = 8'h00;
  reg [15:0] dut_sw       = 16'h0000;
  reg [31:0] dut_chal     = 32'h00000000;
  reg [7:0]  dut_retrans  = 8'h00;
  reg [15:0] dut_chal_crc = 16'h0000;
  reg        got_tel      = 1'b0;
  reg        got_aa       = 1'b0;
  reg        got_fail     = 1'b0;
  reg [7:0]  fail_code    = 8'h00;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (!rst_n) begin
      prev_fl_cs_n <= 1'b1;
    end else begin
      // Watchdog timeout
      if (cyc >= max_cyc) begin
        $display("RESULT T16_ISO7816 FAIL reason=TIMEOUT cyc=%0d got_aa=%b fail=0x%02h qspi_eb=%0d par_retrans=%0d od_errs=%0d hot_flash_txns=%0d",
                 cyc, got_aa, fail_code, u_flash.txns_eb, par_retrans, od_errs, hot_flash_txns);
        $finish;
      end

      // Strict open-drain invariant on uio[4] (IO): DUT MUST NEVER drive push-pull HIGH!
      if (uio_oe[4] === 1'b1 && uio_out[4] === 1'b1) begin
        od_errs <= od_errs + 1;
        $display("[ISO7816 OD ERR cyc=%0d] DUT push-pull HIGH on uio[4] (IO)!", cyc);
      end

      // Hot-ROI Flash CS0# transaction counter (ZERO Flash misses during active ISO session!)
      if (hot_roi_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[ISO7816 FLASH MISS cyc=%0d] CS0# fell during active smartcard ROI!", cyc);
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // HW UART TX Telemetry Parser
      if (rx_v) begin
        $display("[T16_ISO7816 cyc=%0d] UART=0x%02h", cyc, rx_b);
        case (uart_st)
          4'd0: begin
            if (rx_b == 8'hA2)      uart_st <= 4'd1;
            else if (rx_b == 8'hAA) got_aa  <= 1'b1;
            else if ((rx_b & 8'hF0) == 8'hF0) begin
              got_fail  <= 1'b1;
              fail_code <= rx_b;
            end
          end
          4'd1:  begin dut_atr_ts         <= rx_b; uart_st <= 4'd2; end
          4'd2:  begin dut_hist0          <= rx_b; uart_st <= 4'd3; end
          4'd3:  begin dut_hist1          <= rx_b; uart_st <= 4'd4; end
          4'd4:  begin dut_sw[15:8]       <= rx_b; uart_st <= 4'd5; end
          4'd5:  begin dut_sw[7:0]        <= rx_b; uart_st <= 4'd6; end
          4'd6:  begin dut_chal[31:24]    <= rx_b; uart_st <= 4'd7; end
          4'd7:  begin dut_chal[23:16]    <= rx_b; uart_st <= 4'd8; end
          4'd8:  begin dut_chal[15:8]     <= rx_b; uart_st <= 4'd9; end
          4'd9:  begin dut_chal[7:0]      <= rx_b; uart_st <= 4'd10; end
          4'd10: begin dut_retrans        <= rx_b; uart_st <= 4'd11; end
          4'd11: begin dut_chal_crc[7:0]  <= rx_b; uart_st <= 4'd12; end
          4'd12: begin dut_chal_crc[15:8] <= rx_b; got_tel <= 1'b1; uart_st <= 4'd0; end
          default: uart_st <= 4'd0;
        endcase
      end
    end
  end

  // ===========================================================================
  // Behavioral ISO/IEC 7816-3 T=0 Contact Smartcard (ICC) Wire Tasks
  //   - Direct convention (TS = 0x3B): Start=0, D0..D7 LSB-first, Even Parity
  //   - Authentic §7.3.1 guard-time error signaling (NACK @ 10.5..11.5 ETU ->
  //     sampled @ 11.0 ETU -> automatic retransmission!)
  // ===========================================================================
  task automatic icc_tx_byte(input [7:0] b, input reg inject_bad_par);
    reg       par;
    reg [9:0] frame10;
    reg       done;
    reg       bad_now;
    integer   bit_i;
    begin
      done    = 1'b0;
      bad_now = inject_bad_par;
      while (!done) begin
        par     = (^b) ^ bad_now; // Even parity normally; inverted once if inject_bad_par!
        frame10 = {par, b, 1'b0}; // [0]=Start(0), [8:1]=D0..D7, [9]=Parity
        for (bit_i = 0; bit_i < 10; bit_i = bit_i + 1) begin
          icc_io_low = ~frame10[bit_i];
          repeat (etu_cyc) @(posedge clk);
        end
        // 10.0 ETU: release IO HIGH for 2-ETU guard time
        icc_io_low = 1'b0;
        // 11.0 ETU: sample IO for Reader NACK pulse (ISO 7816-3 §7.3.1!)
        repeat (etu_cyc) @(posedge clk);
        if (iso_io_bus === 1'b0) begin
          par_retrans = par_retrans + 1;
          $display("[ICC TX cyc=%0d] NACK detected on byte=0x%02h (bad_par=%b) -> retransmitting! (retrans=%0d)",
                   cyc, b, bad_now, par_retrans);
          if (!bad_now) begin
            $display("[ICC ERR cyc=%0d] Unexpected NACK on valid-parity byte 0x%02h!", cyc, b);
            proto_errs = proto_errs + 1;
          end
          bad_now = 1'b0; // Retransmit cleanly with valid even parity!
          while (iso_io_bus !== 1'b1) @(posedge clk);
          repeat (etu_cyc * 2) @(posedge clk);
        end else begin
          if (bad_now) begin
            $display("[ICC ERR cyc=%0d] Reader FAILED to NACK injected parity error on byte 0x%02h!", cyc, b);
            proto_errs = proto_errs + 1;
          end
          repeat (etu_cyc) @(posedge clk); // Complete 12.0 ETU guard time
          done = 1'b1;
        end
      end
      $display("[ICC TX cyc=%0d] Sent byte=0x%02h OK", cyc, b);
    end
  endtask

  task automatic icc_rx_byte(output [7:0] b, output reg par_ok);
    reg [8:0] word9;
    integer   bit_i;
    begin
      // Wait for idle HIGH, then start-bit falling edge (1 -> 0)
      while (iso_io_bus !== 1'b1) @(posedge clk);
      while (iso_io_bus !== 1'b0) @(posedge clk);
      // Verify start bit at 0.5 ETU
      repeat (etu_cyc / 2) @(posedge clk);
      if (iso_io_bus !== 1'b0) begin
        $display("[ICC RX ERR cyc=%0d] Glitched start bit!", cyc);
        proto_errs = proto_errs + 1;
      end
      // Sample D0..D7 + Even Parity at 1.5 .. 9.5 ETU
      word9 = 9'h0;
      for (bit_i = 0; bit_i < 9; bit_i = bit_i + 1) begin
        repeat (etu_cyc) @(posedge clk);
        word9[bit_i] = iso_io_bus;
      end
      b      = word9[7:0];
      par_ok = (^word9 === 1'b0); // Even parity over {P, D[7:0]}
      if (!par_ok) begin
        $display("[ICC RX ERR cyc=%0d] Parity error from Reader on byte=0x%02h!", cyc, b);
        proto_errs = proto_errs + 1;
      end
      // Wait to 10.5 ETU (guard time ACK = keep IO HIGH)
      repeat (etu_cyc) @(posedge clk);
      $display("[ICC RX cyc=%0d] Recv byte=0x%02h (even_par_ok=%b)", cyc, b, par_ok);
    end
  endtask

  // ===========================================================================
  // Main ISO/IEC 7816-3 Smartcard Protocol Sequence
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  reg [7:0]  hdr1 [0:4];
  reg [7:0]  aid  [0:1];
  reg [7:0]  hdr2 [0:4];
  reg        p_ok;
  integer    i, rst_low_cyc;
  reg [15:0] ref_chal_crc;
  reg        apdu1_ok, apdu2_ok, tel_ok, passed;

  initial begin
    if ($value$plusargs("ISO_ETU_CYC=%d", etu_cyc)) ;
    if ($value$plusargs("MAX_CYC=%d", max_cyc)) ;
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (ui_in[7:6] = 2'b01 static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // -------------------------------------------------------------------------
    // 1. Wait for Reader Cold Reset (RST# = uio[5] pulled LOW -> released HIGH)
    // -------------------------------------------------------------------------
    while (iso_rst_n !== 1'b0) @(posedge clk);
    hot_roi_active = 1'b1; // Start ZERO-Flash-miss ROI on Cold Reset assertion!
    rst_low_cyc = 0;
    while (iso_rst_n === 1'b0) begin
      rst_low_cyc = rst_low_cyc + 1;
      @(posedge clk);
    end
    $display("[ICC cyc=%0d] Cold Reset released after %0d cyc -> sending 6-byte ATR!", cyc, rst_low_cyc);
    if (rst_low_cyc < (etu_cyc * 3)) begin
      $display("[ICC ERR] Cold Reset pulse too short: %0d cyc", rst_low_cyc);
      proto_errs = proto_errs + 1;
    end

    // Wait 4 ETU after RST# release, then transmit standards-compliant 6-byte ATR:
    //   TS=0x3B (direct), T0=0x62 (TB1/TC1 present, 2 hist bytes), TB1=0x00, TC1=0x00, "TV"
    repeat (etu_cyc * 4) @(posedge clk);
    icc_tx_byte(8'h3B, 1'b0);
    icc_tx_byte(8'h62, 1'b0);
    icc_tx_byte(8'h00, 1'b0);
    icc_tx_byte(8'h00, 1'b0);
    icc_tx_byte(8'h54, 1'b0); // 'T'
    icc_tx_byte(8'h56, 1'b0); // 'V'

    // -------------------------------------------------------------------------
    // 2. T=0 APDU #1: SELECT (00 A4 04 00 02) -> Proc 0xA4 -> AID 54 56 -> SW 90 00
    // -------------------------------------------------------------------------
    for (i = 0; i < 5; i = i + 1) icc_rx_byte(hdr1[i], p_ok);
    apdu1_ok = (hdr1[0] == 8'h00) && (hdr1[1] == 8'hA4) &&
               (hdr1[2] == 8'h04) && (hdr1[3] == 8'h00) && (hdr1[4] == 8'h02);
    if (!apdu1_ok) begin
      $display("[ICC ERR] Bad SELECT header: %02h %02h %02h %02h %02h",
               hdr1[0], hdr1[1], hdr1[2], hdr1[3], hdr1[4]);
      proto_errs = proto_errs + 1;
    end

    repeat (etu_cyc * 4) @(posedge clk);
    icc_tx_byte(8'hA4, 1'b0); // Procedure Byte = INS (send all 2 AID bytes!)

    for (i = 0; i < 2; i = i + 1) icc_rx_byte(aid[i], p_ok);
    if (aid[0] !== 8'h54 || aid[1] !== 8'h56) begin
      $display("[ICC ERR] Bad SELECT AID: %02h %02h (exp 54 56)", aid[0], aid[1]);
      proto_errs = proto_errs + 1;
      apdu1_ok   = 1'b0;
    end

    repeat (etu_cyc * 4) @(posedge clk);
    icc_tx_byte(8'h90, 1'b0); // SW1 = 0x90
    icc_tx_byte(8'h00, 1'b0); // SW2 = 0x00

    // -------------------------------------------------------------------------
    // 3. T=0 APDU #2: GET CHALLENGE (00 84 00 00 04)
    //    -> Proc 0x84 + [DE, AD (parity error injected!), BE, EF] + SW 90 00
    // -------------------------------------------------------------------------
    for (i = 0; i < 5; i = i + 1) icc_rx_byte(hdr2[i], p_ok);
    apdu2_ok = (hdr2[0] == 8'h00) && (hdr2[1] == 8'h84) &&
               (hdr2[2] == 8'h00) && (hdr2[3] == 8'h00) && (hdr2[4] == 8'h04);
    if (!apdu2_ok) begin
      $display("[ICC ERR] Bad GET CHALLENGE header: %02h %02h %02h %02h %02h",
               hdr2[0], hdr2[1], hdr2[2], hdr2[3], hdr2[4]);
      proto_errs = proto_errs + 1;
    end

    repeat (etu_cyc * 4) @(posedge clk);
    icc_tx_byte(8'h84, 1'b0); // Procedure Byte = 0x84
    icc_tx_byte(8'hDE, 1'b0); // Challenge byte 0
    icc_tx_byte(8'hAD, 1'b1); // Challenge byte 1: LIVE 1-bit parity error -> NACK & retransmit!
    icc_tx_byte(8'hBE, 1'b0); // Challenge byte 2
    icc_tx_byte(8'hEF, 1'b0); // Challenge byte 3
    icc_tx_byte(8'h90, 1'b0); // SW1 = 0x90
    icc_tx_byte(8'h00, 1'b0); // SW2 = 0x00

    hot_roi_active = 1'b0; // Active smartcard wire session complete!

    // Wait for DUT UART telemetry + crt0.S 0xAA PASS byte
    while (!got_aa && !got_fail) @(posedge clk);
    repeat (16) @(posedge clk);

    ref_chal_crc = usb_crc16_chal(32'hDEADBEEF);
    tel_ok = got_tel &&
             (dut_atr_ts == 8'h3B) && (dut_hist0 == 8'h54) && (dut_hist1 == 8'h56) &&
             (dut_sw == 16'h9000) && (dut_chal == 32'hDEADBEEF) &&
             (dut_retrans == 8'h01) && (dut_chal_crc == ref_chal_crc);

    passed = got_aa && !got_fail && apdu1_ok && apdu2_ok && tel_ok &&
             (par_retrans == 1) && (od_errs == 0) && (proto_errs == 0) &&
             (hot_flash_txns == 0) && (u_flash.txns_eb > 0) &&
             (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (passed) begin
      $display("RESULT T16_ISO7816 PASS clk_mhz=48.0 boot_port=01 qspi_eb=%0d jumpers=0 atr_ts=0x%02x atr_hist=\"%c%c\" apdu_sw=0x%04x challenge=0x%08x par_retrans=%0d od_errs=%0d hot_flash_txns=%0d cyc=%0d",
               u_flash.txns_eb, dut_atr_ts, dut_hist0, dut_hist1, dut_sw, dut_chal,
               par_retrans, od_errs, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T16_ISO7816 FAIL clk_mhz=48.0 boot_port=01 qspi_eb=%0d got_aa=%b fail=0x%02h apdu1=%b apdu2=%b tel=%b ts=0x%02x sw=0x%04x chal=0x%08x crc=0x%04x/0x%04x par_retrans=%0d/%0d od=%0d proto=%0d hot_flash=%0d cyc=%0d",
               u_flash.txns_eb, got_aa, fail_code, apdu1_ok, apdu2_ok, tel_ok,
               dut_atr_ts, dut_sw, dut_chal, dut_chal_crc, ref_chal_crc,
               par_retrans, dut_retrans, od_errs, proto_errs, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
