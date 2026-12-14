`timescale 1ns/1ps
// =============================================================================
// Track 16 Demo 1 Testbench: Full Bidirectional 8-Bit Intel 8080 Read+Write Bus
//                            (Pass-5D Feature C: BIO-9/10/11 = WR#/RD#/A0!)
//
// Strictly 8-port blackbox tt_um_tv0bio_harvard (ZERO internal peeks!).
//   - Clock:    48.0 MHz (20.833333 ns/cyc, off 50/62.5/75 MHz PDN notches)
//   - bootPort: 2'b10 (1-bit SPI Flash on uo[0,1,3] & ui[0]; static ui_in[7:6])
//   - uio[7:0]: Bidirectional 8-bit parallel data bus D[7:0]
//   - uo_out[5]: BIO-9  = WR# (active-low write strobe)
//   - uo_out[6]: BIO-10 = RD# (active-low read strobe)
//   - uo_out[7]: BIO-11 = A0  (0=Command/Addr, 1=Data)
//   - uo_out[4]: HW UART TX (8N1, baudDiv=8 -> telemetry + 0xAA PASS)
//   - Optional `ifdef USE_SDF` 2-arg `$sdf_annotate(sdf_file, u_dut);`
// =============================================================================
module tb_t16_bus8080_rw;
  localparam real    CLK_HALF_NS = 10.416667; // 48.0 MHz exact
  localparam real    CLK_PER_NS  = 20.833333; // 20.833333 ns/cyc
  localparam integer MAX_CYC     = 250000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10 (1-bit SPI Flash: CS0#=uo[0], SCK=uo[1], MOSI=uo[3], MISO=ui[0])
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;
  wire       fl_miso     = fl_sd_oe ? fl_sd_out[1] : 1'b1;

  // Behavioral 8080 Controller + 64B Parallel SRAM
  wire       wr_n  = (uo_out[5] === 1'b1);
  wire       rd_n  = (uo_out[6] === 1'b1);
  wire       a0    = (uo_out[7] === 1'b1);
  wire [7:0] d_out = uio_out;

  reg        bus_armed   = 1'b0;
  reg [7:0]  cur_cmd     = 8'h00;
  reg        expect_addr = 1'b0;
  reg [5:0]  mem_ptr     = 6'd0;
  integer    id_idx      = 0;

  reg [7:0]  dev_id_rom [0:2];
  reg [7:0]  sram       [0:63];
  reg [7:0]  exp_data   [0:31];

  // Combinational SRAM read output when armed and RD# is active LOW (classic async 8080 SRAM!)
  wire       sram_rd_active = bus_armed && !rd_n && wr_n && a0;
  wire [7:0] sram_rd_byte   = (cur_cmd == 8'h04)
                              ? ((id_idx < 3) ? dev_id_rom[id_idx] : 8'hFF)
                              : sram[mem_ptr];

  // ui_in[7:6] = 2'b10 static across reset! [5]=0 (no fault), [4]=1 (UART RX idle), [0]=fl_miso
  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 3'b000, fl_miso};
  wire [7:0] uio_in = sram_rd_active ? sram_rd_byte : uio_out;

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

  // Independent bitwise USB 1.1 CRC-16 (poly 0xA001 reflected, init 0xFFFF, xorout 0xFFFF)
  function [15:0] usb_crc16_ref;
    input integer start_addr;
    input integer len;
    integer idx, bit_i;
    reg [15:0] crc;
    begin
      crc = 16'hFFFF;
      for (idx = 0; idx < len; idx = idx + 1) begin
        crc = crc ^ {8'h00, sram[(start_addr + idx) & 6'h3F]};
        for (bit_i = 0; bit_i < 8; bit_i = bit_i + 1) begin
          if (crc[0]) crc = (crc >> 1) ^ 16'hA001;
          else        crc = (crc >> 1);
        end
      end
      usb_crc16_ref = ~crc;
    end
  endfunction

  // Protocol & Electrical Monitors
  reg        prev_wr_n    = 1'b1;
  reg        prev_rd_n    = 1'b1;
  reg        prev_a0      = 1'b0;
  reg [7:0]  prev_d       = 8'h00;
  reg [7:0]  d_at_wr_fall = 8'h00;
  reg        a0_at_fall   = 1'b0;
  reg        wr_low_seen  = 1'b0;
  reg        rd_low_seen  = 1'b0;

  reg        prev_fl_cs_n   = 1'b1;
  reg        hot_roi_active = 1'b0;
  integer    hot_flash_txns = 0;

  integer    cmd04_cnt   = 0;
  integer    cmd2c_cnt   = 0;
  integer    cmd2e_cnt   = 0;
  integer    id_rd_bytes = 0;
  integer    wr_bytes    = 0;
  integer    rd_bytes    = 0;
  integer    mutex_errs  = 0;
  integer    cont_errs   = 0;
  integer    proto_errs  = 0;

  integer    first_wr_cyc = 0, last_wr_cyc = 0, prev_wr_cyc = 0, min_wr_delta = 999999;
  integer    first_rd_cyc = 0, last_rd_cyc = 0, prev_rd_cyc = 0, min_rd_delta = 999999;

  // UART telemetry capture: 0xA1, id[0], id[1], id[2], crc_lo, crc_hi -> then 0xAA
  reg [2:0]  uart_st    = 3'd0;
  reg [7:0]  dut_id0    = 8'h00, dut_id1 = 8'h00, dut_id2 = 8'h00;
  reg [15:0] dut_crc16  = 16'h0000;
  reg        got_tel    = 1'b0;
  reg        got_aa     = 1'b0;
  reg        got_fail   = 1'b0;
  reg [7:0]  fail_code  = 8'h00;
  integer    cyc        = 0;

  always @(posedge clk) begin : bus8080_mon
    integer delta;
    cyc <= cyc + 1;

    if (!rst_n) begin
      bus_armed      <= 1'b0;
      prev_wr_n      <= 1'b1;
      prev_rd_n      <= 1'b1;
      prev_a0        <= 1'b0;
      prev_d         <= 8'h00;
      wr_low_seen    <= 1'b0;
      rd_low_seen    <= 1'b0;
      prev_fl_cs_n   <= 1'b1;
      hot_roi_active <= 1'b0;
      cur_cmd        <= 8'h00;
      expect_addr    <= 1'b0;
      mem_ptr        <= 6'd0;
      id_idx         <= 0;
    end else begin
      // 1. Hot-ROI Flash CS0# transaction counter (ZERO misses allowed!)
      if (hot_roi_active) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[8080 FLASH MISS] cyc=%0d CS0# fell during active 8080 session!", cyc);
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 2. HW UART TX Telemetry Parser
      if (rx_v) begin
        $display("[T16_BUS8080 cyc=%0d] UART=0x%02h", cyc, rx_b);
        case (uart_st)
          3'd0: begin
            if (rx_b == 8'hA1)      uart_st <= 3'd1;
            else if (rx_b == 8'hAA) got_aa  <= 1'b1;
            else if ((rx_b & 8'hF0) == 8'hF0) begin
              got_fail  <= 1'b1;
              fail_code <= rx_b;
            end
          end
          3'd1: begin dut_id0        <= rx_b; uart_st <= 3'd2; end
          3'd2: begin dut_id1        <= rx_b; uart_st <= 3'd3; end
          3'd3: begin dut_id2        <= rx_b; uart_st <= 3'd4; end
          3'd4: begin dut_crc16[7:0] <= rx_b; uart_st <= 3'd5; end
          3'd5: begin dut_crc16[15:8] <= rx_b; got_tel <= 1'b1; uart_st <= 3'd0; end
          default: uart_st <= 3'd0;
        endcase
      end

      // 3. Arm 8080 Bus Monitor once BIO-9 (WR#) & BIO-10 (RD#) come up idle HIGH!
      if (!bus_armed) begin
        if (wr_n === 1'b1 && rd_n === 1'b1) begin
          bus_armed <= 1'b1;
          prev_wr_n <= 1'b1;
          prev_rd_n <= 1'b1;
          prev_a0   <= a0;
          prev_d    <= d_out;
        end
      end else begin
        // Strict hardware invariant #1: WR# and RD# NEVER both LOW simultaneously!
        if (!wr_n && !rd_n) begin
          mutex_errs <= mutex_errs + 1;
          $display("[8080 MUTEX ERR] cyc=%0d WR#=0 and RD#=0 simultaneously!", cyc);
        end

        // Strict hardware invariant #2: ZERO bus contention on D[7:0]!
        if (!rd_n && (uio_oe !== 8'h00)) begin
          cont_errs <= cont_errs + 1;
          $display("[8080 CONTENTION ERR] cyc=%0d RD#=0 while uio_oe=0x%02h (exp 0x00)!", cyc, uio_oe);
        end
        if (!wr_n && (uio_oe !== 8'hFF)) begin
          cont_errs <= cont_errs + 1;
          $display("[8080 WR-OE ERR] cyc=%0d WR#=0 while uio_oe=0x%02h (exp 0xFF)!", cyc, uio_oe);
        end

        // --- WR# (BIO-9) Strobe Monitor ---
        if (prev_wr_n && !wr_n) begin
          if (!hot_roi_active && rd_bytes == 0) hot_roi_active <= 1'b1;
          wr_low_seen  <= 1'b1;
          d_at_wr_fall <= d_out;
          a0_at_fall   <= a0;
        end else if (!prev_wr_n && !wr_n) begin
          if (d_out !== d_at_wr_fall || a0 !== a0_at_fall) begin
            proto_errs <= proto_errs + 1;
            $display("[8080 WR STABILITY ERR] cyc=%0d D/A0 changed while WR#=0!", cyc);
          end
        end else if (!prev_wr_n && wr_n) begin
          // WR# rising edge: latch D[7:0] & A0!
          if (!wr_low_seen || d_out !== prev_d || a0 !== prev_a0) begin
            proto_errs <= proto_errs + 1;
            $display("[8080 WR SETUP ERR] cyc=%0d d=0x%02h/prev=0x%02h a0=%b/prev=%b",
                     cyc, d_out, prev_d, a0, prev_a0);
          end
          wr_low_seen <= 1'b0;

          if (!prev_a0) begin
            // A0 == 0: Command or Start Address
            if (expect_addr) begin
              mem_ptr     <= prev_d[5:0];
              expect_addr <= 1'b0;
              $display("[8080 ADDR cyc=%0d] cmd=0x%02h start_addr=0x%02h", cyc, cur_cmd, prev_d);
            end else begin
              cur_cmd <= prev_d;
              if (prev_d == 8'h04) begin
                cmd04_cnt   <= cmd04_cnt + 1;
                id_idx      <= 0;
                expect_addr <= 1'b0;
                $display("[8080 CMD cyc=%0d] 0x04 READ_DEV_ID", cyc);
              end else if (prev_d == 8'h2C) begin
                cmd2c_cnt   <= cmd2c_cnt + 1;
                expect_addr <= 1'b1;
                $display("[8080 CMD cyc=%0d] 0x2C BURST_SRAM_WRITE", cyc);
              end else if (prev_d == 8'h2E) begin
                cmd2e_cnt   <= cmd2e_cnt + 1;
                expect_addr <= 1'b1;
                $display("[8080 CMD cyc=%0d] 0x2E BURST_SRAM_READ", cyc);
              end else begin
                proto_errs <= proto_errs + 1;
                $display("[8080 CMD ERR cyc=%0d] unexpected cmd=0x%02h", cyc, prev_d);
              end
            end
          end else begin
            // A0 == 1: Data Write into 64B Parallel SRAM
            if (cur_cmd == 8'h2C && !expect_addr) begin
              sram[mem_ptr] <= prev_d;
              mem_ptr       <= mem_ptr + 6'd1;
              if (wr_bytes == 0) begin
                first_wr_cyc <= cyc;
                prev_wr_cyc  <= cyc;
              end else begin
                delta = cyc - prev_wr_cyc;
                if (delta < min_wr_delta) min_wr_delta <= delta;
                prev_wr_cyc <= cyc;
              end
              last_wr_cyc <= cyc;
              wr_bytes    <= wr_bytes + 1;
            end else begin
              proto_errs <= proto_errs + 1;
              $display("[8080 DATA WR ERR cyc=%0d] unexpected data write 0x%02h (cmd=0x%02h)",
                       cyc, prev_d, cur_cmd);
            end
          end
        end

        // --- RD# (BIO-10) Strobe Monitor ---
        if (prev_rd_n && !rd_n) begin
          rd_low_seen <= 1'b1;
          if (!a0) begin
            proto_errs <= proto_errs + 1;
            $display("[8080 RD A0 ERR cyc=%0d] RD#=0 while A0=0!", cyc);
          end
        end else if (!prev_rd_n && rd_n) begin
          // RD# rising edge: advance controller read pointer!
          rd_low_seen <= 1'b0;
          if (!prev_a0) begin
            proto_errs <= proto_errs + 1;
          end else if (cur_cmd == 8'h04) begin
            id_idx      <= id_idx + 1;
            id_rd_bytes <= id_rd_bytes + 1;
          end else if (cur_cmd == 8'h2E && !expect_addr) begin
            if (rd_bytes == 0) begin
              first_rd_cyc <= cyc;
              prev_rd_cyc  <= cyc;
            end else begin
              delta = cyc - prev_rd_cyc;
              if (delta < min_rd_delta) min_rd_delta <= delta;
              prev_rd_cyc <= cyc;
            end
            last_rd_cyc <= cyc;
            mem_ptr     <= mem_ptr + 6'd1;
            rd_bytes    <= rd_bytes + 1;
            if (rd_bytes == 31) begin
              hot_roi_active <= 1'b0; // All 32 readback bytes finished!
            end
          end else begin
            proto_errs <= proto_errs + 1;
            $display("[8080 RD PROTO ERR cyc=%0d] unexpected RD# (cmd=0x%02h)", cyc, cur_cmd);
          end
        end

        prev_wr_n <= wr_n;
        prev_rd_n <= rd_n;
        prev_a0   <= a0;
        prev_d    <= d_out;
      end
    end
  end

  reg [8*512-1:0] hex_path;
  integer i, sram_errs, wr_span, rd_span;
  reg [15:0] ref_crc16;
  reg [23:0] dut_dev_id;
  real       wr_mbps, rd_mbps;
  reg        passed;

  initial begin
    dev_id_rom[0] = 8'h54; // 'T'
    dev_id_rom[1] = 8'h56; // 'V'
    dev_id_rom[2] = 8'h5D; // ']' (Pass-5D!)

    // Expected 32 bytes written to sram[0x10..0x2F] (LE packing of tx_init_words[0..7])
    exp_data[ 0]=8'h01; exp_data[ 1]=8'h54; exp_data[ 2]=8'h56; exp_data[ 3]=8'h5D;
    exp_data[ 4]=8'hEF; exp_data[ 5]=8'hBE; exp_data[ 6]=8'hAD; exp_data[ 7]=8'hDE;
    exp_data[ 8]=8'hBE; exp_data[ 9]=8'hBA; exp_data[10]=8'hFE; exp_data[11]=8'hCA;
    exp_data[12]=8'h78; exp_data[13]=8'h56; exp_data[14]=8'h34; exp_data[15]=8'h12;
    exp_data[16]=8'hF0; exp_data[17]=8'hDE; exp_data[18]=8'hBC; exp_data[19]=8'h9A;
    exp_data[20]=8'hC3; exp_data[21]=8'h3C; exp_data[22]=8'h5A; exp_data[23]=8'hA5;
    exp_data[24]=8'h0F; exp_data[25]=8'hF0; exp_data[26]=8'hF0; exp_data[27]=8'h0F;
    exp_data[28]=8'h42; exp_data[29]=8'h08; exp_data[30]=8'hCE; exp_data[31]=8'h79;

    for (i = 0; i < 64; i = i + 1) sram[i] = 8'h00;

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
    repeat (16) @(posedge clk);

    sram_errs = 0;
    for (i = 0; i < 32; i = i + 1) begin
      if (sram[6'h10 + i] !== exp_data[i]) begin
        $display("[8080 SRAM ERR] addr=0x%02h got=0x%02h exp=0x%02h",
                 6'h10 + i, sram[6'h10 + i], exp_data[i]);
        sram_errs = sram_errs + 1;
      end
    end

    ref_crc16  = usb_crc16_ref(16, 32);
    dut_dev_id = {dut_id0, dut_id1, dut_id2};

    wr_span = (wr_bytes > 1) ? (last_wr_cyc - first_wr_cyc + min_wr_delta) : 1;
    rd_span = (rd_bytes > 1) ? (last_rd_cyc - first_rd_cyc + min_rd_delta) : 1;
    wr_mbps = (wr_bytes * 48.0) / wr_span;
    rd_mbps = (rd_bytes * 48.0) / rd_span;

    passed = got_aa && !got_fail && got_tel &&
             (cmd04_cnt == 1) && (cmd2c_cnt == 1) && (cmd2e_cnt == 1) &&
             (id_rd_bytes == 3) && (dut_dev_id == 24'h54565D) &&
             (wr_bytes == 32) && (rd_bytes == 32) &&
             (sram_errs == 0) && (dut_crc16 == ref_crc16) &&
             (mutex_errs == 0) && (cont_errs == 0) && (proto_errs == 0) &&
             (hot_flash_txns == 0) &&
             (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (passed) begin
      $display("RESULT T16_BUS8080_RW PASS clk_mhz=48.0 dev_id=0x%06x wr_bytes=%0d rd_bytes=%0d wr_mbps=%.2f rd_mbps=%.2f crc16=0x%04x mutex_errs=%0d cont_errs=%0d hot_flash_txns=%0d cyc=%0d",
               dut_dev_id, wr_bytes, rd_bytes, wr_mbps, rd_mbps, dut_crc16,
               mutex_errs, cont_errs, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T16_BUS8080_RW FAIL got_aa=%b fail=0x%02h tel=%b dev_id=0x%06x cmds=%0d/%0d/%0d id_rd=%0d wr=%0d rd=%0d sram_errs=%0d crc=0x%04x/0x%04x mutex=%0d cont=%0d proto=%0d hot_flash=%0d cyc=%0d",
               got_aa, fail_code, got_tel, dut_dev_id, cmd04_cnt, cmd2c_cnt, cmd2e_cnt,
               id_rd_bytes, wr_bytes, rd_bytes, sram_errs, dut_crc16, ref_crc16,
               mutex_errs, cont_errs, proto_errs, hot_flash_txns, cyc);
    end
    $finish;
  end
endmodule
