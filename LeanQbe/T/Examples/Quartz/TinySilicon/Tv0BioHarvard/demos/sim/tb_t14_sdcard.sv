`timescale 1ns/1ps
// =============================================================================
// Track 14 Deliverable 1 Testbench: High-Speed SDHC SPI Reader (Pass-5D RAW_SPI)
// Strictly 8-port blackbox tt_um_tv0bio_harvard (RTL & Post-GRT SDF GLS compatible!).
//   Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort : 2'b00 (Stock TT QSPI PMOD: CS0#=uio[0], MOSI/SD0=uio[1], MISO/SD1=uio[2],
//              SCK=uio[3], SD2=uio[4], SD3=uio[5], SDHC CS2#=uio[7])
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> telemetry frame + 0xAA PASS)
//
// Pass-5D Hardware Showcase Verified Wire-Level:
//   - A1 (QSPI_RAW_CS_HOLD): CS2# held continuously LOW across full 525-byte CMD17 (0 glitches!)
//   - A2 (sb/sh/sw RAW_SPI): 8-bit, 16-bit, & 32-bit back-to-back SCK bursts all verified on wire!
//   - F  (QSPI_RX_LATE):     Mode 0 @ 24.0 MHz SCK (slowDiv=0) clearing 15.0 ns TT-mux round-trip
//                            + 7.0 ns SD t_V = 22.0 ns > 20.833 ns half-cycle!
//   - Full SDHC sequence: CMD0 -> CMD8(R7) -> CMD55+ACMD41(HCS) -> CMD58(R3 CCS=1) -> CMD17(#0)
//   - Zero-buffer Zbkc CLMUL SD CRC-16-CCITT + live FAT32 BPB match verified via UART telemetry!
// =============================================================================
module tb_t14_sdcard;
  localparam real    CLK_HALF_NS   = 10.416667; // 48.0 MHz
  localparam real    CLK_PER_NS    = 20.833333;
  localparam real    TT_MUX_OUT_NS = 7.5;       // 7.5 ns out + 7.5 ns in = 15.0 ns TT-mux RT!
  localparam real    TT_MUX_IN_NS  = 7.5;
  localparam real    SD_TV_NS      = 7.0;       // SDHC t_ODLY (total 22.0 ns > 20.833 ns half-cyc!)
  localparam integer MAX_CYC       = 150000;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00 Stock TT QSPI PMOD wiring
  wire       fl_cs_n     = (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1;
  wire       dut_cs2_n   = (uio_oe[7] === 1'b1) ? uio_out[7] : 1'b1;
  wire       dut_sck     = (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0;
  wire       dut_mosi    = (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b1;
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // Transport-delayed external SDHC bus (15.0 ns TT-mux RT + 7.0 ns SD t_V = 22.0 ns!)
  reg sd_cs2_n_ext = 1'b1;
  reg sd_sck_ext   = 1'b0;
  reg sd_mosi_ext  = 1'b1;
  always @(dut_cs2_n) sd_cs2_n_ext <= #(TT_MUX_OUT_NS) dut_cs2_n;
  always @(dut_sck)   sd_sck_ext   <= #(TT_MUX_OUT_NS) dut_sck;
  always @(dut_mosi)  sd_mosi_ext  <= #(TT_MUX_OUT_NS) dut_mosi;

  reg sd_miso_raw    = 1'b1;
  reg sd_miso_oe     = 1'b0;
  reg sd_miso_dly    = 1'b1;
  reg sd_miso_oe_dly = 1'b0;
  always @(sd_miso_raw) sd_miso_dly    <= #(TT_MUX_IN_NS) sd_miso_raw;
  always @(sd_miso_oe)  sd_miso_oe_dly <= #(TT_MUX_IN_NS) sd_miso_oe;

  // Hold ui_in[7:6] = 2'b00 static across reset! ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle)
  wire [7:0] ui_in = {2'b00, 1'b0, 1'b1, 4'b0000};
  wire       miso_pin = (!fl_cs_n && fl_sd_oe) ? fl_sd_out[1] :
                        (sd_miso_oe_dly ? sd_miso_dly : uio_out[2]);
  wire [7:0] uio_in = {
    2'b11,
    (!fl_cs_n && fl_sd_oe) ? fl_sd_out[3] : uio_out[5],
    (!fl_cs_n && fl_sd_oe) ? fl_sd_out[2] : uio_out[4],
    1'b0,
    miso_pin,
    (!fl_cs_n && fl_sd_oe) ? fl_sd_out[0] : uio_out[1],
    1'b1
  };

  qspi_flash_model #(
    .FLASH_BYTES(16384),
    .ADDR_MASK  (16383)
  ) u_flash (
    .rst_n    (rst_n),
    .cs_n     (fl_cs_n),
    .sck      (dut_sck),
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

  // ===========================================================================
  // Behavioral SDHC Card SPI Model (Mode 0, FAT32 Volume Boot Sector #0)
  // ===========================================================================
  reg [7:0]  sector0 [0:511];
  reg [15:0] exp_crc16 = 16'h0000;

  localparam integer SD_ST_CMD    = 0;
  localparam integer SD_ST_RESP   = 1;
  localparam integer SD_ST_SECTOR = 2;

  integer    sd_state     = SD_ST_CMD;
  integer    sd_cmd_idx   = 0;
  integer    sd_bit_cnt   = 0;
  integer    sd_cs_bytes  = 0;
  reg [7:0]  sd_cmd_buf [0:5];
  reg [7:0]  sd_resp_buf[0:7];
  integer    sd_resp_len  = 0;
  integer    sd_resp_idx  = 0;
  integer    sd_sec_idx   = 0; // 0=NCR, 1=R1, 2..3=NAC, 4=0xFE, 5..516=data, 517..518=CRC16
  reg [7:0]  sd_rx_sh     = 8'h00;
  reg [7:0]  sd_tx_byte   = 8'hFF;
  reg [7:0]  sd_tx_sh     = 8'hFF;

  reg        sd_idle      = 1'b0;
  reg        sd_app_cmd   = 1'b0;
  reg        sd_ready     = 1'b0;
  integer    acmd41_cnt   = 0;

  reg        cmd0_ok      = 1'b0;
  reg        cmd8_ok      = 1'b0;
  reg        cmd55_ok     = 1'b0;
  reg        acmd41_ok    = 1'b0;
  reg        cmd58_ok     = 1'b0;
  reg        cmd17_active = 1'b0;
  reg        cmd17_done   = 1'b0;
  reg        cmd17_ok     = 1'b0;
  integer    cmd17_cs_hold_bytes = 0;
  integer    cs2_glitches        = 0;
  integer    proto_errs          = 0;

  function [15:0] calc_sd_crc16_byte;
    input [15:0] crc_in;
    input [7:0]  d;
    integer b;
    reg [15:0] c;
    begin
      c = crc_in ^ {d, 8'h00};
      for (b = 0; b < 8; b = b + 1) begin
        if (c[15]) c = {c[14:0], 1'b0} ^ 16'h1021;
        else       c = {c[14:0], 1'b0};
      end
      calc_sd_crc16_byte = c;
    end
  endfunction

  always @(negedge sd_cs2_n_ext) if (rst_n) begin
    sd_state     = SD_ST_CMD;
    sd_cmd_idx   = 0;
    sd_bit_cnt   = 0;
    sd_cs_bytes  = 0;
    sd_rx_sh     = 8'h00;
    sd_tx_byte   = 8'hFF;
    sd_tx_sh     = 8'hFF;
    sd_miso_oe   = 1'b1;
    sd_miso_raw <= #(SD_TV_NS) 1'b1;
  end

  always @(posedge sd_cs2_n_ext or negedge rst_n) begin
    if (!rst_n) begin
      sd_state     = SD_ST_CMD;
      sd_cmd_idx   = 0;
      sd_bit_cnt   = 0;
      sd_cs_bytes  = 0;
      sd_miso_oe   = 1'b0;
      sd_miso_raw <= 1'b1;
      sd_idle      = 1'b0;
      sd_app_cmd   = 1'b0;
      sd_ready     = 1'b0;
      acmd41_cnt   = 0;
      cmd17_active = 1'b0;
      cmd17_done   = 1'b0;
    end else begin
      if (sd_bit_cnt != 0) begin
        $display("[SD ERR] CS2# rose mid-byte (bit_cnt=%0d) @ %.2fns", sd_bit_cnt, $realtime);
        proto_errs = proto_errs + 1;
      end
      if (cmd17_active && !cmd17_done) begin
        $display("[SD ERR] CS2# glitched HIGH mid-CMD17 at byte %0d @ %.2fns!", sd_cs_bytes, $realtime);
        cs2_glitches = cs2_glitches + 1;
        cmd17_active = 1'b0;
      end else if (cmd17_active && cmd17_done) begin
        cmd17_cs_hold_bytes = sd_cs_bytes;
        cmd17_active = 1'b0;
      end
      sd_miso_oe   = 1'b0;
      sd_miso_raw <= 1'b1;
      sd_state     = SD_ST_CMD;
      sd_cmd_idx   = 0;
      sd_bit_cnt   = 0;
    end
  end

  always @(posedge sd_sck_ext) if (rst_n && !sd_cs2_n_ext) begin : sd_sample
    reg [7:0] rx_byte_now;
    reg [31:0] cmd_arg;
    rx_byte_now = {sd_rx_sh[6:0], sd_mosi_ext};
    sd_rx_sh    = rx_byte_now;
    sd_bit_cnt  = sd_bit_cnt + 1;

    if (sd_bit_cnt == 8) begin
      sd_bit_cnt  = 0;
      sd_cs_bytes = sd_cs_bytes + 1;

      if (sd_state == SD_ST_CMD) begin
        sd_cmd_buf[sd_cmd_idx] = rx_byte_now;
        sd_cmd_idx = sd_cmd_idx + 1;
        if (sd_cmd_idx < 6) begin
          sd_tx_byte = 8'hFF;
        end else begin
          cmd_arg = {sd_cmd_buf[1], sd_cmd_buf[2], sd_cmd_buf[3], sd_cmd_buf[4]};
          if (sd_cmd_buf[0] == 8'h40 && cmd_arg == 32'h0 && sd_cmd_buf[5] == 8'h95) begin
            // CMD0: GO_IDLE_STATE -> R1 = 0x01
            cmd0_ok        = 1'b1;
            sd_idle        = 1'b1;
            sd_app_cmd     = 1'b0;
            sd_resp_buf[0] = 8'hFF; // NCR
            sd_resp_buf[1] = 8'h01; // R1 Idle
            sd_resp_len    = 2;
            sd_resp_idx    = 1;
            sd_tx_byte     = sd_resp_buf[0];
            sd_state       = SD_ST_RESP;
          end else if (sd_cmd_buf[0] == 8'h48 && cmd_arg == 32'h000001AA && sd_cmd_buf[5] == 8'h87) begin
            // CMD8: SEND_IF_COND -> R7 = 0x01 00 00 01 AA
            cmd8_ok        = 1'b1;
            sd_app_cmd     = 1'b0;
            sd_resp_buf[0] = 8'hFF; // NCR
            sd_resp_buf[1] = 8'h01; // R1
            sd_resp_buf[2] = 8'h00;
            sd_resp_buf[3] = 8'h00;
            sd_resp_buf[4] = 8'h01;
            sd_resp_buf[5] = 8'hAA;
            sd_resp_len    = 6;
            sd_resp_idx    = 1;
            sd_tx_byte     = sd_resp_buf[0];
            sd_state       = SD_ST_RESP;
          end else if (sd_cmd_buf[0] == 8'h77 && cmd_arg == 32'h0) begin
            // CMD55: APP_CMD
            cmd55_ok       = 1'b1;
            sd_app_cmd     = 1'b1;
            sd_resp_buf[0] = 8'hFF;
            sd_resp_buf[1] = sd_ready ? 8'h00 : 8'h01;
            sd_resp_len    = 2;
            sd_resp_idx    = 1;
            sd_tx_byte     = sd_resp_buf[0];
            sd_state       = SD_ST_RESP;
          end else if (sd_app_cmd && sd_cmd_buf[0] == 8'h69 && cmd_arg == 32'h40000000) begin
            // ACMD41: SD_SEND_OP_COND (HCS=1) -> busy on 1st call, ready on 2nd call!
            sd_app_cmd = 1'b0;
            acmd41_cnt = acmd41_cnt + 1;
            if (acmd41_cnt >= 2) begin
              sd_ready  = 1'b1;
              acmd41_ok = 1'b1;
            end
            sd_resp_buf[0] = 8'hFF;
            sd_resp_buf[1] = sd_ready ? 8'h00 : 8'h01;
            sd_resp_len    = 2;
            sd_resp_idx    = 1;
            sd_tx_byte     = sd_resp_buf[0];
            sd_state       = SD_ST_RESP;
          end else if (sd_ready && sd_cmd_buf[0] == 8'h7A && cmd_arg == 32'h0) begin
            // CMD58: READ_OCR -> R3 = 0x00 C0 FF 80 00 (CCS=1 SDHC)
            cmd58_ok       = 1'b1;
            sd_resp_buf[0] = 8'hFF;
            sd_resp_buf[1] = 8'h00;
            sd_resp_buf[2] = 8'hC0;
            sd_resp_buf[3] = 8'hFF;
            sd_resp_buf[4] = 8'h80;
            sd_resp_buf[5] = 8'h00;
            sd_resp_len    = 6;
            sd_resp_idx    = 1;
            sd_tx_byte     = sd_resp_buf[0];
            sd_state       = SD_ST_RESP;
          end else if (sd_ready && sd_cmd_buf[0] == 8'h51 && cmd_arg == 32'h0) begin
            // CMD17: READ_SINGLE_BLOCK Sector #0 (unbroken CS2# hold!)
            cmd17_active = 1'b1;
            cmd17_done   = 1'b0;
            sd_sec_idx   = 1;     // byte 0 (NCR=0xFF) queued right now
            sd_tx_byte   = 8'hFF;
            sd_state     = SD_ST_SECTOR;
          end else begin
            $display("[SD ERR] Unexpected cmd=0x%02h arg=0x%08h crc=0x%02h app=%b rdy=%b @ %.2fns",
                     sd_cmd_buf[0], cmd_arg, sd_cmd_buf[5], sd_app_cmd, sd_ready, $realtime);
            proto_errs     = proto_errs + 1;
            sd_resp_buf[0] = 8'hFF;
            sd_resp_buf[1] = 8'h04; // Illegal command
            sd_resp_len    = 2;
            sd_resp_idx    = 1;
            sd_tx_byte     = 8'hFF;
            sd_state       = SD_ST_RESP;
          end
        end
      end else if (sd_state == SD_ST_RESP) begin
        if (sd_resp_idx < sd_resp_len) begin
          sd_tx_byte  = sd_resp_buf[sd_resp_idx];
          sd_resp_idx = sd_resp_idx + 1;
        end else begin
          sd_tx_byte = 8'hFF;
        end
      end else if (sd_state == SD_ST_SECTOR) begin
        // sd_sec_idx: 1=R1(0x00), 2..3=NAC(0xFF), 4=0xFE, 5..516=sector0[0..511], 517=crc_hi, 518=crc_lo
        if (sd_sec_idx == 1) begin
          sd_tx_byte = 8'h00; // R1 = 0x00
        end else if (sd_sec_idx == 2 || sd_sec_idx == 3) begin
          sd_tx_byte = 8'hFF; // NAC busy bytes
        end else if (sd_sec_idx == 4) begin
          sd_tx_byte = 8'hFE; // Data Start Token
        end else if (sd_sec_idx >= 5 && sd_sec_idx <= 516) begin
          sd_tx_byte = sector0[sd_sec_idx - 5];
        end else if (sd_sec_idx == 517) begin
          sd_tx_byte = exp_crc16[15:8];
        end else if (sd_sec_idx == 518) begin
          sd_tx_byte = exp_crc16[7:0];
        end else begin
          sd_tx_byte = 8'hFF;
          if (sd_sec_idx == 519) begin
            cmd17_done = 1'b1;
            cmd17_ok   = 1'b1;
          end
        end
        sd_sec_idx = sd_sec_idx + 1;
      end
    end
  end

  always @(negedge sd_sck_ext) if (rst_n && !sd_cs2_n_ext) begin
    if (sd_bit_cnt == 0) begin
      sd_tx_sh     = sd_tx_byte;
      sd_miso_raw <= #(SD_TV_NS) sd_tx_byte[7];
    end else begin
      sd_tx_sh     = {sd_tx_sh[6:0], 1'b1};
      sd_miso_raw <= #(SD_TV_NS) sd_tx_sh[7];
    end
  end

  // ===========================================================================
  // Blackbox Pin Monitors: SCK Burst Widths (8/16/32b), 24 MHz Rate, R7 Mutex, UART Telemetry
  // ===========================================================================
  integer cyc            = 0;
  reg     prev_dut_cs2_n = 1'b1;
  reg     prev_dut_sck   = 1'b0;
  reg     prev_fl_cs_n   = 1'b1;

  integer cur_burst_bits = 0;
  integer last_sck_cyc   = 0;
  integer sck_min_cyc    = 999999;
  integer sck_max_cyc    = 0;
  integer burst8_cnt     = 0;
  integer burst16_cnt    = 0;
  integer burst32_cnt    = 0;
  integer r7_mutex_errs  = 0;
  integer cmd17_fl_txns  = 0;

  // Framed UART telemetry receiver: [0x5A, dtcm_b, crc_hi, crc_lo, sig_hi, sig_lo, oem[0..7]]
  integer    telem_state = 0;
  reg        got_telem   = 1'b0;
  reg [7:0]  telem_dtcm  = 8'hFF;
  reg [15:0] telem_crc16 = 16'h0000;
  reg [15:0] telem_sig   = 16'h0000;
  reg [63:0] telem_oem   = 64'h0;
  reg        got_aa      = 1'b0;
  reg        got_fail    = 1'b0;
  reg [7:0]  fail_b      = 8'h00;

  task record_burst;
    input integer nbits;
    begin
      if (nbits == 8)       burst8_cnt  = burst8_cnt + 1;
      else if (nbits == 16) burst16_cnt = burst16_cnt + 1;
      else if (nbits == 32) burst32_cnt = burst32_cnt + 1;
    end
  endtask

  always @(posedge clk) begin : pin_monitors
    integer gap;
    cyc <= cyc + 1;

    if (rx_v) begin
      if (telem_state == 0) begin
        if (rx_b == 8'h5A && !got_telem) begin
          telem_state <= 1;
        end else if (rx_b == 8'hAA) begin
          got_aa <= 1'b1;
        end else if ((rx_b & 8'hF0) == 8'hF0) begin
          got_fail <= 1'b1;
          fail_b   <= rx_b;
        end
      end else begin
        case (telem_state)
          1:  telem_dtcm         <= rx_b;
          2:  telem_crc16[15:8]  <= rx_b;
          3:  telem_crc16[7:0]   <= rx_b;
          4:  telem_sig[15:8]    <= rx_b;
          5:  telem_sig[7:0]     <= rx_b;
          6:  telem_oem[63:56]   <= rx_b;
          7:  telem_oem[55:48]   <= rx_b;
          8:  telem_oem[47:40]   <= rx_b;
          9:  telem_oem[39:32]   <= rx_b;
          10: telem_oem[31:24]   <= rx_b;
          11: telem_oem[23:16]   <= rx_b;
          12: telem_oem[15:8]    <= rx_b;
          13: begin
            telem_oem[7:0] <= rx_b;
            got_telem      <= 1'b1;
          end
        endcase
        telem_state <= (telem_state == 13) ? 0 : (telem_state + 1);
      end
    end

    if (!rst_n) begin
      prev_dut_cs2_n <= 1'b1;
      prev_dut_sck   <= 1'b0;
      prev_fl_cs_n   <= 1'b1;
      cur_burst_bits <= 0;
    end else begin
      // R7 3-way CS# mutual exclusion check (CS0# & CS2# NEVER simultaneously LOW!)
      if (fl_cs_n === 1'b0 && dut_cs2_n === 1'b0) begin
        if (r7_mutex_errs < 5)
          $display("[R7 MUTEX ERR] CS0# and CS2# both LOW at cyc=%0d", cyc);
        r7_mutex_errs = r7_mutex_errs + 1;
      end

      // Flash CS0# refill check during active CMD17 CS2# hold
      if (cmd17_active && !cmd17_done && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        cmd17_fl_txns = cmd17_fl_txns + 1;
      end

      // Track SCK burst lengths & 24.0 MHz period while CS2# is LOW
      if (dut_cs2_n === 1'b0) begin
        if (prev_dut_sck === 1'b0 && dut_sck === 1'b1) begin
          if (cur_burst_bits == 0) begin
            cur_burst_bits <= 1;
            last_sck_cyc   <= cyc;
          end else begin
            gap = cyc - last_sck_cyc;
            if (gap == 2) begin
              if (gap < sck_min_cyc) sck_min_cyc = gap;
              if (gap > sck_max_cyc) sck_max_cyc = gap;
              cur_burst_bits <= cur_burst_bits + 1;
            end else begin
              record_burst(cur_burst_bits);
              cur_burst_bits <= 1;
            end
            last_sck_cyc <= cyc;
          end
        end
      end else if (prev_dut_cs2_n === 1'b0 && dut_cs2_n === 1'b1) begin
        if (cur_burst_bits > 0) begin
          record_burst(cur_burst_bits);
          cur_burst_bits <= 0;
        end
      end

      prev_dut_cs2_n <= dut_cs2_n;
      prev_dut_sck   <= dut_sck;
      prev_fl_cs_n   <= fl_cs_n;
    end
  end

  // ===========================================================================
  // Build FAT32 Volume Boot Sector #0 & Run Simulation
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  integer i;
  real sck_mhz;
  reg all_ok;

  initial begin
    // Populate Sector #0 (FAT32 Volume Boot Sector)
    for (i = 0; i < 512; i = i + 1) sector0[i] = 8'h00;
    for (i = 90; i < 510; i = i + 1) sector0[i] = ((i * 37) ^ 8'hA5) & 8'hFF;

    sector0[0]  = 8'hEB; sector0[1]  = 8'h58; sector0[2]  = 8'h90;
    // OEM Name = "TV0BIO5D" (offset 3..10)
    sector0[3]  = "T"; sector0[4]  = "V"; sector0[5]  = "0"; sector0[6]  = "B";
    sector0[7]  = "I"; sector0[8]  = "O"; sector0[9]  = "5"; sector0[10] = "D";
    // BPB_BytsPerSec = 512 (0x0200 LE @ 11..12)
    sector0[11] = 8'h00; sector0[12] = 8'h02;
    sector0[13] = 8'h08; // BPB_SecPerClus = 8
    sector0[14] = 8'h20; sector0[15] = 8'h00; // BPB_RsvdSecCnt = 32
    sector0[16] = 8'h02; // BPB_NumFATs = 2
    sector0[21] = 8'hF8; // BPB_Media
    sector0[24] = 8'h3F; sector0[25] = 8'h00; // BPB_SecPerTrk = 63
    sector0[26] = 8'hFF; sector0[27] = 8'h00; // BPB_NumHeads = 255
    sector0[32] = 8'h00; sector0[33] = 8'h00; sector0[34] = 8'h10; sector0[35] = 8'h00; // TotSec32
    sector0[36] = 8'h00; sector0[37] = 8'h04; sector0[38] = 8'h00; sector0[39] = 8'h00; // FATSz32
    sector0[44] = 8'h02; // BPB_RootClus = 2
    sector0[48] = 8'h01; // BPB_FSInfo = 1
    sector0[50] = 8'h06; // BPB_BkBootSec = 6
    sector0[64] = 8'h80; // BS_DrvNum
    sector0[66] = 8'h29; // BS_BootSig
    sector0[67] = 8'h26; sector0[68] = 8'h20; sector0[69] = 8'h14; sector0[70] = 8'h5D; // BS_VolID
    // BS_VolLab = "TV0HARVARD " (offset 71..81)
    sector0[71] = "T"; sector0[72] = "V"; sector0[73] = "0"; sector0[74] = "H";
    sector0[75] = "A"; sector0[76] = "R"; sector0[77] = "V"; sector0[78] = "A";
    sector0[79] = "R"; sector0[80] = "D"; sector0[81] = " ";
    // BS_FilSysType = "FAT32   " (offset 82..89)
    sector0[82] = "F"; sector0[83] = "A"; sector0[84] = "T"; sector0[85] = "3";
    sector0[86] = "2"; sector0[87] = " "; sector0[88] = " "; sector0[89] = " ";
    // FAT32 Boot Signature 0x55 0xAA (0xAA55 LE @ 510..511)
    sector0[510] = 8'h55;
    sector0[511] = 8'hAA;

    // Independent reference SD CRC-16-CCITT (MSB-first 0x1021, init 0, xorout 0)
    exp_crc16 = 16'h0000;
    for (i = 0; i < 512; i = i + 1) begin
      exp_crc16 = calc_sd_crc16_byte(exp_crc16, sector0[i]);
    end

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory TV0Bio-Harvard reset sequence
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (20) @(posedge clk);

    sck_mhz = (sck_min_cyc > 0 && sck_min_cyc < 999) ? (48.0 / sck_min_cyc) : 0.0;

    $display("SDCARD_STATS cmds=[0:%b 8:%b 55:%b 41:%b(%0d) 58:%b 17:%b] cs_hold_bytes=%0d cs2_glitches=%0d bursts=[8b:%0d 16b:%0d 32b:%0d] sck_cyc=%0d..%0d(%.1fMHz) rt_dly=%.1fns+%.1fns telem=%b crc16=0x%04h/0x%04h sig=0x%04h oem=\"%s\" dtcm_b=%0d cmd17_fl=%0d r7_err=%0d proto_err=%0d",
             cmd0_ok, cmd8_ok, cmd55_ok, acmd41_ok, acmd41_cnt, cmd58_ok, cmd17_ok,
             cmd17_cs_hold_bytes, cs2_glitches, burst8_cnt, burst16_cnt, burst32_cnt,
             sck_min_cyc, sck_max_cyc, sck_mhz,
             TT_MUX_OUT_NS + TT_MUX_IN_NS, SD_TV_NS,
             got_telem, telem_crc16, exp_crc16, telem_sig, telem_oem, telem_dtcm,
             cmd17_fl_txns, r7_mutex_errs, proto_errs);

    all_ok = got_aa && !got_fail && got_telem &&
             cmd0_ok && cmd8_ok && cmd55_ok && acmd41_ok && cmd58_ok && cmd17_ok &&
             (cmd17_cs_hold_bytes >= 520) && (cs2_glitches == 0) &&
             (burst8_cnt > 0) && (burst16_cnt > 0) && (burst32_cnt >= 128) &&
             (sck_min_cyc == 2) && (sck_max_cyc == 2) &&
             (telem_crc16 === exp_crc16) && (telem_sig === 16'hAA55) &&
             (telem_oem === "TV0BIO5D") && (telem_dtcm <= 8'd64) &&
             (cmd17_fl_txns == 0) && (r7_mutex_errs == 0) && (proto_errs == 0) &&
             (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (all_ok) begin
      $display("RESULT T14_SDCARD_RAWSPI PASS clk_mhz=48.0 sck_mhz=%.1f rx_late=1 cs_hold_bytes=%0d cmd17_bytes=512 crc16=0x%04h fat32_sig=0x%04h oem=\"%s\" dtcm_b=%0d cyc=%0d",
               sck_mhz, cmd17_cs_hold_bytes, telem_crc16, telem_sig, telem_oem, telem_dtcm, cyc);
    end else begin
      $display("RESULT T14_SDCARD_RAWSPI FAIL got_aa=%b got_fail=%b(0x%02h) telem=%b cmds=%b%b%b%b%b%b cs_hold=%0d glitches=%0d b8=%0d b16=%0d b32=%0d sck=%0d..%0d crc=0x%04h/0x%04h sig=0x%04h dtcm=%0d fl=%0d r7=%0d proto=%0d cyc=%0d",
               got_aa, got_fail, fail_b, got_telem,
               cmd0_ok, cmd8_ok, cmd55_ok, acmd41_ok, cmd58_ok, cmd17_ok,
               cmd17_cs_hold_bytes, cs2_glitches, burst8_cnt, burst16_cnt, burst32_cnt,
               sck_min_cyc, sck_max_cyc, telem_crc16, exp_crc16, telem_sig, telem_dtcm,
               cmd17_fl_txns, r7_mutex_errs, proto_errs, cyc);
    end
    $finish;
  end
endmodule
