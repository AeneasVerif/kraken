`timescale 1ns/1ps
// =============================================================================
// Track 1 Demo 3 TB: Pure-Firmware Open-Drain SW I2C Master + SW I2C Slave
//                    with LIVE CLOCK-STRETCHING in BOTH Directions! @ 48.0 MHz
//   Part A: Verilog 0x50 EEPROM Slave with live 150-cycle SCL clock-stretching
//           on multiple bytes; verifies Write 4B @ reg 0x04 + Repeated START +
//           Read 4B + slave_stretch_events >= 2 + master_waited_cleanly!
//   Part B: After UART 0x52, External Verilog I2C Master writes [0xA5, 0x3C]
//           to DUT Slave @ 0x42, verifies DUT actively pulls SCL LOW to stretch
//           (dut_stretch_events >= 2), issues Repeated START + Read (0x43),
//           and verifies exact readback [0x5A, 0xC3] + 0 mid-phase Flash misses!
// =============================================================================
module tb_t1_sw_i2c;
  reg clk = 1'b0, rst_n = 1'b1, ena = 1'b1;
  always #10.416667 clk = ~clk; // 48.0 MHz (off 50/62.5/75 MHz PDN notches)

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10 (1-bit SPI Flash)
  wire fl_cs_n     = uo_out[0];
  wire fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  // Open-drain wired-AND I2C bus with pull-ups
  reg  part_b_active   = 1'b0;
  reg  ee_scl_low      = 1'b0;
  reg  ee_sda_low      = 1'b0;
  reg  xm_scl_low      = 1'b0;
  reg  xm_sda_low      = 1'b0;
  reg  smbus_clamp_scl = 1'b0;

  wire tb_scl_low  = part_b_active ? xm_scl_low : (ee_scl_low | smbus_clamp_scl);
  wire tb_sda_low  = part_b_active ? xm_sda_low : ee_sda_low;
  wire dut_scl_low = uio_oe[0] & ~uio_out[0];
  wire dut_sda_low = uio_oe[1] & ~uio_out[1];

  wire scl_bus = ~(dut_scl_low | tb_scl_low);
  wire sda_bus = ~(dut_sda_low | tb_sda_low);

  // ui_in[1] = SCL_BUS (so DUT can use QWAIT_UI_RISE 0xB for clock-stretch release!)
  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 2'b00, scl_bus, fl_sd_out[1]};
  wire [7:0] uio_in = {6'b111111, sda_bus, scl_bus};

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

  // HW UART TX monitor (uo_out[4], baudDiv=8)
  wire       hw_rx_v;
  wire [7:0] hw_rx_b;
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(hw_rx_v), .rx_byte(hw_rx_b)
  );

  integer cyc = 0;
  reg got_51 = 0, got_53 = 0, got_52 = 0, got_aa = 0, got_fail = 0;
  reg [7:0] fail_code = 0;
  reg smbus_to_ok     = 1'b0;
  integer push_pull_violations = 0;
  reg     prev_fl_cs_n         = 1'b1;
  reg     part_b_txn_active    = 1'b0;
  integer mid_phase_flash_misses = 0;

  // ===========================================================================
  // PART A: Verilog 0x50 EEPROM Slave with Live 150-Cycle Clock-Stretching!
  // ===========================================================================
  localparam [2:0]
    EE_IDLE     = 3'd0,
    EE_ADDR     = 3'd1,
    EE_ADDR_ACK = 3'd2,
    EE_REG_PTR  = 3'd3,
    EE_WR_DATA  = 3'd4,
    EE_WR_ACK   = 3'd5,
    EE_RD_DATA  = 3'd6,
    EE_RD_ACK   = 3'd7;

  reg [2:0] ee_state = EE_IDLE;
  reg [7:0] ee_mem [0:15];
  reg [7:0] ee_ptr   = 8'h00;
  reg [7:0] ee_sh    = 8'h00;
  integer   ee_bit   = 0;
  reg       ee_rw    = 1'b0;
  reg       ee_is_reg = 1'b0;
  integer   ee_wr_cnt = 0;
  integer   ee_rd_cnt = 0;
  integer   ee_stretch_cnt = 0;
  reg       ee_master_released = 1'b0;
  reg       ee_master_waited_cleanly = 1'b1;
  integer   slave_stretch_events = 0;
  integer   repeated_start_count = 0;
  reg       ee_in_txn = 1'b0;

  reg prev_scl = 1'b1, prev_sda = 1'b1;
  reg prev_dut_sda_low = 1'b0;

  integer init_i;
  initial begin
    for (init_i = 0; init_i < 16; init_i = init_i + 1) ee_mem[init_i] = 8'h00;
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (!rst_n) begin
      prev_scl     <= 1'b1;
      prev_sda     <= 1'b1;
      prev_fl_cs_n <= 1'b1;
      ee_state     <= EE_IDLE;
      ee_scl_low   <= 1'b0;
      ee_sda_low   <= 1'b0;
      ee_stretch_cnt <= 0;
      ee_in_txn    <= 1'b0;
    end else begin
      // Assert 0 Flash CS0# refills during active I2C transactions (Part A & Part B)!
      if ((ee_in_txn || part_b_txn_active) && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        $display("ERROR [T1_SW_I2C cyc=%0d]: Mid-phase Flash CS0# refill during active I2C txn!", cyc);
        mid_phase_flash_misses <= mid_phase_flash_misses + 1;
      end
      prev_fl_cs_n <= fl_cs_n;

      // Strict open-drain invariant check on DUT (never push-pull HIGH!)
      if ((uio_oe[0] && uio_out[0]) || (uio_oe[1] && uio_out[1])) begin
        $display("ERROR [cyc=%0d]: DUT push-pull violation! uio_oe=0x%02h uio_out=0x%02h", cyc, uio_oe, uio_out);
        push_pull_violations <= push_pull_violations + 1;
      end

      // HW UART monitor
      if (hw_rx_v) begin
        $display("[T1_SW_I2C cyc=%0d] HW_UART=0x%02h", cyc, hw_rx_b);
        if (hw_rx_b == 8'h51) got_51 <= 1'b1;
        else if (hw_rx_b == 8'h53) begin
          got_53 <= 1'b1;
          if (smbus_clamp_scl && !dut_scl_low && !dut_sda_low) begin
            smbus_to_ok <= 1'b1;
            $display("[T1_SW_I2C cyc=%0d] PartA2 SMBus Stuck-LOW SCL Timeout Escape PASS (bus released while clamped!)", cyc);
          end
        end
        else if (hw_rx_b == 8'h52) got_52 <= 1'b1;
        else if (hw_rx_b == 8'hAA) got_aa <= 1'b1;
        else if ((hw_rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= hw_rx_b;
        end
      end

      // -----------------------------------------------------------------------
      // Part A EEPROM Slave FSM (active while !part_b_active)
      // -----------------------------------------------------------------------
      if (!part_b_active) begin
        // Live Slave Clock-Stretching timer
        if (ee_stretch_cnt > 0) begin
          ee_scl_low <= 1'b1;
          // Track when Master releases SCL and verify Master waits cleanly!
          if (!dut_scl_low) begin
            if (!ee_master_released) begin
              ee_master_released <= 1'b1;
              prev_dut_sda_low   <= dut_sda_low;
            end else begin
              // Master already released SCL; verify it doesn't corrupt SDA during stretch
              if (dut_sda_low !== prev_dut_sda_low) begin
                $display("ERROR [cyc=%0d]: Master changed SDA while Slave was clock-stretching!", cyc);
                ee_master_waited_cleanly <= 1'b0;
              end
            end
          end else if (ee_master_released) begin
            $display("ERROR [cyc=%0d]: Master re-pulled SCL LOW prematurely during Slave stretch!", cyc);
            ee_master_waited_cleanly <= 1'b0;
          end

          if (ee_stretch_cnt == 1) begin
            ee_scl_low <= 1'b0;
            if (ee_master_released) begin
              slave_stretch_events <= slave_stretch_events + 1;
              $display("[T1_SW_I2C cyc=%0d] PartA Slave clock-stretch #%0d released (Master waited cleanly!)",
                       cyc, slave_stretch_events + 1);
            end
            ee_master_released <= 1'b0;
          end
          ee_stretch_cnt <= ee_stretch_cnt - 1;
        end else begin
          // Detect START / Repeated START (SDA 1->0 while SCL==1)
          if (scl_bus === 1'b1 && prev_scl === 1'b1 && prev_sda === 1'b1 && sda_bus === 1'b0) begin
            if (ee_in_txn) begin
              repeated_start_count <= repeated_start_count + 1;
              $display("[T1_SW_I2C cyc=%0d] PartA Detected REPEATED START!", cyc);
            end
            ee_in_txn  <= 1'b1;
            ee_state   <= EE_ADDR;
            ee_bit     <= 0;
            ee_sh      <= 8'h00;
            ee_sda_low <= 1'b0;
          end
          // Detect STOP (SDA 0->1 while SCL==1)
          else if (scl_bus === 1'b1 && prev_scl === 1'b1 && prev_sda === 1'b0 && sda_bus === 1'b1) begin
            ee_in_txn  <= 1'b0;
            ee_state   <= EE_IDLE;
            ee_sda_low <= 1'b0;
          end
          // SCL rising edge: sample SDA from Master
          else if (prev_scl === 1'b0 && scl_bus === 1'b1) begin
            case (ee_state)
              EE_ADDR, EE_REG_PTR, EE_WR_DATA: begin
                ee_sh  <= {ee_sh[6:0], sda_bus};
                ee_bit <= ee_bit + 1;
              end
              EE_RD_ACK: begin
                // Master ACK=0 -> continue reading; NACK=1 -> stop reading
                if (sda_bus === 1'b1) ee_state <= EE_IDLE;
              end
              default: ;
            endcase
          end
          // SCL falling edge: transition states / drive ACK or Read data / trigger stretch!
          else if (prev_scl === 1'b1 && scl_bus === 1'b0) begin
            case (ee_state)
              EE_ADDR: begin
                if (ee_bit == 8) begin
                  if (ee_sh[7:1] == 7'h50) begin
                    ee_rw      <= ee_sh[0];
                    ee_sda_low <= 1'b1; // ACK!
                    ee_state   <= EE_ADDR_ACK;
                  end else begin
                    ee_sda_low <= 1'b0;
                    ee_state   <= EE_IDLE;
                  end
                end
              end
              EE_ADDR_ACK: begin
                if (ee_rw == 1'b0) begin
                  ee_sda_low <= 1'b0;
                  ee_state   <= EE_REG_PTR;
                  ee_bit     <= 0;
                  ee_is_reg  <= 1'b1;
                end else begin
                  // Read mode: load first read byte from ee_mem[ee_ptr]
                  ee_sh      <= ee_mem[ee_ptr[3:0]];
                  ee_sda_low <= ~ee_mem[ee_ptr[3:0]][7];
                  ee_bit     <= 1;
                  ee_state   <= EE_RD_DATA;
                end
              end
              EE_REG_PTR: begin
                if (ee_bit == 8) begin
                  ee_ptr     <= ee_sh;
                  ee_sda_low <= 1'b1; // ACK reg ptr
                  ee_state   <= EE_WR_ACK;
                end
              end
              EE_WR_DATA: begin
                if (ee_bit == 8) begin
                  ee_mem[ee_ptr[3:0]] <= ee_sh;
                  ee_ptr     <= ee_ptr + 1;
                  ee_wr_cnt  <= ee_wr_cnt + 1;
                  ee_sda_low <= 1'b1; // ACK write byte
                  ee_state   <= EE_WR_ACK;
                  // LIVE CLOCK-STRETCH for 150 cycles on write byte 0 (0xDE) and byte 2 (0xBE)!
                  if (ee_wr_cnt == 0 || ee_wr_cnt == 2) begin
                    ee_scl_low         <= 1'b1;
                    ee_stretch_cnt     <= 150;
                    ee_master_released <= 1'b0;
                  end
                end
              end
              EE_WR_ACK: begin
                ee_sda_low <= 1'b0;
                ee_state   <= EE_WR_DATA;
                ee_bit     <= 0;
              end
              EE_RD_DATA: begin
                if (ee_bit < 8) begin
                  ee_sda_low <= ~ee_sh[7 - ee_bit];
                  ee_bit     <= ee_bit + 1;
                end else begin
                  ee_sda_low <= 1'b0; // Release SDA for Master ACK/NACK
                  ee_ptr     <= ee_ptr + 1;
                  ee_rd_cnt  <= ee_rd_cnt + 1;
                  ee_state   <= EE_RD_ACK;
                end
              end
              EE_RD_ACK: begin
                // Master ACKed -> load next byte (and live clock-stretch on read byte 1!)
                ee_sh      <= ee_mem[ee_ptr[3:0]];
                ee_sda_low <= ~ee_mem[ee_ptr[3:0]][7];
                ee_bit     <= 1;
                ee_state   <= EE_RD_DATA;
                if (ee_rd_cnt == 1) begin
                  ee_scl_low         <= 1'b1;
                  ee_stretch_cnt     <= 150;
                  ee_master_released <= 1'b0;
                end
              end
              default: ;
            endcase
          end
        end
      end

      prev_scl <= scl_bus;
      prev_sda <= sda_bus;
    end
  end

  // ===========================================================================
  // PART B: External Verilog I2C Master Addressing DUT Slave @ 0x42 / 0x43
  //         Detects and measures LIVE FIRMWARE CLOCK-STRETCHING!
  // ===========================================================================
  localparam integer XM_QTR  = 48;
  localparam integer XM_HALF = 96; // 192 cyc/bit = 250.0 kHz @ 48.0 MHz exact!

  integer dut_stretch_events = 0;
  integer dut_stretch_total_cyc = 0;
  integer part_b_ack_errs = 0;
  reg [7:0] part_b_rd0 = 8'h00, part_b_rd1 = 8'h00, part_b2_rd0 = 8'h00;

  task automatic xm_scl_release_wait(output integer stretch_cyc);
    begin
      xm_scl_low  = 1'b0;
      stretch_cyc = 0;
      @(posedge clk);
      while (scl_bus === 1'b0 && stretch_cyc < 5000) begin
        stretch_cyc = stretch_cyc + 1;
        @(posedge clk);
      end
      if (stretch_cyc >= 20) begin
        dut_stretch_events    = dut_stretch_events + 1;
        dut_stretch_total_cyc = dut_stretch_total_cyc + stretch_cyc;
        $display("[T1_SW_I2C cyc=%0d] PartB Detected DUT LIVE CLOCK-STRETCH #%0d (%0d cycles held LOW after Master release!)",
                 cyc, dut_stretch_events, stretch_cyc);
      end
    end
  endtask

  task automatic xm_start;
    integer sc;
    begin
      xm_sda_low = 1'b0;
      repeat (XM_QTR) @(posedge clk);
      xm_scl_release_wait(sc);
      repeat (XM_HALF) @(posedge clk);
      xm_sda_low = 1'b1; // SDA 1->0 while SCL=1
      repeat (XM_QTR) @(posedge clk);
      xm_scl_low = 1'b1;
      repeat (XM_QTR) @(posedge clk);
    end
  endtask

  task automatic xm_stop;
    integer sc;
    begin
      xm_sda_low = 1'b1;
      repeat (XM_QTR) @(posedge clk);
      xm_scl_release_wait(sc);
      repeat (XM_HALF) @(posedge clk);
      xm_sda_low = 1'b0; // SDA 0->1 while SCL=1 (I2C STOP condition!)
      part_b_txn_active = 1'b0; // Transaction ended at STOP; post-STOP bus is idle
      repeat (XM_HALF) @(posedge clk);
    end
  endtask

  task automatic xm_write_byte(input [7:0] b, output reg ack_bit);
    integer i, sc;
    begin
      for (i = 7; i >= 0; i = i - 1) begin
        xm_sda_low = ~b[i];
        repeat (XM_QTR) @(posedge clk);
        xm_scl_release_wait(sc);
        repeat (XM_HALF) @(posedge clk);
        xm_scl_low = 1'b1;
        repeat (XM_QTR) @(posedge clk);
      end
      // 9th clock: release SDA, wait for DUT clock-stretch release, sample ACK!
      xm_sda_low = 1'b0;
      repeat (XM_QTR) @(posedge clk);
      xm_scl_release_wait(sc);
      repeat (XM_QTR) @(posedge clk);
      ack_bit = sda_bus;
      repeat (XM_QTR) @(posedge clk);
      xm_scl_low = 1'b1;
      repeat (XM_QTR) @(posedge clk);
    end
  endtask

  task automatic xm_read_byte(input reg send_nack, output [7:0] b);
    integer i, sc;
    begin
      b = 8'h00;
      xm_sda_low = 1'b0;
      for (i = 7; i >= 0; i = i - 1) begin
        repeat (XM_QTR) @(posedge clk);
        xm_scl_release_wait(sc);
        repeat (XM_QTR) @(posedge clk);
        b[i] = sda_bus;
        repeat (XM_QTR) @(posedge clk);
        xm_scl_low = 1'b1;
        repeat (XM_QTR) @(posedge clk);
      end
      // 9th clock: Master drives ACK (0) or NACK (1)
      xm_sda_low = ~send_nack;
      repeat (XM_QTR) @(posedge clk);
      xm_scl_release_wait(sc);
      repeat (XM_HALF) @(posedge clk);
      xm_scl_low = 1'b1;
      repeat (XM_QTR) @(posedge clk);
      xm_sda_low = 1'b0;
    end
  endtask

  reg [8*512-1:0] hex_path;
  reg ack;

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

    // Wait for Part A completion & SMBus timeout test marker 0x51
    while (!got_51 && !got_fail && cyc < 200000) @(posedge clk);
    if (!got_51) begin
      $display("ERROR: Timeout waiting for Part A2 SMBus marker 0x51!");
    end else begin
      $display("[T1_SW_I2C cyc=%0d] PartA EEPROM[4..7]=[0x%02h,0x%02h,0x%02h,0x%02h] slave_stretches=%0d rep_starts=%0d",
               cyc, ee_mem[4], ee_mem[5], ee_mem[6], ee_mem[7], slave_stretch_events, repeated_start_count);
      // Clamp SCL stuck-LOW to prove SMBus timeout escape (0x53 arrives while clamped!)
      smbus_clamp_scl = 1'b1;
      while (!got_53 && !got_fail && cyc < 220000) @(posedge clk);
      repeat (20) @(posedge clk);
      smbus_clamp_scl = 1'b0;
    end

    // Wait for Part B sync marker 0x52
    while (!got_52 && !got_fail && cyc < 240000) @(posedge clk);
    if (!got_52) begin
      $display("ERROR: Timeout waiting for Part B sync marker 0x52!");
    end else begin
      // Switch bus ownership to External Verilog I2C Master for Part B!
      repeat (200) @(posedge clk);
      part_b_active = 1'b1;
      xm_scl_low    = 1'b0;
      xm_sda_low    = 1'b0;
      repeat (800) @(posedge clk);

      // Txn 1 (2-byte write + Repeated START + 2-byte read + STOP):
      part_b_txn_active = 1'b1;
      xm_start();
      xm_write_byte(8'h42, ack); if (ack !== 1'b0) part_b_ack_errs = part_b_ack_errs + 1;
      xm_write_byte(8'hA5, ack); if (ack !== 1'b0) part_b_ack_errs = part_b_ack_errs + 1;
      xm_write_byte(8'h3C, ack); if (ack !== 1'b0) part_b_ack_errs = part_b_ack_errs + 1;
      xm_start();
      xm_write_byte(8'h43, ack); if (ack !== 1'b0) part_b_ack_errs = part_b_ack_errs + 1;
      xm_read_byte(1'b0, part_b_rd0); // Master ACK
      xm_read_byte(1'b1, part_b_rd1); // Master NACK
      xm_stop();

      // Txn 2 (1-byte write + Repeated START + 1-byte read + STOP -> proves dynamic byte count!):
      repeat (100) @(posedge clk);
      part_b_txn_active = 1'b1;
      xm_start();
      xm_write_byte(8'h42, ack); if (ack !== 1'b0) part_b_ack_errs = part_b_ack_errs + 1;
      xm_write_byte(8'h7E, ack); if (ack !== 1'b0) part_b_ack_errs = part_b_ack_errs + 1;
      xm_start();
      xm_write_byte(8'h43, ack); if (ack !== 1'b0) part_b_ack_errs = part_b_ack_errs + 1;
      xm_read_byte(1'b1, part_b2_rd0); // Master NACK after 1 byte!
      xm_stop();
      part_b_txn_active = 1'b0;

      $display("[T1_SW_I2C cyc=%0d] PartB Readback=[0x%02h,0x%02h] dyn1B=0x%02h(exp 0x81) dut_stretches=%0d ack_errs=%0d",
               cyc, part_b_rd0, part_b_rd1, part_b2_rd0, dut_stretch_events, part_b_ack_errs);
    end

    // Wait for firmware completion (0xAA)
    while (!got_aa && !got_fail && cyc < 300000) @(posedge clk);
    repeat (20) @(posedge clk);

    if (got_aa && !got_fail && smbus_to_ok &&
        ee_mem[4] == 8'hDE && ee_mem[5] == 8'hAD && ee_mem[6] == 8'hBE && ee_mem[7] == 8'hEF &&
        repeated_start_count >= 1 && slave_stretch_events >= 2 && ee_master_waited_cleanly &&
        dut_stretch_events >= 3 && part_b_rd0 == 8'h5A && part_b_rd1 == 8'hC3 && part_b2_rd0 == 8'h81 &&
        part_b_ack_errs == 0 && push_pull_violations == 0 && mid_phase_flash_misses == 0 &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT: T1_SW_I2C PASS clk_mhz=48.0 cyc=%0d slave_stretch=%0d dut_stretch=%0d dut_stretch_cyc=%0d rd=[0x%02h,0x%02h] mid_misses=%0d txns03=%0d smbus_to=OK dyn_sr_stop=2B+1B",
               cyc, slave_stretch_events, dut_stretch_events, dut_stretch_total_cyc,
               part_b_rd0, part_b_rd1, mid_phase_flash_misses, u_flash.txns_03);
    end else begin
      $display("RESULT: T1_SW_I2C FAIL clk_mhz=48.0 cyc=%0d got_aa=%b fail=0x%02h smbus_to=%b slv_str=%0d clean=%b rep=%0d dut_str=%0d rd=[0x%02h,0x%02h,0x%02h] ack_e=%0d pp_e=%0d mid_misses=%0d",
               cyc, got_aa, fail_code, smbus_to_ok, slave_stretch_events, ee_master_waited_cleanly,
               repeated_start_count, dut_stretch_events, part_b_rd0, part_b_rd1, part_b2_rd0,
               part_b_ack_errs, push_pull_violations, mid_phase_flash_misses);
    end
    $finish;
  end
endmodule
