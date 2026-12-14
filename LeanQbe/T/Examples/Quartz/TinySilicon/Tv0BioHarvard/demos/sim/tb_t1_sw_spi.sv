`timescale 1ns/1ps
// =============================================================================
// Track 1 Demo 2 TB: Pure-Firmware 4-Mode SW SPI Master + SW SPI Slave @ 48.0 MHz
//   Part A: Strict wire-level 4-mode Verilog SPI Slave checker verifying DUT Master
//           (idle CPOL, sample/shift CPHA, MOSI setup, 2 bytes/mode across Modes 0..3)
//   Part B: External Verilog 4-mode SPI Master (1.20 MHz = 40 cyc/SCLK @ 48.0 MHz)
//           driving DUT SW SPI Slave across Modes 0..3, verifying MISO TX & MOSI RX
//           + 0 mid-phase Flash CS0# refills during active CS#=0 transfers!
// =============================================================================
module tb_t1_sw_spi;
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

  // Part A DUT Master pins
  wire dut_m_cs_n = uio_oe[0] ? uio_out[0] : 1'b1;
  wire dut_m_sclk = uio_oe[1] ? uio_out[1] : 1'b0;
  wire dut_m_mosi = uio_oe[2] ? uio_out[2] : 1'b0;

  // Part B DUT Slave MISO pin
  wire dut_s_miso = uio_oe[3] ? uio_out[3] : 1'bz;

  // TB-driven signals on unified uio[3:0] (ZERO ui_in jumpers via Pass-5D edgeSrcUio=1!)
  reg  part_b_en     = 1'b0;
  reg  tb_s_miso     = 1'b0; // Part A: TB Slave -> DUT Master MISO on uio_in[3]
  reg  tb_s_miso_mux = 1'b0;
  always @(tb_s_miso) tb_s_miso_mux <= #28.0 tb_s_miso;
  reg  tb_m_sclk     = 1'b0; // Part B: TB Master -> DUT Slave SCLK on uio_in[1]
  reg  tb_m_mosi     = 1'b0; // Part B: TB Master -> DUT Slave MOSI on uio_in[2]
  reg  tb_m_cs_n     = 1'b1; // Part B: TB Master -> DUT Slave CS#  on uio_in[0]

  // Pass-5D ZERO-JUMPER proof: ui_in[5:1] = 5'b00000!
  wire [7:0] ui_in  = {2'b10, 5'b00000, fl_sd_out[1]};
  wire [7:0] uio_in = part_b_en
                      ? {4'b1111, 1'b1, tb_m_mosi, tb_m_sclk, tb_m_cs_n}
                      : {4'b1111, tb_s_miso_mux, 3'b111};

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
  reg got_aa = 0, got_fail = 0;
  reg [7:0] fail_code = 0;

  // Synchronization flags from HW UART
  reg [3:0] part_a_armed = 4'b0;
  reg [3:0] part_b_req   = 4'b0;
  reg       part_b_abort_req = 1'b0;
  reg       part_b_abort_ok  = 1'b0;

  // ===========================================================================
  // PART A: Strict Wire-Level 4-Mode Verilog SPI Slave Checker
  // ===========================================================================
  reg       slv_active  = 1'b0;
  reg [1:0] slv_mode    = 2'd0;
  wire      slv_cpol    = slv_mode[1];
  wire      slv_cpha    = slv_mode[0];
  reg [7:0] slv_tx_mem [0:1];
  reg [7:0] slv_rx_mem [0:1];
  reg [7:0] slv_exp_mem[0:1];
  integer   slv_rx_bit  = 0;
  integer   slv_tx_bit  = 0;
  integer   slv_edge_cnt = 0;
  reg       prev_cs_n   = 1'b1;
  reg       prev_sclk   = 1'b0;
  reg       prev_mosi   = 1'b0;
  integer   mosi_stable_cyc = 0;

  integer part_a_pass_modes = 0;
  integer part_a_errs       = 0;
  integer part_b_pass_modes = 0;
  integer part_b_errs       = 0;
  reg     prev_fl_cs_n      = 1'b1;
  integer mid_phase_flash_misses = 0;

  // Expected vectors for Part A (DUT Master -> TB Slave, TB Slave -> DUT Master)
  function [7:0] pa_exp0(input [1:0] m);
    case (m) 2'd0: pa_exp0=8'hA5; 2'd1: pa_exp0=8'h5A; 2'd2: pa_exp0=8'h3C; default: pa_exp0=8'hC3; endcase
  endfunction
  function [7:0] pa_exp1(input [1:0] m);
    case (m) 2'd0: pa_exp1=8'h69; 2'd1: pa_exp1=8'h96; 2'd2: pa_exp1=8'hF0; default: pa_exp1=8'h0F; endcase
  endfunction
  function [7:0] pa_rsp0(input [1:0] m);
    case (m) 2'd0: pa_rsp0=8'h11; 2'd1: pa_rsp0=8'h22; 2'd2: pa_rsp0=8'h33; default: pa_rsp0=8'h44; endcase
  endfunction
  function [7:0] pa_rsp1(input [1:0] m);
    case (m) 2'd0: pa_rsp1=8'hA1; 2'd1: pa_rsp1=8'hB2; 2'd2: pa_rsp1=8'hC3; default: pa_rsp1=8'hD4; endcase
  endfunction

  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (!rst_n) begin
      prev_cs_n    <= 1'b1;
      prev_sclk    <= 1'b0;
      prev_mosi    <= 1'b0;
      prev_fl_cs_n <= 1'b1;
      slv_active   <= 1'b0;
    end else begin
      // Assert 0 Flash CS0# refills during active SPI CS#=0 windows (Part A or Part B)!
      if (((slv_active && !part_b_en && dut_m_cs_n === 1'b0) || (part_b_en && tb_m_cs_n === 1'b0)) &&
          prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        $display("ERROR [T1_SW_SPI cyc=%0d]: Mid-phase Flash CS0# refill while SPI CS#=0!", cyc);
        mid_phase_flash_misses <= mid_phase_flash_misses + 1;
      end
      prev_fl_cs_n <= fl_cs_n;

      // Track MOSI stability for setup check
      if (dut_m_mosi === prev_mosi) mosi_stable_cyc <= mosi_stable_cyc + 1;
      else mosi_stable_cyc <= 0;

      // HW UART sync decoder
      if (hw_rx_v) begin
        $display("[T1_SW_SPI cyc=%0d] HW_UART=0x%02h", cyc, hw_rx_b);
        if ((hw_rx_b & 8'hFC) == 8'h20) begin
          part_b_en      <= 1'b0;
          slv_mode       <= hw_rx_b[1:0];
          slv_tx_mem[0]  <= pa_rsp0(hw_rx_b[1:0]);
          slv_tx_mem[1]  <= pa_rsp1(hw_rx_b[1:0]);
          slv_exp_mem[0] <= pa_exp0(hw_rx_b[1:0]);
          slv_exp_mem[1] <= pa_exp1(hw_rx_b[1:0]);
          slv_rx_mem[0]  <= 8'h00;
          slv_rx_mem[1]  <= 8'h00;
          slv_rx_bit     <= 0;
          slv_tx_bit     <= 0;
          slv_edge_cnt   <= 0;
          slv_active     <= 1'b1;
          part_a_armed[hw_rx_b[1:0]] <= 1'b1;
        end else if ((hw_rx_b & 8'hFC) == 8'h30) begin
          slv_active <= 1'b0;
          part_b_en  <= 1'b1;
          part_b_req[hw_rx_b[1:0]] <= 1'b1;
        end else if (hw_rx_b == 8'h34) begin
          slv_active       <= 1'b0;
          part_b_en        <= 1'b1;
          part_b_abort_req <= 1'b1;
        end else if (hw_rx_b == 8'hAA) begin
          got_aa <= 1'b1;
        end else if ((hw_rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= hw_rx_b;
        end
      end

      // Strict wire-level Part A SPI Slave checker
      if (slv_active && !part_b_en) begin
        // CS# falling edge: verify idle CPOL and preload MSB if CPHA==0
        if (prev_cs_n === 1'b1 && dut_m_cs_n === 1'b0) begin
          if (dut_m_sclk !== slv_cpol) begin
            $display("ERROR [PartA Mode %0d cyc=%0d]: Idle CPOL mismatch at CS# fall! got=%b exp=%b",
                     slv_mode, cyc, dut_m_sclk, slv_cpol);
            part_a_errs <= part_a_errs + 1;
          end
          slv_rx_bit   <= 0;
          slv_tx_bit   <= 0;
          slv_edge_cnt <= 0;
          if (slv_cpha == 1'b0) begin
            tb_s_miso  <= slv_tx_mem[0][7];
            slv_tx_bit <= 1;
          end
        end

        // Active SCLK edge checks while CS# == 0
        if (dut_m_cs_n === 1'b0 && prev_cs_n === 1'b0 && (dut_m_sclk !== prev_sclk)) begin : spi_edge
          reg is_rise, is_sample, is_shift;
          is_rise   = (prev_sclk === 1'b0 && dut_m_sclk === 1'b1);
          // Sample edge: Mode 0/3 -> rise, Mode 1/2 -> fall
          is_sample = (slv_cpol == slv_cpha) ? is_rise : !is_rise;
          is_shift  = !is_sample;
          slv_edge_cnt <= slv_edge_cnt + 1;

          if (is_sample) begin
            if (mosi_stable_cyc < 4) begin
              $display("ERROR [PartA Mode %0d cyc=%0d]: MOSI setup violation (%0d cyc) on bit %0d!",
                       slv_mode, cyc, mosi_stable_cyc, slv_rx_bit);
              part_a_errs <= part_a_errs + 1;
            end
            if (slv_rx_bit < 16) begin
              slv_rx_mem[slv_rx_bit >> 3][7 - (slv_rx_bit & 7)] <= dut_m_mosi;
              slv_rx_bit <= slv_rx_bit + 1;
            end
          end

          if (is_shift) begin
            if (slv_tx_bit < 16) begin
              tb_s_miso  <= slv_tx_mem[slv_tx_bit >> 3][7 - (slv_tx_bit & 7)];
              slv_tx_bit <= slv_tx_bit + 1;
            end else begin
              tb_s_miso <= 1'b0;
            end
          end
        end

        // CS# rising edge: verify idle CPOL, edge count == 32, and RX bytes exact!
        if (prev_cs_n === 1'b0 && dut_m_cs_n === 1'b1) begin
          if (dut_m_sclk !== slv_cpol) begin
            $display("ERROR [PartA Mode %0d cyc=%0d]: Idle CPOL mismatch at CS# rise! got=%b exp=%b",
                     slv_mode, cyc, dut_m_sclk, slv_cpol);
            part_a_errs <= part_a_errs + 1;
          end else if (slv_rx_bit != 16 || slv_edge_cnt != 32) begin
            $display("ERROR [PartA Mode %0d cyc=%0d]: Bad bit/edge count rx_bit=%0d edges=%0d",
                     slv_mode, cyc, slv_rx_bit, slv_edge_cnt);
            part_a_errs <= part_a_errs + 1;
          end else if (slv_rx_mem[0] !== slv_exp_mem[0] || slv_rx_mem[1] !== slv_exp_mem[1]) begin
            $display("ERROR [PartA Mode %0d cyc=%0d]: MOSI RX mismatch got=[0x%02h,0x%02h] exp=[0x%02h,0x%02h]",
                     slv_mode, cyc, slv_rx_mem[0], slv_rx_mem[1], slv_exp_mem[0], slv_exp_mem[1]);
            part_a_errs <= part_a_errs + 1;
          end else begin
            $display("[T1_SW_SPI] PartA Master Mode %0d (CPOL=%0b CPHA=%0b) PASS: TX=[0x%02h,0x%02h] RX=[0x%02h,0x%02h]",
                     slv_mode, slv_cpol, slv_cpha,
                     slv_rx_mem[0], slv_rx_mem[1], slv_tx_mem[0], slv_tx_mem[1]);
            part_a_pass_modes <= part_a_pass_modes + 1;
          end
          slv_active <= 1'b0;
        end
      end

      prev_cs_n <= dut_m_cs_n;
      prev_sclk <= dut_m_sclk;
      prev_mosi <= dut_m_mosi;
    end
  end

  // ===========================================================================
  // PART B: External Verilog 4-Mode SPI Master Driving DUT SW SPI Slave
  // SCLK = 40 cycles/period (20 cyc half-period -> 1.25 MHz @ 50 MHz)
  // ===========================================================================
  task automatic run_part_b_mode(
    input [1:0] mode,
    input [7:0] tx0, input [7:0] tx1,
    input [7:0] exp_rx0, input [7:0] exp_rx1
  );
    reg       cpol, cpha;
    reg [7:0] tx_arr [0:1];
    reg [7:0] rx_arr [0:1];
    integer   b_idx, bit_i;
    localparam integer HALF_PER = 20; // 40 cyc/SCLK = 1.20 MHz @ 48.0 MHz
    begin
      cpol = mode[1];
      cpha = mode[0];
      tx_arr[0] = tx0; tx_arr[1] = tx1;
      rx_arr[0] = 8'h00; rx_arr[1] = 8'h00;

      // Set idle SCLK = CPOL while CS# = 1; give DUT time to park at CS# wait
      tb_m_cs_n = 1'b1;
      tb_m_sclk = cpol;
      tb_m_mosi = 1'b0;
      repeat (800) @(posedge clk);

      // Assert CS# LOW (if CPHA==0, drive bit 7 of byte 0 right away!)
      tb_m_cs_n = 1'b0;
      if (!cpha) tb_m_mosi = tx_arr[0][7];
      // Give DUT SW SPI Slave generous CS#->SCLK setup (60 cycles)
      repeat (60) @(posedge clk);

      for (b_idx = 0; b_idx < 2; b_idx = b_idx + 1) begin
        for (bit_i = 7; bit_i >= 0; bit_i = bit_i - 1) begin
          if (!cpha) begin
            // CPHA=0: MOSI already driven; leading edge SAMPLES, trailing edge SHIFTS
            tb_m_mosi = tx_arr[b_idx][bit_i];
            if (b_idx != 0 || bit_i != 7) repeat (HALF_PER) @(posedge clk);
            // Leading edge (SAMPLE MISO from DUT!)
            tb_m_sclk = ~cpol;
            if (dut_s_miso === 1'bx || dut_s_miso === 1'bz) begin
              $display("ERROR [PartB Mode %0d cyc=%0d]: MISO X/Z at sample edge!", mode, cyc);
              part_b_errs = part_b_errs + 1;
            end
            rx_arr[b_idx][bit_i] = dut_s_miso;
            repeat (HALF_PER) @(posedge clk);
            // Trailing edge (SHIFT edge)
            tb_m_sclk = cpol;
          end else begin
            // CPHA=1: leading edge SHIFTS, trailing edge SAMPLES
            tb_m_sclk = ~cpol;
            tb_m_mosi = tx_arr[b_idx][bit_i];
            repeat (HALF_PER) @(posedge clk);
            // Trailing edge (SAMPLE MISO from DUT!)
            tb_m_sclk = cpol;
            if (dut_s_miso === 1'bx || dut_s_miso === 1'bz) begin
              $display("ERROR [PartB Mode %0d cyc=%0d]: MISO X/Z at sample edge!", mode, cyc);
              part_b_errs = part_b_errs + 1;
            end
            rx_arr[b_idx][bit_i] = dut_s_miso;
            repeat (HALF_PER) @(posedge clk);
          end
        end
      end

      repeat (HALF_PER) @(posedge clk);
      tb_m_cs_n = 1'b1;
      repeat (20) @(posedge clk);

      if (rx_arr[0] !== exp_rx0 || rx_arr[1] !== exp_rx1) begin
        $display("ERROR [PartB Mode %0d]: DUT Slave MISO mismatch got=[0x%02h,0x%02h] exp=[0x%02h,0x%02h]",
                 mode, rx_arr[0], rx_arr[1], exp_rx0, exp_rx1);
        part_b_errs = part_b_errs + 1;
      end else begin
        $display("[T1_SW_SPI] PartB Slave  Mode %0d (CPOL=%0b CPHA=%0b, 1.20 MHz) PASS: MOSI=[0x%02h,0x%02h] MISO=[0x%02h,0x%02h]",
                 mode, cpol, cpha, tx0, tx1, rx_arr[0], rx_arr[1]);
        part_b_pass_modes = part_b_pass_modes + 1;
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

    // Wait for Part B requests (Modes 0..3) and drive each mode from external SPI Master
    while (!part_b_req[0] && !got_fail && cyc < 80000) @(posedge clk);
    if (part_b_req[0]) run_part_b_mode(2'd0, 8'hD2, 8'h4B, 8'h51, 8'hE2);

    while (!part_b_req[1] && !got_fail && cyc < 100000) @(posedge clk);
    if (part_b_req[1]) run_part_b_mode(2'd1, 8'h7E, 8'h81, 8'h62, 8'hD3);

    while (!part_b_req[2] && !got_fail && cyc < 120000) @(posedge clk);
    if (part_b_req[2]) run_part_b_mode(2'd2, 8'hB4, 8'h2D, 8'h73, 8'hC4);

    while (!part_b_req[3] && !got_fail && cyc < 140000) @(posedge clk);
    if (part_b_req[3]) run_part_b_mode(2'd3, 8'h9A, 8'h65, 8'h84, 8'hB5);

    // Part B2: Early CS# abort safety test (clock only 5 bits in Mode 0, then deassert CS#!)
    while (!part_b_abort_req && !got_fail && cyc < 160000) @(posedge clk);
    if (part_b_abort_req) begin : run_cs_abort
      integer b_i, wait_oe;
      tb_m_cs_n = 1'b1;
      tb_m_sclk = 1'b0;
      tb_m_mosi = 1'b0;
      repeat (800) @(posedge clk);
      tb_m_cs_n = 1'b0;
      repeat (60) @(posedge clk);
      for (b_i = 0; b_i < 5; b_i = b_i + 1) begin
        tb_m_mosi = b_i[0];
        if (b_i != 0) repeat (20) @(posedge clk);
        tb_m_sclk = 1'b1;
        repeat (20) @(posedge clk);
        tb_m_sclk = 1'b0;
      end
      repeat (20) @(posedge clk);
      tb_m_cs_n = 1'b1; // Early CS# deassertion after only 5 of 16 bits!
      wait_oe = 0;
      while (uio_oe[3] !== 1'b0 && wait_oe < 80) begin
        @(posedge clk);
        wait_oe = wait_oe + 1;
      end
      if (uio_oe[3] === 1'b0) begin
        part_b_abort_ok = 1'b1;
        $display("[T1_SW_SPI] PartB Early CS# Abort (5/16 bits) PASS: MISO tri-stated in %0d cyc (no hang!)", wait_oe);
      end else begin
        $display("ERROR [PartB CS# Abort]: DUT failed to release MISO (uio_oe[3]=%b)!", uio_oe[3]);
        part_b_errs = part_b_errs + 1;
      end
    end

    // Wait for firmware PASS (0xAA)
    while (!got_aa && !got_fail && cyc < 180000) @(posedge clk);
    repeat (20) @(posedge clk);

    if (got_aa && !got_fail && part_a_pass_modes == 4 && part_a_errs == 0 &&
        part_b_pass_modes == 4 && part_b_abort_ok && part_b_errs == 0 && mid_phase_flash_misses == 0 &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT: T1_SW_SPI PASS clk_mhz=48.0 cyc=%0d partA_modes=%0d/4 partB_modes=%0d/4 sclk_slave_mhz=1.20 mid_misses=%0d txns03=%0d mux_rt_ns=28 cs_abort=OK",
               cyc, part_a_pass_modes, part_b_pass_modes, mid_phase_flash_misses, u_flash.txns_03);
    end else begin
      $display("RESULT: T1_SW_SPI FAIL clk_mhz=48.0 cyc=%0d got_aa=%b got_fail=%b fail_code=0x%02h pa=%0d/4(e=%0d) pb=%0d/4(abort=%b,e=%0d) mid_misses=%0d",
               cyc, got_aa, got_fail, fail_code, part_a_pass_modes, part_a_errs, part_b_pass_modes, part_b_abort_ok, part_b_errs, mid_phase_flash_misses);
    end
    $finish;
  end
endmodule
