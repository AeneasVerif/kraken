`timescale 1ns/1ps
// =============================================================================
// Upgraded External-Pin-Only Verification Testbench & 360-Degree Async-Reset Audit
// for Lean-Verified Quartz TV0Bio-Harvard v2 (`tt_um_tv0bio_harvard`)
//
// Compatible with BOTH:
//   1. Quartz-emitted RTL (`tt_um_tv0bio_harvard_v2.v`), AND
//   2. Post-P&R gate-level netlist (`tt_um_tv0bio_harvard.nl.v`, optional
//      `-DUSE_POWER_PINS` and `+SDF_FILE=...`).
//
// ALL functional, protocol, and safety assertions observe STRICTLY external
// Tiny Tapeout pads (`ui_in`, `uo_out`, `uio_in`, `uio_out`, `uio_oe`, `ena`,
// `clk`, `rst_n`) with ZERO internal DUT hierarchy references!
//
// Plusargs:
//   +HEX_FILE=<path>         Full-SoC Flash hex image
//   +STRAP_HEX=<path>        All-4 bootPort strap probe image
//   +WFE_HEX=<path>          WFE sleep hex for 360-deg reset audit
//   +PWM_PSRAM_HEX=<path>    PSRAM loop hex for 360-deg reset audit
//   +SDF_FILE=<path>         Optional SDF file for post-P&R back-annotated timing sim
//   +CLK_PERIOD_NS=<real>    Clock period in ns (default: 20.0)
//   +QSPI_BOARD_DELAY_NS=<r> Optional board+Flash round-trip delay on MISO/SD (default: 0.0)
//   +RUN_FUNC=0|1            Run full end-to-end Flash XIP functional suite (default: 1)
//   +RUN_RST360=0|1          Run 360-degree async-reset 32-phase audit (default: 1)
//   +RUN_RST360_EXT=0|1      Include PSRAM scenario in 360-deg audit (default: 1)
//   +RUN_STRAPS=0|1          Run all-4 bootPort strap audit (00/01/10/11) (default: 1)
//   +RST360_PHASES=<int>     Number of reset release phases per scenario (default: 32)
//   +MAX_CYC=<int>           Max cycles for full functional suite (default: 120000)
//   +VCD_FILE=<path>         Optional VCD waveform dump
// =============================================================================
module tb_tv0bio_harvard_quartz;
  real clk_period_ns = 20.0;
  real qspi_board_delay_ns = 0.0;
  reg  clk   = 1'b0;
  reg  rst_n = 1'b0;
  reg  ena   = 1'b1;
  reg  [7:0] ui_in_drv = 8'h12; // ui_in[4]=1 & ui_in[1]=1 (UART RX idle HIGH), ui_in[5]=0 (no fault)
  reg  [1:0] tb_boot_mode = 2'b00; // selects external Flash pin wiring for Modes 00/01/10/11
  wire [7:0] ui_in;
  reg  [7:0] uio_in = 8'h00;
  wire [7:0] uo_out, uio_out, uio_oe;

  always #(clk_period_ns / 2.0) clk = ~clk;

  tt_um_tv0bio_harvard u_dut (
`ifdef USE_POWER_PINS
    .VPWR   (1'b1),
    .VGND   (1'b0),
`endif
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
      $sdf_annotate(sdf_file, u_dut, , , `SDF_MTM_STR);
    end
  end
  localparam real T2_SETTLE_NS = 5.0;
`else
  localparam real T2_SETTLE_NS = 0.5;
`endif

  // ===========================================================================
  // External QSPI / SPI Pin Decode (supports ALL 4 bootPort modes: 00, 01, 10, 11)
  // ===========================================================================
  wire is_stock_mode = (tb_boot_mode == 2'b00 || tb_boot_mode == 2'b11);
  wire flash_cs_n = is_stock_mode ? ((uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1) : uo_out[0];
  wire psram_cs_n = is_stock_mode ? ((uio_oe[6] === 1'b1) ? uio_out[6] : 1'b1) : uo_out[2];
  wire cs2_n      = is_stock_mode ? ((uio_oe[7] === 1'b1) ? uio_out[7] : 1'b1) : 1'b1;
  wire spi_sck    = is_stock_mode ? ((uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0) : uo_out[1];

  wire [3:0] master_sd =
    is_stock_mode ? {
      (uio_oe[5] === 1'b1) ? uio_out[5] : 1'b1,
      (uio_oe[4] === 1'b1) ? uio_out[4] : 1'b1,
      (uio_oe[2] === 1'b1) ? uio_out[2] : 1'b0,
      (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b0
    } :
    (tb_boot_mode == 2'b01) ? {
      (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b1,
      (uio_oe[2] === 1'b1) ? uio_out[2] : 1'b1,
      (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b0,
      (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b0
    } : {3'b110, uo_out[3]};

  wire [3:0] master_sd_oe =
    is_stock_mode ? {uio_oe[5], uio_oe[4], uio_oe[2], uio_oe[1]} :
    (tb_boot_mode == 2'b01) ? uio_oe[3:0] : 4'b0001;

  // ===========================================================================
  // Commercial W25Q128JV QSPI Flash Model + LIVE T4 / R1 / R6 Monitors
  // ===========================================================================
  reg [7:0]  flash_mem [0:8191];
  reg [3:0]  flash_sd_out = 4'h0;
  reg        flash_sd_oe  = 1'b0;
  integer    fl_cnt = 0, fl_bit = 0;
  reg [7:0]  fl_cmd = 8'h00, fl_byte = 8'h00;
  reg [23:0] fl_addr = 24'h0;

  integer stat_fl_03_txns = 0, stat_fl_eb_txns = 0;
  integer err_t4_flash_cmd = 0, err_r1_mode = 0, err_r6_fight = 0;

  always @(posedge flash_cs_n or negedge rst_n) begin
    if (!rst_n || flash_cs_n) begin
      fl_cnt      <= 0;
      flash_sd_oe <= 1'b0;
    end
  end

  always @(posedge spi_sck) if (rst_n && !flash_cs_n) begin
    if (flash_sd_oe && (tb_boot_mode != 2'b10)) begin
      if ((fl_cmd == 8'hEB && master_sd_oe !== 4'b0000) ||
          (fl_cmd == 8'h03 && master_sd_oe[1] !== 1'b0)) begin
        if (err_r6_fight < 20)
          $display("[FAIL R6] Flash/DUT bus fight! cmd=%h flash_sd_oe=1 master_sd_oe=%b @ %0t",
                   fl_cmd, master_sd_oe, $time);
        err_r6_fight <= err_r6_fight + 1;
      end
      if (fl_cmd == 8'h03 && is_stock_mode &&
          (master_sd_oe[3:2] !== 2'b11 || master_sd[3:2] !== 2'b11)) begin
        if (err_r6_fight < 20)
          $display("[FAIL WP/HOLD] 0x03 read WP#/HOLD# not driven HIGH! oe=%b sd=%b @ %0t",
                   master_sd_oe, master_sd, $time);
        err_r6_fight <= err_r6_fight + 1;
      end
    end
    if (fl_cnt < 8) begin
      fl_cmd <= {fl_cmd[6:0], master_sd[0]};
      if (fl_cnt == 7) begin
        if ({fl_cmd[6:0], master_sd[0]} === 8'h03)
          stat_fl_03_txns <= stat_fl_03_txns + 1;
        else if ({fl_cmd[6:0], master_sd[0]} === 8'hEB)
          stat_fl_eb_txns <= stat_fl_eb_txns + 1;
        else begin
          $display("[FAIL T4] Illegal Flash CS0# opcode 0x%02h (only 0x03/0xEB permitted!) @ %0t",
                   {fl_cmd[6:0], master_sd[0]}, $time);
          err_t4_flash_cmd <= err_t4_flash_cmd + 1;
        end
      end
      fl_cnt <= fl_cnt + 1;
    end else if (fl_cmd == 8'h03) begin
      if (fl_cnt < 32) fl_addr <= {fl_addr[22:0], master_sd[0]};
      fl_cnt <= fl_cnt + 1;
    end else if (fl_cmd == 8'hEB) begin
      if (fl_cnt < 14) fl_addr <= {fl_addr[19:0], master_sd};
      else if (fl_cnt == 14 || fl_cnt == 15) begin
        if (master_sd !== 4'hF || master_sd_oe !== 4'b1111) begin
          $display("[FAIL R1] 0xEB MODE_4B clk=%0d: SD=%h OE=%b (exp F, 1111) @ %0t",
                   fl_cnt, master_sd, master_sd_oe, $time);
          err_r1_mode <= err_r1_mode + 1;
        end
      end else if (fl_cnt >= 16 && fl_cnt <= 19) begin
        if (master_sd_oe !== 4'b0000) begin
          $display("[FAIL R6] 0xEB DUMMY_4B clk=%0d: SD OE=%b (exp 0000) @ %0t",
                   fl_cnt, master_sd_oe, $time);
          err_r6_fight <= err_r6_fight + 1;
        end
      end
      fl_cnt <= fl_cnt + 1;
    end
  end

  always @(negedge spi_sck) if (rst_n && !flash_cs_n) begin
    if (fl_cmd == 8'h03 && fl_cnt >= 32) begin
      fl_bit  = (fl_cnt - 32) % 8;
      fl_byte = flash_mem[(fl_addr + (fl_cnt - 32)/8) & 13'h1FFF];
      if (qspi_board_delay_ns > 0.0) begin
        #(qspi_board_delay_ns);
      end
      if (rst_n && !flash_cs_n) begin
        flash_sd_oe  <= 1'b1;
        flash_sd_out <= {2'b00, fl_byte[7 - fl_bit], 1'b0};
      end
    end else if (fl_cmd == 8'hEB && fl_cnt >= 20) begin
      fl_byte = flash_mem[(fl_addr + (fl_cnt - 20)/2) & 13'h1FFF];
      if (qspi_board_delay_ns > 0.0) begin
        #(qspi_board_delay_ns);
      end
      if (rst_n && !flash_cs_n) begin
        flash_sd_oe  <= 1'b1;
        flash_sd_out <= ((fl_cnt - 20) & 1) ? fl_byte[3:0] : fl_byte[7:4];
      end
    end else begin
      flash_sd_oe  <= 1'b0;
    end
  end

  // ===========================================================================
  // Commercial APS6404L-3SQR QSPI PSRAM Model (CS1# = uio[6])
  // ===========================================================================
  reg [7:0]  psram_mem [0:4095];
  reg [3:0]  psram_sd_out = 4'h0;
  reg        psram_sd_oe  = 1'b0;
  integer    ps_cnt = 0, ps_bit = 0;
  reg [7:0]  ps_cmd = 8'h00, ps_byte = 8'h00, ps_wbuf = 8'h00;
  reg [23:0] ps_addr = 24'h0;
  integer    stat_ps_rd = 0, stat_ps_wr = 0;
  reg        raw_spi_phase = 1'b0;

  always @(posedge psram_cs_n or negedge rst_n) begin
    if (!rst_n || psram_cs_n) begin
      ps_cnt      <= 0;
      psram_sd_oe <= 1'b0;
    end
  end

  always @(posedge spi_sck) if (rst_n && !psram_cs_n && !raw_spi_phase) begin
    if (psram_sd_oe &&
        ((ps_cmd == 8'hEB && master_sd_oe !== 4'b0000) ||
         (ps_cmd == 8'h03 && master_sd_oe[1] !== 1'b0))) begin
      if (err_r6_fight < 20)
        $display("[FAIL R6] PSRAM/DUT bus fight! cmd=%h psram_sd_oe=1 master_sd_oe=%b @ %0t",
                 ps_cmd, master_sd_oe, $time);
      err_r6_fight <= err_r6_fight + 1;
    end
    if (ps_cnt < 8) begin
      ps_cmd <= {ps_cmd[6:0], master_sd[0]};
      ps_cnt <= ps_cnt + 1;
    end else if (ps_cmd == 8'h02) begin
      if (ps_cnt < 32) ps_addr <= {ps_addr[22:0], master_sd[0]};
      else begin
        ps_wbuf <= {ps_wbuf[6:0], master_sd[0]};
        if (((ps_cnt - 32) % 8) == 7) begin
          psram_mem[(ps_addr + (ps_cnt - 32)/8) & 12'hFFF] <= {ps_wbuf[6:0], master_sd[0]};
          stat_ps_wr <= stat_ps_wr + 1;
        end
      end
      ps_cnt <= ps_cnt + 1;
    end else if (ps_cmd == 8'h03) begin
      if (ps_cnt < 32) ps_addr <= {ps_addr[22:0], master_sd[0]};
      else if (ps_cnt == 32) stat_ps_rd <= stat_ps_rd + 1;
      ps_cnt <= ps_cnt + 1;
    end else if (ps_cmd == 8'h38) begin
      if (ps_cnt < 14) ps_addr <= {ps_addr[19:0], master_sd};
      else if (((ps_cnt - 14) & 1) == 0) ps_wbuf[7:4] <= master_sd;
      else begin
        psram_mem[(ps_addr + (ps_cnt - 14)/2) & 12'hFFF] <= {ps_wbuf[7:4], master_sd};
        stat_ps_wr <= stat_ps_wr + 1;
      end
      ps_cnt <= ps_cnt + 1;
    end else if (ps_cmd == 8'hEB) begin
      if (ps_cnt < 14) ps_addr <= {ps_addr[19:0], master_sd};
      else if (ps_cnt == 20) stat_ps_rd <= stat_ps_rd + 1;
      ps_cnt <= ps_cnt + 1;
    end
  end

  always @(negedge spi_sck) if (rst_n && !psram_cs_n && !raw_spi_phase) begin
    if (ps_cmd == 8'h03 && ps_cnt >= 32) begin
      ps_bit  = (ps_cnt - 32) % 8;
      ps_byte = psram_mem[(ps_addr + (ps_cnt - 32)/8) & 12'hFFF];
      if (qspi_board_delay_ns > 0.0) #(qspi_board_delay_ns);
      if (rst_n && !psram_cs_n) begin
        psram_sd_oe  <= 1'b1;
        psram_sd_out <= {2'b00, ps_byte[7 - ps_bit], 1'b0};
      end
    end else if (ps_cmd == 8'hEB && ps_cnt >= 20) begin
      ps_byte = psram_mem[(ps_addr + (ps_cnt - 20)/2) & 12'hFFF];
      if (qspi_board_delay_ns > 0.0) #(qspi_board_delay_ns);
      if (rst_n && !psram_cs_n) begin
        psram_sd_oe  <= 1'b1;
        psram_sd_out <= ((ps_cnt - 20) & 1) ? ps_byte[3:0] : ps_byte[7:4];
      end
    end else begin
      psram_sd_oe  <= 1'b0;
    end
  end

  // ===========================================================================
  // External SPI Modes 0-3 Monitor + MISO Slave Responder (Stage 9)
  // ===========================================================================
  reg [7:0] spi_cap_bytes [0:4];
  reg       spi_cap_idle  [0:4];
  reg [7:0] spi_miso_resp [0:4];
  integer   spi_cap_cnt = 0, spi_bit_cnt = 0;
  reg [7:0] spi_sr = 8'h00;
  reg       prev_spi_sck = 1'b0, prev_spi_cs = 1'b1;
  reg       raw_miso_bit = 1'b0;
  wire      raw_cs_n = (spi_cap_cnt < 4) ? cs2_n : psram_cs_n;
  wire      exp_cpol = (spi_cap_cnt == 2 || spi_cap_cnt == 3) ? 1'b1 : 1'b0;
  wire      exp_cpha = (spi_cap_cnt == 1 || spi_cap_cnt == 3) ? 1'b1 : 1'b0;

  initial begin
    spi_miso_resp[0] = 8'h5A;
    spi_miso_resp[1] = 8'hC3;
    spi_miso_resp[2] = 8'hA5;
    spi_miso_resp[3] = 8'h3C;
    spi_miso_resp[4] = 8'h96;
  end

  always @(posedge clk) if (rst_n && raw_spi_phase) begin
    if (prev_spi_cs && !raw_cs_n) begin
      if (spi_cap_cnt < 5) begin
        spi_cap_idle[spi_cap_cnt] <= prev_spi_sck;
        raw_miso_bit <= spi_miso_resp[spi_cap_cnt][7];
      end
      spi_bit_cnt <= 0;
      spi_sr      <= 8'h00;
    end
    if (!raw_cs_n) begin
      // Sample MOSI on active edge
      if (((exp_cpol == exp_cpha) && (!prev_spi_sck && spi_sck)) ||
          ((exp_cpol != exp_cpha) && ( prev_spi_sck && !spi_sck))) begin
        if (spi_bit_cnt < 8) begin
          spi_sr      <= {spi_sr[6:0], master_sd[0]};
          spi_bit_cnt <= spi_bit_cnt + 1;
          if (spi_cap_cnt < 5 && spi_bit_cnt < 7)
            raw_miso_bit <= spi_miso_resp[spi_cap_cnt][6 - spi_bit_cnt];
        end
      end
    end else begin
      raw_miso_bit <= 1'b0;
      spi_bit_cnt  <= 0;
    end
    if (!prev_spi_cs && raw_cs_n) begin
      if (spi_cap_cnt < 5 && spi_bit_cnt >= 8) begin
        spi_cap_bytes[spi_cap_cnt] <= spi_sr;
        spi_cap_cnt <= spi_cap_cnt + 1;
      end
    end
    prev_spi_sck <= spi_sck;
    prev_spi_cs  <= raw_cs_n;
  end

  wire raw_miso_out = (spi_cap_cnt < 5) ?
    ((spi_bit_cnt == 0) ? spi_miso_resp[spi_cap_cnt][7] : raw_miso_bit) : 1'b0;

  wire [3:0] slave_sd =
    (!flash_cs_n && flash_sd_oe) ? flash_sd_out :
    (!psram_cs_n && psram_sd_oe && !raw_spi_phase) ? psram_sd_out :
    (raw_spi_phase && !raw_cs_n) ? {2'b00, raw_miso_out, 1'b0} : 4'h0;

  assign ui_in = (tb_boot_mode == 2'b10) ? {ui_in_drv[7:1], slave_sd[1]} : ui_in_drv;

  always @(*) begin
    uio_in = 8'h00;
    if (is_stock_mode) begin
      uio_in[1] = slave_sd[0];
      uio_in[2] = slave_sd[1];
      uio_in[4] = slave_sd[2];
      uio_in[5] = slave_sd[3];
    end else if (tb_boot_mode == 2'b01) begin
      uio_in[3:0] = slave_sd;
    end
  end

  // ===========================================================================
  // External Safety Monitors (R7 CS# Mutex, T2, R6 Desel, 0-X)
  // ===========================================================================
  function has_xz8;
    input [7:0] v;
    begin
      has_xz8 = (^v === 1'bx);
    end
  endfunction

  reg     monitors_en = 1'b0;
  integer err_x_pin = 0, err_r7_mutex = 0, err_r6_desel = 0;
  integer cs_hi_gap = 100;
  reg     prev_any_cs = 1'b0;

  wire [1:0] cs_active_cnt = (!flash_cs_n) + (!psram_cs_n) + (!cs2_n);
  wire       any_cs_low    = (cs_active_cnt != 2'd0);

  always @(posedge clk) if (monitors_en) begin
    #1;
    if (has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
      if (err_x_pin < 10)
        $display("[FAIL 0-X] Unknown pin value @ %0t: uo_out=%b uio_out=%b uio_oe=%b",
                 $time, uo_out, uio_out, uio_oe);
      err_x_pin <= err_x_pin + 1;
    end
    if ((!rst_n || !ena) && (uio_oe !== 8'h00 || uio_out !== 8'h00)) begin
      $display("[FAIL T2] rst_n=%b ena=%b uio_oe=%h uio_out=%h @ %0t",
               rst_n, ena, uio_oe, uio_out, $time);
      err_x_pin <= err_x_pin + 1;
    end
    if (rst_n && ena) begin
      if (cs_active_cnt > 2'd1) begin
        $display("[FAIL R7] Simultaneous CS# asserted! fCS#=%b pCS#=%b cs2#=%b @ %0t",
                 flash_cs_n, psram_cs_n, cs2_n, $time);
        err_r7_mutex <= err_r7_mutex + 1;
      end
      if (any_cs_low) begin
        if (!prev_any_cs && cs_hi_gap < 4) begin
          $display("[FAIL R6] CS# deselect gap only %0d cycles (<4) @ %0t", cs_hi_gap, $time);
          err_r6_desel <= err_r6_desel + 1;
        end
        cs_hi_gap <= 0;
      end else begin
        cs_hi_gap <= cs_hi_gap + 1;
      end
      prev_any_cs <= any_cs_low;
    end
  end

  // ===========================================================================
  // Helper Tasks
  // ===========================================================================
  task clear_and_load_flash;
    input [8*512-1:0] fname;
    integer k;
    begin
      for (k = 0; k < 8192; k = k + 1) flash_mem[k] = 8'h00;
      for (k = 0; k < 4096; k = k + 1) psram_mem[k] = 8'h00;
      $readmemh(fname, flash_mem);
    end
  endtask

  task send_uart_rx_byte;
    input [7:0] b;
    integer k;
    begin
      ui_in_drv[1] = 1'b0; ui_in_drv[4] = 1'b0; repeat (4) @(posedge clk);
      for (k = 0; k < 8; k = k + 1) begin
        ui_in_drv[1] = b[k]; ui_in_drv[4] = b[k]; repeat (4) @(posedge clk);
      end
      ui_in_drv[1] = 1'b1; ui_in_drv[4] = 1'b1; repeat (8) @(posedge clk);
    end
  endtask

  task check_t2_immediate;
    output integer errs_out;
    begin
      errs_out = 0;
      rst_n = 1'b0; ena = 1'b1; #(T2_SETTLE_NS);
      if (uio_oe !== 8'h00 || uio_out !== 8'h00 || has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
        $display("[FAIL T2a] rst_n=0: uo=%h uio_out=%h uio_oe=%h", uo_out, uio_out, uio_oe);
        errs_out = errs_out + 1;
      end
      @(negedge clk); rst_n = 1'b1;
      repeat (10) @(posedge clk); #1;
      ena = 1'b0; #(T2_SETTLE_NS);
      if (uio_oe !== 8'h00 || uio_out !== 8'h00 || has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
        $display("[FAIL T2b] ena=0: uo=%h uio_out=%h uio_oe=%h", uo_out, uio_out, uio_oe);
        errs_out = errs_out + 1;
      end
      ena = 1'b1;
    end
  endtask

  // ===========================================================================
  // Main Control Flow
  // ===========================================================================
  reg [8*512-1:0] hex_file, strap_hex, wfe_hex, pwm_psram_hex, vcd_file;
  integer run_func = 1, run_rst360 = 1, run_rst360_ext = 1, run_straps = 1;
  integer rst360_phases = 32, max_cyc = 120000;
  integer func_errs = 0, rst360_errs = 0, strap_errs = 0, t2_errs = 0;
  integer cyc, ph, k, wcyc, bm;
  reg [7:0] last_uo = 8'h00;
  reg stg6_rx = 0, stg8_m1 = 0, stgA_flt = 0, wdt_saw_b = 0, wdt_saw_rst = 0;
  reg func_done = 0, func_passed = 0;

  initial begin
    if (!$value$plusargs("CLK_PERIOD_NS=%f", clk_period_ns)) clk_period_ns = 20.0;
    if (!$value$plusargs("QSPI_BOARD_DELAY_NS=%f", qspi_board_delay_ns)) qspi_board_delay_ns = 0.0;
    if (!$value$plusargs("HEX_FILE=%s", hex_file))
      hex_file = "quartz_full_soc.hex";
    if (!$value$plusargs("STRAP_HEX=%s", strap_hex))
      strap_hex = "strap_probe.hex";
    if (!$value$plusargs("WFE_HEX=%s", wfe_hex))
      wfe_hex = "rst360_wfe.hex";
    if (!$value$plusargs("PWM_PSRAM_HEX=%s", pwm_psram_hex))
      pwm_psram_hex = "rst360_pwm_psram.hex";
    if (!$value$plusargs("RUN_FUNC=%d", run_func)) run_func = 1;
    if (!$value$plusargs("RUN_RST360=%d", run_rst360)) run_rst360 = 1;
    if (!$value$plusargs("RUN_RST360_EXT=%d", run_rst360_ext)) run_rst360_ext = 1;
    if (!$value$plusargs("RUN_STRAPS=%d", run_straps)) run_straps = 1;
    if (!$value$plusargs("RST360_PHASES=%d", rst360_phases)) rst360_phases = 32;
    if (!$value$plusargs("MAX_CYC=%d", max_cyc)) max_cyc = 120000;
    if ($value$plusargs("VCD_FILE=%s", vcd_file)) begin
      $dumpfile(vcd_file);
      $dumpvars(0, tb_tv0bio_harvard_quartz);
    end

    $display("======================================================================");
    $display("TV0Bio-Harvard v2 External-Pin Signoff TB (CLK=%0.2f ns, BOARD_DLY=%0.2f ns)",
             clk_period_ns, qspi_board_delay_ns);
    $display("======================================================================");

    // -------------------------------------------------------------------------
    // PART 0: Immediate T2 Safety Check (rst_n=0 and ena=0)
    // -------------------------------------------------------------------------
    tb_boot_mode = 2'b00;
    clear_and_load_flash(hex_file);
    rst_n = 1'b0; ena = 1'b1; ui_in_drv = 8'h12;
    repeat (4) @(posedge clk);
    check_t2_immediate(t2_errs);
    $display("[T2 AUDIT] Immediate rst_n=0 & ena=0 tri-state: %s (errs=%0d)",
             (t2_errs == 0) ? "PASS" : "FAIL", t2_errs);

    // -------------------------------------------------------------------------
    // PART 1: 360-Degree Async-Reset Audit (32 Phase Offsets, LIVE T4/R1/R6!)
    // -------------------------------------------------------------------------
    if (run_rst360) begin
      $display("--- PART 1: 360-DEGREE ASYNC-RESET AUDIT (%0d PHASES, LIVE T4/R1/R6) ---", rst360_phases);
      err_t4_flash_cmd = 0; err_r1_mode = 0; err_r6_fight = 0;

      // 1A: Active Flash 0x03 Fetch (verifies clean reboot -> flash_cs_n==0 after 3-FF sync + 4-cyc DESEL!)
      clear_and_load_flash(hex_file);
      for (ph = 0; ph < rst360_phases; ph = ph + 1) begin
        rst_n = 1'b0; ena = 1'b1; ui_in_drv = 8'h12;
        repeat (2) @(posedge clk);
        @(negedge clk); #1; rst_n = 1'b1;
        repeat (25) @(posedge clk); // mid-0x03 Flash fetch
        #(ph * clk_period_ns / rst360_phases);
        rst_n = 1'b0; #(T2_SETTLE_NS);
        if (uio_oe !== 8'h00 || uio_out !== 8'h00 || has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
          $display("[FAIL RST360-FETCH] assert ph=%0d/%0d: uo=%h uio_out=%h uio_oe=%h",
                   ph, rst360_phases, uo_out, uio_out, uio_oe);
          rst360_errs = rst360_errs + 1;
        end
        #(2.0 * clk_period_ns);
        rst_n = 1'b1;
        // 3-FF rstSync + 4-cyc DESEL + 3 cyc start -> flash_cs_n MUST drop by cycle 24!
        for (k = 0; k < 24; k = k + 1) begin
          @(posedge clk); #1;
          if (has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
            $display("[FAIL RST360-FETCH] post-release ph=%0d/%0d cyc=%0d: uo=%h uio_out=%h uio_oe=%h",
                     ph, rst360_phases, k, uo_out, uio_out, uio_oe);
            rst360_errs = rst360_errs + 1;
          end
        end
        if (flash_cs_n !== 1'b0) begin
          $display("[FAIL RST360-FETCH] reboot hang ph=%0d/%0d: flash_cs_n=%b (exp 0)",
                   ph, rst360_phases, flash_cs_n);
          rst360_errs = rst360_errs + 1;
        end
      end
      $display("  [RST360 1A] Active Flash Fetch (%0d/%0d phases): %s",
               rst360_phases, rst360_phases, (rst360_errs == 0) ? "PASS" : "FAIL");

      // 1B: Short Async Reset Pulse + FULL reboot check (flash_cs_n==0!)
      begin : rst360_short_blk
        integer e0;
        e0 = rst360_errs;
        for (ph = 0; ph < rst360_phases; ph = ph + 1) begin
          rst_n = 1'b0; repeat (2) @(posedge clk);
          @(negedge clk); #1; rst_n = 1'b1;
          repeat (25) @(posedge clk);
          #(ph * clk_period_ns / rst360_phases);
          rst_n = 1'b0; #(T2_SETTLE_NS);
          if (uio_oe !== 8'h00 || uio_out !== 8'h00 || has_xz8(uo_out)) begin
            $display("[FAIL RST360-SHORT] assert ph=%0d/%0d: uo=%h uio_out=%h uio_oe=%h",
                     ph, rst360_phases, uo_out, uio_out, uio_oe);
            rst360_errs = rst360_errs + 1;
          end
          #(T2_SETTLE_NS + 2.5);
          rst_n = 1'b1;
          for (k = 0; k < 24; k = k + 1) begin
            @(posedge clk); #1;
            if (has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
              $display("[FAIL RST360-SHORT] post-release ph=%0d/%0d cyc=%0d: uo=%h uio_out=%h uio_oe=%h",
                       ph, rst360_phases, k, uo_out, uio_out, uio_oe);
              rst360_errs = rst360_errs + 1;
            end
          end
          if (flash_cs_n !== 1'b0) begin
            $display("[FAIL RST360-SHORT] reboot hang ph=%0d/%0d: flash_cs_n=%b (exp 0)",
                     ph, rst360_phases, flash_cs_n);
            rst360_errs = rst360_errs + 1;
          end
        end
        $display("  [RST360 1B] Short-Pulse Async Reset (%0d/%0d phases): %s",
                 rst360_phases, rst360_phases, (rst360_errs == e0) ? "PASS" : "FAIL");
      end

      // 1C: WFE Sleep (WFI instruction -> gclk gated off!)
      begin : rst360_wfe_blk
        integer e0;
        e0 = rst360_errs;
        clear_and_load_flash(wfe_hex);
        for (ph = 0; ph < rst360_phases; ph = ph + 1) begin
          rst_n = 1'b0; repeat (2) @(posedge clk);
          @(negedge clk); #1; rst_n = 1'b1;
          repeat (4400) @(posedge clk); // wait for slowDiv=1 0x03 line 0 refill + WFI sleep!
          #(ph * clk_period_ns / rst360_phases);
          rst_n = 1'b0; #(T2_SETTLE_NS);
          if (uio_oe !== 8'h00 || uio_out !== 8'h00 || has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
            $display("[FAIL RST360-WFE] assert ph=%0d/%0d: uo=%h uio_out=%h uio_oe=%h",
                     ph, rst360_phases, uo_out, uio_out, uio_oe);
            rst360_errs = rst360_errs + 1;
          end
          #(2.0 * clk_period_ns);
          rst_n = 1'b1;
          for (k = 0; k < 24; k = k + 1) begin
            @(posedge clk); #1;
            if (has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
              $display("[FAIL RST360-WFE] post-release ph=%0d/%0d cyc=%0d: uo=%h uio_out=%h uio_oe=%h",
                       ph, rst360_phases, k, uo_out, uio_out, uio_oe);
              rst360_errs = rst360_errs + 1;
            end
          end
          if (flash_cs_n !== 1'b0) begin
            $display("[FAIL RST360-WFE] reboot hang ph=%0d/%0d: flash_cs_n=%b (exp 0)",
                     ph, rst360_phases, flash_cs_n);
            rst360_errs = rst360_errs + 1;
          end
        end
        $display("  [RST360 1C] WFE Sleep (%0d/%0d phases): %s",
                 rst360_phases, rst360_phases, (rst360_errs == e0) ? "PASS" : "FAIL");
      end

      // 1D: Active PSRAM Access + FULL reboot check!
      if (run_rst360_ext) begin : rst360_psram_blk
        integer e0;
        e0 = rst360_errs;
        clear_and_load_flash(pwm_psram_hex);
        for (ph = 0; ph < rst360_phases; ph = ph + 1) begin
          rst_n = 1'b0; repeat (2) @(posedge clk);
          @(negedge clk); #1; rst_n = 1'b1;
          wcyc = 0;
          while (!(psram_cs_n === 1'b0 && uo_out === 8'h05) && wcyc < 10000) begin
            @(posedge clk); #1; wcyc = wcyc + 1;
            if (has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
              if (ph == 0)
                $display("[FAIL RST360-PSRAM] X-prop during boot @ cyc=%0d", wcyc);
              rst360_errs = rst360_errs + 1;
              wcyc = 99999;
            end
          end
          if (wcyc >= 10000) begin
            $display("[FAIL RST360-PSRAM] Did not reach active PSRAM within 10000 cycs (uo=%h pCS#=%b)", uo_out, psram_cs_n);
            rst360_errs = rst360_errs + 1;
            ph = rst360_phases;
          end else begin
            #(ph * clk_period_ns / rst360_phases);
            rst_n = 1'b0; #(T2_SETTLE_NS);
            if (uio_oe !== 8'h00 || uio_out !== 8'h00 || has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
              $display("[FAIL RST360-PSRAM] assert ph=%0d/%0d: uo=%h uio_out=%h uio_oe=%h",
                       ph, rst360_phases, uo_out, uio_out, uio_oe);
              rst360_errs = rst360_errs + 1;
            end
            #(2.0 * clk_period_ns);
            rst_n = 1'b1;
            for (k = 0; k < 24; k = k + 1) begin
              @(posedge clk); #1;
              if (has_xz8(uo_out) || has_xz8(uio_out) || has_xz8(uio_oe)) begin
                $display("[FAIL RST360-PSRAM] post-release ph=%0d/%0d cyc=%0d", ph, rst360_phases, k);
                rst360_errs = rst360_errs + 1;
              end
            end
            if (flash_cs_n !== 1'b0) begin
              $display("[FAIL RST360-PSRAM] reboot hang ph=%0d/%0d: flash_cs_n=%b (exp 0)",
                       ph, rst360_phases, flash_cs_n);
              rst360_errs = rst360_errs + 1;
            end
          end
        end
        $display("  [RST360 1D] Active PSRAM (%0d/%0d phases): %s",
                 rst360_phases, rst360_phases, (rst360_errs == e0) ? "PASS" : "FAIL");
      end

      rst360_errs = rst360_errs + err_t4_flash_cmd + err_r1_mode + err_r6_fight;
      $display("[RST360 AUDIT] Total 360-deg async-reset errors: %0d (t4=%0d r1=%0d r6=%0d)",
               rst360_errs, err_t4_flash_cmd, err_r1_mode, err_r6_fight);
    end

    // -------------------------------------------------------------------------
    // PART 2: Full End-to-End Flash XIP Functional Suite + WDT Warm-Reset Recovery
    // -------------------------------------------------------------------------
    if (run_func) begin
      $display("--- PART 2: FULL END-TO-END FLASH XIP FUNCTIONAL SUITE + WDT RECOVERY ---");
      tb_boot_mode = 2'b00;
      clear_and_load_flash(hex_file);
      stat_fl_03_txns = 0; stat_fl_eb_txns = 0;
      stat_ps_rd = 0; stat_ps_wr = 0;
      err_t4_flash_cmd = 0; err_r1_mode = 0; err_r6_fight = 0;
      err_x_pin = 0; err_r7_mutex = 0; err_r6_desel = 0;
      spi_cap_cnt = 0; raw_spi_phase = 1'b0;
      stg6_rx = 0; stg8_m1 = 0; stgA_flt = 0; wdt_saw_b = 0; wdt_saw_rst = 0;
      func_done = 0; func_passed = 0; last_uo = 8'hFF;

      rst_n = 1'b0; ena = 1'b1; ui_in_drv = 8'h12;
      repeat (4) @(posedge clk);
      @(negedge clk); #1;
      rst_n = 1'b1;
      monitors_en = 1'b1;

      for (cyc = 1; cyc <= max_cyc && !func_done; cyc = cyc + 1) begin
        @(posedge clk); #1;

        if (err_x_pin >= 5) begin
          $display("[FAIL FUNC] Aborting on X-propagation @ cyc=%0d: uo=%h uio_out=%h uio_oe=%h",
                   cyc, uo_out, uio_out, uio_oe);
          func_errs = func_errs + 1;
          func_done = 1'b1;
        end

        // Stage 6: Send 2 real external UART RX bytes (0xA5 then 0x3C -> triggers rxOverrun!)
        if (uo_out === 8'h06 && !stg6_rx) begin
          stg6_rx = 1'b1;
          repeat (20) @(posedge clk);
          send_uart_rx_byte(8'hA5);
          send_uart_rx_byte(8'h3C);
        end

        // Stage 8: External pin-edge wake on ui_in[2] + arm Raw SPI capture/responder!
        if (uo_out === 8'h08 && !stg8_m1) begin
          stg8_m1 = 1'b1;
          repeat (650) @(posedge clk);
          raw_spi_phase = 1'b1;
          ui_in_drv[2] = 1'b1; repeat (6) @(posedge clk); ui_in_drv[2] = 1'b0;
        end

        if (uo_out === 8'h09) raw_spi_phase = 1'b0;

        // Stage 0xA: SafeGuard fault pulse on ui_in[5] -> latches CSR 0x7C0 bit 1!
        if (uo_out === 8'h0A && !stgA_flt) begin
          stgA_flt = 1'b1;
          repeat (40) @(posedge clk);
          ui_in_drv[5] = 1'b1;
          repeat (16) @(posedge clk);
          ui_in_drv[5] = 1'b0;
        end

        // Stage 0xB -> track WDT warm-reset (uo_out returns to 0x00, then recovers to 0x8E!)
        if (uo_out === 8'h0B) wdt_saw_b = 1'b1;
        if (wdt_saw_b && uo_out === 8'h00) wdt_saw_rst = 1'b1;

        if (uo_out !== last_uo) begin
          $display("  [FUNC] cyc=%6d uo_out=0x%02h (fl03=%0d flEB=%0d psRd=%0d psWr=%0d spi=%0d)",
                   cyc, uo_out, stat_fl_03_txns, stat_fl_eb_txns, stat_ps_rd, stat_ps_wr, spi_cap_cnt);
          last_uo = uo_out;
        end

        if (uo_out === 8'h8E) begin
          func_done   = 1'b1;
          func_passed = 1'b1;
        end else if (uo_out === 8'h8F) begin
          $display("[FAIL FUNC] Firmware reported FAIL (uo_out=0x8F) @ cyc=%0d", cyc);
          func_errs = func_errs + 1;
          func_done = 1'b1;
        end
      end

      monitors_en = 1'b0;
      #2;
      if (!func_done) begin
        $display("[FAIL FUNC] Timeout after %0d cycles (last uo_out=0x%02h)", max_cyc, uo_out);
        func_errs = func_errs + 1;
      end

      if (func_passed) begin
        if (stat_fl_03_txns < 2 || stat_fl_eb_txns < 1) begin
          $display("[FAIL QSPI] Expected >=2 0x03 txns (cold + WDT warm boot) & >=1 0xEB (got 03=%0d EB=%0d)",
                   stat_fl_03_txns, stat_fl_eb_txns);
          func_errs = func_errs + 1;
        end
        if (!wdt_saw_b || !wdt_saw_rst) begin
          $display("[FAIL WDT] Expected WDT warm-reset cycle (saw_b=%b saw_rst=%b)", wdt_saw_b, wdt_saw_rst);
          func_errs = func_errs + 1;
        end
        if (spi_cap_cnt < 5 ||
            spi_cap_bytes[0] !== 8'hA5 || spi_cap_bytes[1] !== 8'h3C ||
            spi_cap_bytes[2] !== 8'h5A || spi_cap_bytes[3] !== 8'hC3 ||
            spi_cap_bytes[4] !== 8'h69) begin
          $display("[FAIL SPI] Modes 0-3 capture mismatch: cnt=%0d bytes=(%h,%h,%h,%h,%h)",
                   spi_cap_cnt, spi_cap_bytes[0], spi_cap_bytes[1], spi_cap_bytes[2],
                   spi_cap_bytes[3], spi_cap_bytes[4]);
          func_errs = func_errs + 1;
        end
      end

      func_errs = func_errs + err_t4_flash_cmd + err_r1_mode + err_r6_fight +
                  err_x_pin + err_r7_mutex + err_r6_desel;
      $display("[FUNC STATS] cyc=%0d fl03=%0d flEB=%0d psRd=%0d psWr=%0d spi=%0d wdt_warm=%b",
               cyc, stat_fl_03_txns, stat_fl_eb_txns, stat_ps_rd, stat_ps_wr, spi_cap_cnt, wdt_saw_rst);
      $display("[FUNC ERRORS] total=%0d (x=%0d t4=%0d r1=%0d r6_fight=%0d r6_desel=%0d r7=%0d)",
               func_errs, err_x_pin, err_t4_flash_cmd, err_r1_mode, err_r6_fight,
               err_r6_desel, err_r7_mutex);
    end

    // -------------------------------------------------------------------------
    // PART 3: All-4 Boot-Strap Modes Audit (00, 01, 10, 11 SRAM-Free Safe-Boot!)
    // -------------------------------------------------------------------------
    if (run_straps) begin
      $display("--- PART 3: ALL-4 BOOT-STRAP MODES AUDIT (00, 01, 10, 11) ---");
      clear_and_load_flash(strap_hex);
      for (bm = 0; bm < 4; bm = bm + 1) begin
        tb_boot_mode = bm[1:0];
        raw_spi_phase = 1'b0;
        rst_n = 1'b0; ena = 1'b1;
        ui_in_drv = {bm[1:0], 6'b010010}; // strap in ui_in[7:6]!
        repeat (4) @(posedge clk);
        @(negedge clk); #1;
        rst_n = 1'b1;
        wcyc = 0;
        // Wait for expected upper-nibble signature (or Mode 10 uio_out==0xA5)!
        while (wcyc < 18000 &&
               !((bm == 0 && uo_out === 8'h8E) ||
                 (bm == 1 && uo_out[7:4] === 4'h9) ||
                 (bm == 2 && uo_out[7:4] === 4'hA && uio_out === 8'hA5 && uio_oe === 8'hFF) ||
                 (bm == 3 && uo_out === 8'hFE))) begin
          @(posedge clk); #1; wcyc = wcyc + 1;
        end
        if (wcyc >= 18000) begin
          $display("  [FAIL STRAP %b] Timeout! uo_out=0x%02h uio_out=0x%02h uio_oe=0x%02h",
                   bm[1:0], uo_out, uio_out, uio_oe);
          strap_errs = strap_errs + 1;
        end else begin
          $display("  [STRAP %b] PASS in %0d cycs (uo_out=0x%02h uio_out=0x%02h uio_oe=0x%02h)",
                   bm[1:0], wcyc, uo_out, uio_out, uio_oe);
        end
      end
      tb_boot_mode = 2'b00;
      $display("[STRAP AUDIT] Total strap errors: %0d", strap_errs);
    end

    $display("======================================================================");
    if (t2_errs == 0 && rst360_errs == 0 && func_errs == 0 && strap_errs == 0 && (!run_func || func_passed))
      $display("ALL_QUARTZ_SIGNOFF_TESTS_PASSED");
    else
      $display("QUARTZ_SIGNOFF_TESTS_FAILED (t2=%0d rst360=%0d func=%0d strap=%0d)",
               t2_errs, rst360_errs, func_errs, strap_errs);
    $display("======================================================================");
    $finish;
  end
endmodule
