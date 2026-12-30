`timescale 1ns/1ps
// =============================================================================
// BaoInk-X4P — Strictly 8-Port Blackbox Co-Simulation Testbench for TTIHP27a
// (`tt_um_tv0bio_harvard` Pass-5D, RTL & ihp-sg13cmos5l Gate-Level Netlist)
// Wave-3 Full Closure Edition (Stages 1..7 + Timing-Stress GLS Mode)
// =============================================================================
// Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
// BootPort : 2'b00 (Stock TT QSPI PMOD, ui_in[7:6] = 2'b00 static across rst_n)
//
// Plusargs:
//   +HEX_FILE=<path>        Firmware hex image
//   +RAW_RT_DLY_NS=<float>  0.0 (Run A/B cycle-exact) or 19.0 (Run C timing stress)
//   +CS_SKEW_NS=<float>     CS#-vs-SCK skew when RAW_RT_DLY_NS > 0 (default 6.0 ns)
//   +SLAVE_TV_NS=<float>    Slave t_V when RAW_RT_DLY_NS > 0 (default 2.0 ns)
//
// Behavioral Wire-Level Checkers & Peripheral Models:
//   1. W25Q128JV QSPI Flash (CS0#=uio[0]) + T4 Flash Read-Only checker
//   2. APS6404L QSPI PSRAM (CS1#=uio[6], 0x03/0xEB read & 0x02/0x38 write)
//   3. Explicit TS3A5018 SPDT EPD Mux (PF5 epd_bus_sel_bao) + Contention Checker
//   4. 3-Batch EPD SPI Checker (CS2#=uio[7]: SSD1677 + UC8179 + UC8279 w/ VER[2]=0x42,
//      48-byte RMTP 0xA2 OTP readback, 49-byte 0x20 LUT burst, 0x11 DSP, 0x12 DRF)
//   5. Continuous R7 3-Way CS# Mutex Checker (CS0# / CS1# / CS2#)
//   6. Open-Drain I2C Bus + Slaves: BM8563 (0x51), CW2017 (0x63: 3850mV & 4350mV), GT911 (0x5D)
//   7. 1-Bit Sigma-Delta RC ADC Plant (VDD=3.318V, V_IN=1.925V nom & 2.175V Rev C HV-LiPo)
//   8. Frontlight PWM Monitor (uo_out[7]: active gamma duty + 0 during sleep/fault/WDT)
//   9. Non-Vacuous WFE Sleep Monitor (>= 100 quiescent cycles before ui_in[3] wake)
//  10. Active Dual-CPU Baochip-1x BFM (PF5 handover + 16B UART0 tile push + ACK 0x5A)
//  11. SafeGuard Fault (ui_in[5] -> CSR 0x7C0[1]) + WDT Warm-Reset Recovery (CSR 0x7C0[0])
//  12. Strict 0-X / 0-Z Output Pad Monitor after reset release
// =============================================================================

module aps6404l_psram_model #(
  parameter integer MEM_BYTES = 4096,
  parameter integer ADDR_MASK = 4095,
  parameter real    T_V_NS    = 0.0
) (
  input  wire       rst_n,
  input  wire       cs_n,
  input  wire       sck,
  input  wire [3:0] sd_in,
  input  wire [3:0] sd_in_oe,
  output reg  [3:0] sd_out,
  output reg        sd_out_oe
);
  reg [7:0]  mem [0:MEM_BYTES-1];
  integer    cnt;
  reg [7:0]  cmd;
  reg [23:0] addr;
  reg [3:0]  wr_hi_nib;
  reg [7:0]  wr_sh1;
  integer    txns_03, txns_eb, txns_02, txns_38;
  integer    err_illegal_cmd, err_r1_mode;

  integer i;
  initial begin
    for (i = 0; i < MEM_BYTES; i = i + 1) mem[i] = 8'h00;
    sd_out          = 4'h0;
    sd_out_oe       = 1'b0;
    cnt             = 0;
    cmd             = 8'h00;
    addr            = 24'h0;
    wr_hi_nib       = 4'h0;
    wr_sh1          = 8'h00;
    txns_03         = 0;
    txns_eb         = 0;
    txns_02         = 0;
    txns_38         = 0;
    err_illegal_cmd = 0;
    err_r1_mode     = 0;
  end

  always @(posedge cs_n or negedge rst_n) begin
    if (!rst_n || cs_n) begin
      cnt       <= 0;
      cmd       <= 8'h00;
      sd_out_oe <= 1'b0;
      sd_out    <= 4'h0;
    end
  end

  always @(posedge sck) if (rst_n && !cs_n) begin
    if (cnt < 8) begin
      cmd <= {cmd[6:0], sd_in[0]};
      if (cnt == 7) begin
        case ({cmd[6:0], sd_in[0]})
          8'h03: txns_03 <= txns_03 + 1;
          8'hEB: txns_eb <= txns_eb + 1;
          8'h02: txns_02 <= txns_02 + 1;
          8'h38: txns_38 <= txns_38 + 1;
          default: err_illegal_cmd <= err_illegal_cmd + 1;
        endcase
      end
      cnt <= cnt + 1;
    end else if (cmd == 8'h03) begin
      if (cnt < 32) addr <= {addr[22:0], sd_in[0]};
      cnt <= cnt + 1;
    end else if (cmd == 8'hEB) begin
      if (cnt < 14) addr <= {addr[19:0], sd_in};
      else if (cnt == 14 || cnt == 15) begin
        if (sd_in !== 4'hF || sd_in_oe !== 4'hF) err_r1_mode <= err_r1_mode + 1;
      end
      cnt <= cnt + 1;
    end else if (cmd == 8'h38) begin
      if (cnt < 14) begin
        addr <= {addr[19:0], sd_in};
      end else begin
        if (((cnt - 14) & 1) == 0) begin
          wr_hi_nib <= sd_in;
        end else begin
          mem[(addr + ((cnt - 14) / 2)) & ADDR_MASK] <= {wr_hi_nib, sd_in};
        end
      end
      cnt <= cnt + 1;
    end else if (cmd == 8'h02) begin
      if (cnt < 32) begin
        addr <= {addr[22:0], sd_in[0]};
      end else begin
        wr_sh1 <= {wr_sh1[6:0], sd_in[0]};
        if (((cnt - 32) & 7) == 7) begin
          mem[(addr + ((cnt - 32) / 8)) & ADDR_MASK] <= {wr_sh1[6:0], sd_in[0]};
        end
      end
      cnt <= cnt + 1;
    end
  end

  always @(negedge sck) if (rst_n && !cs_n) begin : ps_drv
    reg [7:0] b;
    reg [3:0] nxt_out;
    integer   bi;
    if (cmd == 8'h03 && cnt >= 32) begin
      bi      = (cnt - 32) % 8;
      b       = mem[(addr + (cnt - 32) / 8) & ADDR_MASK];
      nxt_out = {2'b00, b[7 - bi], 1'b0};
      if (T_V_NS > 0.0) begin
        sd_out_oe <= #(T_V_NS) 1'b1;
        sd_out    <= #(T_V_NS) nxt_out;
      end else begin
        sd_out_oe <= 1'b1;
        sd_out    <= nxt_out;
      end
    end else if (cmd == 8'hEB && cnt >= 20) begin
      b       = mem[(addr + (cnt - 20) / 2) & ADDR_MASK];
      nxt_out = ((cnt - 20) & 1) ? b[3:0] : b[7:4];
      if (T_V_NS > 0.0) begin
        sd_out_oe <= #(T_V_NS) 1'b1;
        sd_out    <= #(T_V_NS) nxt_out;
      end else begin
        sd_out_oe <= 1'b1;
        sd_out    <= nxt_out;
      end
    end else begin
      sd_out_oe <= 1'b0;
      sd_out    <= 4'h0;
    end
  end
endmodule


module tb_x4pro_ttihp27a;
  localparam real    CLK_HALF_NS   = 10.416667; // 48.0 MHz
  localparam real    CLK_PER_NS    = 20.833333;
  localparam real    I2C_FALL_NS   = 2.0;
  localparam real    I2C_RISE_NS   = 40.0;
  localparam integer MAX_CYC       = 600000;
  localparam integer TILE_BYTES    = 64;
  localparam integer PUSH_BYTES    = 16;
  localparam integer UC82_LUT_LEN  = 49;
  localparam integer UC82_RMTP_LEN = 49;

  // Runtime timing-stress controls (0.0 ns for Run A/B; 19.0 ns + 6.0 ns skew + 2.0 ns t_V for Run C!)
  real raw_rt_dly_ns = 0.0;
  real cs_skew_ns    = 6.0;
  real slave_tv_ns   = 2.0;
  real dly_out       = 0.0;
  real dly_out_cs    = 0.0;
  real dly_in        = 0.0;
  real slave_tv      = 0.0;
  reg  use_dly       = 1'b0;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;

  // ===========================================================================
  // 1. QSPI / RAW_SPI Bus Wiring + TS3A5018 Mux + Configurable Timing-Stress Shell
  // ===========================================================================
  wire       fl_cs_n     = (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1;
  wire       ps_cs_n     = (uio_oe[6] === 1'b1) ? uio_out[6] : 1'b1;
  wire       epd_cs_n    = (uio_oe[7] === 1'b1) ? uio_out[7] : 1'b1;
  wire       dut_sck     = (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0;
  wire       dut_mosi    = (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b1;
  wire [3:0] bus_sd_in   = {
    (uio_oe[5] === 1'b1) ? uio_out[5] : 1'b1,
    (uio_oe[4] === 1'b1) ? uio_out[4] : 1'b1,
    (uio_oe[2] === 1'b1) ? uio_out[2] : 1'b1,
    (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b1
  };
  wire [3:0] bus_sd_oe   = {
    (uio_oe[5] === 1'b1),
    (uio_oe[4] === 1'b1),
    (uio_oe[2] === 1'b1),
    (uio_oe[1] === 1'b1)
  };

  // Explicit 2x TS3A5018RSVR SPDT Analog Mux (PF5 epd_bus_sel_bao: 0=TTIHP27a, 1=Baochip-1x)
  reg  epd_bus_sel_bao = 1'b0; // 100k PD -> defaults 0 (TTIHP27a autonomous ownership)
  reg  bao_epd_cs_n    = 1'b1;
  reg  bao_epd_sck     = 1'b0;
  reg  bao_epd_mosi    = 1'b1;
  reg  bao_epd_dc_n    = 1'b1;
  reg  bao_epd_rst_n   = 1'b1;

  wire dut_epd_dc_n  = (rst_n && (uo_out[0] === 1'b0 || uo_out[0] === 1'b1)) ? uo_out[0] : 1'b1;
  wire dut_epd_rst_n = (rst_n && (uo_out[1] === 1'b0 || uo_out[1] === 1'b1)) ? uo_out[1] : 1'b1;

  wire mux_epd_cs_n  = epd_bus_sel_bao ? bao_epd_cs_n  : epd_cs_n;
  wire mux_epd_sck   = epd_bus_sel_bao ? bao_epd_sck   : dut_sck;
  wire mux_epd_mosi  = epd_bus_sel_bao ? bao_epd_mosi  : dut_mosi;
  wire mux_epd_dc_n  = epd_bus_sel_bao ? bao_epd_dc_n  : dut_epd_dc_n;
  wire mux_epd_rst_n = epd_bus_sel_bao ? bao_epd_rst_n : dut_epd_rst_n;

  // Outgoing transport delays (+6.0 ns CS#-vs-SCK skew in Run C timing-stress mode!)
  reg       ext_fl_cs_n_dly = 1'b1, ext_ps_cs_n_dly = 1'b1, ext_sck_dly = 1'b0;
  reg [3:0] ext_sd_dly = 4'hF, ext_sd_oe_dly = 4'h0;
  reg       epd_cs_n_ext_dly = 1'b1, epd_sck_ext_dly = 1'b0, epd_mosi_ext_dly = 1'b1;
  reg       epd_dc_n_ext_dly = 1'b1, epd_rst_n_ext_dly = 1'b1;

  always @(fl_cs_n)        ext_fl_cs_n_dly   <= #(dly_out_cs) fl_cs_n;
  always @(ps_cs_n)        ext_ps_cs_n_dly   <= #(dly_out_cs) ps_cs_n;
  always @(dut_sck)        ext_sck_dly       <= #(dly_out)    dut_sck;
  always @(bus_sd_in[0])   ext_sd_dly[0]     <= #(dly_out)    bus_sd_in[0];
  always @(bus_sd_in[1])   ext_sd_dly[1]     <= #(dly_out)    bus_sd_in[1];
  always @(bus_sd_in[2])   ext_sd_dly[2]     <= #(dly_out)    bus_sd_in[2];
  always @(bus_sd_in[3])   ext_sd_dly[3]     <= #(dly_out)    bus_sd_in[3];
  always @(bus_sd_oe[0])   ext_sd_oe_dly[0]  <= #(dly_out)    bus_sd_oe[0];
  always @(bus_sd_oe[1])   ext_sd_oe_dly[1]  <= #(dly_out)    bus_sd_oe[1];
  always @(bus_sd_oe[2])   ext_sd_oe_dly[2]  <= #(dly_out)    bus_sd_oe[2];
  always @(bus_sd_oe[3])   ext_sd_oe_dly[3]  <= #(dly_out)    bus_sd_oe[3];

  always @(mux_epd_cs_n)   epd_cs_n_ext_dly  <= #(dly_out_cs) mux_epd_cs_n;
  always @(mux_epd_sck)    epd_sck_ext_dly   <= #(dly_out)    mux_epd_sck;
  always @(mux_epd_mosi)   epd_mosi_ext_dly  <= #(dly_out)    mux_epd_mosi;
  always @(mux_epd_dc_n)   epd_dc_n_ext_dly  <= #(dly_out)    mux_epd_dc_n;
  always @(mux_epd_rst_n)  epd_rst_n_ext_dly <= #(dly_out)    mux_epd_rst_n;

  wire       ext_fl_cs_n   = use_dly ? ext_fl_cs_n_dly   : fl_cs_n;
  wire       ext_ps_cs_n   = use_dly ? ext_ps_cs_n_dly   : ps_cs_n;
  wire       ext_sck       = use_dly ? ext_sck_dly       : dut_sck;
  wire [3:0] ext_sd        = use_dly ? ext_sd_dly        : bus_sd_in;
  wire [3:0] ext_sd_oe     = use_dly ? ext_sd_oe_dly     : bus_sd_oe;

  wire       epd_cs_n_ext  = use_dly ? epd_cs_n_ext_dly  : mux_epd_cs_n;
  wire       epd_sck_ext   = use_dly ? epd_sck_ext_dly   : mux_epd_sck;
  wire       epd_mosi_ext  = use_dly ? epd_mosi_ext_dly  : mux_epd_mosi;
  wire       epd_dc_n_ext  = use_dly ? epd_dc_n_ext_dly  : mux_epd_dc_n;
  wire       epd_rst_n_ext = use_dly ? epd_rst_n_ext_dly : mux_epd_rst_n;

  wire [3:0] fl_sd_out, ps_sd_out;
  wire       fl_sd_oe,  ps_sd_oe;

  // Slave t_V + return-path TT-mux delay (0.0 ns in Run A/B; 2.0 ns t_V + 9.5 ns in = 21.0 ns RT in Run C!)
  reg [3:0] fl_sd_tv = 4'h0, ps_sd_tv = 4'h0;
  reg       fl_oe_tv = 1'b0, ps_oe_tv = 1'b0;
  always @(fl_sd_out[0]) fl_sd_tv[0] <= #(slave_tv) fl_sd_out[0];
  always @(fl_sd_out[1]) fl_sd_tv[1] <= #(slave_tv) fl_sd_out[1];
  always @(fl_sd_out[2]) fl_sd_tv[2] <= #(slave_tv) fl_sd_out[2];
  always @(fl_sd_out[3]) fl_sd_tv[3] <= #(slave_tv) fl_sd_out[3];
  always @(fl_sd_oe)     fl_oe_tv    <= #(slave_tv) fl_sd_oe;
  always @(ps_sd_out[0]) ps_sd_tv[0] <= #(slave_tv) ps_sd_out[0];
  always @(ps_sd_out[1]) ps_sd_tv[1] <= #(slave_tv) ps_sd_out[1];
  always @(ps_sd_out[2]) ps_sd_tv[2] <= #(slave_tv) ps_sd_out[2];
  always @(ps_sd_out[3]) ps_sd_tv[3] <= #(slave_tv) ps_sd_out[3];
  always @(ps_sd_oe)     ps_oe_tv    <= #(slave_tv) ps_sd_oe;

  wire [3:0] fl_sd_eff = use_dly ? fl_sd_tv : fl_sd_out;
  wire       fl_oe_eff = use_dly ? fl_oe_tv : fl_sd_oe;
  wire [3:0] ps_sd_eff = use_dly ? ps_sd_tv : ps_sd_out;
  wire       ps_oe_eff = use_dly ? ps_oe_tv : ps_sd_oe;

  reg epd_miso_raw = 1'b1;
  reg epd_miso_oe  = 1'b0;

  // SN74LVC1G125 + TS3A5018 isolation: EPD MISO ONLY reaches TT_QSPI_SD1 when PF5==0 AND CS2#==0!
  wire epd_miso_ext_en = (!epd_bus_sel_bao) && epd_miso_oe && (epd_cs_n_ext === 1'b0);

  wire [3:0] slave_bus_sd =
    (!ext_fl_cs_n && fl_oe_eff) ? fl_sd_eff :
    (!ext_ps_cs_n && ps_oe_eff) ? ps_sd_eff :
    (epd_miso_ext_en)           ? {2'b00, epd_miso_raw, 1'b0} : 4'h0;
  wire slave_bus_oe =
    (!ext_fl_cs_n && fl_oe_eff) || (!ext_ps_cs_n && ps_oe_eff) || epd_miso_ext_en;

  reg [3:0] slave_bus_sd_dly = 4'h0;
  reg       slave_bus_oe_dly = 1'b0;
  always @(slave_bus_sd[0]) slave_bus_sd_dly[0] <= #(dly_in) slave_bus_sd[0];
  always @(slave_bus_sd[1]) slave_bus_sd_dly[1] <= #(dly_in) slave_bus_sd[1];
  always @(slave_bus_sd[2]) slave_bus_sd_dly[2] <= #(dly_in) slave_bus_sd[2];
  always @(slave_bus_sd[3]) slave_bus_sd_dly[3] <= #(dly_in) slave_bus_sd[3];
  always @(slave_bus_oe)    slave_bus_oe_dly    <= #(dly_in) slave_bus_oe;

  wire [3:0] ret_sd = use_dly ? slave_bus_sd_dly : slave_bus_sd;
  wire       ret_oe = use_dly ? slave_bus_oe_dly : slave_bus_oe;

  wire sd0_in = ret_oe ? ret_sd[0] : bus_sd_in[0];
  wire sd1_in = ret_oe ? ret_sd[1] : bus_sd_in[1];
  wire sd2_in = ret_oe ? ret_sd[2] : bus_sd_in[2];
  wire sd3_in = ret_oe ? ret_sd[3] : bus_sd_in[3];

  wire [7:0] uio_in = {2'b11, sd3_in, sd2_in, 1'b0, sd1_in, sd0_in, 1'b1};

  // Dedicated digital inputs ui_in[7:0] matching master_pin_and_arch_contract.json
  reg  epd_busy_pin   = 1'b0; // ui_in[0]: SSD1677 active-HIGH / UC8179 & UC8279 active-LOW
  reg  i2c_sda_bus    = 1'b1; // ui_in[1]: shared open-drain I2C0_SDA
  reg  adc_comp_in    = 1'b0; // ui_in[2]: qAdcAssist comparator output
  reg  wake_int_n_pin = 1'b1; // ui_in[3]: active-LOW button/GT911 wake (idle HIGH)
  reg  bao_uart_tx    = 1'b1; // ui_in[4]: Baochip-1x UART TX -> TT UART_RX (idle HIGH)
  reg  fault_in_pin   = 1'b0; // ui_in[5]: HW SafeGuard faultIn (idle LOW, pulsed in Stage 7a)
  // ui_in[7:6] = 2'b00 static across rst_n (bootPort = 00)
  wire [7:0] ui_in = {2'b00, fault_in_pin, bao_uart_tx, wake_int_n_pin,
                      adc_comp_in, i2c_sda_bus, epd_busy_pin};

  qspi_flash_model #(
    .FLASH_BYTES(16384),
    .ADDR_MASK  (16383),
    .T_V_NS     (0.0)
  ) u_flash (
    .rst_n    (rst_n),
    .cs_n     (ext_fl_cs_n),
    .sck      (ext_sck),
    .sd_in    (ext_sd),
    .sd_in_oe (ext_sd_oe),
    .sd_out   (fl_sd_out),
    .sd_out_oe(fl_sd_oe)
  );

  aps6404l_psram_model #(
    .MEM_BYTES(4096),
    .ADDR_MASK(4095),
    .T_V_NS   (0.0)
  ) u_psram (
    .rst_n    (rst_n),
    .cs_n     (ext_ps_cs_n),
    .sck      (ext_sck),
    .sd_in    (ext_sd),
    .sd_in_oe (ext_sd_oe),
    .sd_out   (ps_sd_out),
    .sd_out_oe(ps_sd_oe)
  );

  // Strictly 8-port blackbox DUT (identical for RTL and sg13cmos5l GLS!)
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
  // 2. Open-Drain I2C Bus + Slaves: BM8563 (0x51), CW2017 (0x63), GT911 (0x5D)
  // ===========================================================================
  reg  tb_vbat_hv  = 1'b0; // 0 = 3.85V nominal; 1 = 4.35V Rev C HV-LiPo (TW 236257)

  wire mst_scl_low = rst_n && (uo_out[2] === 1'b1);
  wire mst_sda_low = rst_n && (uo_out[3] === 1'b1);
  reg  slv_sda_low = 1'b0;

  wire raw_i2c_scl = ~mst_scl_low;
  wire raw_i2c_sda = ~(mst_sda_low | slv_sda_low);
  reg  i2c_scl_bus = 1'b1;

  always @(raw_i2c_scl) begin
    if (raw_i2c_scl === 1'b0) i2c_scl_bus <= #(I2C_FALL_NS) 1'b0;
    else                      i2c_scl_bus <= #(I2C_RISE_NS) 1'b1;
  end
  always @(raw_i2c_sda) begin
    if (raw_i2c_sda === 1'b0) i2c_sda_bus <= #(I2C_FALL_NS) 1'b0;
    else                      i2c_sda_bus <= #(I2C_RISE_NS) 1'b1;
  end

  localparam integer I2C_IDLE     = 0;
  localparam integer I2C_ADDR     = 1;
  localparam integer I2C_ADDR_ACK = 2;
  localparam integer I2C_RX_DATA  = 3;
  localparam integer I2C_RX_ACK   = 4;
  localparam integer I2C_TX_DATA  = 5;
  localparam integer I2C_TX_ACK   = 6;
  localparam integer I2C_DONE     = 7;

  localparam integer DEV_NONE     = 0;
  localparam integer DEV_BM8563   = 1;
  localparam integer DEV_CW2017   = 2;
  localparam integer DEV_GT911    = 3;

  integer    i2c_state       = I2C_IDLE;
  integer    i2c_dev         = DEV_NONE;
  integer    i2c_bit         = 0;
  reg        i2c_rw          = 1'b0;
  reg        i2c_ack_pend    = 1'b0;
  reg [7:0]  i2c_rx_sh       = 8'h00;
  reg [7:0]  i2c_tx_byte     = 8'hFF;
  reg [7:0]  bm_reg_ptr      = 8'h00;
  reg [7:0]  cw_reg_ptr      = 8'h00;
  reg [15:0] gt_reg_ptr      = 16'h0000;
  integer    i2c_wr_idx      = 0;
  reg [7:0]  gt_status_reg   = 8'h91; // ready(0x80) | homeKey(0x10) | 1 contact(0x01)

  integer    i2c_starts      = 0;
  integer    i2c_rep_starts  = 0;
  integer    i2c_stops       = 0;
  reg        bm8563_read_ok  = 1'b0;
  reg        cw2017_nom_ok   = 1'b0;
  reg        cw2017_hv_ok    = 1'b0;
  reg        gt911_16b_ok    = 1'b0;
  reg        gt911_read_ok   = 1'b0;
  reg        gt911_clr_ok    = 1'b0;
  integer    i2c_proto_errs  = 0;

  function [7:0] i2c_dev_read_byte;
    input integer dev;
    input [7:0]   r8;
    input [15:0]  r16;
    input         hv_mode;
    begin
      if (dev == DEV_BM8563) begin
        case (r8)
          8'h02:   i2c_dev_read_byte = 8'h45; // VL=0, BCD 45 sec
          8'h03:   i2c_dev_read_byte = 8'h32; // BCD 32 min
          8'h04:   i2c_dev_read_byte = 8'h14; // BCD 14 hr
          default: i2c_dev_read_byte = 8'h00;
        endcase
      end else if (dev == DEV_CW2017) begin
        if (!hv_mode) begin
          // Nominal 3850 mV -> raw14 = 12320 = 0x3020; SOC = 78% = 0x4E
          case (r8)
            8'h00:   i2c_dev_read_byte = 8'h0D;
            8'h02:   i2c_dev_read_byte = 8'h30;
            8'h03:   i2c_dev_read_byte = 8'h20;
            8'h04:   i2c_dev_read_byte = 8'h4E;
            default: i2c_dev_read_byte = 8'h00;
          endcase
        end else begin
          // Rev C 4.35 V HV-LiPo (TW 236257): 4350 mV -> raw14 = 13920 = 0x3660; SOC = 100% = 0x64
          case (r8)
            8'h00:   i2c_dev_read_byte = 8'h0D;
            8'h02:   i2c_dev_read_byte = 8'h36;
            8'h03:   i2c_dev_read_byte = 8'h60;
            8'h04:   i2c_dev_read_byte = 8'h64;
            default: i2c_dev_read_byte = 8'h00;
          endcase
        end
      end else if (dev == DEV_GT911) begin
        case (r16)
          16'h814E: i2c_dev_read_byte = gt_status_reg;
          16'h8150: i2c_dev_read_byte = 8'h78; // rawX_lo = 120
          16'h8151: i2c_dev_read_byte = 8'h00;
          16'h8152: i2c_dev_read_byte = 8'h80; // rawY_lo = 640
          16'h8153: i2c_dev_read_byte = 8'h02;
          16'h8154: i2c_dev_read_byte = 8'h20;
          16'h8155: i2c_dev_read_byte = 8'h00;
          default:  i2c_dev_read_byte = 8'h00;
        endcase
      end else begin
        i2c_dev_read_byte = 8'hFF;
      end
    end
  endfunction

  always @(negedge i2c_sda_bus) if (rst_n && i2c_scl_bus === 1'b1) begin
    if (i2c_state != I2C_IDLE) i2c_rep_starts = i2c_rep_starts + 1;
    i2c_starts   = i2c_starts + 1;
    i2c_state    = I2C_ADDR;
    i2c_bit      = 0;
    i2c_wr_idx   = 0;
    i2c_ack_pend = 1'b0;
    slv_sda_low  = 1'b0;
  end

  always @(posedge i2c_sda_bus) if (rst_n && i2c_scl_bus === 1'b1) begin
    if (i2c_state != I2C_IDLE) i2c_stops = i2c_stops + 1;
    i2c_state    = I2C_IDLE;
    i2c_dev      = DEV_NONE;
    i2c_bit      = 0;
    i2c_ack_pend = 1'b0;
    slv_sda_low  = 1'b0;
  end

  always @(posedge i2c_scl_bus) if (rst_n) begin : i2c_sample
    reg [7:0] b_now;
    case (i2c_state)
      I2C_ADDR: begin
        b_now     = {i2c_rx_sh[6:0], i2c_sda_bus};
        i2c_rx_sh = b_now;
        i2c_bit   = i2c_bit + 1;
        if (i2c_bit == 8) begin
          i2c_bit = 0;
          i2c_rw  = b_now[0];
          case (b_now[7:1])
            7'h51: begin i2c_dev = DEV_BM8563; i2c_ack_pend = 1'b1; end
            7'h63: begin i2c_dev = DEV_CW2017; i2c_ack_pend = 1'b1; end
            7'h5D: begin i2c_dev = DEV_GT911;  i2c_ack_pend = 1'b1; end
            default: begin
              i2c_dev        = DEV_NONE;
              i2c_ack_pend   = 1'b0;
              i2c_proto_errs = i2c_proto_errs + 1;
            end
          endcase
          i2c_state = I2C_ADDR_ACK;
        end
      end

      I2C_ADDR_ACK: begin
        if (i2c_ack_pend) begin
          i2c_bit = 0;
          if (i2c_rw) begin
            i2c_tx_byte = i2c_dev_read_byte(i2c_dev,
                            (i2c_dev == DEV_BM8563) ? bm_reg_ptr : cw_reg_ptr,
                            gt_reg_ptr, tb_vbat_hv);
            i2c_state   = I2C_TX_DATA;
          end else begin
            i2c_wr_idx = 0;
            i2c_state  = I2C_RX_DATA;
          end
        end else begin
          i2c_state = I2C_DONE;
        end
      end

      I2C_RX_DATA: begin
        b_now     = {i2c_rx_sh[6:0], i2c_sda_bus};
        i2c_rx_sh = b_now;
        i2c_bit   = i2c_bit + 1;
        if (i2c_bit == 8) begin
          i2c_bit      = 0;
          i2c_ack_pend = 1'b1;
          if (i2c_dev == DEV_BM8563) begin
            if (i2c_wr_idx == 0) bm_reg_ptr = b_now;
            else                 bm_reg_ptr = bm_reg_ptr + 8'd1;
          end else if (i2c_dev == DEV_CW2017) begin
            if (i2c_wr_idx == 0) cw_reg_ptr = b_now;
            else                 cw_reg_ptr = cw_reg_ptr + 8'd1;
          end else if (i2c_dev == DEV_GT911) begin
            if (i2c_wr_idx == 0) begin
              gt_reg_ptr[15:8] = b_now;
            end else if (i2c_wr_idx == 1) begin
              gt_reg_ptr[7:0] = b_now;
              if (gt_reg_ptr == 16'h814E || gt_reg_ptr == 16'h8150) gt911_16b_ok = 1'b1;
            end else begin
              if (gt_reg_ptr == 16'h814E && b_now == 8'h00) begin
                gt_status_reg = 8'h00;
                gt911_clr_ok  = 1'b1;
              end
              gt_reg_ptr = gt_reg_ptr + 16'd1;
            end
          end
          i2c_wr_idx = i2c_wr_idx + 1;
          i2c_state  = I2C_RX_ACK;
        end
      end

      I2C_RX_ACK: begin
        i2c_bit   = 0;
        i2c_state = I2C_RX_DATA;
      end

      I2C_TX_DATA: begin
        i2c_bit = i2c_bit + 1;
        if (i2c_bit == 8) begin
          i2c_bit = 0;
          if (i2c_dev == DEV_BM8563) begin
            if (bm_reg_ptr == 8'h04) bm8563_read_ok = 1'b1;
            bm_reg_ptr = bm_reg_ptr + 8'd1;
          end else if (i2c_dev == DEV_CW2017) begin
            if (cw_reg_ptr == 8'h04) begin
              if (!tb_vbat_hv) cw2017_nom_ok = 1'b1;
              else             cw2017_hv_ok  = 1'b1;
            end
            cw_reg_ptr = cw_reg_ptr + 8'd1;
          end else if (i2c_dev == DEV_GT911) begin
            if (gt_reg_ptr == 16'h8155) gt911_read_ok = 1'b1;
            gt_reg_ptr = gt_reg_ptr + 16'd1;
          end
          i2c_state = I2C_TX_ACK;
        end
      end

      I2C_TX_ACK: begin
        if (i2c_sda_bus === 1'b0) begin
          i2c_tx_byte = i2c_dev_read_byte(i2c_dev,
                          (i2c_dev == DEV_BM8563) ? bm_reg_ptr : cw_reg_ptr,
                          gt_reg_ptr, tb_vbat_hv);
          i2c_bit     = 0;
          i2c_state   = I2C_TX_DATA;
        end else begin
          i2c_state = I2C_DONE;
        end
      end
      default: ;
    endcase
  end

  always @(negedge i2c_scl_bus) if (rst_n) begin
    case (i2c_state)
      I2C_ADDR_ACK, I2C_RX_ACK: slv_sda_low = i2c_ack_pend;
      I2C_TX_DATA:              slv_sda_low = ~i2c_tx_byte[7 - i2c_bit];
      default:                  slv_sda_low = 1'b0;
    endcase
  end

  // ===========================================================================
  // 3. 1-Bit Sigma-Delta RC ADC Plant (VDD_3V3 = 3.318 V, R1=R2=47k, C=2.2nF)
  //    Point 1: 3.85 V nom -> V_IN = 1.925 V (~594 / 1024)
  //    Point 2: 4.35 V Rev C HV-LiPo -> V_IN = 2.175 V (~671 / 1024)
  // ===========================================================================
  localparam real ADC_VDD     = 3.318; // Rev C MT3406 nominal VDD_3V3
  localparam real ADC_VIN_NOM = 1.925; // V_BAT = 3.85 V / 2
  localparam real ADC_VIN_HV  = 2.175; // V_BAT = 4.35 V / 2 (TW 236257 HV-LiPo ceiling)
  localparam real ADC_VTH     = 1.659; // sg13cmos5l_IOPadIn V_th = 0.50 * VDD_3V3
  localparam real ADC_ALPHA   = (20.833333e-9) / (47.0e3 * 2.2e-9);

  real    adc_vc         = 1.659;
  reg     prev_adc_fb    = 1'b0;
  integer adc_fb_toggles = 0;

  always @(posedge clk) begin : adc_plant
    real v_fb, v_in_now;
    if (!rst_n) begin
      adc_vc      <= 1.659;
      adc_comp_in <= 1'b0;
      prev_adc_fb <= 1'b0;
    end else begin
      v_in_now = tb_vbat_hv ? ADC_VIN_HV : ADC_VIN_NOM;
      v_fb     = (uo_out[6] === 1'b1) ? ADC_VDD : 0.0;
      if (uo_out[6] !== prev_adc_fb && (uo_out[6] === 1'b0 || uo_out[6] === 1'b1)) begin
        adc_fb_toggles = adc_fb_toggles + 1;
      end
      prev_adc_fb <= (uo_out[6] === 1'b1);
      adc_vc       = adc_vc + ADC_ALPHA * ((v_in_now - adc_vc) + (v_fb - adc_vc));
      if (adc_vc < 0.0)     adc_vc = 0.0;
      if (adc_vc > ADC_VDD) adc_vc = ADC_VDD;
      adc_comp_in <= (adc_vc >= ADC_VTH) ? 1'b1 : 1'b0;
    end
  end

  // ===========================================================================
  // 4. 3-Batch EPD SPI Checker (SSD1677 + UC8179 + UC8279, Mode 0, CS2#=uio[7])
  // ===========================================================================
  reg [7:0]  exp_tile_bw    [0:TILE_BYTES-1];
  reg [7:0]  exp_tile_old   [0:TILE_BYTES-1];
  reg [7:0]  exp_push_tile  [0:PUSH_BYTES-1];
  reg [7:0]  exp_push_xor   = 8'h00;
  reg [15:0] exp_tile_crc16 = 16'h0000;
  reg [15:0] exp_push_crc16 = 16'h0000;
  reg [7:0]  exp_uc82_lut   [0:UC82_LUT_LEN-1];

  // EPD personality: 0 = SSD1677 (BUSY HIGH), 1 = UC8179 (BUSY_N LOW), 2 = UC8279 (BUSY_N LOW)
  integer   epd_mode            = 0;
  integer   epd_rst_pulses      = 0;
  reg       epd_in_rst          = 1'b0;
  integer   epd_rst_start_cyc   = 0;
  integer   epd_busy_cnt        = 0;
  reg       epd_busy_active     = 1'b0;
  reg       epd_busy_trig       = 1'b0;
  reg       epd_busy_trig_q     = 1'b0;
  reg       epd_rst_trig        = 1'b0;
  reg       epd_rst_trig_q      = 1'b0;

  reg [7:0] epd_cur_cmd         = 8'h00;
  integer   epd_byte_idx        = 0;
  integer   epd_bit_cnt         = 0;
  reg [7:0] epd_rx_sh           = 8'h00;
  reg [7:0] epd_tx_byte         = 8'hFF;
  reg [7:0] epd_tx_sh           = 8'hFF;
  reg       epd_saw_ssd_dslp    = 1'b0;
  reg       epd_saw_uc_dslp     = 1'b0;
  reg       epd_saw_uc82_dslp   = 1'b0;

  // Stage 6 & 7 state flags needed by EPD checker
  reg       stage6_handover_done = 1'b0;
  reg       stage7_active        = 1'b0;

  // Protocol & pixel verification flags/counters
  reg       ssd_probe_ok        = 1'b0;
  reg       ssd_init_ok         = 1'b0;
  reg       ssd_win_ok          = 1'b0;
  reg       ssd_bw_ok           = 1'b0;
  reg       ssd_red_ok          = 1'b0;
  reg       ssd_ctrl2_full_ok   = 1'b0;
  reg       ssd_act_full_ok     = 1'b0;
  reg       ssd_part_ctrl1_ok   = 1'b0;
  reg       ssd_part_bw_ok      = 1'b0;
  reg       ssd_part_ctrl2_ok   = 1'b0;
  reg       ssd_part_act_ok     = 1'b0;

  reg       uc_probe_ok         = 1'b0;
  reg       uc_init_ok          = 1'b0;
  reg       uc_dtm1_ok          = 1'b0;
  reg       uc_dtm2_ok          = 1'b0;
  reg       uc_drf_ok           = 1'b0;

  reg       uc82_probe_ok       = 1'b0;
  reg       uc82_rmtp_ok        = 1'b0;
  reg       uc82_tres_ok        = 1'b0;
  reg       uc82_cdi_ok         = 1'b0;
  reg       uc82_pon_seen       = 1'b0;
  reg       uc82_psr_after_pon  = 1'b0;
  reg       uc82_lut_ok         = 1'b0;
  reg       uc82_dtm1_ok        = 1'b0;
  reg       uc82_dtm2_ok        = 1'b0;
  integer   uc82_dsp_cnt        = 0;
  reg       uc82_drf_ok         = 1'b0;
  integer   uc82_lut_match      = 0;
  integer   uc82_dtm1_match     = 0;
  integer   uc82_dtm2_match     = 0;

  reg       s6_epd_bw_ok        = 1'b0;
  reg       s6_epd_act_ok       = 1'b0;
  integer   s6_epd_bw_match     = 0;

  integer   epd_bw_match        = 0;
  integer   epd_red_match       = 0;
  integer   epd_dtm1_match      = 0;
  integer   epd_dtm2_match      = 0;
  integer   epd_part_bw_match   = 0;
  integer   epd_dc_errs         = 0;
  integer   epd_cs_glitches     = 0;
  integer   epd_proto_errs      = 0;
  integer   epd_max_cs_bytes    = 0;
  reg       epd_burst_chk_act   = 1'b0;
  integer   epd_burst_chk_len   = 0;
  integer   epd_burst_chk_exp   = 0;

  integer   cyc                 = 0;

  function [15:0] calc_crc16_hdlc_byte;
    input [15:0] crc_in;
    input [7:0]  d;
    integer b;
    reg [15:0] c;
    begin
      c = crc_in ^ {8'h00, d};
      for (b = 0; b < 8; b = b + 1) begin
        if (c[0]) c = (c >> 1) ^ 16'h8408;
        else      c = (c >> 1);
      end
      calc_crc16_hdlc_byte = c;
    end
  endfunction

  // EPD Hardware Reset Pulse Detector & 3-Batch Personality Switcher (frozen in Stage 7 WDT)
  always @(negedge epd_rst_n_ext) if (rst_n && cyc > 20 && !stage7_active) begin
    epd_in_rst        = 1'b1;
    epd_rst_start_cyc = cyc;
  end

  always @(posedge epd_rst_n_ext) if (rst_n && epd_in_rst && !stage7_active) begin
    epd_in_rst = 1'b0;
    if ((cyc - epd_rst_start_cyc) >= 16) begin
      epd_rst_pulses = epd_rst_pulses + 1;
      if (epd_saw_ssd_dslp && !epd_saw_uc_dslp) begin
        epd_mode = 1; // Batch 1: UC8179
      end else if (epd_saw_uc_dslp && !epd_saw_uc82_dslp) begin
        epd_mode = 2; // Batch 2: UC8279
      end else if (epd_saw_uc82_dslp) begin
        epd_mode = 0; // Back to SSD1677 for Stage 5 partial refresh & Stage 6 pushed tile blit
      end else begin
        epd_mode = 0;
      end
      epd_rst_trig = ~epd_rst_trig;
    end
  end

  // Single-driver EPD BUSY / BUSY_N controller (1800 cycles per refresh)
  always @(posedge clk) begin
    if (!rst_n) begin
      epd_busy_active <= 1'b0;
      epd_busy_cnt    <= 0;
      epd_busy_pin    <= 1'b0;
      epd_busy_trig_q <= 1'b0;
      epd_rst_trig_q  <= 1'b0;
    end else if (epd_rst_trig !== epd_rst_trig_q) begin
      epd_rst_trig_q  <= epd_rst_trig;
      epd_busy_active <= 1'b0;
      epd_busy_cnt    <= 0;
      epd_busy_pin    <= (epd_mode != 0) ? 1'b1 : 1'b0; // UC8179/UC8279 idle HIGH, SSD1677 idle LOW
    end else if (epd_busy_trig !== epd_busy_trig_q) begin
      epd_busy_trig_q <= epd_busy_trig;
      epd_busy_active <= 1'b1;
      epd_busy_cnt    <= 1800;
      epd_busy_pin    <= (epd_mode != 0) ? 1'b0 : 1'b1; // UC8179/UC8279 busy LOW, SSD1677 busy HIGH
    end else if (epd_busy_active) begin
      if (epd_busy_cnt > 1) begin
        epd_busy_cnt <= epd_busy_cnt - 1;
      end else begin
        epd_busy_active <= 1'b0;
        epd_busy_cnt    <= 0;
        epd_busy_pin    <= (epd_mode != 0) ? 1'b1 : 1'b0;
      end
    end
  end

  always @(negedge epd_cs_n_ext) if (rst_n) begin
    epd_byte_idx      = 0;
    epd_bit_cnt       = 0;
    epd_cur_cmd       = 8'h00;
    epd_rx_sh         = 8'h00;
    epd_tx_byte       = 8'hFF;
    epd_tx_sh         = 8'hFF;
    epd_burst_chk_act = 1'b0;
    epd_burst_chk_len = 0;
    epd_burst_chk_exp = 0;
    epd_miso_oe       = 1'b1;
    if (use_dly) epd_miso_raw <= #(slave_tv) 1'b1;
    else         epd_miso_raw <= 1'b1;
  end

  always @(posedge epd_cs_n_ext or negedge rst_n) begin
    if (!rst_n) begin
      epd_byte_idx      = 0;
      epd_bit_cnt       = 0;
      epd_miso_oe       = 1'b0;
      epd_miso_raw     <= 1'b1;
      epd_burst_chk_act = 1'b0;
    end else begin
      if (epd_bit_cnt != 0) begin
        $display("[EPD ERR] CS2# rose mid-byte (bit=%0d cmd=0x%02h) @ cyc=%0d", epd_bit_cnt, epd_cur_cmd, cyc);
        epd_proto_errs = epd_proto_errs + 1;
      end
      if (epd_byte_idx > epd_max_cs_bytes) epd_max_cs_bytes = epd_byte_idx;
      if (epd_burst_chk_act && epd_burst_chk_len != epd_burst_chk_exp) begin
        $display("[EPD ERR] CS2# glitched mid-burst! cmd=0x%02h bytes=%0d/%0d @ cyc=%0d",
                 epd_cur_cmd, epd_burst_chk_len, epd_burst_chk_exp, cyc);
        epd_cs_glitches = epd_cs_glitches + 1;
      end
      // Verify UC8279 CDI (0x50) is strictly 1 data byte (1 cmd + 1 data = 2 bytes)!
      if (epd_mode == 2 && epd_cur_cmd == 8'h50 && epd_byte_idx != 2) begin
        $display("[EPD ERR] UC8279 CDI 0x50 expected 1 data byte, got %0d @ cyc=%0d", epd_byte_idx - 1, cyc);
        epd_proto_errs = epd_proto_errs + 1;
      end
      epd_burst_chk_act = 1'b0;
      epd_miso_oe       = 1'b0;
      epd_miso_raw     <= 1'b1;
    end
  end

  always @(posedge epd_sck_ext) if (rst_n && !epd_cs_n_ext) begin : epd_sample
    reg [7:0] rx_now;
    integer   didx;
    rx_now      = {epd_rx_sh[6:0], epd_mosi_ext};
    epd_rx_sh   = rx_now;
    epd_bit_cnt = epd_bit_cnt + 1;

    if (epd_bit_cnt == 8) begin
      epd_bit_cnt = 0;
      if (epd_byte_idx == 0) begin
        if (epd_dc_n_ext !== 1'b0) begin
          $display("[EPD ERR] DC# not LOW on cmd 0x%02h @ cyc=%0d", rx_now, cyc);
          epd_dc_errs = epd_dc_errs + 1;
        end
        epd_cur_cmd = rx_now;

        // Prepare half-duplex read response for FLG (0x71), VER (0x70), RMTP (0xA2)
        if (rx_now == 8'h71) begin
          epd_tx_byte = (epd_mode != 0) ? 8'h13 : 8'hFF;
        end else if (rx_now == 8'h70) begin
          epd_tx_byte = (epd_mode != 0) ? 8'h00 : 8'hFF;
        end else if (rx_now == 8'hA2 && epd_mode == 2) begin
          epd_tx_byte       = 8'h00; // RMTP dummy byte 0
          epd_burst_chk_act = 1'b1;
          epd_burst_chk_len = 0;
          epd_burst_chk_exp = UC82_RMTP_LEN;
        end else begin
          epd_tx_byte = 8'hFF;
        end

        // Track 0-data commands and unbroken burst starts per controller personality
        if (epd_mode == 0) begin
          if (rx_now == 8'h24 || rx_now == 8'h26) begin
            epd_burst_chk_act = 1'b1;
            epd_burst_chk_len = 0;
            epd_burst_chk_exp = (rx_now == 8'h24 && stage6_handover_done) ? PUSH_BYTES : TILE_BYTES;
            if (rx_now == 8'h24 && !epd_saw_uc82_dslp)                          epd_bw_match      = 0;
            if (rx_now == 8'h24 &&  epd_saw_uc82_dslp && !stage6_handover_done) epd_part_bw_match = 0;
            if (rx_now == 8'h24 &&  stage6_handover_done)                       s6_epd_bw_match   = 0;
            if (rx_now == 8'h26)                                                epd_red_match     = 0;
          end else if (rx_now == 8'h20) begin
            if (!epd_saw_uc82_dslp)          ssd_act_full_ok = 1'b1;
            else if (!stage6_handover_done)  ssd_part_act_ok = 1'b1;
            else                             s6_epd_act_ok   = 1'b1;
            epd_busy_trig = ~epd_busy_trig;
          end
        end else if (epd_mode == 1) begin
          if (rx_now == 8'h10 || rx_now == 8'h13) begin
            epd_burst_chk_act = 1'b1;
            epd_burst_chk_len = 0;
            epd_burst_chk_exp = TILE_BYTES;
            if (rx_now == 8'h10) epd_dtm1_match = 0;
            if (rx_now == 8'h13) epd_dtm2_match = 0;
          end else if (rx_now == 8'h12) begin
            uc_drf_ok     = 1'b1;
            epd_busy_trig = ~epd_busy_trig;
          end
        end else begin
          // UC8279 (epd_mode == 2)
          if (rx_now == 8'h04) begin
            uc82_pon_seen = 1'b1;
          end else if (rx_now == 8'h20) begin
            epd_burst_chk_act = 1'b1;
            epd_burst_chk_len = 0;
            epd_burst_chk_exp = UC82_LUT_LEN;
            uc82_lut_match    = 0;
          end else if (rx_now == 8'h10 || rx_now == 8'h13) begin
            epd_burst_chk_act = 1'b1;
            epd_burst_chk_len = 0;
            epd_burst_chk_exp = TILE_BYTES;
            if (rx_now == 8'h10) uc82_dtm1_match = 0;
            if (rx_now == 8'h13) uc82_dtm2_match = 0;
          end else if (rx_now == 8'h11) begin
            uc82_dsp_cnt = uc82_dsp_cnt + 1; // DSP (Data Stop)
          end else if (rx_now == 8'h12) begin
            uc82_drf_ok   = 1'b1;
            epd_busy_trig = ~epd_busy_trig;
          end
        end
      end else begin
        if (epd_dc_n_ext !== 1'b1) begin
          $display("[EPD ERR] DC# not HIGH on data byte %0d of cmd 0x%02h @ cyc=%0d",
                   epd_byte_idx, epd_cur_cmd, cyc);
          epd_dc_errs = epd_dc_errs + 1;
        end
        didx = epd_byte_idx - 1;

        if (epd_cur_cmd == 8'h70) begin
          if (epd_mode == 1) begin
            case (epd_byte_idx)
              1:       epd_tx_byte = 8'h00;
              2:       epd_tx_byte = 8'h01; // UC8179
              default: epd_tx_byte = 8'hFF;
            endcase
            if (epd_byte_idx == 5) uc_probe_ok = 1'b1;
          end else if (epd_mode == 2) begin
            case (epd_byte_idx)
              1:       epd_tx_byte = 8'h00;
              2:       epd_tx_byte = 8'h42; // UC8279 BOE 4.28" D/E
              default: epd_tx_byte = 8'hFF;
            endcase
            if (epd_byte_idx == 5) uc82_probe_ok = 1'b1;
          end else begin
            epd_tx_byte = 8'hFF;
            if (epd_byte_idx == 5) ssd_probe_ok = 1'b1;
          end
        end else if (epd_cur_cmd == 8'hA2 && epd_mode == 2) begin
          epd_burst_chk_len = epd_burst_chk_len + 1;
          if (epd_byte_idx == 1) begin
            epd_tx_byte = 8'hA5; // MTP[0] = 0xA5 programmed refresh key
          end else if (epd_byte_idx < UC82_RMTP_LEN) begin
            epd_tx_byte = (((epd_byte_idx - 1) * 29) ^ 8'h3C) & 8'hFF;
          end else begin
            epd_tx_byte = 8'hFF;
          end
          if (epd_byte_idx == UC82_RMTP_LEN) uc82_rmtp_ok = 1'b1;
        end else if (epd_mode == 0) begin
          case (epd_cur_cmd)
            8'h01: if (didx == 2 && rx_now == 8'h02) ssd_init_ok = 1'b1;
            8'h45: if (didx == 1 && rx_now == 8'h01) ssd_win_ok  = 1'b1;
            8'h24: begin
              epd_burst_chk_len = epd_burst_chk_len + 1;
              if (!epd_saw_uc82_dslp) begin
                if (didx < TILE_BYTES && rx_now == exp_tile_bw[didx]) begin
                  epd_bw_match = epd_bw_match + 1;
                  if (epd_bw_match == TILE_BYTES) ssd_bw_ok = 1'b1;
                end
              end else if (!stage6_handover_done) begin
                if (didx < TILE_BYTES && rx_now == exp_tile_bw[didx]) begin
                  epd_part_bw_match = epd_part_bw_match + 1;
                  if (epd_part_bw_match == TILE_BYTES) ssd_part_bw_ok = 1'b1;
                end
              end else begin
                if (didx < PUSH_BYTES && rx_now == exp_push_tile[didx]) begin
                  s6_epd_bw_match = s6_epd_bw_match + 1;
                  if (s6_epd_bw_match == PUSH_BYTES) s6_epd_bw_ok = 1'b1;
                end
              end
            end
            8'h26: begin
              epd_burst_chk_len = epd_burst_chk_len + 1;
              if (didx < TILE_BYTES && rx_now == exp_tile_old[didx]) begin
                epd_red_match = epd_red_match + 1;
                if (epd_red_match == TILE_BYTES) ssd_red_ok = 1'b1;
              end
            end
            8'h21: if (epd_saw_uc82_dslp && rx_now == 8'h00) ssd_part_ctrl1_ok = 1'b1;
            8'h22: begin
              if (!epd_saw_uc82_dslp && rx_now == 8'hF7) ssd_ctrl2_full_ok = 1'b1;
              if ( epd_saw_uc82_dslp && rx_now == 8'hFC) ssd_part_ctrl2_ok = 1'b1;
            end
            8'h10: if (rx_now == 8'h03) epd_saw_ssd_dslp = 1'b1;
            default: ;
          endcase
        end else if (epd_mode == 1) begin
          case (epd_cur_cmd)
            8'h61: if (didx == 3 && rx_now == 8'h58) uc_init_ok = 1'b1;
            8'h10: begin
              epd_burst_chk_len = epd_burst_chk_len + 1;
              if (didx < TILE_BYTES && rx_now == exp_tile_old[didx]) begin
                epd_dtm1_match = epd_dtm1_match + 1;
                if (epd_dtm1_match == TILE_BYTES) uc_dtm1_ok = 1'b1;
              end
            end
            8'h13: begin
              epd_burst_chk_len = epd_burst_chk_len + 1;
              if (didx < TILE_BYTES && rx_now == exp_tile_bw[didx]) begin
                epd_dtm2_match = epd_dtm2_match + 1;
                if (epd_dtm2_match == TILE_BYTES) uc_dtm2_ok = 1'b1;
              end
            end
            8'h07: if (rx_now == 8'hA5) epd_saw_uc_dslp = 1'b1;
            default: ;
          endcase
        end else begin
          // UC8279 (epd_mode == 2) payload checks
          case (epd_cur_cmd)
            8'h61: if (didx == 3 && rx_now == 8'h58) uc82_tres_ok = 1'b1;
            8'h50: if (didx == 0 && rx_now == 8'h97) uc82_cdi_ok  = 1'b1;
            8'h00: if (uc82_pon_seen && didx == 1 && rx_now == 8'h48) uc82_psr_after_pon = 1'b1;
            8'h20: begin
              epd_burst_chk_len = epd_burst_chk_len + 1;
              if (didx < UC82_LUT_LEN && rx_now == exp_uc82_lut[didx]) begin
                uc82_lut_match = uc82_lut_match + 1;
                if (uc82_lut_match == UC82_LUT_LEN) uc82_lut_ok = 1'b1;
              end
            end
            8'h10: begin
              epd_burst_chk_len = epd_burst_chk_len + 1;
              if (didx < TILE_BYTES && rx_now == exp_tile_old[didx]) begin
                uc82_dtm1_match = uc82_dtm1_match + 1;
                if (uc82_dtm1_match == TILE_BYTES) uc82_dtm1_ok = 1'b1;
              end
            end
            8'h13: begin
              epd_burst_chk_len = epd_burst_chk_len + 1;
              if (didx < TILE_BYTES && rx_now == exp_tile_bw[didx]) begin
                uc82_dtm2_match = uc82_dtm2_match + 1;
                if (uc82_dtm2_match == TILE_BYTES) uc82_dtm2_ok = 1'b1;
              end
            end
            8'h07: if (rx_now == 8'hA5) epd_saw_uc82_dslp = 1'b1;
            default: ;
          endcase
        end
      end
      epd_byte_idx = epd_byte_idx + 1;
    end
  end

  always @(negedge epd_sck_ext) if (rst_n && !epd_cs_n_ext) begin
    if (epd_bit_cnt == 0) begin
      epd_tx_sh = epd_tx_byte;
      if (use_dly) epd_miso_raw <= #(slave_tv) epd_tx_byte[7];
      else         epd_miso_raw <= epd_tx_byte[7];
    end else begin
      epd_tx_sh = {epd_tx_sh[6:0], 1'b1};
      if (use_dly) epd_miso_raw <= #(slave_tv) epd_tx_sh[7];
      else         epd_miso_raw <= epd_tx_sh[7];
    end
  end

  // ===========================================================================
  // 5. Monitors: R7 3-Way CS# Mutex, TS3A5018 Contention, Bursts, PWM, WFE,
  //    Baochip-1x BFM (Stage 5 & 6), SafeGuard + WDT Recovery (Stage 7), 0-X
  // ===========================================================================
  integer r7_mutex_errs          = 0;
  integer epd_bus_contention_err = 0;
  integer xz_pad_errs            = 0;
  reg     prev_epd_cs_n          = 1'b1;
  reg     prev_dut_sck           = 1'b0;
  integer cur_burst_bits         = 0;
  integer last_sck_cyc           = 0;
  integer sck_min_cyc            = 999999;
  integer sck_max_cyc            = 0;
  integer burst8_cnt             = 0;
  integer burst16_cnt            = 0;
  integer burst32_cnt            = 0;

  // Frontlight PWM monitor (uo_out[7])
  integer fl_active_hi    = 0;
  integer fl_active_lo    = 0;
  integer fl_sleep_hi_err = 0;

  // Non-vacuous WFE sleep monitor
  reg     saw_hv_marker   = 1'b0;
  reg     saw_slp_marker  = 1'b0;
  reg     in_sleep_window = 1'b0;
  reg     sleep_verified  = 1'b0;
  integer slp_settle_cnt  = 0;
  integer slp_quiet_cnt   = 0;
  integer slp_pin_changes = 0;
  integer slp_wake_pulse  = 0;
  reg [7:0] slp_ref_uo    = 8'h00;
  reg [7:0] slp_ref_uio   = 8'h00;
  reg [7:0] slp_ref_oe    = 8'h00;
  reg [7:0] prev_uo_slp   = 8'h00;
  reg [7:0] prev_uio_slp  = 8'h00;
  reg [7:0] prev_oe_slp   = 8'h00;

  // Baochip-1x BIO-9 wake monitor (uo_out[5], active-LOW; frozen in Stage 7 WDT!)
  reg     bao_wake_armed      = 1'b0;
  integer bao_hi_streak       = 0;
  reg     bao_wake_in_low     = 1'b0;
  integer bao_wake_low_start  = 0;
  integer bao_wake_pre_slp    = 0;
  integer bao_wake_post_slp   = 0;
  integer bao_wake_pulse_cyc  = 0;

  // Multi-byte Baochip-1x UART0 TX BFM (ui_in[4] @ 8N1 BAUD_DIV=8)
  reg [7:0] bao_tx_buf [0:17];
  integer   bao_tx_len         = 0;
  integer   bao_tx_idx         = 0;
  integer   bao_tx_wait        = 0;
  integer   bao_tx_gap_cfg     = 0;
  reg       bao_tx_active      = 1'b0;
  reg       bao_tx_in_byte     = 1'b0;
  reg [9:0] bao_tx_frame       = 10'h3FF;
  integer   bao_tx_bit         = 0;
  integer   bao_tx_div         = 0;
  reg       bao_ack_sent       = 1'b0;
  reg       s6_pkt_sent        = 1'b0;

  // Stage 6 tracking
  reg       s6_started             = 1'b0;
  reg       s6_ack_5a_ok           = 1'b0;
  reg       s6_psram_store_ok      = 1'b0;
  integer   s6_psram_wr_base       = 0;
  integer   s6_psram_wr_isolated   = 0;
  reg       s6_crc_pkt_ok          = 1'b0;
  reg [15:0] t_push_crc16          = 16'h0000;
  reg [7:0] s6_crc_hi              = 8'h00;
  reg [7:0] s6_crc_lo              = 8'h00;

  // Stage 7 tracking (SafeGuard fault + WDT warm-reset recovery)
  integer   flt_pulse_delay        = 0;
  integer   flt_pulse_rem          = 0;
  reg       flt_pulse_injected     = 1'b0;
  reg       flt_recovery_ok        = 1'b0;
  reg       flt_fl_parked_ok       = 1'b0;
  reg       flt_cs2_idle_ok        = 1'b0;
  reg       in_wdt_reset_window    = 1'b0;
  integer   wdt_flash03_before     = 0;
  integer   wdt_fl_unsafe_errs     = 0;
  integer   wdt_cs2_unsafe_errs    = 0;
  reg       wdt_ok_seen            = 1'b0;
  reg       wdt_warm_reboot_seen   = 1'b0;

  // Structured UART RX state machine on uo_out[4]
  //   0=HV, 1=SLP, 2=TELEM_HDR, 3=TELEM_BODY, 4=S6_HDR, 5=S6_ACK_5A,
  //   6=S6_CRC_PKT, 7=FLT, 8=FLT_OK, 9=WDT, 10=WDT_OK, 11=PASS, 12=CRT0_AA
  integer   u_phase       = 0;
  integer   u_idx         = 0;
  reg [7:0] telem_pkt [0:26];
  reg [7:0] telem_xor     = 8'h00;
  reg       got_telem     = 1'b0;
  reg       telem_xor_ok  = 1'b0;
  reg       got_pass_str  = 1'b0;
  reg       got_aa        = 1'b0;
  reg       got_fail      = 1'b0;
  reg [7:0] fail_b        = 8'h00;

  // Decoded telemetry fields
  reg [7:0]  t_det_mask    = 8'h00;
  reg [7:0]  t_rtc_hr      = 8'h00;
  reg [7:0]  t_rtc_min     = 8'h00;
  reg [7:0]  t_rtc_sec     = 8'h00;
  reg [15:0] t_vcell_nom   = 16'h0000;
  reg [7:0]  t_soc_nom     = 8'h00;
  reg [15:0] t_touch_x     = 16'h0000;
  reg [15:0] t_touch_y     = 16'h0000;
  reg [7:0]  t_touch_flg   = 8'h00;
  reg [15:0] t_adc_nom     = 16'h0000;
  reg [15:0] t_fl_duty     = 16'h0000;
  reg [15:0] t_tile_crc16  = 16'h0000;
  reg [15:0] t_sleep_cyc   = 16'h0000;
  reg [7:0]  t_wfe_stat    = 8'h00;
  reg [7:0]  t_dtcm_b      = 8'hFF;
  reg [15:0] t_vcell_hv    = 16'h0000;
  reg [7:0]  t_soc_hv      = 8'h00;
  reg [15:0] t_adc_hv      = 16'h0000;

  task record_burst;
    input integer nbits;
    begin
      if (nbits == 8)       burst8_cnt  = burst8_cnt + 1;
      else if (nbits == 16) burst16_cnt = burst16_cnt + 1;
      else if (nbits == 32) burst32_cnt = burst32_cnt + 1;
    end
  endtask

  function has_xz8;
    input [7:0] v;
    integer k;
    reg bad;
    begin
      bad = 1'b0;
      for (k = 0; k < 8; k = k + 1) begin
        if (v[k] !== 1'b0 && v[k] !== 1'b1) bad = 1'b1;
      end
      has_xz8 = bad;
    end
  endfunction

  // 0-X / 0-Z Output Monitor sampled on negedge clk after reset settles
  always @(negedge clk) if (rst_n && cyc > 24) begin : xz_check
    integer k;
    if (has_xz8(uo_out) || has_xz8(uio_oe)) begin
      if (xz_pad_errs < 5)
        $display("[XZ ERR] uo_out=%b uio_oe=%b @ cyc=%0d", uo_out, uio_oe, cyc);
      xz_pad_errs = xz_pad_errs + 1;
    end
    for (k = 0; k < 8; k = k + 1) begin
      if (uio_oe[k] === 1'b1 && (uio_out[k] !== 1'b0 && uio_out[k] !== 1'b1)) begin
        if (xz_pad_errs < 5)
          $display("[XZ ERR] uio_out[%0d]=%b while uio_oe=1 @ cyc=%0d", k, uio_out[k], cyc);
        xz_pad_errs = xz_pad_errs + 1;
      end
    end
  end

  always @(posedge clk) begin : main_monitors
    integer gap, cs_low_cnt, k;
    reg ps_match;
    cyc <= cyc + 1;

    if ((cyc > 0) && ((cyc % 20000) == 0)) begin
      $display("[HB cyc=%0d] u_phase=%0d fl03=%0d fleb=%0d i2c=%0d hv=%b rst_p=%0d adc_tog=%0d ps_eb=%0d ps_38=%0d b32=%0d slp=%b pf5=%b wdt_ok=%b aa=%b fail=%b",
               cyc, u_phase, u_flash.txns_03, u_flash.txns_eb, i2c_starts, tb_vbat_hv, epd_rst_pulses, adc_fb_toggles,
               u_psram.txns_eb, u_psram.txns_38, burst32_cnt, saw_slp_marker,
               epd_bus_sel_bao, wdt_ok_seen, got_aa, got_fail);
      $fflush();
    end

    // -------------------------------------------------------------------------
    // UART RX stream decoder (Stages 1..7)
    // -------------------------------------------------------------------------
    if (rx_v) begin
      if ((u_phase != 3) && !(u_phase == 6 && u_idx >= 2) && (rx_b & 8'hF0) == 8'hF0) begin
        got_fail <= 1'b1;
        fail_b   <= rx_b;
        $display("[FW FAIL] crt0 emitted error byte 0x%02h (code %0d) @ cyc=%0d u_phase=%0d",
                 rx_b, rx_b & 8'h0F, cyc, u_phase);
      end else begin
        case (u_phase)
          0: begin // Match "HV\n" -> switch simulated battery to Rev C 4.35V HV-LiPo!
            if      (u_idx == 0 && rx_b == "H")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "V")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == 8'h0A) begin
              tb_vbat_hv    <= 1'b1;
              saw_hv_marker <= 1'b1;
              u_phase       <= 1;
              u_idx         <= 0;
            end else u_idx <= (rx_b == "H") ? 1 : 0;
          end

          1: begin // Match "SLP\n"
            if      (u_idx == 0 && rx_b == "S")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "L")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == "P")   u_idx <= 3;
            else if (u_idx == 3 && rx_b == 8'h0A) begin
              saw_slp_marker <= 1'b1;
              slp_settle_cnt <= 0;
              u_phase        <= 2;
              u_idx          <= 0;
            end else u_idx <= (rx_b == "S") ? 1 : 0;
          end

          2: begin // Match Telemetry Header 0x5A 0x4B
            if      (u_idx == 0 && rx_b == 8'h5A) u_idx <= 1;
            else if (u_idx == 1 && rx_b == 8'h4B) begin
              u_phase   <= 3;
              u_idx     <= 0;
              telem_xor <= 8'h00;
            end else u_idx <= (rx_b == 8'h5A) ? 1 : 0;
          end

          3: begin // Collect 27 payload bytes + 1 XOR checksum byte
            if (u_idx < 27) begin
              telem_pkt[u_idx] <= rx_b;
              telem_xor        <= telem_xor ^ rx_b;
              u_idx            <= u_idx + 1;
            end else begin
              telem_xor_ok <= (rx_b == telem_xor);
              got_telem    <= 1'b1;
              t_det_mask   <= telem_pkt[0];
              t_rtc_hr     <= telem_pkt[1];
              t_rtc_min    <= telem_pkt[2];
              t_rtc_sec    <= telem_pkt[3];
              t_vcell_nom  <= {telem_pkt[4], telem_pkt[5]};
              t_soc_nom    <= telem_pkt[6];
              t_touch_x    <= {telem_pkt[7], telem_pkt[8]};
              t_touch_y    <= {telem_pkt[9], telem_pkt[10]};
              t_touch_flg  <= telem_pkt[11];
              t_adc_nom    <= {telem_pkt[12], telem_pkt[13]};
              t_fl_duty    <= {telem_pkt[14], telem_pkt[15]};
              t_tile_crc16 <= {telem_pkt[16], telem_pkt[17]};
              t_sleep_cyc  <= {telem_pkt[18], telem_pkt[19]};
              t_wfe_stat   <= telem_pkt[20];
              t_dtcm_b     <= telem_pkt[21];
              t_vcell_hv   <= {telem_pkt[22], telem_pkt[23]};
              t_soc_hv     <= telem_pkt[24];
              t_adc_hv     <= {telem_pkt[25], telem_pkt[26]};
              // Queue 0xAC ACK on Baochip-1x UART0 TX (ui_in[4])
              bao_tx_buf[0]  <= 8'hAC;
              bao_tx_len     <= 1;
              bao_tx_idx     <= 0;
              bao_tx_wait    <= 8;
              bao_tx_gap_cfg <= 0;
              bao_tx_active  <= 1'b1;
              u_phase        <= 4;
              u_idx          <= 0;
            end
          end

          4: begin // Match "S6\n" -> Baochip takes PF5 TS3A5018 ownership & streams 16B tile!
            if      (u_idx == 0 && rx_b == "S")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "6")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == 8'h0A) begin
              s6_started       <= 1'b1;
              epd_bus_sel_bao  <= 1'b1; // PF5 = 1: Baochip owns TS3A5018 EPD mux!
              s6_psram_wr_base <= u_psram.txns_38;
              bao_tx_buf[0]    <= 8'h55;
              for (k = 0; k < PUSH_BYTES; k = k + 1) bao_tx_buf[1 + k] <= exp_push_tile[k];
              bao_tx_buf[17]   <= exp_push_xor;
              bao_tx_len       <= 18;
              bao_tx_idx       <= 0;
              bao_tx_wait      <= 600; // allow FW to enter qwait RX loop & warm cache line
              bao_tx_gap_cfg   <= 40;
              bao_tx_active    <= 1'b1;
              u_phase          <= 5;
              u_idx            <= 0;
            end else u_idx <= (rx_b == "S") ? 1 : 0;
          end

          5: begin // Match 0x5A ACK from TTIHP27a after storing tile in PSRAM 0x0040_0040!
            if (rx_b == 8'h5A) begin
              ps_match = 1'b1;
              for (k = 0; k < PUSH_BYTES; k = k + 1) begin
                if (u_psram.mem[TILE_BYTES + k] !== exp_push_tile[k]) ps_match = 1'b0;
              end
              s6_ack_5a_ok         <= 1'b1;
              s6_psram_store_ok    <= ps_match;
              s6_psram_wr_isolated <= u_psram.txns_38 - s6_psram_wr_base;
              // Release PF5 = 0 -> TTIHP27a regains EPD bus ownership!
              epd_bus_sel_bao      <= 1'b0;
              stage6_handover_done <= 1'b1;
              u_phase              <= 6;
              u_idx                <= 0;
            end
          end

          6: begin // Match Stage 6 CRC report: 0x53 0x36 crc_hi crc_lo xor
            if      (u_idx == 0 && rx_b == 8'h53) u_idx <= 1;
            else if (u_idx == 1 && rx_b == 8'h36) u_idx <= 2;
            else if (u_idx == 2) begin s6_crc_hi <= rx_b; u_idx <= 3; end
            else if (u_idx == 3) begin s6_crc_lo <= rx_b; u_idx <= 4; end
            else if (u_idx == 4) begin
              t_push_crc16  <= {s6_crc_hi, s6_crc_lo};
              s6_crc_pkt_ok <= (rx_b == (s6_crc_hi ^ s6_crc_lo));
              u_phase       <= 7;
              u_idx         <= 0;
            end else u_idx <= (rx_b == 8'h53) ? 1 : 0;
          end

          7: begin // Match "FLT\n" -> inject clean pulse on ui_in[5] SafeGuard faultIn!
            if      (u_idx == 0 && rx_b == "F")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "L")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == "T")   u_idx <= 3;
            else if (u_idx == 3 && rx_b == 8'h0A) begin
              stage7_active   <= 1'b1;
              flt_pulse_delay <= 16;
              u_phase         <= 8;
              u_idx           <= 0;
            end else u_idx <= (rx_b == "F") ? 1 : 0;
          end

          8: begin // Match "FLT_OK\n" -> verify frontlight parked LOW & CS2# HIGH!
            if      (u_idx == 0 && rx_b == "F")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "L")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == "T")   u_idx <= 3;
            else if (u_idx == 3 && rx_b == "_")   u_idx <= 4;
            else if (u_idx == 4 && rx_b == "O")   u_idx <= 5;
            else if (u_idx == 5 && rx_b == "K")   u_idx <= 6;
            else if (u_idx == 6 && rx_b == 8'h0A) begin
              flt_recovery_ok  <= 1'b1;
              flt_fl_parked_ok <= (uo_out[7] === 1'b0);
              flt_cs2_idle_ok  <= (epd_cs_n === 1'b1);
              u_phase          <= 9;
              u_idx            <= 0;
            end else u_idx <= (rx_b == "F") ? 1 : 0;
          end

          9: begin // Match "WDT\n" -> arm continuous WDT warm-reset safety window!
            if      (u_idx == 0 && rx_b == "W")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "D")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == "T")   u_idx <= 3;
            else if (u_idx == 3 && rx_b == 8'h0A) begin
              in_wdt_reset_window <= 1'b1;
              wdt_flash03_before  <= u_flash.txns_03;
              u_phase             <= 10;
              u_idx               <= 0;
            end else u_idx <= (rx_b == "W") ? 1 : 0;
          end

          10: begin // Match "WDT_OK\n" emitted after sticky CSR 0x7C0[0] warm-reset recovery!
            if      (u_idx == 0 && rx_b == "W")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "D")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == "T")   u_idx <= 3;
            else if (u_idx == 3 && rx_b == "_")   u_idx <= 4;
            else if (u_idx == 4 && rx_b == "O")   u_idx <= 5;
            else if (u_idx == 5 && rx_b == "K")   u_idx <= 6;
            else if (u_idx == 6 && rx_b == 8'h0A) begin
              in_wdt_reset_window  <= 1'b0;
              wdt_ok_seen          <= 1'b1;
              wdt_warm_reboot_seen <= (u_flash.txns_03 > wdt_flash03_before);
              u_phase              <= 11;
              u_idx                <= 0;
            end else u_idx <= (rx_b == "W") ? 1 : 0;
          end

          11: begin // Match "PASS\n"
            if      (u_idx == 0 && rx_b == "P")   u_idx <= 1;
            else if (u_idx == 1 && rx_b == "A")   u_idx <= 2;
            else if (u_idx == 2 && rx_b == "S")   u_idx <= 3;
            else if (u_idx == 3 && rx_b == "S")   u_idx <= 4;
            else if (u_idx == 4 && rx_b == 8'h0A) begin
              got_pass_str <= 1'b1;
              u_phase      <= 12;
              u_idx        <= 0;
            end else u_idx <= (rx_b == "P") ? 1 : 0;
          end

          12: begin // Match crt0.S 0xAA completion marker
            if (rx_b == 8'hAA) got_aa <= 1'b1;
          end
        endcase
      end
    end

    // -------------------------------------------------------------------------
    // Multi-byte Baochip-1x UART0 TX BFM (ui_in[4] @ 8N1 BAUD_DIV=8)
    // -------------------------------------------------------------------------
    if (!rst_n) begin
      bao_uart_tx    <= 1'b1;
      bao_tx_active  <= 1'b0;
      bao_tx_in_byte <= 1'b0;
      bao_tx_wait    <= 0;
      bao_ack_sent   <= 1'b0;
      s6_pkt_sent    <= 1'b0;
    end else if (bao_tx_active) begin
      if (!bao_tx_in_byte) begin
        if (bao_tx_wait > 0) begin
          bao_tx_wait <= bao_tx_wait - 1;
        end else if (bao_tx_idx < bao_tx_len) begin
          bao_tx_in_byte <= 1'b1;
          bao_tx_frame   <= {1'b1, bao_tx_buf[bao_tx_idx], 1'b0};
          bao_tx_bit     <= 0;
          bao_tx_div     <= 7;
          bao_uart_tx    <= 1'b0; // start bit
        end else begin
          bao_tx_active <= 1'b0;
          bao_uart_tx   <= 1'b1;
          if (bao_tx_len == 1)  bao_ack_sent <= 1'b1;
          if (bao_tx_len == 18) s6_pkt_sent  <= 1'b1;
        end
      end else begin
        if (bao_tx_div == 0) begin
          if (bao_tx_bit == 9) begin
            bao_tx_in_byte <= 1'b0;
            bao_tx_idx     <= bao_tx_idx + 1;
            bao_tx_wait    <= bao_tx_gap_cfg;
            bao_uart_tx    <= 1'b1;
          end else begin
            bao_tx_bit  <= bao_tx_bit + 1;
            bao_uart_tx <= bao_tx_frame[bao_tx_bit + 1];
            bao_tx_div  <= 7;
          end
        end else begin
          bao_tx_div <= bao_tx_div - 1;
        end
      end
    end

    // -------------------------------------------------------------------------
    // Stage 7a SafeGuard Fault Pulse Generator (ui_in[5])
    // -------------------------------------------------------------------------
    if (!rst_n) begin
      fault_in_pin       <= 1'b0;
      flt_pulse_delay    <= 0;
      flt_pulse_rem      <= 0;
      flt_pulse_injected <= 1'b0;
    end else if (flt_pulse_delay > 0) begin
      flt_pulse_delay <= flt_pulse_delay - 1;
      if (flt_pulse_delay == 1) begin
        fault_in_pin       <= 1'b1;
        flt_pulse_rem      <= 12;
        flt_pulse_injected <= 1'b1;
      end
    end else if (flt_pulse_rem > 0) begin
      flt_pulse_rem <= flt_pulse_rem - 1;
      if (flt_pulse_rem == 1) fault_in_pin <= 1'b0;
    end

    if (!rst_n) begin
      prev_epd_cs_n  <= 1'b1;
      prev_dut_sck   <= 1'b0;
      cur_burst_bits <= 0;
      wake_int_n_pin <= 1'b1;
    end else begin
      // -----------------------------------------------------------------------
      // Continuous R7 3-Way CS# Mutex Checker (CS0# / CS1# / CS2#)
      // -----------------------------------------------------------------------
      cs_low_cnt = (fl_cs_n === 1'b0 ? 1 : 0) +
                   (ps_cs_n === 1'b0 ? 1 : 0) +
                   (epd_cs_n === 1'b0 ? 1 : 0);
      if (cs_low_cnt >= 2) begin
        if (r7_mutex_errs < 5)
          $display("[R7 MUTEX ERR] CS0#=%b CS1#=%b CS2#=%b @ cyc=%0d",
                   fl_cs_n, ps_cs_n, epd_cs_n, cyc);
        r7_mutex_errs = r7_mutex_errs + 1;
      end

      // -----------------------------------------------------------------------
      // Continuous TS3A5018 EPD Bus Contention Checker (PF5 epd_bus_sel_bao)
      // TTIHP27a MUST NEVER assert CS2# while Baochip-1x owns the EPD mux!
      // -----------------------------------------------------------------------
      if (epd_bus_sel_bao && (epd_cs_n === 1'b0)) begin
        if (epd_bus_contention_err < 5)
          $display("[BUS CONTENTION ERR] TTIHP27a asserted CS2#=0 while PF5 epd_bus_sel_bao=1 @ cyc=%0d", cyc);
        epd_bus_contention_err = epd_bus_contention_err + 1;
      end

      // -----------------------------------------------------------------------
      // Continuous Stage 7b WDT Warm-Reset Safety Checker (uo_out[7]==0 & CS2#==1)
      // -----------------------------------------------------------------------
      if (in_wdt_reset_window) begin
        if (uo_out[7] !== 1'b0) begin
          if (wdt_fl_unsafe_errs < 5)
            $display("[WDT SAFE ERR] uo_out[7]=%b != 0 during WDT warm-reset window @ cyc=%0d", uo_out[7], cyc);
          wdt_fl_unsafe_errs = wdt_fl_unsafe_errs + 1;
        end
        if (epd_cs_n !== 1'b1) begin
          if (wdt_cs2_unsafe_errs < 5)
            $display("[WDT SAFE ERR] CS2#=%b != 1 during WDT warm-reset window @ cyc=%0d", epd_cs_n, cyc);
          wdt_cs2_unsafe_errs = wdt_cs2_unsafe_errs + 1;
        end
      end

      // -----------------------------------------------------------------------
      // EPD RAW_SPI SCK Burst Width (8/16/32b) & 24.0 MHz Rate Monitor
      // -----------------------------------------------------------------------
      if (epd_cs_n === 1'b0) begin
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
      end else if (prev_epd_cs_n === 1'b0 && epd_cs_n === 1'b1) begin
        if (cur_burst_bits > 0) begin
          record_burst(cur_burst_bits);
          cur_burst_bits <= 0;
        end
      end
      prev_epd_cs_n <= epd_cs_n;
      prev_dut_sck  <= dut_sck;

      // -----------------------------------------------------------------------
      // Frontlight PWM Monitor (uo_out[7])
      // -----------------------------------------------------------------------
      if (in_sleep_window) begin
        if (uo_out[7] !== 1'b0) fl_sleep_hi_err = fl_sleep_hi_err + 1;
      end else if (!saw_slp_marker && cyc > 100) begin
        if (uo_out[7] === 1'b1)      fl_active_hi = fl_active_hi + 1;
        else if (fl_active_hi > 0 && uo_out[7] === 1'b0) fl_active_lo = fl_active_lo + 1;
      end

      // -----------------------------------------------------------------------
      // Non-Vacuous WFE Sleep Monitor & ui_in[3] Button/GT911 Wake Driver
      // -----------------------------------------------------------------------
      if (saw_slp_marker && !sleep_verified) begin
        if (!in_sleep_window) begin
          if (fl_cs_n === 1'b1 && ps_cs_n === 1'b1 && epd_cs_n === 1'b1 &&
              dut_sck === 1'b0 && uo_out[4] === 1'b1 && uo_out[7] === 1'b0 &&
              uo_out === prev_uo_slp && uio_out === prev_uio_slp && uio_oe === prev_oe_slp) begin
            slp_settle_cnt <= slp_settle_cnt + 1;
            if (slp_settle_cnt >= 32) begin
              in_sleep_window <= 1'b1;
              slp_quiet_cnt   <= 0;
              slp_ref_uo      <= uo_out;
              slp_ref_uio     <= uio_out;
              slp_ref_oe      <= uio_oe;
            end
          end else begin
            slp_settle_cnt <= 0;
          end
        end else begin
          if (uo_out !== slp_ref_uo || uio_out !== slp_ref_uio || uio_oe !== slp_ref_oe ||
              fl_cs_n !== 1'b1 || ps_cs_n !== 1'b1 || epd_cs_n !== 1'b1 || dut_sck !== 1'b0) begin
            slp_pin_changes = slp_pin_changes + 1;
          end
          slp_quiet_cnt <= slp_quiet_cnt + 1;
          if (slp_quiet_cnt >= 100) begin
            in_sleep_window <= 1'b0;
            sleep_verified  <= 1'b1;
            wake_int_n_pin  <= 1'b0;
            slp_wake_pulse  <= 12;
          end
        end
        prev_uo_slp  <= uo_out;
        prev_uio_slp <= uio_out;
        prev_oe_slp  <= uio_oe;
      end else if (slp_wake_pulse > 0) begin
        slp_wake_pulse <= slp_wake_pulse - 1;
        if (slp_wake_pulse == 1) wake_int_n_pin <= 1'b1;
      end

      // -----------------------------------------------------------------------
      // Baochip-1x BIO-9 Wake Monitor (uo_out[5], active-LOW; frozen in Stage 7!)
      // -----------------------------------------------------------------------
      if (!stage7_active) begin
        if (!bao_wake_armed) begin
          if (uo_out[5] === 1'b1) begin
            bao_hi_streak = bao_hi_streak + 1;
            if (bao_hi_streak >= 16) bao_wake_armed = 1'b1;
          end else begin
            bao_hi_streak = 0;
          end
        end else begin
          if (!bao_wake_in_low && uo_out[5] === 1'b0) begin
            bao_wake_in_low    = 1'b1;
            bao_wake_low_start = cyc;
          end else if (bao_wake_in_low && uo_out[5] === 1'b1) begin
            bao_wake_in_low = 1'b0;
            if (!sleep_verified) begin
              bao_wake_pre_slp = bao_wake_pre_slp + 1;
            end else begin
              bao_wake_post_slp  = bao_wake_post_slp + 1;
              bao_wake_pulse_cyc = cyc - bao_wake_low_start;
            end
          end
        end
      end
    end
  end

  // ===========================================================================
  // 6. Initialize Flash, PSRAM, LUTs, & Push Tile; Run Co-Sim & Check All 7 Stages
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  integer i;
  real sck_mhz, fl_duty_pct;
  reg all_ok;

  initial begin
    if (!$value$plusargs("RAW_RT_DLY_NS=%f", raw_rt_dly_ns)) raw_rt_dly_ns = 0.0;
    if (!$value$plusargs("CS_SKEW_NS=%f",    cs_skew_ns))    cs_skew_ns    = 6.0;
    if (!$value$plusargs("SLAVE_TV_NS=%f",   slave_tv_ns))   slave_tv_ns   = 2.0;

    if (raw_rt_dly_ns > 0.0) begin
      use_dly    = 1'b1;
      dly_out    = raw_rt_dly_ns / 2.0;
      dly_out_cs = dly_out + cs_skew_ns;
      dly_in     = raw_rt_dly_ns / 2.0;
      slave_tv   = slave_tv_ns;
    end else begin
      use_dly    = 1'b0;
      dly_out    = 0.0;
      dly_out_cs = 0.0;
      dly_in     = 0.0;
      slave_tv   = 0.0;
    end

    // Populate APS6404L PSRAM with pre-rendered NEW BW tile (0x00..0x3F) & OLD tile (0x40..0x7F)
    exp_tile_crc16 = 16'hFFFF;
    for (i = 0; i < TILE_BYTES; i = i + 1) begin
      exp_tile_bw[i]              = ((i * 37) ^ 8'hA5) & 8'hFF;
      exp_tile_old[i]             = ((i * 53) ^ 8'h5A) & 8'hFF;
      u_psram.mem[i]              = exp_tile_bw[i];
      u_psram.mem[TILE_BYTES + i] = exp_tile_old[i];
      exp_tile_crc16              = calc_crc16_hdlc_byte(exp_tile_crc16, exp_tile_bw[i]);
    end
    exp_tile_crc16 = ~exp_tile_crc16;

    // Populate expected 49-byte UC8279 VCOM LUT bank (0x20)
    for (i = 0; i < UC82_LUT_LEN; i = i + 1) begin
      exp_uc82_lut[i] = ((i * 19) ^ 8'h5A) & 8'hFF;
    end

    // Populate Stage 6 16-byte Baochip-1x pushed tile + XOR + expected CLMUL CRC-16
    exp_push_xor   = 8'h00;
    exp_push_crc16 = 16'hFFFF;
    for (i = 0; i < PUSH_BYTES; i = i + 1) begin
      exp_push_tile[i] = ((i * 73) ^ 8'hC3) & 8'hFF;
      exp_push_xor     = exp_push_xor ^ exp_push_tile[i];
      exp_push_crc16   = calc_crc16_hdlc_byte(exp_push_crc16, exp_push_tile[i]);
    end
    exp_push_crc16 = ~exp_push_crc16;

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory TV0Bio-Harvard cold reset sequence (ui_in[7:6]=2'b00 static!)
    #1;
    rst_n = 1'b0;
    repeat (10) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (24) @(posedge clk);

    sck_mhz = (sck_min_cyc > 0 && sck_min_cyc < 999) ? (48.0 / sck_min_cyc) : 0.0;
    fl_duty_pct = ((fl_active_hi + fl_active_lo) > 0) ?
                  (100.0 * fl_active_hi / (fl_active_hi + fl_active_lo)) : 0.0;

    $display("X4PRO_TIMING_CFG rt_dly_ns=%.1f cs_skew_ns=%.1f slave_tv_ns=%.1f total_rt_ns=%.1f",
             raw_rt_dly_ns, (use_dly ? cs_skew_ns : 0.0), slave_tv,
             raw_rt_dly_ns + slave_tv);
    $display("X4PRO_STAGE1_EPD_DETECT rst_pulses=%0d ssd_probe=%b uc81_probe=%b uc82_probe=%b uc82_rmtp=%b det_mask=0x%02h",
             epd_rst_pulses, ssd_probe_ok, uc_probe_ok, uc82_probe_ok, uc82_rmtp_ok, t_det_mask);
    $display("X4PRO_STAGE2_I2C starts=%0d rep_starts=%0d stops=%0d bm8563=%b(%02d:%02d:%02d) cw2017_nom=%b(%0dmV,%0d%%) cw2017_hv=%b(%0dmV,%0d%%) gt911=[16b:%b rd:%b clr:%b xy=(%0d,%0d) flg=0x%02h] errs=%0d",
             i2c_starts, i2c_rep_starts, i2c_stops,
             bm8563_read_ok, t_rtc_hr, t_rtc_min, t_rtc_sec,
             cw2017_nom_ok, t_vcell_nom, t_soc_nom,
             cw2017_hv_ok, t_vcell_hv, t_soc_hv,
             gt911_16b_ok, gt911_read_ok, gt911_clr_ok, t_touch_x, t_touch_y, t_touch_flg,
             i2c_proto_errs);
    $display("X4PRO_STAGE3_MIXEDSIG adc_nom=%0d adc_hv=%0d adc_fb_toggles=%0d fl_duty=%0d fl_wire_pct=%.2f%% fl_hi=%0d fl_lo=%0d fl_slp_err=%0d",
             t_adc_nom, t_adc_hv, adc_fb_toggles, t_fl_duty, fl_duty_pct,
             fl_active_hi, fl_active_lo, fl_sleep_hi_err);
    $display("X4PRO_STAGE4_PSRAM_EPD psram=[0xEB:%0d 0x38:%0d err:%0d] ssd=[init:%b win:%b bw:%b(%0d/64) red:%b(%0d/64) c2:%b act:%b] uc81=[init:%b dtm1:%b(%0d/64) dtm2:%b(%0d/64) drf:%b] uc82=[tres:%b cdi1b:%b psr_post_pon:%b lut49:%b(%0d/49) dtm1:%b(%0d/64) dtm2:%b(%0d/64) dsp:%0d drf:%b] bursts=[8b:%0d 16b:%0d 32b:%0d] sck=%0d..%0d(%.1fMHz) max_cs_b=%0d crc16=0x%04h/0x%04h dc_err=%0d cs_gl=%0d epd_err=%0d",
             u_psram.txns_eb, u_psram.txns_38, u_psram.err_illegal_cmd + u_psram.err_r1_mode,
             ssd_init_ok, ssd_win_ok, ssd_bw_ok, epd_bw_match, ssd_red_ok, epd_red_match,
             ssd_ctrl2_full_ok, ssd_act_full_ok,
             uc_init_ok, uc_dtm1_ok, epd_dtm1_match, uc_dtm2_ok, epd_dtm2_match, uc_drf_ok,
             uc82_tres_ok, uc82_cdi_ok, uc82_psr_after_pon, uc82_lut_ok, uc82_lut_match,
             uc82_dtm1_ok, uc82_dtm1_match, uc82_dtm2_ok, uc82_dtm2_match, uc82_dsp_cnt, uc82_drf_ok,
             burst8_cnt, burst16_cnt, burst32_cnt, sck_min_cyc, sck_max_cyc, sck_mhz,
             epd_max_cs_bytes, t_tile_crc16, exp_tile_crc16, epd_dc_errs, epd_cs_glitches, epd_proto_errs);
    $display("X4PRO_STAGE5_WFE_BAO slp_ok=%b quiet_cyc=%0d pin_chg=%0d fw_slp_cyc=%0d wfe_stat=0x%02h part=[c1:%b bw:%b(%0d/64) c2:%b act:%b] bao_wake=[pre:%0d post:%0d width:%0d] telem=%b(xor:%b) ack_sent=%b",
             sleep_verified, slp_quiet_cnt, slp_pin_changes, t_sleep_cyc, t_wfe_stat,
             ssd_part_ctrl1_ok, ssd_part_bw_ok, epd_part_bw_match, ssd_part_ctrl2_ok, ssd_part_act_ok,
             bao_wake_pre_slp, bao_wake_post_slp, bao_wake_pulse_cyc,
             got_telem, telem_xor_ok, bao_ack_sent);
    $display("X4PRO_STAGE6_HANDOVER s6_start=%b pkt_sent=%b psram_store=%b psram_wr_iso=%0d ack_5a=%b pf5_released=%b epd_blit=%b(%0d/16) act=%b crc_ok=%b(0x%04h/0x%04h) bus_contend_err=%0d",
             s6_started, s6_pkt_sent, s6_psram_store_ok, s6_psram_wr_isolated,
             s6_ack_5a_ok, stage6_handover_done, s6_epd_bw_ok, s6_epd_bw_match,
             s6_epd_act_ok, s6_crc_pkt_ok, t_push_crc16, exp_push_crc16, epd_bus_contention_err);
    $display("X4PRO_STAGE7_SAFETY_WDT flt_inj=%b flt_ok=%b flt_fl_park=%b flt_cs2_hi=%b wdt_ok=%b wdt_reboot=%b wdt_fl_err=%0d wdt_cs2_err=%0d pass_str=%b aa=%b fail=%b(0x%02h)",
             flt_pulse_injected, flt_recovery_ok, flt_fl_parked_ok, flt_cs2_idle_ok,
             wdt_ok_seen, wdt_warm_reboot_seen, wdt_fl_unsafe_errs, wdt_cs2_unsafe_errs,
             got_pass_str, got_aa, got_fail, fail_b);
    $display("X4PRO_SAFETY flash=[0x03:%0d 0xEB:%0d ill:%0d r1:%0d] r7_mutex_err=%0d xz_err=%0d dtcm_b=%0d total_cyc=%0d",
             u_flash.txns_03, u_flash.txns_eb, u_flash.err_illegal_cmd, u_flash.err_r1_mode,
             r7_mutex_errs, xz_pad_errs, t_dtcm_b, cyc);

    all_ok =
      // Completion & Safety
      got_aa && got_pass_str && !got_fail && got_telem && telem_xor_ok && bao_ack_sent &&
      (r7_mutex_errs == 0) && (epd_bus_contention_err == 0) && (xz_pad_errs == 0) &&
      (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0) &&
      (u_flash.txns_03 >= 2) && (u_flash.txns_eb > 0) &&
      // Stage 1: Full 3-Batch EPD Auto-Detect (SSD1677 + UC8179 + UC8279 + RMTP 0xA2)
      (epd_rst_pulses >= 4) && ssd_probe_ok && uc_probe_ok && uc82_probe_ok && uc82_rmtp_ok &&
      (t_det_mask === 8'h07) &&
      // Stage 2: I2C Sensor Suite (BM8563 + CW2017 3850mV & 4350mV + GT911)
      (i2c_proto_errs == 0) && (i2c_rep_starts >= 5) &&
      bm8563_read_ok && (t_rtc_hr === 8'd14) && (t_rtc_min === 8'd32) && (t_rtc_sec === 8'd45) &&
      cw2017_nom_ok && (t_vcell_nom === 16'd3850) && (t_soc_nom === 8'd78) &&
      cw2017_hv_ok  && (t_vcell_hv  === 16'd4350) && (t_soc_hv  === 8'd100) &&
      gt911_16b_ok && gt911_read_ok && gt911_clr_ok &&
      (t_touch_x === 16'd640) && (t_touch_y === 16'd359) && (t_touch_flg === 8'h11) &&
      // Stage 3: Dual-Point qAdcAssist (3.85V nom & 4.35V HV-LiPo) + Frontlight qDacPwm10
      saw_hv_marker && (adc_fb_toggles > 200) &&
      (t_adc_nom >= 16'd540) && (t_adc_nom <= 16'd650) &&
      (t_adc_hv  >= 16'd620) && (t_adc_hv  <= 16'd725) && (t_adc_hv > (t_adc_nom + 16'd45)) &&
      (t_fl_duty === 16'd325) && (fl_active_hi > 500) && (fl_active_lo > 500) && (fl_sleep_hi_err == 0) &&
      // Stage 4: PSRAM + SSD1677 + UC8179 + UC8279 (49B LUT + DSP + DRF) + Pass-5D RAW_SPI
      (u_psram.txns_eb >= 64) && (u_psram.txns_38 >= 5) &&
      (u_psram.err_illegal_cmd == 0) && (u_psram.err_r1_mode == 0) &&
      ssd_init_ok && ssd_win_ok && ssd_bw_ok && ssd_red_ok && ssd_ctrl2_full_ok && ssd_act_full_ok &&
      uc_init_ok && uc_dtm1_ok && uc_dtm2_ok && uc_drf_ok &&
      uc82_tres_ok && uc82_cdi_ok && uc82_psr_after_pon && uc82_lut_ok &&
      uc82_dtm1_ok && uc82_dtm2_ok && (uc82_dsp_cnt == 2) && uc82_drf_ok &&
      (burst8_cnt > 0) && (burst16_cnt > 0) && (burst32_cnt >= 100) &&
      (sck_min_cyc == 2) && (sck_max_cyc == 2) && (epd_max_cs_bytes == 65) &&
      (t_tile_crc16 === exp_tile_crc16) &&
      (epd_dc_errs == 0) && (epd_cs_glitches == 0) && (epd_proto_errs == 0) &&
      // Stage 5: Non-Vacuous WFE Sleep + Partial Refresh + Baochip-1x Wake/ACK
      sleep_verified && (slp_quiet_cnt >= 100) && (slp_pin_changes == 0) &&
      (t_sleep_cyc >= 16'd100) && (t_wfe_stat[2] === 1'b1) &&
      ssd_part_ctrl1_ok && ssd_part_bw_ok && ssd_part_ctrl2_ok && ssd_part_act_ok &&
      (bao_wake_pre_slp == 0) && (bao_wake_post_slp == 1) && (bao_wake_pulse_cyc >= 16) &&
      // Stage 6: Active Dual-CPU PF5 TS3A5018 Handover + UART0 PSRAM Tile Push
      s6_started && s6_pkt_sent && s6_psram_store_ok && (s6_psram_wr_isolated >= 4) &&
      s6_ack_5a_ok && stage6_handover_done && s6_epd_bw_ok && s6_epd_act_ok &&
      s6_crc_pkt_ok && (t_push_crc16 === exp_push_crc16) &&
      // Stage 7: SafeGuard Fault (ui_in[5]) + WDT Sticky Warm-Reset Recovery (CSR 0x7C0)
      flt_pulse_injected && flt_recovery_ok && flt_fl_parked_ok && flt_cs2_idle_ok &&
      wdt_ok_seen && wdt_warm_reboot_seen && (wdt_fl_unsafe_errs == 0) && (wdt_cs2_unsafe_errs == 0);

    if (all_ok) begin
      $display("RESULT X4PRO_TTIHP27A_COSIM PASS clk_mhz=48.0 sck_mhz=%.1f adc_nom=%0d adc_hv=%0d fl_pct=%.2f crc16=0x%04h s6_crc16=0x%04h sleep_cyc=%0d dtcm_b=%0d total_cyc=%0d",
               sck_mhz, t_adc_nom, t_adc_hv, fl_duty_pct, t_tile_crc16, t_push_crc16, t_sleep_cyc, t_dtcm_b, cyc);
    end else begin
      $display("RESULT X4PRO_TTIHP27A_COSIM FAIL total_cyc=%0d", cyc);
    end
    $finish;
  end
endmodule
