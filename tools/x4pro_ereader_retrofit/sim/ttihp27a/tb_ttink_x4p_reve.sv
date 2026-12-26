`timescale 1ns/1ps
// =============================================================================
// TTInk-X4P Rev K — Full Board-2 Hardware & Dec-24 `4x2` (`Opt 9 + B2 + P1-2`)
// Strictly 8-Port Blackbox 4-Run Co-Simulation Testbench (`tb_ttink_x4p_reve.sv`)
// =============================================================================
// Models 100% of Locked TTInk-X4P Rev K Hardware (docs/rev_e_pin_contracts.json):
//   - Official 65-pin `QFN_TT_IHP_REV25A` `tt_um_tv0bio_harvard` (`lean_soc_p12.v` RTL &
//     `V1_C5_NO6` Track-B `657`-latch Post-PnR gate-level netlist)
//   - `S2`: 64 KiB QSPI XIP Flash (`u_flash`) + 2.0 MiB mapped `APS6404L` QSPI PSRAM (`u_psram`)
//     with dedicated `1.75 MiB` Book Arena (`0x0044_0000..0x005F_FFFF`) ceiling enforcement
//   - `K1 + K5`: Single `NXP PCAL6416AHF,128` (`0x20`) with true hardware Input Latch
//     (`IN_LATCH1=0x45`, `PULL_EN1=0x47`, `PULL_SEL1=0x49`, `INT_MASK1=0x4B`, `INT_STATUS1=0x4D`,
//     `IN1=0x01`, `OUT0=0x02`, open-drain `INT# -> TT_WAKE_INT_N`) + `4x` active-HIGH
//     `TI TPS22919DCKR` load switches (`PERIPH`, `SD`, `TOUCH`, `WIFI`) + `EPD_RST_N` on `P0_4`
//   - `K2`: `TI SN74AUP1G17` (`10 kOhm + 100 pF` `1.0 us` RC glitch filter rejecting `< 0.5 us`
//     pulses on `uo_out[1] = TT_SLEEP_STROBE`) + `TI SN74LVC1G74` (`D=1, PRE#=1, CLR# = SYS_RST_N
//     & TT_WAKE_INT_N, Q# = TT_Y_OE`) ACTUALLY GATING `clk_gated = clk_48m & tt_y_oe` into `u_dut`!
//   - `K3`: `Seiko Epson RX8130CE B6` (`0x32`: `0x10..0x1F` BCD calendar, `VLF` recovery,
//     `CHGEN=0`, `FSEL=00` `32.768 kHz` `FOUT`, `/IRQ -> PCAL6416A P1_6`)
//   - `K4 + K6`: `TT_UART_RTS_N` (`uo_out[6]` BIO-10) <-> `ESP32-C5` `1.000 Mbps` `C5_UART0_CTS`
//     mid-burst flow-control stall/resume handshake, `C5_WAKE_TT_N` transient latched wake, and
//     direct 1-cycle active-HIGH `GT911` `TOUCH_INT` on `ui_in[2]` (`47 kOhm R_TOUCH_IPD` `0x5D` strap)!
// =============================================================================

module reve_aps6404l_psram_model #(
  parameter integer MEM_BYTES   = 4194304,
  parameter integer ADDR_MASK   = 4194303,
  parameter integer STORE_BYTES = 524288
) (
  input  wire       rst_n,
  input  wire       pwr_en,
  input  wire       cs_n,
  input  wire       sck,
  input  wire [3:0] sd_in,
  input  wire [3:0] sd_in_oe,
  output reg  [3:0] sd_out,
  output reg        sd_out_oe
);
  reg [7:0]  mem [0:STORE_BYTES-1];
  integer    cnt;
  reg [7:0]  cmd;
  reg [23:0] addr;
  reg [3:0]  wr_hi_nib;
  integer    txns_eb, txns_38, err_pwr_off, err_illegal;

  integer i;
  initial begin
    for (i = 0; i < STORE_BYTES; i = i + 1) mem[i] = 8'h00;
    sd_out = 4'h0; sd_out_oe = 1'b0;
    cnt = 0; cmd = 8'h00; addr = 24'h0; wr_hi_nib = 4'h0;
    txns_eb = 0; txns_38 = 0; err_pwr_off = 0; err_illegal = 0;
  end

  always @(posedge cs_n or negedge rst_n or negedge pwr_en) begin
    if (!rst_n || cs_n || !pwr_en) begin
      cnt <= 0; cmd <= 8'h00; sd_out_oe <= 1'b0; sd_out <= 4'h0;
    end
  end

  always @(posedge sck) if (rst_n && !cs_n) begin : ps_wr
    integer widx;
    if (!pwr_en) begin
      err_pwr_off <= err_pwr_off + 1;
    end else if (cnt < 8) begin
      cmd <= {cmd[6:0], sd_in[0]};
      if (cnt == 7) begin
        if ({cmd[6:0], sd_in[0]} == 8'hEB)      txns_eb <= txns_eb + 1;
        else if ({cmd[6:0], sd_in[0]} == 8'h38) txns_38 <= txns_38 + 1;
        else                                    err_illegal <= err_illegal + 1;
      end
      cnt <= cnt + 1;
    end else if (cmd == 8'hEB) begin
      if (cnt < 14) addr <= {addr[19:0], sd_in};
      cnt <= cnt + 1;
    end else if (cmd == 8'h38) begin
      if (cnt < 14) begin
        addr <= {addr[19:0], sd_in};
      end else begin
        if (((cnt - 14) & 1) == 0) begin
          wr_hi_nib <= sd_in;
        end else begin
          widx = (addr + ((cnt - 14) / 2)) & ADDR_MASK;
          if (widx >= 24'h200000) begin
            err_illegal <= err_illegal + 1; // Above 0x0060_0000 SocHarvard 2 MiB isPsram / 1.75 MiB Book Arena ceiling!
          end else if (widx < STORE_BYTES) begin
            mem[widx] <= {wr_hi_nib, sd_in};
          end
        end
      end
      cnt <= cnt + 1;
    end
  end

  always @(negedge sck) if (rst_n && !cs_n && pwr_en) begin : ps_drv
    reg [7:0] b;
    integer   ridx;
    if (cmd == 8'hEB && cnt >= 20) begin
      ridx      = (addr + (cnt - 20) / 2) & ADDR_MASK;
      b         = (ridx < STORE_BYTES) ? mem[ridx] : 8'h00;
      sd_out_oe <= 1'b1;
      sd_out    <= ((cnt - 20) & 1) ? b[3:0] : b[7:4];
    end else begin
      sd_out_oe <= 1'b0;
      sd_out    <= 4'h0;
    end
  end
endmodule


module tb_ttink_x4p_reve;
  localparam real    CLK_HALF_NS      = 10.416667; // 48.000 MHz
  localparam real    I2C_FALL_NS      = 2.0;
  localparam real    I2C_RISE_NS      = 40.0;
  localparam integer BAUD_DIV         = 48;        // Unified 1.000 Mbps @ 48.0 MHz
  localparam integer MAX_CYC_SELFTEST = 2200000;
  localparam integer MAX_CYC_PROD     = 24000000;
  localparam integer TILE_BYTES       = 64;
  localparam integer C5_TILE_BYTES    = 16;
  localparam integer C5_BURST256_LEN  = 256;
  localparam integer SD_READ_BYTES    = 64;
  localparam integer UC82_LUT_LEN     = 49;
  localparam integer EPD_PLANE_BYTES  = 48000;
  localparam integer PSRAM_BOOK_ARENA_OFF   = 32'h0004_0000; // 0x0044_0000 - 0x0040_0000
  localparam integer PSRAM_BOOK_ARENA_BYTES = 32'h001C_0000; // 1.75 MiB (0x0044_0000..0x005F_FFFF)

  // SN74AUP1G17 + 10k*100pF (1.0 us = 48 cycles @ 48 MHz) Schmitt RC thresholds:
  //   - Any glitch <= 24 cyc (<= 0.50 us) stays strictly below V_T+ (72 cyc = 1.50 us) -> REJECTED!
  //   - Any sleep strobe >= 72 cyc (>= 1.50 us) drives SLP_CLK_SCHMITT HIGH asynchronously mid-high-phase
  //     (+7.0 ns into clk_48m=1) -> clocks SN74LVC1G74 -> truncates SG-210STF final high pulse to 7.0 ns!
  localparam integer RC_VTN_CYC              = 24;   // 0.50 us lower Schmitt threshold
  localparam integer RC_VTP_CYC              = 72;   // 1.50 us upper Schmitt threshold
  localparam integer RC_MAX_CYC              = 120;  // 2.50 us rail saturation
  localparam real    YTT_STOP_RUNT_NS        = 7.0;  // R2K8-M4: 7.0 ns async mid-high-phase truncated runt stop pulse!
  localparam real    YTT_WAKE_ASYNC_NS       = 3.7;  // R2K8-M4: 3.7 ns async mid-high-phase CLR# wake edge!
  localparam integer YTT_STARTUP_HOLDOFF_CYC = 256;  // R2K8-M4: 256-cycle (~5.33 us) SG-210STF startup counter!
  localparam integer TT_DEFAULT_TILE_ID      = 17;

  real    raw_rt_dly_ns = 0.0;
  real    cs_skew_ns    = 6.0;
  real    slave_tv_ns   = 2.0;
  real    dly_out       = 0.0;
  real    dly_out_cs    = 0.0;
  real    dly_in        = 0.0;
  real    slave_tv      = 0.0;
  reg     use_dly       = 1'b0;
  integer prod_mode_arg = 0;
  wire    prod_mode     = (prod_mode_arg != 0);

  // Free-running 48.000 MHz Board Reference / SG-210STF Crystal Timebase
  reg  clk_48m          = 1'b0;
  reg  tb_por_rst_n     = 1'b1;
  reg  sw_rst_pinhole_n = 1'b1; // R1R8-H1 / R2K8-H2: user SW_RST pinhole -> SYS_RST_N!
  wire sys_rst_n        = tb_por_rst_n & sw_rst_pinhole_n;
  always #CLK_HALF_NS clk_48m = ~clk_48m;

  wire [7:0] uo_out, uio_out, uio_oe;

  // ===========================================================================
  // 0. Rev K + Round-8b Hardware Power-Bootstrap, U_TTLATCH (`SN74LVC74ABQAR`),
  //    PCAL6416AHF (0x20) Open-Drain INT#, SN74AUP1G17 (1.0 us RC), SN74LVC1G74
  //    & Realistic Asynchronous `SG-210STF` Oscillator Stop (7.0 ns Runt Pulse!)
  //    + 256-Cycle Startup Holdoff Into `tt_um_tv0bio_harvard` (`657` Latches)!
  // ===========================================================================
  reg [7:0] pcal_out0        = 8'hFF;
  reg [7:0] pcal_out1        = 8'hFF;
  reg [7:0] pcal_pol0        = 8'h00;
  reg [7:0] pcal_pol1        = 8'h00;
  reg [7:0] pcal_cfg0        = 8'hFF;
  reg [7:0] pcal_cfg1        = 8'hFF;
  reg [7:0] pcal_in_latch1   = 8'h00; // 0x45: 0xFF enables hardware Input Latch on P1_0..P1_7
  reg [7:0] pcal_pull_en1    = 8'h00; // 0x47
  reg [7:0] pcal_pull_sel1   = 8'hFF; // 0x49
  reg [7:0] pcal_int_mask0   = 8'hFF; // 0x4A
  reg [7:0] pcal_int_mask1   = 8'hFF; // 0x4B: 0x00 unmasks all P1 inputs, 0x80 masks P1_7 when WIFI OFF!
  reg [7:0] pcal_p1_ref      = 8'hFF; // Reference baseline at last IN1 read (P1_3=1 NC card inserted!)
  reg [7:0] pcal_p1_latched  = 8'hFF; // Latched first-transition state when IN_LATCH1=1
  reg [7:0] pcal_int_status1 = 8'h00; // 0x4D: active interrupt bitmap
  reg       pcal_clear_pend  = 1'b0;  // Set when IN1 (0x01) read completes 8th bit

  // Updated Board-2 default-ON R_WIFI_DEF_PU (100 kOhm pull-up on WIFI_SW_ON when PCAL6416A is reset/Hi-Z!):
  //   - When PCAL6416A P0_3 is Hi-Z (pcal_cfg0[3]===1'b1 after POR or SW_RST!) or driven HIGH (pcal_out0[3]===1'b1),
  //     WIFI_SW_ON = 1 -> U_WIFI_SW (TPS22919DCKR) powers VDD_3V3_WIFI ON!
  //   - When TTIHP27a actively drives PCAL6416A P0_3 LOW (pcal_cfg0[3]===1'b0 && pcal_out0[3]===1'b0),
  //     WIFI_SW_ON = 0 -> U_WIFI_SW cuts VDD_3V3_WIFI = 0 V (0.1 uA)!
  wire wifi_sw_on      = !((pcal_cfg0[3] === 1'b0) && (pcal_out0[3] === 1'b0));
  wire vdd_3v3_wifi_on = wifi_sw_on;

  // Always-on SN74LVC74ABQAR dual D-FF (U_TTLATCH: 1CLR#/2CLR# = SYS_RST_N, 1Q = TT_CTRL_ENA, 2Q = TT_RST_N)
  // clocked by ESP32-C5 GPIO24/25/26 (+ GPIO23 Q_SEL_RST & GPIO6 C5_TT_SEL_INC) whenever VDD_3V3_WIFI is ON!
  reg     c5_gpio1_sd_sel     = 1'b0;
  reg     c5_gpio6_sel_inc    = 1'b0;
  reg     c5_gpio23_sel_rst   = 1'b0;
  reg     c5_gpio24_latch_clk = 1'b0;
  reg     c5_gpio25_ena_d     = 1'b0;
  reg     c5_gpio26_rst_d     = 1'b0;
  reg     ena                 = 1'b0;
  reg     rst_n               = 1'b0;
  integer tt_mux_sel_counter  = 0;
  integer c5_s4_boot_runs     = 0;
  integer c5_b_state          = 0;
  integer c5_b_cnt            = 0;

  always @(posedge c5_gpio24_latch_clk or negedge sys_rst_n) begin
    if (!sys_rst_n) begin
      ena   <= 1'b0;
      rst_n <= 1'b0;
    end else begin
      ena   <= c5_gpio25_ena_d;
      rst_n <= c5_gpio26_rst_d;
    end
  end

  always @(posedge c5_gpio6_sel_inc or posedge c5_gpio23_sel_rst or negedge sys_rst_n) begin
    if (!sys_rst_n) begin
      tt_mux_sel_counter <= 0;
    end else if (c5_gpio23_sel_rst) begin
      tt_mux_sel_counter <= 0;
    end else begin
      tt_mux_sel_counter <= tt_mux_sel_counter + 1;
    end
  end

  // ESP32-C5 Deterministic Cold-Boot & SW_RST Re-Bootstrap S4-VULN-1 Tile-17 Selector
  // (Runs with RX8130CE FOUT == 0 throughout cold boot & SW_RST recovery — zero FOUT dependency!)
  always @(posedge clk_48m or negedge sys_rst_n) begin
    if (!sys_rst_n) begin
      c5_b_state          <= 0;
      c5_b_cnt            <= 0;
      c5_gpio1_sd_sel     <= 1'b0;
      c5_gpio6_sel_inc    <= 1'b0;
      c5_gpio23_sel_rst   <= 1'b0;
      c5_gpio24_latch_clk <= 1'b0;
      c5_gpio25_ena_d     <= 1'b0;
      c5_gpio26_rst_d     <= 1'b0;
    end else if (!vdd_3v3_wifi_on) begin
      c5_b_state          <= 0;
      c5_b_cnt            <= 0;
      c5_gpio1_sd_sel     <= 1'b0;
      c5_gpio6_sel_inc    <= 1'b0;
      c5_gpio23_sel_rst   <= 1'b0;
      c5_gpio24_latch_clk <= 1'b0;
      c5_gpio25_ena_d     <= 1'b0;
      c5_gpio26_rst_d     <= 1'b0;
    end else begin
      case (c5_b_state)
        0: begin // Power-on / SW_RST release with VDD_3V3_WIFI ON (via R_WIFI_DEF_PU!) & U_TTLATCH cleared
          if (!ena || !rst_n) begin
            c5_gpio1_sd_sel     <= 1'b0;
            c5_gpio25_ena_d     <= 1'b0;
            c5_gpio26_rst_d     <= 1'b0;
            c5_gpio24_latch_clk <= 1'b0;
            c5_gpio23_sel_rst   <= 1'b1; // Q_SEL_RST active-HIGH -> TT_SEL_RST_N = 0
            c5_b_cnt            <= 0;
            c5_b_state          <= 1;
          end
        end
        1: begin
          c5_gpio23_sel_rst <= 1'b0; // Release TT_SEL_RST_N = 1
          c5_b_cnt          <= 0;
          c5_b_state        <= 2;
        end
        2: begin // Clock 17 rising edges on GPIO6 (C5_TT_SEL_INC)
          if (c5_b_cnt < (TT_DEFAULT_TILE_ID * 2)) begin
            c5_gpio6_sel_inc <= ((c5_b_cnt & 1) == 0);
            c5_b_cnt         <= c5_b_cnt + 1;
          end else begin
            c5_gpio6_sel_inc <= 1'b0;
            c5_gpio25_ena_d  <= 1'b1; // 1D = ENA = 1
            c5_gpio26_rst_d  <= 1'b0; // 2D = RST_N = 0
            c5_b_state       <= 3;
          end
        end
        3: begin // Clock (ENA=1, RST_N=0) into U_TTLATCH
          c5_gpio24_latch_clk <= 1'b1;
          c5_b_cnt            <= 0;
          c5_b_state          <= 4;
        end
        4: begin // S4-VULN-1 mandatory >= 8-cycle hold @ 48 MHz with ENA=1, RST_N=0!
          c5_gpio24_latch_clk <= 1'b0;
          if (c5_b_cnt < 10) begin
            c5_b_cnt <= c5_b_cnt + 1;
          end else begin
            c5_gpio26_rst_d <= 1'b1; // 2D = RST_N = 1
            c5_b_state      <= 5;
          end
        end
        5: begin // Clock permanent run state (ENA=1, RST_N=1) into U_TTLATCH!
          c5_gpio24_latch_clk <= 1'b1;
          c5_b_state          <= 6;
        end
        6: begin
          c5_gpio24_latch_clk <= 1'b0;
          c5_s4_boot_runs     <= c5_s4_boot_runs + 1;
          c5_b_state          <= 7;
        end
        default: begin
          if (!ena || !rst_n) c5_b_state <= 0;
        end
      endcase
    end
  end

  reg pcal_btn_up_n       = 1'b1; // P1_0
  reg pcal_btn_dn_n       = 1'b1; // P1_1
  reg pcal_btn_pwr_n      = 1'b1; // P1_2 (interactive button press)
  reg slp_btn_pwr_wake_n  = 1'b1; // P1_2 (async +3.7 ns transient wake pulse during deep sleep!)
  wire eff_btn_pwr_n      = pcal_btn_pwr_n & slp_btn_pwr_wake_n;
  reg  sd_card_inserted   = 1'b1; // P1_3 Hirose DM3NW-SF-PEJ NC switch: 1 = card inserted (switch OPEN), 0 = empty slot (switch CLOSED to GND)
  wire pcal_p13_floating  = sd_card_inserted && (pcal_pull_en1[3] !== 1'b1);
  wire pcal_sd_cd_n       = !sd_card_inserted ? 1'b0 :
                            (pcal_pull_en1[3] === 1'b1) ? pcal_pull_sel1[3] : 1'bx;
  reg pcal_chg_stat_n     = 1'b1; // P1_4
  reg pcal_cw_alrt_n      = 1'b1; // P1_5
  wire rx8130_irq_n;              // P1_6 (from RX8130CE /IRQ)
  reg pcal_c5_wake_n      = 1'b1; // B4 (C5 GPIO15 + R_C5_WAKE_PU to VDD_3V3_WIFI)
  // SN74AXC4T774RSVR A4 (TT_C5_WAKE_N -> PCAL P1_7): when VDD_3V3_WIFI==0V, 71 kOhm internal PD holds A4 = 0 V!
  wire a4_tt_c5_wake_n    = vdd_3v3_wifi_on ? pcal_c5_wake_n : 1'b0;

  wire [7:0] pcal_p1_pins = {
    a4_tt_c5_wake_n, rx8130_irq_n, pcal_cw_alrt_n, pcal_chg_stat_n,
    pcal_sd_cd_n, eff_btn_pwr_n, pcal_btn_dn_n, pcal_btn_up_n
  };

  // Authentic PCAL6416AHF Pin 22 open-drain INT# -> TT_WAKE_INT_N (combinational edge detect + input latch,
  // gated by ~pcal_int_mask1 so async +3.7 ns SW_PWR edge immediately asserts INT#=0 while masked P1_7=0 is ignored!)
  wire [7:0] pcal_live_irq1 = pcal_cfg1 & (~pcal_int_mask1) &
                              (pcal_int_status1 | (pcal_p1_pins ^ pcal_p1_ref));
  wire wake_int_n_pin = (pcal_live_irq1 === 8'h00) ? 1'b1 : 1'b0;
  wire y_tt_clr_n     = sys_rst_n & wake_int_n_pin;

  // SN74AUP1G17 + 10k*100pF (1.0 us RC) Schmitt Glitch Filter on uo_out[1] (TT_SLEEP_STROBE)
  // Crossing V_T+ fires #(YTT_STOP_RUNT_NS) (+7.0 ns) AFTER posedge clk_48m (mid-high-phase of clk_48m!)
  wire    tt_sleep_strobe = (rst_n && (uo_out[1] === 1'b1)) ? 1'b1 : 1'b0;
  integer rc_slp_cnt      = 0;
  reg     rc_saw_sub_pulse = 1'b0;
  reg     slp_clk_schmitt = 1'b0;
  integer slp_glitch_pulses_rejected = 0;

  always @(posedge clk_48m or negedge sys_rst_n) begin
    if (!sys_rst_n) begin
      rc_slp_cnt       <= 0;
      rc_saw_sub_pulse <= 1'b0;
      slp_clk_schmitt  <= 1'b0;
    end else begin
      if (tt_sleep_strobe) begin
        if (rc_slp_cnt < RC_MAX_CYC) rc_slp_cnt <= rc_slp_cnt + 1;
        if ((rc_slp_cnt + 1) >= 4 && !slp_clk_schmitt) rc_saw_sub_pulse <= 1'b1;
        if ((rc_slp_cnt + 1) >= RC_VTP_CYC && !slp_clk_schmitt) begin
          rc_saw_sub_pulse <= 1'b0;
          slp_clk_schmitt  <= #(YTT_STOP_RUNT_NS) 1'b1; // Async +7.0 ns mid-high-phase rising edge!
        end
      end else begin
        if (rc_slp_cnt > 0) rc_slp_cnt <= rc_slp_cnt - 1;
        if (rc_slp_cnt <= 1) begin
          if (rc_saw_sub_pulse && !slp_clk_schmitt) begin
            slp_glitch_pulses_rejected <= slp_glitch_pulses_rejected + 1;
          end
          rc_saw_sub_pulse <= 1'b0;
        end
        if (rc_slp_cnt <= RC_VTN_CYC) begin
          slp_clk_schmitt <= 1'b0;
        end
      end
    end
  end

  // SN74LVC1G74DCUR (U_YTT_FF): D=1, PRE#=1, CLK=slp_clk_schmitt, CLR#=y_tt_clr_n, Q#=tt_y_oe
  reg     ytt_ff_q          = 1'b0;
  reg     tt_y_oe           = 1'b1;
  integer ytt_sleep_entries = 0;
  integer ytt_async_wakes   = 0;

  always @(posedge slp_clk_schmitt or negedge y_tt_clr_n) begin
    if (!y_tt_clr_n) begin
      if (!tt_y_oe) ytt_async_wakes <= ytt_async_wakes + 1;
      ytt_ff_q <= 1'b0;
      tt_y_oe  <= 1'b1;
    end else begin
      ytt_ff_q          <= 1'b1;
      tt_y_oe           <= 1'b0;
      ytt_sleep_entries <= ytt_sleep_entries + 1;
    end
  end

  // Realistic Seiko Epson SG-210STF 48.0000 MHz XO Model (R2K8-M4):
  //   - When ST# (tt_y_oe) falls asynchronously mid-high-phase (+7.0 ns into clk_48m==1), Y_TT OUT
  //     immediately tri-states (`y_tt_out_oe <= 0`) and 100k R_TT_CLK_PD pulls TT_CLK_48M to 0 V,
  //     truncating the final 48 MHz high pulse to an exact 7.0 ns runt pulse!
  //   - When ST# (tt_y_oe) rises asynchronously (+3.7 ns mid-high-phase on CLR#), Y_TT holds OUT Hi-Z
  //     (pulled to 0 V by R_TT_CLK_PD) across its 256-cycle (~5.33 us) internal startup counter,
  //     enabling `y_tt_out_oe <= 1` strictly on negedge clk_48m so TT_CLK_48M resumes on a clean full period!
  reg     y_tt_out_oe              = 1'b1;
  integer ytt_startup_cnt          = 0;
  integer ytt_startup_holdoff_last = 0;
  wire    r_tt_clk_pd              = 1'b0;

  always @(negedge clk_48m or negedge tt_y_oe or negedge sys_rst_n) begin
    if (!sys_rst_n) begin
      y_tt_out_oe     <= 1'b1;
      ytt_startup_cnt <= 0;
    end else if (!tt_y_oe) begin
      y_tt_out_oe     <= 1'b0;
      ytt_startup_cnt <= 0;
    end else if (!y_tt_out_oe) begin
      if ((ytt_startup_cnt + 1) >= YTT_STARTUP_HOLDOFF_CYC) begin
        y_tt_out_oe              <= 1'b1;
        ytt_startup_holdoff_last <= ytt_startup_cnt + 1;
        ytt_startup_cnt          <= 0;
      end else begin
        ytt_startup_cnt <= ytt_startup_cnt + 1;
      end
    end
  end

  // ACTUAL GATED 48.000 MHz CLOCK FEEDING tt_um_tv0bio_harvard Pin 50 (`TT_CLK_48M`)!
  wire clk_gated = y_tt_out_oe ? clk_48m : r_tt_clk_pd;
`ifdef GL_TEST
  tri0 y_tt_pad_4state = y_tt_out_oe ? clk_48m : 1'bz;
`endif

  real clk_gated_last_rise_ns        = 0.0;
  real ytt_stop_runt_width_ns        = 0.0;
  real ytt_first_wake_width_ns       = 0.0;
  reg  ytt_awaiting_first_wake_pulse = 1'b0;
  always @(posedge clk_gated) begin
    clk_gated_last_rise_ns = $realtime;
  end
  always @(negedge clk_gated) begin
    if (sys_rst_n && (tt_y_oe === 1'b0)) begin
      ytt_stop_runt_width_ns        = $realtime - clk_gated_last_rise_ns;
      ytt_awaiting_first_wake_pulse = 1'b1;
    end else if (sys_rst_n && ytt_awaiting_first_wake_pulse && (y_tt_out_oe === 1'b1)) begin
      ytt_first_wake_width_ns       = $realtime - clk_gated_last_rise_ns;
      ytt_awaiting_first_wake_pulse = 1'b0;
    end
  end

  integer slp_clk_toggles_while_gated = 0;
  integer slp_gated_off_cycles        = 0;
  integer slp_max_gated_off_cycles    = 0;
  always @(posedge clk_gated or negedge clk_gated) begin
    if (sys_rst_n && rst_n && (!y_tt_out_oe) && (slp_gated_off_cycles > 0)) begin
      slp_clk_toggles_while_gated = slp_clk_toggles_while_gated + 1;
    end
  end

  // PCAL6416AHF Hardware Input Latch Evaluation (runs continuously even while clk_gated == 0!)
  always @(negedge clk_48m or negedge sys_rst_n) begin : pcal_latch_eval
    integer b;
    if (!sys_rst_n) begin
      pcal_out0        <= 8'hFF;
      pcal_out1        <= 8'hFF;
      pcal_pol0        <= 8'h00;
      pcal_pol1        <= 8'h00;
      pcal_cfg0        <= 8'hFF;
      pcal_cfg1        <= 8'hFF;
      pcal_in_latch1   <= 8'h00;
      pcal_pull_en1    <= 8'h00;
      pcal_pull_sel1   <= 8'hFF;
      pcal_int_mask0   <= 8'hFF;
      pcal_int_mask1   <= 8'hFF;
      pcal_p1_ref      <= pcal_p1_pins;
      pcal_p1_latched  <= pcal_p1_pins;
      pcal_int_status1 <= 8'h00;
    end else if (pcal_clear_pend) begin
      pcal_p1_ref      <= pcal_p1_pins;
      pcal_p1_latched  <= pcal_p1_pins;
      pcal_int_status1 <= 8'h00;
    end else begin
      for (b = 0; b < 8; b = b + 1) begin
        if (pcal_cfg1[b]) begin
          if (pcal_in_latch1[b]) begin
            if (!pcal_int_status1[b] && (pcal_p1_pins[b] !== pcal_p1_ref[b])) begin
              pcal_p1_latched[b] <= pcal_p1_pins[b];
              if (!pcal_int_mask1[b]) pcal_int_status1[b] <= 1'b1;
            end
          end else begin
            pcal_p1_latched[b] <= pcal_p1_pins[b];
            if (!pcal_int_mask1[b] && (pcal_p1_pins[b] !== pcal_p1_ref[b]))
              pcal_int_status1[b] <= 1'b1;
            else
              pcal_int_status1[b] <= 1'b0;
          end
        end
      end
    end
  end

  // ===========================================================================
  // 1. QSPI / RAW_SPI Bus + U_CS_DEMUX (74LVC1G19GW) + U_EPD_BUF (SN74LVC1G125)
  //    + 4x Active-HIGH TPS22919DCKR Load Switches Driven by PCAL6416A Port 0
  // ===========================================================================
  wire periph_pwr_on = (pcal_cfg0[0] === 1'b0) && (pcal_out0[0] === 1'b1);
  wire sd_pwr_on     = (pcal_cfg0[1] === 1'b0) && (pcal_out0[1] === 1'b1);
  wire touch_pwr_on  = (pcal_cfg0[2] === 1'b0) && (pcal_out0[2] === 1'b1);
  wire wifi_pwr_off  = !vdd_3v3_wifi_on;
  wire dut_epd_rst_n = (periph_pwr_on && (pcal_cfg0[4] === 1'b0)) ? pcal_out0[4] : 1'b0;
  wire touch_rst_n   = (pcal_cfg0[5] === 1'b0) ? pcal_out0[5] : 1'b0;
  wire fl_mux_tt     = (pcal_cfg0[6] === 1'b0) && (pcal_out0[6] === 1'b0);
  wire psram_pwr_on  = 1'b1; // U_PSRAM APS6404L on always-on VDD_3V3
  wire sd_mux_tt     = !c5_gpio1_sd_sel; // ESP32-C5 GPIO1 SD_BUS_SEL_C5 = 0 (100k R_SDMUX_PD)

  wire       fl_cs_n        = (uio_oe[0] === 1'b1) ? uio_out[0] : 1'b1;
  wire       ps_cs_n        = (uio_oe[6] === 1'b1) ? uio_out[6] : 1'b1;
  wire       raw_cs2_n      = (uio_oe[7] === 1'b1) ? uio_out[7] : 1'b1;
  wire       dut_sck        = (uio_oe[3] === 1'b1) ? uio_out[3] : 1'b0;
  wire       dut_mosi       = (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b1;
  wire       tt_spi_dev_sel = (rst_n && (uo_out[5] === 1'b0 || uo_out[5] === 1'b1)) ? uo_out[5] : 1'b0;
  wire       tt_uart_rts_n  = (rst_n && (uo_out[6] === 1'b0 || uo_out[6] === 1'b1)) ? uo_out[6] : 1'b1;

  wire epd_cs_n = raw_cs2_n | tt_spi_dev_sel;
  wire sd_cs_n  = raw_cs2_n | (~tt_spi_dev_sel);

  wire [3:0] bus_sd_in = {
    (uio_oe[5] === 1'b1) ? uio_out[5] : 1'b1,
    (uio_oe[4] === 1'b1) ? uio_out[4] : 1'b1,
    (uio_oe[2] === 1'b1) ? uio_out[2] : 1'b1,
    (uio_oe[1] === 1'b1) ? uio_out[1] : 1'b1
  };
  wire [3:0] bus_sd_oe = {
    (uio_oe[5] === 1'b1), (uio_oe[4] === 1'b1), (uio_oe[2] === 1'b1), (uio_oe[1] === 1'b1)
  };
  wire dut_epd_dc_n = (rst_n && (uo_out[0] === 1'b0 || uo_out[0] === 1'b1)) ? uo_out[0] : 1'b1;

  // Timing-stress delay shell
  reg       ext_fl_cs_n_dly = 1'b1, ext_ps_cs_n_dly = 1'b1, ext_sck_dly = 1'b0;
  reg [3:0] ext_sd_dly = 4'hF, ext_sd_oe_dly = 4'h0;
  reg       epd_cs_n_dly = 1'b1, sd_cs_n_dly = 1'b1, epd_mosi_dly = 1'b1;
  reg       epd_dc_n_dly = 1'b1, epd_rst_n_dly = 1'b0;

  always @(fl_cs_n)       ext_fl_cs_n_dly <= #(dly_out_cs) fl_cs_n;
  always @(ps_cs_n)       ext_ps_cs_n_dly <= #(dly_out_cs) ps_cs_n;
  always @(dut_sck)       ext_sck_dly     <= #(dly_out)    dut_sck;
  always @(bus_sd_in[0])  ext_sd_dly[0]   <= #(dly_out)    bus_sd_in[0];
  always @(bus_sd_in[1])  ext_sd_dly[1]   <= #(dly_out)    bus_sd_in[1];
  always @(bus_sd_in[2])  ext_sd_dly[2]   <= #(dly_out)    bus_sd_in[2];
  always @(bus_sd_in[3])  ext_sd_dly[3]   <= #(dly_out)    bus_sd_in[3];
  always @(bus_sd_oe[0])  ext_sd_oe_dly[0]<= #(dly_out)    bus_sd_oe[0];
  always @(bus_sd_oe[1])  ext_sd_oe_dly[1]<= #(dly_out)    bus_sd_oe[1];
  always @(bus_sd_oe[2])  ext_sd_oe_dly[2]<= #(dly_out)    bus_sd_oe[2];
  always @(bus_sd_oe[3])  ext_sd_oe_dly[3]<= #(dly_out)    bus_sd_oe[3];
  always @(epd_cs_n)      epd_cs_n_dly    <= #(dly_out_cs) epd_cs_n;
  always @(sd_cs_n)       sd_cs_n_dly     <= #(dly_out_cs) sd_cs_n;
  always @(dut_mosi)      epd_mosi_dly    <= #(dly_out)    dut_mosi;
  always @(dut_epd_dc_n)  epd_dc_n_dly    <= #(dly_out)    dut_epd_dc_n;
  always @(dut_epd_rst_n) epd_rst_n_dly   <= #(dly_out)    dut_epd_rst_n;

  wire       ext_fl_cs_n   = use_dly ? ext_fl_cs_n_dly : fl_cs_n;
  wire       ext_ps_cs_n   = use_dly ? ext_ps_cs_n_dly : ps_cs_n;
  wire       ext_sck       = use_dly ? ext_sck_dly     : dut_sck;
  wire [3:0] ext_sd        = use_dly ? ext_sd_dly      : bus_sd_in;
  wire [3:0] ext_sd_oe     = use_dly ? ext_sd_oe_dly   : bus_sd_oe;
  wire       epd_cs_n_ext  = use_dly ? epd_cs_n_dly    : epd_cs_n;
  wire       sd_cs_n_ext   = use_dly ? sd_cs_n_dly     : sd_cs_n;
  wire       epd_mosi_ext  = use_dly ? epd_mosi_dly    : dut_mosi;
  wire       epd_dc_n_ext  = use_dly ? epd_dc_n_dly    : dut_epd_dc_n;
  wire       epd_rst_n_ext = use_dly ? epd_rst_n_dly   : dut_epd_rst_n;

  wire [3:0] fl_sd_out, ps_sd_out;
  wire       fl_sd_oe,  ps_sd_oe;
  reg  [3:0] fl_sd_tv = 4'h0, ps_sd_tv = 4'h0;
  reg        fl_oe_tv = 1'b0, ps_oe_tv = 1'b0;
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

  reg epd_miso_raw = 1'b1, epd_miso_oe = 1'b0;
  reg sd_miso_raw  = 1'b1, sd_miso_oe  = 1'b0;

  // Explicit U_EPD_BUF (SN74LVC1G125DCKR powered from VDD_3V3_PERIPH -> I_off Hi-Z when periph_pwr_on==0)
  wire epd_panel_sdo = periph_pwr_on ? epd_miso_raw : 1'b0;
  wire u_epd_buf_oe  = periph_pwr_on && epd_miso_oe && (epd_cs_n_ext === 1'b0);
  wire sd_miso_en    = sd_pwr_on && sd_mux_tt && sd_miso_oe && (sd_cs_n_ext === 1'b0);

  wire [3:0] slave_bus_sd =
    (!ext_fl_cs_n && fl_oe_eff) ? fl_sd_eff :
    (!ext_ps_cs_n && ps_oe_eff) ? ps_sd_eff :
    u_epd_buf_oe                ? {2'b00, epd_panel_sdo, 1'b0} :
    sd_miso_en                  ? {2'b00, sd_miso_raw,   1'b0} : 4'h0;
  wire slave_bus_oe =
    (!ext_fl_cs_n && fl_oe_eff) || (!ext_ps_cs_n && ps_oe_eff) || u_epd_buf_oe || sd_miso_en;

  reg [3:0] slave_bus_sd_dly = 4'h0;
  reg       slave_bus_oe_dly = 1'b0;
  always @(slave_bus_sd[0]) slave_bus_sd_dly[0] <= #(dly_in) slave_bus_sd[0];
  always @(slave_bus_sd[1]) slave_bus_sd_dly[1] <= #(dly_in) slave_bus_sd[1];
  always @(slave_bus_sd[2]) slave_bus_sd_dly[2] <= #(dly_in) slave_bus_sd[2];
  always @(slave_bus_sd[3]) slave_bus_sd_dly[3] <= #(dly_in) slave_bus_sd[3];
  always @(slave_bus_oe)    slave_bus_oe_dly    <= #(dly_in) slave_bus_oe;

  wire [3:0] ret_sd = use_dly ? slave_bus_sd_dly : slave_bus_sd;
  wire       ret_oe = use_dly ? slave_bus_oe_dly : slave_bus_oe;

  wire [7:0] uio_in = {
    2'b11,
    ret_oe ? ret_sd[3] : bus_sd_in[3],
    ret_oe ? ret_sd[2] : bus_sd_in[2],
    1'b0,
    ret_oe ? ret_sd[1] : bus_sd_in[1],
    ret_oe ? ret_sd[0] : bus_sd_in[0],
    1'b1
  };

  // Dedicated inputs ui_in[7:0] matching TTInk-X4P Rev K (ui_in[2] = direct GT911 TOUCH_INT w/ 47k PD!)
  reg  epd_busy_pin = 1'b0; // ui_in[0]
  reg  i2c_sda_bus  = 1'b1; // ui_in[1]
  reg  [7:0] gt_status_reg = 8'h00;
  wire touch_int_pin = (touch_pwr_on && touch_rst_n && (gt_status_reg[7] === 1'b1)) ? 1'b1 : 1'b0; // ui_in[2]
  reg  c5_uart_tx   = 1'b1; // B2 (C5 GPIO11 U0TXD)
  // SN74AXC4T774RSVR A2 (TT_UART_RX -> ui_in[4]): when VDD_3V3_WIFI==0V, 71 kOhm internal PD holds A2 = 0 V!
  wire tt_uart_rx_a2 = vdd_3v3_wifi_on ? c5_uart_tx : 1'b0;
  reg  fault_in_pin = 1'b0; // ui_in[5]
  wire [7:0] ui_in  = {2'b00, fault_in_pin, tt_uart_rx_a2, wake_int_n_pin,
                       touch_int_pin, i2c_sda_bus, epd_busy_pin};

  qspi_flash_model #(
    .FLASH_BYTES(65536),
    .ADDR_MASK  (65535),
    .T_V_NS     (0.0)
  ) u_flash (
    .rst_n(rst_n), .cs_n(ext_fl_cs_n), .sck(ext_sck),
    .sd_in(ext_sd), .sd_in_oe(ext_sd_oe),
    .sd_out(fl_sd_out), .sd_out_oe(fl_sd_oe)
  );

  reve_aps6404l_psram_model #(
    .MEM_BYTES  (4194304),
    .ADDR_MASK  (4194303),
    .STORE_BYTES(524288)
  ) u_psram (
    .rst_n(rst_n), .pwr_en(psram_pwr_on), .cs_n(ext_ps_cs_n), .sck(ext_sck),
    .sd_in(ext_sd), .sd_in_oe(ext_sd_oe),
    .sd_out(ps_sd_out), .sd_out_oe(ps_sd_oe)
  );

  // Dec-24 `4x2` Hardened `tt_um_tv0bio_harvard` (`Opt 9 + B2 + P1-2` / `657`-Latch Post-PnR)
  // Clocked by REAL gated `clk_gated = clk_48m & tt_y_oe` from `SN74LVC1G74`!
  tt_um_tv0bio_harvard u_dut (
    .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk_gated), .rst_n(rst_n)
  );

  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon #(.BAUD_DIV(BAUD_DIV)) u_umon (
    .clk(clk_48m), .rst_n(rst_n), .tx_pin(uo_out[4]), .rx_valid(rx_v), .rx_byte(rx_b)
  );

  // ===========================================================================
  // 2. Single-Master Open-Drain I2C0 Bus + All 4 Rev K Slaves:
  //      - 0x20 : NXP PCAL6416AHF,128 (Agile I/O + Hardware Input Latch)
  //      - 0x32 : Seiko Epson RX8130CE B6 (BCD Calendar + 32.768 kHz FOUT + /IRQ)
  //      - 0x5D : Goodix GT911 Capacitive Touch (strapped via 47k R_TOUCH_IPD on ui_in[2])
  //      - 0x63 : CellWise CW2017BAAD Fuel Gauge (common_cw2017_regs.h)
  // ===========================================================================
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

  // Seiko Epson RX8130CE B6 (0x32) Registers + 32.768 kHz FOUT Generator
  // (R1R8-H2 / R2K8-H1 / C5-COLD-BOOT: rx8130_osc_started == 0 throughout cold boot & SW_RST recovery
  //  so FOUT stays strictly static 0 until AFTER cold-boot S4-VULN-1 + U_TTLATCH + 0xAA handshake!)
  reg [7:0] rx8130_regs [0:31];
  reg       rx8130_osc_started = 1'b0;
  reg       rx8130_fout_32k_seen = 1'b0;
  wire      rx8130_fout_en  = (rx8130_regs[8'h1C][7:6] == 2'b00); // FSEL=00 -> 32.768 kHz; 11 -> OFF (1.5 uA)!
  assign    rx8130_irq_n    = ~((rx8130_regs[8'h1E][3] && rx8130_regs[8'h1D][3]) ||
                                (rx8130_regs[8'h1E][4] && rx8130_regs[8'h1D][4]));
  integer   rx8130_fout_div = 0;
  reg       rx8130_fout_pin = 1'b0;
  integer   rx8130_fout_tog = 0;
  integer   fout_tog_during_cold_boot = 0;
  always @(posedge clk_48m) begin
    if (!sys_rst_n || !rx8130_fout_en || !rx8130_osc_started) begin
      rx8130_fout_div <= 0;
      rx8130_fout_pin <= 1'b0;
    end else if (rx8130_fout_div >= 731) begin // ~32.768 kHz half-period @ 48 MHz
      rx8130_fout_div      <= 0;
      rx8130_fout_pin      <= ~rx8130_fout_pin;
      rx8130_fout_tog      <= rx8130_fout_tog + 1;
      rx8130_fout_32k_seen <= 1'b1;
    end else begin
      rx8130_fout_div <= rx8130_fout_div + 1;
    end
  end

  localparam integer I2C_IDLE=0, I2C_ADDR=1, I2C_ADDR_ACK=2, I2C_RX_DATA=3,
                     I2C_RX_ACK=4, I2C_TX_DATA=5, I2C_TX_ACK=6, I2C_DONE=7;
  localparam integer DEV_NONE=0, DEV_PCAL6416A=1, DEV_RX8130CE=2,
                     DEV_CW2017=3, DEV_GT911=4;

  integer    i2c_state = I2C_IDLE, i2c_dev = DEV_NONE, i2c_bit = 0, i2c_wr_idx = 0;
  reg        i2c_rw = 1'b0, i2c_ack_pend = 1'b0;
  reg [7:0]  i2c_rx_sh = 8'h00, i2c_tx_byte = 8'hFF;
  reg [7:0]  reg8_ptr = 8'h00;
  reg [15:0] gt_reg_ptr = 16'h0000;
  reg [15:0] gt_raw_x = 16'h0078;
  reg [15:0] gt_raw_y = 16'h0280;
  reg [15:0] gt_csize = 16'h0020;
  integer    gt_swipe_stage = 0;
  integer    gt_init_clears = 0;
  integer    gt_boot_arm_cnt = 0;
  reg        gt_strapped_0x5d = 1'b0;
  reg        prev_touch_rst_n = 1'b0;
  reg        saw_touch_int_high = 1'b0;
  integer    pcal_in1_reads = 0;
  integer    pcal_int_status_reads = 0;
  reg        pcal_latched_wake_read_ok = 1'b0;
  integer    btn_pwr_low_reads = 0;

  integer i2c_starts = 0, i2c_proto_errs = 0;
  reg     pcal_init_ok = 1'b0, pcal_agile_ok = 1'b0;
  reg     rx8130_cal_rd_ok = 1'b0, rx8130_ok = 1'b0, cw2017_4350_ok = 1'b0, gt911_ok = 1'b0;

  reg [7:0] cw_mode_reg      = 8'hF0;
  reg [7:0] cw_int_cfg_reg   = 8'h00;
  reg [7:0] cw_soc_alert_reg = 8'h0A;
  reg [7:0] cw_batinfo       [0:79];
  integer   cw_batinfo_wr_cnt = 0;
  integer   cw_rst_step       = 0;
  reg       cw2017_batinfo_ok = 1'b0, cw2017_soft_rst_ok = 1'b0;

  function [7:0] pcal_Effective_in1;
    input dummy;
    integer b;
    reg [7:0] v;
    begin
      for (b = 0; b < 8; b = b + 1) begin
        v[b] = (pcal_int_status1[b] ? pcal_p1_latched[b] : pcal_p1_pins[b]) ^ pcal_pol1[b];
      end
      pcal_Effective_in1 = v;
    end
  endfunction

  function [7:0] i2c_read_byte;
    input integer dev;
    input [7:0]   r8;
    input [15:0]  r16;
    begin
      if (dev == DEV_PCAL6416A) begin
        case (r8)
          8'h00: i2c_read_byte = pcal_out0 ^ pcal_pol0;
          8'h01: i2c_read_byte = pcal_Effective_in1(1'b0);
          8'h02: i2c_read_byte = pcal_out0;
          8'h03: i2c_read_byte = pcal_out1;
          8'h04: i2c_read_byte = pcal_pol0;
          8'h05: i2c_read_byte = pcal_pol1;
          8'h06: i2c_read_byte = pcal_cfg0;
          8'h07: i2c_read_byte = pcal_cfg1;
          8'h45: i2c_read_byte = pcal_in_latch1;
          8'h47: i2c_read_byte = pcal_pull_en1;
          8'h49: i2c_read_byte = pcal_pull_sel1;
          8'h4A: i2c_read_byte = pcal_int_mask0;
          8'h4B: i2c_read_byte = pcal_int_mask1;
          8'h4D: i2c_read_byte = pcal_int_status1;
          default: i2c_read_byte = 8'h00;
        endcase
      end else if (dev == DEV_RX8130CE) begin
        i2c_read_byte = (r8 >= 8'h10 && r8 <= 8'h1F) ? rx8130_regs[r8[4:0]] : 8'h00;
      end else if (dev == DEV_CW2017) begin
        if (r8 >= 8'h10 && r8 < 8'h60) begin
          i2c_read_byte = cw_batinfo[r8 - 8'h10];
        end else case (r8)
          8'h00: i2c_read_byte = (cw_mode_reg == 8'h00) ? 8'h0D : 8'hA0;
          8'h02: i2c_read_byte = 8'h36;
          8'h03: i2c_read_byte = 8'h60;
          8'h04: i2c_read_byte = (cw_mode_reg == 8'h00) ? 8'h64 : 8'hFF;
          8'h05: i2c_read_byte = 8'h00;
          8'h06: i2c_read_byte = 8'h82; // 25 C
          8'h08: i2c_read_byte = cw_mode_reg;
          8'h09: i2c_read_byte = 8'h00;
          8'h0A: i2c_read_byte = cw_int_cfg_reg;
          8'h0B: i2c_read_byte = cw_soc_alert_reg;
          default: i2c_read_byte = 8'h00;
        endcase
      end else if (dev == DEV_GT911) begin
        case (r16)
          16'h814E: i2c_read_byte = gt_status_reg;
          16'h8150: i2c_read_byte = gt_raw_x[7:0];
          16'h8151: i2c_read_byte = gt_raw_x[15:8];
          16'h8152: i2c_read_byte = gt_raw_y[7:0];
          16'h8153: i2c_read_byte = gt_raw_y[15:8];
          16'h8154: i2c_read_byte = gt_csize[7:0];
          16'h8155: i2c_read_byte = gt_csize[15:8];
          default:  i2c_read_byte = 8'h00;
        endcase
      end else begin
        i2c_read_byte = 8'hFF;
      end
    end
  endfunction

  always @(negedge i2c_sda_bus) if (rst_n && i2c_scl_bus === 1'b1) begin
    i2c_starts = i2c_starts + 1;
    i2c_state = I2C_ADDR; i2c_bit = 0; i2c_wr_idx = 0; i2c_ack_pend = 1'b0; slv_sda_low = 1'b0;
  end
  always @(posedge i2c_sda_bus) if (rst_n && i2c_scl_bus === 1'b1) begin
    i2c_state = I2C_IDLE; i2c_dev = DEV_NONE; i2c_bit = 0; i2c_ack_pend = 1'b0; slv_sda_low = 1'b0;
  end

  always @(posedge i2c_scl_bus) if (rst_n) begin : i2c_fsm
    reg [7:0] b_now;
    case (i2c_state)
      I2C_ADDR: begin
        b_now = {i2c_rx_sh[6:0], i2c_sda_bus};
        i2c_rx_sh = b_now;
        i2c_bit = i2c_bit + 1;
        if (i2c_bit == 8) begin
          i2c_bit = 0; i2c_rw = b_now[0];
          case (b_now[7:1])
            7'h20: begin i2c_dev = DEV_PCAL6416A; i2c_ack_pend = 1'b1; end
            7'h32: begin i2c_dev = DEV_RX8130CE;  i2c_ack_pend = 1'b1; end
            7'h63: begin i2c_dev = DEV_CW2017;    i2c_ack_pend = 1'b1; end
            7'h5D: begin
              if (gt_strapped_0x5d) begin
                i2c_dev = DEV_GT911; i2c_ack_pend = 1'b1;
              end else begin
                i2c_dev = DEV_NONE; i2c_ack_pend = 1'b0; i2c_proto_errs = i2c_proto_errs + 1;
              end
            end
            default: begin i2c_dev = DEV_NONE; i2c_ack_pend = 1'b0; i2c_proto_errs = i2c_proto_errs + 1; end
          endcase
          i2c_state = I2C_ADDR_ACK;
        end
      end
      I2C_ADDR_ACK: begin
        if (i2c_ack_pend) begin
          i2c_bit = 0;
          if (i2c_rw) begin
            i2c_tx_byte = i2c_read_byte(i2c_dev, reg8_ptr, gt_reg_ptr);
            i2c_state   = I2C_TX_DATA;
          end else begin
            i2c_wr_idx = 0; i2c_state = I2C_RX_DATA;
          end
        end else i2c_state = I2C_DONE;
      end
      I2C_RX_DATA: begin
        b_now = {i2c_rx_sh[6:0], i2c_sda_bus};
        i2c_rx_sh = b_now;
        i2c_bit = i2c_bit + 1;
        if (i2c_bit == 8) begin
          i2c_bit = 0; i2c_ack_pend = 1'b1;
          if (i2c_dev == DEV_GT911) begin
            if (i2c_wr_idx == 0)      gt_reg_ptr[15:8] = b_now;
            else if (i2c_wr_idx == 1) gt_reg_ptr[7:0]  = b_now;
            else begin
              if (gt_reg_ptr == 16'h814E && b_now == 8'h00) begin
                gt911_ok = 1'b1;
                gt_init_clears = gt_init_clears + 1;
                if (gt_swipe_stage == 1) begin
                  gt_swipe_stage = 2;
                  gt_raw_x       = 16'd240;
                  gt_raw_y       = 16'd220; // landscape lx = 220 (dx = -400 -> NEXT_PAGE!)
                  gt_csize       = 16'd24;
                  gt_status_reg  = 8'h81;
                end else if (gt_swipe_stage == 2) begin
                  gt_swipe_stage = 3;
                  gt_status_reg  = 8'h80;   // Finger lift (buffer_ready=1, count=0)
                end else begin
                  gt_swipe_stage = 0;
                  gt_status_reg  = 8'h00;
                end
              end
              gt_reg_ptr = gt_reg_ptr + 16'd1;
            end
          end else begin
            if (i2c_wr_idx == 0) begin
              reg8_ptr = b_now;
            end else begin
              if (i2c_dev == DEV_PCAL6416A) begin
                case (reg8_ptr)
                  8'h02: pcal_out0      = b_now;
                  8'h03: pcal_out1      = b_now;
                  8'h04: pcal_pol0      = b_now;
                  8'h05: pcal_pol1      = b_now;
                  8'h06: begin pcal_cfg0 = b_now; if (b_now == 8'h00) pcal_init_ok = 1'b1; end
                  8'h07: pcal_cfg1      = b_now;
                  8'h45: pcal_in_latch1 = b_now;
                  8'h47: pcal_pull_en1  = b_now;
                  8'h49: pcal_pull_sel1 = b_now;
                  8'h4A: pcal_int_mask0 = b_now;
                  8'h4B: pcal_int_mask1 = b_now;
                  default: ;
                endcase
                if (pcal_in_latch1 == 8'hFF && pcal_pull_en1 == 8'h0F &&
                    (pcal_pull_sel1 & 8'h0F) == 8'h0F && pcal_int_mask1 == 8'h00 &&
                    pcal_cfg0 == 8'h00 && pcal_cfg1 == 8'hFF) begin
                  pcal_agile_ok = 1'b1;
                end
              end else if (i2c_dev == DEV_RX8130CE) begin
                if (reg8_ptr >= 8'h10 && reg8_ptr <= 8'h1F) begin
                  rx8130_regs[reg8_ptr[4:0]] = b_now;
                end
              end else if (i2c_dev == DEV_CW2017) begin
                if (reg8_ptr == 8'h08) begin
                  cw_mode_reg = b_now;
                  if (b_now == 8'hF0) cw_rst_step = 1;
                  else if (cw_rst_step == 1 && b_now == 8'h30) cw_rst_step = 2;
                  else if (cw_rst_step == 2 && b_now == 8'h00) begin
                    cw_rst_step = 3; cw2017_soft_rst_ok = 1'b1;
                  end
                end else if (reg8_ptr == 8'h0A) begin
                  cw_int_cfg_reg = b_now;
                end else if (reg8_ptr == 8'h0B) begin
                  cw_soc_alert_reg = b_now;
                end else if (reg8_ptr >= 8'h10 && reg8_ptr < 8'h60) begin
                  cw_batinfo[reg8_ptr - 8'h10] = b_now;
                  cw_batinfo_wr_cnt = cw_batinfo_wr_cnt + 1;
                end
              end
              reg8_ptr = reg8_ptr + 8'd1;
            end
          end
          i2c_wr_idx = i2c_wr_idx + 1;
          i2c_state  = I2C_RX_ACK;
        end
      end
      I2C_RX_ACK: begin i2c_bit = 0; i2c_state = I2C_RX_DATA; end
      I2C_TX_DATA: begin
        i2c_bit = i2c_bit + 1;
        if (i2c_bit == 8) begin
          i2c_bit = 0;
          if (i2c_dev == DEV_PCAL6416A && reg8_ptr == 8'h4D) begin
            pcal_int_status_reads = pcal_int_status_reads + 1;
            if (pcal_int_status1 != 8'h00) pcal_latched_wake_read_ok = 1'b1;
          end
          if (i2c_dev == DEV_PCAL6416A && reg8_ptr == 8'h01) begin
            pcal_in1_reads = pcal_in1_reads + 1;
            if (pcal_p1_pins[2] === 1'b0) btn_pwr_low_reads = btn_pwr_low_reads + 1;
            if (pcal_int_status1 != 8'h00) pcal_latched_wake_read_ok = 1'b1;
            pcal_clear_pend = 1'b1; // Clear latched INT# on next clk_48m negedge!
          end
          if (i2c_dev == DEV_RX8130CE && reg8_ptr == 8'h16) rx8130_cal_rd_ok = 1'b1;
          if (i2c_dev == DEV_CW2017   && reg8_ptr == 8'h04) cw2017_4350_ok = 1'b1;
          if (i2c_dev == DEV_GT911) gt_reg_ptr = gt_reg_ptr + 16'd1;
          else                      reg8_ptr   = reg8_ptr   + 8'd1;
          i2c_state = I2C_TX_ACK;
        end
      end
      I2C_TX_ACK: begin
        if (i2c_sda_bus === 1'b0) begin
          i2c_tx_byte = i2c_read_byte(i2c_dev, reg8_ptr, gt_reg_ptr);
          i2c_bit = 0; i2c_state = I2C_TX_DATA;
        end else i2c_state = I2C_DONE;
      end
      default: ;
    endcase
  end

  always @(negedge clk_48m) begin
    if (pcal_clear_pend) pcal_clear_pend <= 1'b0;
  end

  always @(negedge i2c_scl_bus) if (rst_n) begin
    case (i2c_state)
      I2C_ADDR_ACK, I2C_RX_ACK: slv_sda_low = i2c_ack_pend;
      I2C_TX_DATA:              slv_sda_low = ~i2c_tx_byte[7 - i2c_bit];
      default:                  slv_sda_low = 1'b0;
    endcase
  end

  // GT911 0x5D Hardware Strap Monitor (R_TOUCH_IPD = 47k holds TOUCH_INT=0 at TOUCH_RST_N rise!)
  always @(posedge clk_48m) begin
    if (!sys_rst_n) begin
      prev_touch_rst_n <= 1'b0;
      gt_strapped_0x5d <= 1'b0;
      gt_boot_arm_cnt  <= 0;
    end else begin
      if (!prev_touch_rst_n && touch_rst_n && touch_pwr_on) begin
        if (touch_int_pin === 1'b0) gt_strapped_0x5d <= 1'b1;
        if (!prod_mode) gt_boot_arm_cnt <= 64;
      end
      prev_touch_rst_n <= (touch_rst_n && touch_pwr_on);
      if (!prod_mode && gt_boot_arm_cnt > 0) begin
        gt_boot_arm_cnt <= gt_boot_arm_cnt - 1;
        if (gt_boot_arm_cnt == 1) gt_status_reg <= 8'h91; // Assert TOUCH_INT (ui_in[2]) HIGH!
      end
      if (touch_int_pin === 1'b1) saw_touch_int_high <= 1'b1;
    end
  end

  // ===========================================================================
  // 3. Rev K K6 uo_out[6] (`TT_UART_RTS_N`) Activity & Flow-Control Monitor
  // ===========================================================================
  integer cyc          = 0;
  integer dut_cyc      = 0;
  integer uo6_toggles  = 0;
  integer uo6_high_cyc = 0;
  reg     prev_uo6     = 1'b0;

  always @(posedge clk_gated) if (rst_n) dut_cyc <= dut_cyc + 1;

  always @(posedge clk_48m) begin : revk_uo6_rts_mon
    if (!rst_n) begin
      prev_uo6 <= 1'b0;
    end else if (cyc > 24) begin
      if (uo_out[6] === 1'b1) uo6_high_cyc = uo6_high_cyc + 1;
      if (uo_out[6] !== prev_uo6 && (uo_out[6] === 1'b0 || uo_out[6] === 1'b1))
        uo6_toggles = uo6_toggles + 1;
      prev_uo6 <= (uo_out[6] === 1'b1);
    end
  end

  // ===========================================================================
  // 4. Unified 0x8408 Reflected HDLC/X-25 CRC-16 + Expected Payloads
  // ===========================================================================
  reg [7:0]  exp_bw_tile  [0:TILE_BYTES-1];
  reg [7:0]  exp_c5_tile  [0:C5_TILE_BYTES-1];
  reg [7:0]  exp_burst256 [0:C5_BURST256_LEN-1];
  reg [7:0]  exp_sd_sec0  [0:SD_READ_BYTES-1];
  reg [7:0]  exp_uc82_lut [0:UC82_LUT_LEN-1];
  reg [15:0] exp_c5_crc16       = 16'h0000;
  reg [15:0] exp_burst256_crc16 = 16'h0000;
  reg [15:0] exp_sd_crc16       = 16'h0000;

  function [15:0] crc16_hdlc_byte;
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
      crc16_hdlc_byte = c;
    end
  endfunction

  function [15:0] crc16_sd_ccitt_byte;
    input [15:0] crc_in;
    input [7:0]  d;
    integer b;
    reg [15:0] c;
    begin
      c = crc_in ^ {d, 8'h00};
      for (b = 0; b < 8; b = b + 1) begin
        if (c[15]) c = (c << 1) ^ 16'h1021;
        else       c = (c << 1);
      end
      crc16_sd_ccitt_byte = c;
    end
  endfunction

  // ===========================================================================
  // 5A. 3-Batch EPD SPI Model (on epd_cs_n_ext, reset via PCAL6416A P0_4!)
  // ===========================================================================
  integer   epd_mode = 0, epd_rst_pulses = 0, epd_rst_start = 0;
  reg       epd_in_rst = 1'b0, epd_busy_active = 1'b0;
  integer   epd_busy_cnt = 0;
  reg       epd_busy_trig = 1'b0, epd_busy_trig_q = 1'b0;
  reg       epd_rst_trig = 1'b0, epd_rst_trig_q = 1'b0;
  reg       epd_saw_ssd_dslp = 1'b0, epd_saw_ssd_analog_off = 1'b0, epd_saw_uc81_dslp = 1'b0, epd_saw_uc82_dslp = 1'b0;
  reg       stage_wdt_active = 1'b0;

  reg [7:0] epd_cur_cmd = 8'h00, epd_rx_sh = 8'h00, epd_tx_byte = 8'hFF, epd_tx_sh = 8'hFF;
  integer   epd_byte_idx = 0, epd_bit_cnt = 0;
  integer   epd_c5_match = 0, epd_ssd_fast_new_match = 0, epd_ssd_fast_old_match = 0;
  integer   epd_uc81_match = 0, epd_uc82_lut_match = 0, epd_uc82_dtm2_match = 0;
  reg       ssd_ok = 1'b0, ssd_fast_fc_seen = 1'b0, ssd_fast_diff_ok = 1'b0;
  reg       uc81_ok = 1'b0, uc82_ok = 1'b0, uc82_pon_seen = 1'b0, uc82_psr_ok = 1'b0;
  integer   epd_dc_errs = 0;
  integer   epd_prod_refreshes = 0;
  integer   epd_prod_24_bytes  = 0;

  always @(negedge epd_rst_n_ext) if (rst_n && cyc > 20 && periph_pwr_on && !stage_wdt_active) begin
    epd_in_rst = 1'b1; epd_rst_start = cyc;
  end
  always @(posedge epd_rst_n_ext) if (rst_n && epd_in_rst && periph_pwr_on && !stage_wdt_active) begin
    epd_in_rst = 1'b0;
    if ((cyc - epd_rst_start) >= 16) begin
      epd_rst_pulses = epd_rst_pulses + 1;
      if (prod_mode) begin
        epd_mode = 0;
      end else begin
        if (epd_saw_ssd_dslp && !epd_saw_uc81_dslp) epd_mode = 1;
        else if (epd_saw_uc81_dslp && !epd_saw_uc82_dslp) epd_mode = 2;
        else epd_mode = 0;
      end
      epd_rst_trig = ~epd_rst_trig;
    end
  end

  always @(posedge clk_48m) begin
    if (!rst_n) begin
      epd_busy_active <= 1'b0; epd_busy_cnt <= 0; epd_busy_pin <= 1'b0;
      epd_busy_trig_q <= 1'b0; epd_rst_trig_q <= 1'b0;
    end else if (epd_rst_trig !== epd_rst_trig_q) begin
      epd_rst_trig_q <= epd_rst_trig; epd_busy_active <= 1'b0; epd_busy_cnt <= 0;
      epd_busy_pin <= (epd_mode != 0) ? 1'b1 : 1'b0;
    end else if (epd_busy_trig !== epd_busy_trig_q) begin
      epd_busy_trig_q <= epd_busy_trig; epd_busy_active <= 1'b1; epd_busy_cnt <= 1800;
      epd_busy_pin <= (epd_mode != 0) ? 1'b0 : 1'b1;
    end else if (epd_busy_active) begin
      if (epd_busy_cnt > 1) epd_busy_cnt <= epd_busy_cnt - 1;
      else begin
        epd_busy_active <= 1'b0; epd_busy_cnt <= 0;
        epd_busy_pin <= (epd_mode != 0) ? 1'b1 : 1'b0;
      end
    end
  end

  always @(negedge epd_cs_n_ext) if (rst_n) begin
    epd_byte_idx = 0; epd_bit_cnt = 0; epd_rx_sh = 8'h00;
    epd_tx_byte = 8'hFF; epd_tx_sh = 8'hFF; epd_miso_oe = 1'b1;
    if (use_dly) epd_miso_raw <= #(slave_tv) 1'b1; else epd_miso_raw <= 1'b1;
  end
  always @(posedge epd_cs_n_ext or negedge rst_n) begin
    if (!rst_n) begin epd_byte_idx = 0; epd_bit_cnt = 0; epd_miso_oe = 1'b0; epd_miso_raw <= 1'b1; end
    else        begin epd_miso_oe = 1'b0; epd_miso_raw <= 1'b1; end
  end

  always @(posedge ext_sck) if (rst_n && !epd_cs_n_ext) begin : epd_spi_rx
    reg [7:0] rx_now;
    integer didx;
    rx_now = {epd_rx_sh[6:0], epd_mosi_ext};
    epd_rx_sh = rx_now;
    epd_bit_cnt = epd_bit_cnt + 1;
    if (epd_bit_cnt == 8) begin
      epd_bit_cnt = 0;
      if (epd_byte_idx == 0 && epd_dc_n_ext === 1'b0) begin
        epd_cur_cmd = rx_now;
        if (rx_now == 8'h71)      epd_tx_byte = (epd_mode != 0) ? 8'h13 : 8'hFF;
        else if (rx_now == 8'h70) epd_tx_byte = (epd_mode != 0) ? 8'h00 : 8'hFF;
        else                      epd_tx_byte = 8'hFF;
        if (epd_mode == 0 && rx_now == 8'h20) begin
          epd_busy_trig = ~epd_busy_trig;
          epd_prod_refreshes = epd_prod_refreshes + 1;
        end
        if (epd_mode == 1 && rx_now == 8'h12) epd_busy_trig = ~epd_busy_trig;
        if (epd_mode == 2 && rx_now == 8'h04) uc82_pon_seen = 1'b1;
        if (epd_mode == 2 && rx_now == 8'h12) epd_busy_trig = ~epd_busy_trig;
      end else if (epd_byte_idx == 0 && !prod_mode) begin
        epd_dc_errs = epd_dc_errs + 1;
      end else begin
        if (epd_dc_n_ext !== 1'b1) epd_dc_errs = epd_dc_errs + 1;
        didx = epd_byte_idx - 1;
        if (epd_cur_cmd == 8'h24) epd_prod_24_bytes = epd_prod_24_bytes + 1;
        if (epd_cur_cmd == 8'h70) begin
          if (epd_mode == 1)      epd_tx_byte = (epd_byte_idx == 1) ? 8'h00 : (epd_byte_idx == 2) ? 8'h01 : 8'hFF;
          else if (epd_mode == 2) epd_tx_byte = (epd_byte_idx == 1) ? 8'h00 : (epd_byte_idx == 2) ? 8'h42 : 8'hFF;
          else                    epd_tx_byte = 8'hFF;
        end else if (epd_mode == 0) begin
          if (!prod_mode) begin
            if (epd_cur_cmd == 8'h24 && didx < C5_TILE_BYTES) begin
              if (!ssd_ok && rx_now == exp_c5_tile[didx]) begin
                epd_c5_match = epd_c5_match + 1;
                if (epd_c5_match == C5_TILE_BYTES) ssd_ok = 1'b1;
              end else if (ssd_ok && rx_now == exp_burst256[didx]) begin
                epd_ssd_fast_new_match = epd_ssd_fast_new_match + 1;
              end
            end
            if (epd_cur_cmd == 8'h26 && ssd_ok && didx < C5_TILE_BYTES && rx_now == exp_c5_tile[didx]) begin
              epd_ssd_fast_old_match = epd_ssd_fast_old_match + 1;
            end
            if (epd_cur_cmd == 8'h22 && (rx_now == 8'hFC || rx_now == 8'hDC)) ssd_fast_fc_seen = 1'b1;
            if (ssd_ok && epd_ssd_fast_new_match == C5_TILE_BYTES &&
                epd_ssd_fast_old_match == C5_TILE_BYTES && ssd_fast_fc_seen)
              ssd_fast_diff_ok = 1'b1;
          end else begin
            if (epd_cur_cmd == 8'h22 && (rx_now == 8'hDC || rx_now == 8'hFC)) ssd_fast_fc_seen = 1'b1;
            if (epd_cur_cmd == 8'h22 && rx_now == 8'h03) epd_saw_ssd_analog_off = 1'b1;
          end
          if (epd_cur_cmd == 8'h10 && rx_now == 8'h03) epd_saw_ssd_dslp = 1'b1;
        end else if (epd_mode == 1) begin
          if (epd_cur_cmd == 8'h13 && didx < TILE_BYTES && rx_now == exp_bw_tile[didx]) begin
            epd_uc81_match = epd_uc81_match + 1;
            if (epd_uc81_match == TILE_BYTES) uc81_ok = 1'b1;
          end
          if (epd_cur_cmd == 8'h07 && rx_now == 8'hA5) epd_saw_uc81_dslp = 1'b1;
        end else begin
          if (epd_cur_cmd == 8'h00 && uc82_pon_seen && didx == 1 && rx_now == 8'h48) uc82_psr_ok = 1'b1;
          if (epd_cur_cmd == 8'h20 && didx < UC82_LUT_LEN && rx_now == exp_uc82_lut[didx])
            epd_uc82_lut_match = epd_uc82_lut_match + 1;
          if (epd_cur_cmd == 8'h13 && didx < TILE_BYTES && rx_now == exp_bw_tile[didx])
            epd_uc82_dtm2_match = epd_uc82_dtm2_match + 1;
          if (epd_uc82_lut_match == UC82_LUT_LEN && epd_uc82_dtm2_match == TILE_BYTES && uc82_psr_ok)
            uc82_ok = 1'b1;
          if (epd_cur_cmd == 8'h07 && rx_now == 8'hA5) epd_saw_uc82_dslp = 1'b1;
        end
      end
      epd_byte_idx = epd_byte_idx + 1;
    end
  end


`include "tb_ttink_x4p_reve_part2.svh"
endmodule
