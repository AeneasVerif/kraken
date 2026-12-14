`timescale 1ns/1ps
// =============================================================================
// TV0Bio-Harvard Track 6 — Coupled 2-Chip `BIO-Bus8` (`8+1`) Testbench
// (`sim/tb_t6_biobus8.sv`)
//
// Instantiates TWO full locked 1,259-FF `tt_um_tv0bio_harvard` DUTs (`2,518` FFs
// total: `u_chip_a`, `u_chip_b`) strapped to `bootPort = 2'b10` (1-bit SPI Flash
// via `qspi_flash_model`), interacting STRICTLY via the 8 Tiny Tapeout ports
// (`ui_in`, `uo_out`, `uio_in`, `uio_out`, `uio_oe`, `ena`, `clk`, `rst_n`):
//   - Independent off-notch drifting clocks [R45-M2] (`+CLK_A_NS=21.277` / 47.0 MHz,
//     `+CLK_B_NS=20.408` / 49.0 MHz = +4.26% drift, `+CLK_B_PHASE_NS=7.1`; off 50/62.5/75 MHz PDN notch!)
//   - `+T_MUX_NS=15.0` TT shuttle-mux delay per chip (30.0 ns chip-to-chip RT)
//   - Open-drain PCB channel: `2.0 ns` NMOS fall, `+T_RC_RISE_NS=40.0` RC pull-up
//   - Physical collision (`bus_uio == 0xFC`) detector + wired-AND BCLK stretch monitor
//   - Dual `uart_rx_mon` monitors (`uo_out[4]`, 8N1, baudDiv=8) + `0-X` pad monitors
//   - Optional `-DUSE_SDF_A` / `-DUSE_SDF_B` `$sdf_annotate` hooks for Post-GRT GLS
// =============================================================================
module tb_t6_biobus8;
  real    clk_a_ns       = 21.277;
  real    clk_b_ns       = 20.408;
  real    clk_b_phase_ns = 7.100;
  real    t_mux_ns       = 15.0;
  real    t_rc_rise_ns   = 40.0;
  real    t_rc_fall_ns   = 2.0;
  integer max_cyc        = 350000;

  reg clk_a = 1'b0;
  reg clk_b = 1'b0;
  reg clk_go = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;

  initial begin
    @(posedge clk_go);
    forever #(clk_a_ns / 2.0) clk_a = ~clk_a;
  end

  initial begin
    @(posedge clk_go);
    #(clk_b_phase_ns);
    forever #(clk_b_ns / 2.0) clk_b = ~clk_b;
  end

  wire [7:0] a_uo_out, a_uio_out, a_uio_oe;
  wire [7:0] b_uo_out, b_uio_out, b_uio_oe;
  reg  [7:0] a_uio_in = 8'hFF, b_uio_in = 8'hFF;
  reg        a_bclk_in = 1'b0, b_bclk_in = 1'b0;

  // Independent 1-bit SPI Flash models (bootPort = 2'b10: CS0#=uo[0], SCK=uo[1], MOSI=uo[3], MISO=ui[0])
  wire [3:0] fl_a_sd_out, fl_b_sd_out;
  wire       fl_a_sd_oe,  fl_b_sd_oe;

  qspi_flash_model #(
    .FLASH_BYTES(16384),
    .ADDR_MASK(16383),
    .T_V_NS(6.0)
  ) u_flash_a (
    .rst_n    (rst_n),
    .cs_n     (a_uo_out[0]),
    .sck      (a_uo_out[1]),
    .sd_in    ({3'b000, a_uo_out[3]}),
    .sd_in_oe (4'b0001),
    .sd_out   (fl_a_sd_out),
    .sd_out_oe(fl_a_sd_oe)
  );

  qspi_flash_model #(
    .FLASH_BYTES(16384),
    .ADDR_MASK(16383),
    .T_V_NS(6.0)
  ) u_flash_b (
    .rst_n    (rst_n),
    .cs_n     (b_uo_out[0]),
    .sck      (b_uo_out[1]),
    .sd_in    ({3'b000, b_uo_out[3]}),
    .sd_in_oe (4'b0001),
    .sd_out   (fl_b_sd_out),
    .sd_out_oe(fl_b_sd_oe)
  );

  // bootPort = 2'b10: ui_in[7:6]=10, [5]=0 (no fault), [4]=1 (UART RX idle), [3]=bclk_in, [0]=Flash MISO
  wire [7:0] a_ui_in = {2'b10, 1'b0, 1'b1, a_bclk_in, 2'b00, fl_a_sd_out[1]};
  wire [7:0] b_ui_in = {2'b10, 1'b0, 1'b1, b_bclk_in, 2'b00, fl_b_sd_out[1]};

  tt_um_tv0bio_harvard u_chip_a (
    .ui_in  (a_ui_in),
    .uo_out (a_uo_out),
    .uio_in (a_uio_in),
    .uio_out(a_uio_out),
    .uio_oe (a_uio_oe),
    .ena    (ena),
    .clk    (clk_a),
    .rst_n  (rst_n)
  );

  tt_um_tv0bio_harvard u_chip_b (
    .ui_in  (b_ui_in),
    .uo_out (b_uo_out),
    .uio_in (b_uio_in),
    .uio_out(b_uio_out),
    .uio_oe (b_uio_oe),
    .ena    (ena),
    .clk    (clk_b),
    .rst_n  (rst_n)
  );

`ifdef USE_SDF_A
  reg [8*512-1:0] sdf_a_file;
  initial if ($value$plusargs("SDF_A=%s", sdf_a_file)) $sdf_annotate(sdf_a_file, u_chip_a);
`endif
`ifdef USE_SDF_B
  reg [8*512-1:0] sdf_b_file;
  initial if ($value$plusargs("SDF_B=%s", sdf_b_file)) $sdf_annotate(sdf_b_file, u_chip_b);
`endif

  // ===========================================================================
  // Coupled 8+1 Open-Drain BIO-Bus8 Channel:
  //   Chip A -> 15ns TT mux -> Open-Drain PCB (2ns fall / 40ns RC rise) -> 15ns TT mux -> Chip B
  // ===========================================================================
  wire [7:0] a_od_low = a_uio_oe & ~a_uio_out;
  wire [7:0] b_od_low = b_uio_oe & ~b_uio_out;
  reg  [7:0] a_ext_low = 8'h00, b_ext_low = 8'h00;

  wire a_bclk_low = (a_uo_out[5] === 1'b0);
  wire b_bclk_low = (b_uo_out[5] === 1'b0);
  reg  a_bclk_ext_low = 1'b1, b_bclk_ext_low = 1'b1;

  reg  [7:0] bus_uio  = 8'hFF;
  reg        bus_bclk = 1'b0;

  genvar gi;
  generate
    for (gi = 0; gi < 8; gi = gi + 1) begin : g_bus8
      always @(a_od_low[gi]) a_ext_low[gi] <= #(t_mux_ns) (rst_n ? a_od_low[gi] : 1'b0);
      always @(b_od_low[gi]) b_ext_low[gi] <= #(t_mux_ns) (rst_n ? b_od_low[gi] : 1'b0);
      wire raw_wire = ~(a_ext_low[gi] | b_ext_low[gi]);
      always @(raw_wire) begin
        if (raw_wire === 1'b0) bus_uio[gi] <= #(t_rc_fall_ns) 1'b0;
        else                   bus_uio[gi] <= #(t_rc_rise_ns) 1'b1;
      end
      always @(bus_uio[gi]) a_uio_in[gi] <= #(t_mux_ns) bus_uio[gi];
      always @(bus_uio[gi]) b_uio_in[gi] <= #(t_mux_ns) bus_uio[gi];
    end
  endgenerate

  // +1 Wired-AND Open-Drain BCLK Bus (15ns TT mux + asymmetric RC pull-up)
  always @(a_bclk_low) a_bclk_ext_low <= #(t_mux_ns) (rst_n ? a_bclk_low : 1'b1);
  always @(b_bclk_low) b_bclk_ext_low <= #(t_mux_ns) (rst_n ? b_bclk_low : 1'b1);
  wire raw_bclk = ~(a_bclk_ext_low | b_bclk_ext_low);
  always @(raw_bclk) begin
    if (raw_bclk === 1'b0) bus_bclk <= #(t_rc_fall_ns) 1'b0;
    else                   bus_bclk <= #(t_rc_rise_ns) 1'b1;
  end
  always @(bus_bclk) a_bclk_in <= #(t_mux_ns) bus_bclk;
  always @(bus_bclk) b_bclk_in <= #(t_mux_ns) bus_bclk;

  // ===========================================================================
  // Physical PCB Telemetry: Collision Detector + Wired-AND BCLK Stretch Monitor
  // ===========================================================================
  reg     mon_en              = 1'b0;
  integer stat_bus_collisions = 0;
  integer stat_arb_fc_hits    = 0;
  integer stat_stretch_events = 0;
  real    max_stretch_ns      = 0.0;
  real    stretch_start_ns    = -1.0;
  reg     in_stretch          = 1'b0;

  wire phys_col_now = mon_en && rst_n && (a_ext_low != 8'h00) && (b_ext_low != 8'h00);
  wire arb_fc_now   = mon_en && rst_n && (a_ext_low == 8'h01) && (b_ext_low == 8'h02) && (bus_uio == 8'hFC);

  always @(posedge phys_col_now) begin
    stat_bus_collisions = stat_bus_collisions + 1;
  end

  always @(posedge arb_fc_now) begin
    stat_arb_fc_hits = stat_arb_fc_hits + 1;
  end

  // Wired-AND BCLK clock-stretch: one chip released HIGH while peer actively holds LOW
  wire phys_stretch_now = mon_en && rst_n && (a_bclk_ext_low ^ b_bclk_ext_low);
  always @(phys_stretch_now) begin : chk_stretch
    real dur;
    if (phys_stretch_now && !in_stretch) begin
      in_stretch = 1'b1;
      stretch_start_ns = $realtime;
    end else if (!phys_stretch_now && in_stretch) begin
      dur = $realtime - stretch_start_ns;
      in_stretch = 1'b0;
      if (dur >= 300.0) begin
        stat_stretch_events = stat_stretch_events + 1;
        if (dur > max_stretch_ns) max_stretch_ns = dur;
      end
    end
  end

  // ===========================================================================
  // Dual Hardware UART TX Monitors (`uart_rx_mon`, 8N1, baudDiv=8)
  // ===========================================================================
  wire       ua_v, ub_v;
  wire [7:0] ua_b, ub_b;

  uart_rx_mon #(.BAUD_DIV(8)) u_umon_a (
    .clk     (clk_a),
    .rst_n   (rst_n),
    .tx_pin  (a_uo_out[4]),
    .rx_valid(ua_v),
    .rx_byte (ua_b)
  );

  uart_rx_mon #(.BAUD_DIV(8)) u_umon_b (
    .clk     (clk_b),
    .rst_n   (rst_n),
    .tx_pin  (b_uo_out[4]),
    .rx_valid(ub_v),
    .rx_byte (ub_b)
  );

  reg [7:0] uart_a_log [0:31];
  reg [7:0] uart_b_log [0:31];
  integer   uart_a_cnt = 0, uart_b_cnt = 0;
  reg       a_saw_aa = 1'b0, b_saw_aa = 1'b0;
  reg       a_saw_fail = 1'b0, b_saw_fail = 1'b0;
  integer   cyc_a = 0, cyc_b = 0;

  always @(posedge clk_a) if (mon_en && rst_n) begin
    cyc_a <= cyc_a + 1;
    if (ua_v) begin
      if (uart_a_cnt < 32) uart_a_log[uart_a_cnt] = ua_b;
      uart_a_cnt = uart_a_cnt + 1;
      $display("[T6 cyc_a=%0d] CHIP_A UART=0x%02h", cyc_a, ua_b);
      if (ua_b == 8'hAA) a_saw_aa = 1'b1;
      if (ua_b[7:4] == 4'hF) a_saw_fail = 1'b1;
    end
  end

  always @(posedge clk_b) if (mon_en && rst_n) begin
    cyc_b <= cyc_b + 1;
    if (ub_v) begin
      if (uart_b_cnt < 32) uart_b_log[uart_b_cnt] = ub_b;
      uart_b_cnt = uart_b_cnt + 1;
      $display("[T6 cyc_b=%0d] CHIP_B UART=0x%02h", cyc_b, ub_b);
      if (ub_b == 8'hAA) b_saw_aa = 1'b1;
      if (ub_b[7:4] == 4'hF) b_saw_fail = 1'b1;
    end
  end

  // ===========================================================================
  // 0-X Pad Monitor on Both Chips (sampled on each chip's own negedge clock)
  // ===========================================================================
  function has_xz8;
    input [7:0] v;
    begin has_xz8 = (^v === 1'bx); end
  endfunction

  integer err_x_a = 0, err_x_b = 0;

  always @(negedge clk_a) if (mon_en && rst_n) begin
    if (has_xz8(a_uo_out) || has_xz8(a_uio_out) || has_xz8(a_uio_oe)) err_x_a = err_x_a + 1;
  end
  always @(negedge clk_b) if (mon_en && rst_n) begin
    if (has_xz8(b_uo_out) || has_xz8(b_uio_out) || has_xz8(b_uio_oe)) err_x_b = err_x_b + 1;
  end

  // ===========================================================================
  // Main Control & Verification Assertions
  // ===========================================================================
  reg [8*512-1:0] hex_a, hex_b;
  integer i, cyc;
  reg done = 1'b0, passed = 1'b0;
  reg seq_ok = 1'b0;

  initial begin
    if (!$value$plusargs("CLK_A_NS=%f", clk_a_ns))             clk_a_ns       = 21.277;
    if (!$value$plusargs("CLK_B_NS=%f", clk_b_ns))             clk_b_ns       = 20.408;
    if (!$value$plusargs("CLK_B_PHASE_NS=%f", clk_b_phase_ns)) clk_b_phase_ns = 7.100;
    if (!$value$plusargs("T_MUX_NS=%f", t_mux_ns))             t_mux_ns       = 15.0;
    if (!$value$plusargs("T_RC_RISE_NS=%f", t_rc_rise_ns))     t_rc_rise_ns   = 40.0;
    if (!$value$plusargs("T_RC_FALL_NS=%f", t_rc_fall_ns))     t_rc_fall_ns   = 2.0;
    if (!$value$plusargs("MAX_CYC=%d", max_cyc))               max_cyc        = 350000;
    if (!$value$plusargs("HEX_A=%s", hex_a)) begin
      $display("T6_BIOBUS8_FAIL reason=MISSING_HEX_A");
      $finish;
    end
    if (!$value$plusargs("HEX_B=%s", hex_b)) begin
      $display("T6_BIOBUS8_FAIL reason=MISSING_HEX_B");
      $finish;
    end

    $readmemh(hex_a, u_flash_a.mem);
    $readmemh(hex_b, u_flash_b.mem);

    // Launch independent drifting clocks after plusargs are loaded
    clk_go = 1'b1;

    // Clean negedge rst_n pulse resets BOTH chips' gated + AON FF banks
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk_a);
    @(negedge clk_a);
    rst_n = 1'b1;
    repeat (4) @(posedge clk_a);
    mon_en = 1'b1;

    for (cyc = 1; cyc <= max_cyc && !done; cyc = cyc + 1) begin
      @(posedge clk_a);
      if (a_saw_fail || b_saw_fail) done = 1'b1;
      if (a_saw_aa && b_saw_aa) begin
        repeat (16) @(posedge clk_a);
        done = 1'b1;
      end
    end

    mon_en = 1'b0;

    seq_ok = (uart_a_cnt == 6) && (uart_b_cnt == 6) &&
             (uart_a_log[0] == 8'h01) && (uart_a_log[1] == 8'h02) &&
             (uart_a_log[2] == 8'h03) && (uart_a_log[3] == 8'h04) &&
             (uart_a_log[4] == 8'h05) && (uart_a_log[5] == 8'hAA) &&
             (uart_b_log[0] == 8'h01) && (uart_b_log[1] == 8'h02) &&
             (uart_b_log[2] == 8'h03) && (uart_b_log[3] == 8'h04) &&
             (uart_b_log[4] == 8'h05) && (uart_b_log[5] == 8'hAA);

    passed = seq_ok && !a_saw_fail && !b_saw_fail &&
             (err_x_a == 0) && (err_x_b == 0) &&
             (stat_bus_collisions >= 1) && (stat_arb_fc_hits >= 1) &&
             (stat_stretch_events >= 28) && (max_stretch_ns >= 1000.0) &&
             (u_flash_a.err_illegal_cmd == 0) && (u_flash_b.err_illegal_cmd == 0) &&
             (u_flash_a.txns_eb == 0) && (u_flash_b.txns_eb == 0);

    $write("T6_BIOBUS8_%s f_a=%.2f f_b=%.2f drift_pct=%+.2f mux=%.1f rc_rise=%.1f cyc_a=%0d cyc_b=%0d wire_bytes=48 burst_bytes=20 col=%0d arb_fc=%0d stretch_ev=%0d max_stretch_ns=%.1f err_x=(a=%0d b=%0d) fl03=(a=%0d b=%0d) uart_a=[",
           passed ? "PASS" : "FAIL",
           1000.0 / clk_a_ns, 1000.0 / clk_b_ns,
           ((1000.0 / clk_b_ns) - (1000.0 / clk_a_ns)) / (1000.0 / clk_a_ns) * 100.0,
           t_mux_ns, t_rc_rise_ns, cyc_a, cyc_b,
           stat_bus_collisions, stat_arb_fc_hits, stat_stretch_events, max_stretch_ns,
           err_x_a, err_x_b, u_flash_a.txns_03, u_flash_b.txns_03);
    for (i = 0; i < uart_a_cnt; i = i + 1) begin
      if (i > 0) $write(",");
      $write("%02h", uart_a_log[i]);
    end
    $write("] uart_b=[");
    for (i = 0; i < uart_b_cnt; i = i + 1) begin
      if (i > 0) $write(",");
      $write("%02h", uart_b_log[i]);
    end
    $display("]");
    $finish;
  end
endmodule
