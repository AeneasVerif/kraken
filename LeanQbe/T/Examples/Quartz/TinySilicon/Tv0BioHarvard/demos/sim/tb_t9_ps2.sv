`timescale 1ns/1ps
// =============================================================================
// Track 9 Demo 1 TB: PS/2 Mouse Host + PS/2 Keyboard Device
//                    First Showcase of bootPort = 2'b01 (Split Quad Flash)!
//
// Strictly 8-port blackbox tt_um_tv0bio_harvard (ZERO internal peeks!).
//   - 48.000 MHz clock (20.833 ns/cyc, off 50/62.5/75 MHz PDN notches)
//   - bootPort = 2'b01 (ui_in[7:6] = 2'b01 static across reset!)
//     * Quad Flash: cs_n = uo_out[0], sck = uo_out[1], sd[3:0] = uio[3:0]
//     * Free BIO-Light: uio[7:4] (uio[4] = PS2_CLK, uio[5] = PS2_DATA open-drain)
//     * Hardware edge-wait tap: ui_in[1] = wired-AND PS2_CLK
//     * HW UART TX monitor: uo_out[4] (baudDiv = 8, expects 0xAA PASS)
//   - Optional `ifdef USE_SDF` back-annotation hook for Post-GRT SDF GLS
// =============================================================================
module tb_t9_ps2;
  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;

  always #10.416667 clk = ~clk; // 48.0 MHz exact

  localparam integer PS2_HALF = 96; // 192 cyc/bit in fast RTL sim
  localparam integer MAX_CYC  = 250000;

  // DUT ports
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b01 (Split Quad Flash): CS0#=uo[0], SCK=uo[1], SD[3:0]=uio[3:0]
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = uio_out[3:0];
  wire [3:0] fl_sd_in_oe = uio_oe[3:0];

  // Strict open-drain wired-AND PS/2 bus on uio[4] (CLK) & uio[5] (DATA)
  reg  part_b_active  = 1'b0;
  reg  mouse_clk_low  = 1'b0;
  reg  mouse_data_low = 1'b0;
  reg  host_clk_low   = 1'b0;
  reg  host_data_low  = 1'b0;

  wire tb_clk_low   = part_b_active ? host_clk_low  : mouse_clk_low;
  wire tb_data_low  = part_b_active ? host_data_low : mouse_data_low;
  wire dut_clk_low  = uio_oe[4] & ~uio_out[4];
  wire dut_data_low = uio_oe[5] & ~uio_out[5];

  wire ps2_clk_bus  = ~(dut_clk_low  | tb_clk_low);
  wire ps2_data_bus = ~(dut_data_low | tb_data_low);

  // ui_in[7:6] = 2'b01 (Split Quad!), ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle),
  // ui_in[1] = wired-AND PS2_CLK (for QWAIT_UI_EDGE / QWAIT_UI_RISE!)
  wire [7:0] ui_in  = {2'b01, 1'b0, 1'b1, 2'b00, ps2_clk_bus, 1'b0};
  wire [7:0] uio_in = {2'b11, ps2_data_bus, ps2_clk_bus,
                       fl_sd_oe ? fl_sd_out : uio_out[3:0]};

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
  reg [8*512-1:0] sdf_file;
  initial begin
    if ($value$plusargs("SDF_FILE=%s", sdf_file)) begin
      $sdf_annotate(sdf_file, u_dut);
    end
  end
`endif

  // HW UART TX Monitor (uo_out[4], baudDiv = 8)
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(rx_v), .rx_byte(rx_b)
  );

  // Telemetry & error counters
  integer cyc         = 0;
  integer od_errs     = 0;
  integer parity_errs = 0;
  integer proto_errs  = 0;

  reg       got_52    = 1'b0;
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  // Decoded telemetry echoed by DUT over HW UART TX
  reg [2:0] uart_cap_state = 3'd0;
  reg [7:0] dut_mouse_id   = 8'hFF;
  reg [7:0] dut_mouse_p0   = 8'h00;
  reg [7:0] dut_mouse_p1   = 8'h00;
  reg [7:0] dut_mouse_p2   = 8'h00;
  reg [7:0] dut_kbd_led    = 8'hFF;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (rst_n) begin
      // Watchdog timeout
      if (cyc >= MAX_CYC) begin
        $display("RESULT T9_PS2_SPLITQUAD FAIL reason=TIMEOUT cyc=%0d got_52=%b got_aa=%b fail=0x%02h qspi_eb=%0d od_errs=%0d parity_errs=%0d",
                 cyc, got_52, got_aa, fail_code, u_flash.txns_eb, od_errs, parity_errs);
        $finish;
      end

      // Strict open-drain assertion: DUT must NEVER drive push-pull HIGH on uio[5:4]!
      if ((uio_oe[4] && uio_out[4]) || (uio_oe[5] && uio_out[5])) begin
        od_errs <= od_errs + 1;
        $display("[ERR OD cyc=%0d] DUT push-pull HIGH violation on PS/2! uio_oe=0x%02h uio_out=0x%02h",
                 cyc, uio_oe, uio_out);
      end

      // HW UART telemetry parser
      if (rx_v) begin
        $display("[T9_PS2 cyc=%0d] UART=0x%02h", cyc, rx_b);
        case (uart_cap_state)
          3'd0: begin
            if (rx_b == 8'hA1)      uart_cap_state <= 3'd1;
            else if (rx_b == 8'hB2) uart_cap_state <= 3'd5;
            else if (rx_b == 8'h52) got_52 <= 1'b1;
            else if (rx_b == 8'hAA) got_aa <= 1'b1;
            else if ((rx_b & 8'hF0) == 8'hF0) begin
              got_fail  <= 1'b1;
              fail_code <= rx_b;
            end
          end
          3'd1: begin dut_mouse_id <= rx_b; uart_cap_state <= 3'd2; end
          3'd2: begin dut_mouse_p0 <= rx_b; uart_cap_state <= 3'd3; end
          3'd3: begin dut_mouse_p1 <= rx_b; uart_cap_state <= 3'd4; end
          3'd4: begin dut_mouse_p2 <= rx_b; uart_cap_state <= 3'd0; end
          3'd5: begin dut_kbd_led  <= rx_b; uart_cap_state <= 3'd0; end
          default: uart_cap_state <= 3'd0;
        endcase
      end
    end
  end

  // ===========================================================================
  // PART A TASKS: External PS/2 Mouse Device Model (Device generates PS2_CLK!)
  // ===========================================================================
  task automatic mouse_rx_host_cmd(
    output [7:0]   cmd,
    output integer inh_cyc,
    output reg     ok
  );
    reg [9:0] rx10; // [7:0]=data, [8]=parity, [9]=stop
    integer   i;
    reg       par_ok, stop_ok;
    begin
      ok      = 1'b0;
      inh_cyc = 0;
      rx10    = 10'h0;

      // 1. Wait for Host Inhibit (PS2_CLK pulled LOW) and measure duration
      while (ps2_clk_bus !== 1'b0) @(posedge clk);
      while (ps2_clk_bus === 1'b0) begin
        inh_cyc = inh_cyc + 1;
        @(posedge clk);
      end

      // 2. Verify Host RTS (PS2_CLK released HIGH while PS2_DATA held LOW)
      if (ps2_data_bus !== 1'b0) begin
        $display("[ERR MOUSE cyc=%0d] Expected RTS (DATA=0) after Inhibit release!", cyc);
        proto_errs = proto_errs + 1;
      end
      repeat (PS2_HALF / 2) @(posedge clk);

      // 3. Generate 10 PS2_CLK pulses for D0..D7, OddParity, Stop(1)
      for (i = 0; i < 10; i = i + 1) begin
        mouse_clk_low = 1'b1; // Host changes DATA while CLK is LOW
        repeat (PS2_HALF) @(posedge clk);
        mouse_clk_low = 1'b0; // Device samples DATA while CLK is HIGH
        repeat (PS2_HALF / 2) @(posedge clk);
        rx10[i] = ps2_data_bus;
        repeat (PS2_HALF / 2) @(posedge clk);
      end

      cmd     = rx10[7:0];
      par_ok  = (^rx10[8:0] === 1'b1); // Odd parity over {parity, data[7:0]}
      stop_ok = (rx10[9] === 1'b1);
      if (!par_ok || !stop_ok) begin
        $display("[ERR MOUSE RX cyc=%0d] cmd=0x%02h par_ok=%b stop_ok=%b (rx10=0x%03h)",
                 cyc, cmd, par_ok, stop_ok, rx10);
        parity_errs = parity_errs + 1;
      end

      // 4. 11th pulse: Mouse drives Line-ACK (DATA=0), pulses CLK LOW, releases both
      mouse_data_low = 1'b1;
      repeat (PS2_HALF / 2) @(posedge clk);
      mouse_clk_low  = 1'b1;
      repeat (PS2_HALF) @(posedge clk);
      mouse_clk_low  = 1'b0;
      repeat (PS2_HALF / 2) @(posedge clk);
      mouse_data_low = 1'b0;
      repeat (PS2_HALF * 2) @(posedge clk);

      ok = par_ok && stop_ok && (inh_cyc >= 180);
      $display("[PART A MOUSE cyc=%0d] RX Host cmd=0x%02h (inhibit=%0d cyc, par=%b, stop=%b) -> Line-ACK sent",
               cyc, cmd, inh_cyc, par_ok, stop_ok);
    end
  endtask

  task automatic mouse_tx_byte(input [7:0] b);
    reg [10:0] frame11;
    reg        par;
    integer    i;
    begin
      par     = ~(^b); // Odd parity
      frame11 = {1'b1, par, b, 1'b0}; // Stop=1, Par, D7..D0, Start=0
      for (i = 0; i < 11; i = i + 1) begin
        mouse_data_low = ~frame11[i]; // Present bit while CLK HIGH
        repeat (PS2_HALF / 2) @(posedge clk);
        mouse_clk_low  = 1'b1;        // Host samples on CLK falling edge!
        repeat (PS2_HALF) @(posedge clk);
        mouse_clk_low  = 1'b0;        // Release CLK HIGH
        repeat (PS2_HALF / 2) @(posedge clk);
      end
      mouse_data_low = 1'b0;
      repeat (PS2_HALF * 4) @(posedge clk);
      $display("[PART A MOUSE cyc=%0d] TX Dev->Host byte=0x%02h (odd_par=%b)", cyc, b, par);
    end
  endtask

  // ===========================================================================
  // PART B TASKS: External PS/2 Host Model (DUT Keyboard generates PS2_CLK!)
  // ===========================================================================
  task automatic host_tx_cmd(input [7:0] b, output reg ack_ok);
    reg [9:0] shift10;
    reg       par;
    integer   i;
    begin
      par     = ~(^b);
      shift10 = {1'b1, par, b}; // Stop=1, OddPar, D7..D0
      ack_ok  = 1'b0;

      // 1. Inhibit bus (CLK LOW >= 220 cyc) + RTS (DATA LOW, release CLK)
      host_clk_low = 1'b1;
      repeat (220) @(posedge clk);
      host_data_low = 1'b1;
      repeat (24) @(posedge clk);
      host_clk_low = 1'b0;
      while (ps2_clk_bus !== 1'b1) @(posedge clk);

      // 2. Drive D0..D7, OddPar, Stop(1) on DUT CLK falling edges
      for (i = 0; i < 10; i = i + 1) begin
        while (ps2_clk_bus !== 1'b0) @(posedge clk);
        host_data_low = ~shift10[i];
        while (ps2_clk_bus !== 1'b1) @(posedge clk);
      end

      // 3. 11th clock: verify DUT Keyboard Line-ACK (DATA=0 on CLK falling edge)
      while (ps2_clk_bus !== 1'b0) @(posedge clk);
      ack_ok = (ps2_data_bus === 1'b0);
      while (ps2_clk_bus !== 1'b1 || ps2_data_bus !== 1'b1) @(posedge clk);

      if (!ack_ok) begin
        $display("[ERR PART B HOST cyc=%0d] Missing DUT Line-ACK for byte 0x%02h!", cyc, b);
        proto_errs = proto_errs + 1;
      end else begin
        $display("[PART B HOST cyc=%0d] TX Host->Kbd byte=0x%02h (odd_par=%b) -> DUT Line-ACK OK!", cyc, b, par);
      end
    end
  endtask

  task automatic host_rx_byte(output [7:0] b, output reg frame_ok);
    reg [10:0] frame11;
    integer    i;
    reg        start_ok, stop_ok, par_ok;
    begin
      frame11 = 11'h0;
      for (i = 0; i < 11; i = i + 1) begin
        while (ps2_clk_bus !== 1'b0) @(posedge clk);
        frame11[i] = ps2_data_bus; // Host samples on CLK falling edge
        while (ps2_clk_bus !== 1'b1) @(posedge clk);
      end
      b        = frame11[8:1];
      start_ok = (frame11[0] === 1'b0);
      stop_ok  = (frame11[10] === 1'b1);
      par_ok   = (^frame11[9:1] === 1'b1); // Odd parity over {par, data}
      frame_ok = start_ok && stop_ok && par_ok;
      if (!frame_ok) begin
        $display("[ERR PART B HOST RX cyc=%0d] byte=0x%02h start=%b stop=%b par_ok=%b",
                 cyc, b, start_ok, stop_ok, par_ok);
        parity_errs = parity_errs + 1;
      end else begin
        $display("[PART B HOST cyc=%0d] RX Kbd->Host byte=0x%02h (odd_par=%b, frame OK)", cyc, b, frame11[9]);
      end
    end
  endtask

  // ===========================================================================
  // Main Test Sequence
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  reg [7:0] m_cmd1, m_cmd2;
  integer   inh1, inh2;
  reg       ok1, ok2, ack_ed, ack_02, frm_ok;
  reg [7:0] kbd_ack1, kbd_ack2;
  reg [7:0] sc0, sc1, sc2;
  reg       part_a_ok, part_b_ok;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: Pass +HEX_FILE=<path>");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (rst_n=1 at t=0, #1 rst_n=0, 8 clk, negedge rst_n=1)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // -------------------------------------------------------------------------
    // PART A: External PS/2 Mouse responding to DUT PS/2 Host
    // -------------------------------------------------------------------------
    // 1. Expect 0xFF (Reset) -> respond 0xFA (ACK), 0xAA (BAT PASS), 0x00 (Mouse ID)
    mouse_rx_host_cmd(m_cmd1, inh1, ok1);
    repeat (PS2_HALF * 24) @(posedge clk);
    mouse_tx_byte(8'hFA);
    mouse_tx_byte(8'hAA);
    mouse_tx_byte(8'h00);

    // 2. Expect 0xF4 (Enable Data Reporting) -> respond 0xFA (ACK) + 3B movement pkt
    mouse_rx_host_cmd(m_cmd2, inh2, ok2);
    repeat (PS2_HALF * 24) @(posedge clk);
    mouse_tx_byte(8'hFA);
    mouse_tx_byte(8'h09); // Left button pressed + sync bit 3
    mouse_tx_byte(8'h1A); // dx = +26
    mouse_tx_byte(8'hEC); // dy = -20

    // Wait for Part A UART telemetry + Part B ready marker (0x52)
    while (!got_52 && !got_fail) @(posedge clk);
    if (got_fail) begin
      $display("RESULT T9_PS2_SPLITQUAD FAIL reason=PART_A_FW_FAIL code=0x%02h cyc=%0d", fail_code, cyc);
      $finish;
    end

    part_a_ok = ok1 && ok2 && (m_cmd1 == 8'hFF) && (m_cmd2 == 8'hF4) &&
                (dut_mouse_id == 8'h00) &&
                (dut_mouse_p0 == 8'h09) && (dut_mouse_p1 == 8'h1A) && (dut_mouse_p2 == 8'hEC);

    // -------------------------------------------------------------------------
    // PART B: External PS/2 Host talking to DUT PS/2 Device (Keyboard)
    // -------------------------------------------------------------------------
    repeat (800) @(posedge clk);
    part_b_active = 1'b1;
    repeat (200) @(posedge clk);

    // 1. Send 0xED (Set LEDs) -> expect Line-ACK + 0xFA (ACK)
    host_tx_cmd(8'hED, ack_ed);
    host_rx_byte(kbd_ack1, frm_ok);
    repeat (PS2_HALF * 4) @(posedge clk);

    // 2. Send 0x02 (NumLock LED) -> expect Line-ACK + 0xFA (ACK)
    host_tx_cmd(8'h02, ack_02);
    host_rx_byte(kbd_ack2, frm_ok);

    // 3. Receive DUT Keyboard Set-2 scan codes: Make 'A' (0x1C), Break 'A' (0xF0, 0x1C)
    host_rx_byte(sc0, frm_ok);
    host_rx_byte(sc1, frm_ok);
    host_rx_byte(sc2, frm_ok);

    // Wait for crt0.S PASS byte 0xAA on HW UART TX
    while (!got_aa && !got_fail) @(posedge clk);
    repeat (16) @(posedge clk);

    part_b_ok = ack_ed && ack_02 &&
                (kbd_ack1 == 8'hFA) && (kbd_ack2 == 8'hFA) &&
                (dut_kbd_led == 8'h02) &&
                (sc0 == 8'h1C) && (sc1 == 8'hF0) && (sc2 == 8'h1C);

    if (got_aa && !got_fail && part_a_ok && part_b_ok &&
        od_errs == 0 && parity_errs == 0 && proto_errs == 0 &&
        u_flash.txns_eb > 0 && u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT T9_PS2_SPLITQUAD PASS clk_mhz=48.0 boot_port=01 qspi_eb=%0d mouse_id=0x%02h mouse_pkt=[%02h,%02h,%02h] kbd_led=0x%02h kbd_scancodes=[%02h,%02h,%02h] od_errs=%0d parity_errs=%0d cyc=%0d",
               u_flash.txns_eb, dut_mouse_id, dut_mouse_p0, dut_mouse_p1, dut_mouse_p2,
               dut_kbd_led, sc0, sc1, sc2, od_errs, parity_errs, cyc);
    end else begin
      $display("RESULT T9_PS2_SPLITQUAD FAIL clk_mhz=48.0 boot_port=01 qspi_eb=%0d got_aa=%b fail=0x%02h part_a=%b part_b=%b m_id=0x%02h pkt=[%02h,%02h,%02h] led=0x%02h sc=[%02h,%02h,%02h] od=%0d par=%0d proto=%0d fl_err=%0d/%0d cyc=%0d",
               u_flash.txns_eb, got_aa, fail_code, part_a_ok, part_b_ok,
               dut_mouse_id, dut_mouse_p0, dut_mouse_p1, dut_mouse_p2,
               dut_kbd_led, sc0, sc1, sc2, od_errs, parity_errs, proto_errs,
               u_flash.err_illegal_cmd, u_flash.err_r1_mode, cyc);
    end
    $finish;
  end
endmodule
