`timescale 1ns/1ps
// =============================================================================
// Track 19 Deliverable 2 TB: Authentic IEEE-488.1 / 488.2 GPIB SCPI Instrument
//                            (Pass-5D Feature C: 1-Cycle Native BIO-9/10/11!)
//
// Strictly 8-port blackbox tt_um_tv0bio_harvard (ZERO internal peeks!):
//   - Clock:     48.000 MHz (20.833333 ns/cyc)
//   - bootPort:  2'b10 (1-bit SPI Flash on uo[0,1,3] & ui[0]; static ui_in[7:6])
//   - uio[7:0]:  DIO[8:1] (IEEE-488 active-low 8-bit parallel data bus: ~byte)
//   - uo_out[5]: BIO-9  = DAV_OUT#  (open-collector wired-AND with Controller)
//   - uo_out[6]: BIO-10 = NRFD_OUT# (open-collector wired-AND with Controller)
//   - uo_out[7]: BIO-11 = NDAC_OUT# (open-collector wired-AND with Controller)
//   - ui_in[1]:  ATN#
//   - ui_in[2]:  DAV_BUS#  (#1 bus transceiver delay breaks #0 delta loops!)
//   - ui_in[3]:  NRFD_BUS# (#1 bus transceiver delay breaks #0 delta loops!)
//   - ui_in[4]:  NDAC_BUS# (#1 bus transceiver delay breaks #0 delta loops!)
//   - ui_in[5]:  EOI#
//   - uo_out[4]: HW UART TX (8N1, baudDiv=8: 0x55 armed/warm, 0xAA PASS)
//   - Optional `ifdef USE_SDF` 2-arg `$sdf_annotate(sdf_file, u_dut);`
// =============================================================================
module tb_t19_gpib;
  localparam real    CLK_HALF_NS = 10.416667; // 48.000 MHz exact
  localparam integer MAX_CYC     = 250000;
  localparam [7:0]   GPIB_UNL    = 8'h3F;
  localparam [7:0]   GPIB_UNT    = 8'h5F;
  localparam [7:0]   GPIB_MLA5   = 8'h25;
  localparam [7:0]   GPIB_MTA5   = 8'h45;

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

  // DUT open-collector GPIB handshake outputs on BIO-9/10/11
  wire dut_dav_n  = (uo_out[5] === 1'b0) ? 1'b0 : 1'b1;
  wire dut_nrfd_n = (uo_out[6] === 1'b0) ? 1'b0 : 1'b1;
  wire dut_ndac_n = (uo_out[7] === 1'b0) ? 1'b0 : 1'b1;

  // GPIB Controller behavioral drivers
  reg        tb_atn_n   = 1'b1;
  reg        tb_dav_n   = 1'b1;
  reg        tb_nrfd_n  = 1'b1;
  reg        tb_ndac_n  = 1'b1;
  reg        tb_eoi_n   = 1'b1;
  reg        tb_dio_oe  = 1'b0;
  reg  [7:0] tb_dio_out = 8'hFF;

  // Wired-AND GPIB bus with #1 (1 ns) bus transceiver delay to break #0 delta loops!
  wire       dav_bus_raw  = tb_dav_n  & dut_dav_n;
  wire       nrfd_bus_raw = tb_nrfd_n & dut_nrfd_n;
  wire       ndac_bus_raw = tb_ndac_n & dut_ndac_n;
  wire [7:0] dio_bus_raw  = tb_dio_oe ? tb_dio_out :
                            ((uio_oe !== 8'h00) ? ((uio_out & uio_oe) | ~uio_oe) : 8'hFF);

  wire       #1 dav_bus_n  = dav_bus_raw;
  wire       #1 nrfd_bus_n = nrfd_bus_raw;
  wire       #1 ndac_bus_n = ndac_bus_raw;
  wire [7:0] #1 dio_bus    = dio_bus_raw;

  // ui_in[7:6] = 2'b10 static across reset!
  wire [7:0] ui_in  = {2'b10, tb_eoi_n, ndac_bus_n, nrfd_bus_n, dav_bus_n, tb_atn_n, fl_miso};
  wire [7:0] uio_in = dio_bus;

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

  // Continuous IEEE-488.1 Protocol, Contention, and Hot-ROI Flash Monitors
  integer   cyc            = 0;
  reg       got_ready_55   = 1'b0;
  reg       got_aa         = 1'b0;
  reg       got_fail       = 1'b0;
  reg [7:0] fail_code      = 8'h00;

  reg       bus_armed      = 1'b0;
  reg       in_ah_active   = 1'b0;
  reg       in_talk_phase  = 1'b0;
  reg       hot_roi_active = 1'b0;
  reg       prev_fl_cs_n   = 1'b1;
  reg       prev_dut_dav_n = 1'b1;
  reg       prev_dut_nrfd_n= 1'b1;
  reg       prev_dut_ndac_n= 1'b1;
  reg [7:0] prev_uio_out   = 8'hFF;

  integer   hot_flash_txns = 0;
  integer   proto_errs     = 0;
  integer   cont_errs      = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (!rst_n) begin
      prev_fl_cs_n    <= 1'b1;
      prev_dut_dav_n  <= 1'b1;
      prev_dut_nrfd_n <= 1'b1;
      prev_dut_ndac_n <= 1'b1;
      prev_uio_out    <= 8'hFF;
    end else begin
      if (cyc >= MAX_CYC) begin
        $display("RESULT T19_GPIB_IEEE488 FAIL reason=TIMEOUT cyc=%0d rdy55=%b aa=%b fail=0x%02h proto=%0d cont=%0d hot_fl=%0d",
                 cyc, got_ready_55, got_aa, fail_code, proto_errs, cont_errs, hot_flash_txns);
        $fflush;
        $finish;
      end

      if (hot_roi_active && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        hot_flash_txns <= hot_flash_txns + 1;
        $display("[ERR HOT-FLASH-MISS cyc=%0d] Flash CS0# fell during active GPIB Listen/Talk ROI!", cyc);
      end
      prev_fl_cs_n <= fl_cs_n;

      if (rx_v) begin
        $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
        $fflush;
        if (rx_b == 8'h55)      got_ready_55 <= 1'b1;
        else if (rx_b == 8'hAA) got_aa       <= 1'b1;
        else if ((rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= rx_b;
        end
      end

      if (bus_armed) begin
        // 1. Strict ZERO DIO Bus Contention Invariants
        if (tb_dio_oe && (uio_oe !== 8'h00)) begin
          cont_errs <= cont_errs + 1;
          $display("[ERR CONTENTION cyc=%0d] Controller tb_dio_oe=1 while DUT uio_oe=0x%02h!", cyc, uio_oe);
        end
        if (!tb_atn_n && (uio_oe !== 8'h00)) begin
          cont_errs <= cont_errs + 1;
          $display("[ERR ATN-OE cyc=%0d] ATN#=0 while DUT uio_oe=0x%02h!", cyc, uio_oe);
        end
        if (!dut_dav_n && (uio_oe !== 8'hFF)) begin
          cont_errs <= cont_errs + 1;
          $display("[ERR TALK-OE cyc=%0d] DUT DAV#=0 while uio_oe=0x%02h (exp 0xFF)!", cyc, uio_oe);
        end
        if (!tb_dav_n && !dut_dav_n) begin
          proto_errs <= proto_errs + 1;
          $display("[ERR DUAL-DAV cyc=%0d] Both Controller and DUT asserted DAV#=0!", cyc);
        end

        // 2. Strict IEEE-488.1 3-Wire Interlocked State-Machine Invariants
        if (!in_talk_phase) begin
          if (!dut_dav_n) begin
            proto_errs <= proto_errs + 1;
            $display("[ERR LISTENER-DAV cyc=%0d] DUT asserted DAV#=0 while not Talker!", cyc);
          end
          if (in_ah_active) begin
            if (!prev_dut_nrfd_n && dut_nrfd_n && !dav_bus_raw) begin
              proto_errs <= proto_errs + 1;
              $display("[ERR AH-NRFD cyc=%0d] DUT raised NRFD#=1 while DAV#=0!", cyc);
            end
            if (!prev_dut_ndac_n && dut_ndac_n && dav_bus_raw) begin
              proto_errs <= proto_errs + 1;
              $display("[ERR AH-NDAC-HI cyc=%0d] DUT raised NDAC#=1 while DAV#=1!", cyc);
            end
            if (!prev_dut_ndac_n && dut_ndac_n && dut_nrfd_n) begin
              proto_errs <= proto_errs + 1;
              $display("[ERR AH-ORDER cyc=%0d] DUT raised NDAC#=1 while NRFD#=1!", cyc);
            end
            if (prev_dut_ndac_n && !dut_ndac_n && !dav_bus_raw) begin
              proto_errs <= proto_errs + 1;
              $display("[ERR AH-NDAC-LO cyc=%0d] DUT dropped NDAC#=0 while DAV#=0!", cyc);
            end
          end
        end else begin
          if (!dut_nrfd_n || !dut_ndac_n) begin
            proto_errs <= proto_errs + 1;
            $display("[ERR TALK-HS cyc=%0d] Talker held NRFD#=%b NDAC#=%b LOW!", cyc, dut_nrfd_n, dut_ndac_n);
          end
          if (prev_dut_dav_n && !dut_dav_n && !nrfd_bus_raw) begin
            proto_errs <= proto_errs + 1;
            $display("[ERR SH-NRFD cyc=%0d] Talker asserted DAV#=0 while NRFD#=0!", cyc);
          end
          if (prev_dut_dav_n && !dut_dav_n && ndac_bus_raw) begin
            proto_errs <= proto_errs + 1;
            $display("[ERR SH-NDAC cyc=%0d] Talker asserted DAV#=0 while NDAC#=1!", cyc);
          end
          if (!prev_dut_dav_n && !dut_dav_n && (uio_out !== prev_uio_out)) begin
            proto_errs <= proto_errs + 1;
            $display("[ERR SH-STAB cyc=%0d] Talker changed DIO (0x%02h -> 0x%02h) while DAV#=0!",
                     cyc, prev_uio_out, uio_out);
          end
          if (!prev_dut_dav_n && dut_dav_n && !ndac_bus_raw) begin
            proto_errs <= proto_errs + 1;
            $display("[ERR SH-REL cyc=%0d] Talker deasserted DAV#=1 while NDAC#=0!", cyc);
          end
        end
      end

      prev_dut_dav_n  <= dut_dav_n;
      prev_dut_nrfd_n <= dut_nrfd_n;
      prev_dut_ndac_n <= dut_ndac_n;
      prev_uio_out    <= uio_out;
    end
  end

  // ===========================================================================
  // GPIB Controller Source Task (Commands ATN#=0 and Listen Data ATN#=1)
  // ===========================================================================
  task automatic gpib_ctrl_send_byte(
    input  [7:0]   b,
    input  reg     is_atn,
    input  reg     is_eoi,
    output integer nrfd_wait_cyc
  );
    integer w;
    begin
      nrfd_wait_cyc = 0;
      @(negedge clk);
      tb_atn_n   = ~is_atn;
      tb_eoi_n   = ~is_eoi;
      tb_dio_out = ~b;
      tb_dio_oe  = 1'b1;

      // 1. Wait for Acceptor to hold NDAC_BUS# == 0 (acknowledged bus / ready for handshake)
      w = 0;
      while (ndac_bus_raw !== 1'b0 && w < 2000) begin
        @(posedge clk);
        w = w + 1;
      end
      if (ndac_bus_raw !== 1'b0) begin
        $display("[ERR CTRL-TX cyc=%0d] Timeout waiting for NDAC#=0 (byte=0x%02h)", cyc, b);
        proto_errs = proto_errs + 1;
      end

      // 2. Wait for Acceptor Ready For Data (NRFD_BUS# == 1), measuring Listener stretch!
      while (nrfd_bus_raw !== 1'b1 && nrfd_wait_cyc < 4000) begin
        @(posedge clk);
        nrfd_wait_cyc = nrfd_wait_cyc + 1;
      end
      if (nrfd_bus_raw !== 1'b1) begin
        $display("[ERR CTRL-TX cyc=%0d] Timeout waiting for NRFD#=1 (byte=0x%02h)", cyc, b);
        proto_errs = proto_errs + 1;
      end

      // 3. Setup margin + assert DAV# = 0
      repeat (2) @(posedge clk);
      @(negedge clk);
      tb_dav_n = 1'b0;

      // 4. Wait for Acceptor Data Accepted (NDAC_BUS# == 1)
      w = 0;
      while (ndac_bus_raw !== 1'b1 && w < 2000) begin
        @(posedge clk);
        w = w + 1;
      end
      if (ndac_bus_raw !== 1'b1 || nrfd_bus_raw !== 1'b0) begin
        $display("[ERR CTRL-TX cyc=%0d] Bad accept state NDAC#=%b NRFD#=%b (byte=0x%02h)",
                 cyc, ndac_bus_raw, nrfd_bus_raw, b);
        proto_errs = proto_errs + 1;
      end

      // 5. Deassert DAV# = 1 & EOI# = 1, wait for Acceptor NDAC_BUS# == 0
      @(negedge clk);
      tb_dav_n = 1'b1;
      tb_eoi_n = 1'b1;
      w = 0;
      while (ndac_bus_raw !== 1'b0 && w < 2000) begin
        @(posedge clk);
        w = w + 1;
      end
      if (ndac_bus_raw !== 1'b0) begin
        $display("[ERR CTRL-TX cyc=%0d] Timeout waiting for post-DAV NDAC#=0 (byte=0x%02h)", cyc, b);
        proto_errs = proto_errs + 1;
      end
    end
  endtask

  // ===========================================================================
  // GPIB Controller Acceptor Task (Receives Talker Burst w/ Deliberate Stretches)
  // ===========================================================================
  task automatic gpib_ctrl_recv_byte(
    output [7:0]   b,
    input  integer nrfd_stretch_cyc,
    input  integer ndac_stretch_cyc
  );
    integer w, s;
    reg [7:0] latched_raw;
    begin
      b = 8'h00;

      // 1. Deliberate Controller NRFD#=0 pacing stretch (proves Talker obeys NRFD#!)
      if (nrfd_stretch_cyc > 0) begin
        for (s = 0; s < nrfd_stretch_cyc; s = s + 1) begin
          @(posedge clk);
          if (dut_dav_n !== 1'b1) begin
            $display("[ERR NRFD-STRETCH cyc=%0d] Talker asserted DAV#=0 during %0d-cyc NRFD# stretch!",
                     cyc, nrfd_stretch_cyc);
            proto_errs = proto_errs + 1;
          end
        end
      end

      // 2. Assert Ready For Data (NRFD# = 1) and wait for Talker DAV# = 0
      @(negedge clk);
      tb_nrfd_n = 1'b1;
      w = 0;
      while (dut_dav_n !== 1'b0 && w < 2000) begin
        @(posedge clk);
        w = w + 1;
      end
      if (dut_dav_n !== 1'b0) begin
        $display("[ERR CTRL-RX cyc=%0d] Timeout waiting for Talker DAV#=0!", cyc);
        proto_errs = proto_errs + 1;
      end

      // 3. Drop NRFD# = 0 and latch active-low DIO[7:0]
      @(negedge clk);
      tb_nrfd_n   = 1'b0;
      latched_raw = dio_bus_raw;
      b           = ~latched_raw;

      // 4. Deliberate Controller NDAC#=0 acceptance stretch (proves Talker obeys NDAC#!)
      if (ndac_stretch_cyc > 0) begin
        for (s = 0; s < ndac_stretch_cyc; s = s + 1) begin
          @(posedge clk);
          if (dut_dav_n !== 1'b0 || dio_bus_raw !== latched_raw) begin
            $display("[ERR NDAC-STRETCH cyc=%0d] Talker broke DAV#=%b or DIO=0x%02h during %0d-cyc NDAC# stretch!",
                     cyc, dut_dav_n, dio_bus_raw, ndac_stretch_cyc);
            proto_errs = proto_errs + 1;
          end
        end
      end

      // 5. Assert Data Accepted (NDAC# = 1) and wait for Talker DAV# = 1
      @(negedge clk);
      tb_ndac_n = 1'b1;
      w = 0;
      while (dut_dav_n !== 1'b1 && w < 2000) begin
        @(posedge clk);
        w = w + 1;
      end
      if (dut_dav_n !== 1'b1) begin
        $display("[ERR CTRL-RX cyc=%0d] Timeout waiting for Talker DAV#=1!", cyc);
        proto_errs = proto_errs + 1;
      end

      // 6. Drop NDAC# = 0 to complete cycle and allow DUT 2-FF uiSync2 to observe NDAC#=0
      @(negedge clk);
      tb_ndac_n = 1'b0;
      repeat (4) @(posedge clk);
    end
  endtask

  // ===========================================================================
  // Main IEEE-488.1 / 488.2 SCPI Instrument Verification Sequence
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  reg [7:0] scpi_cmd [0:5];
  reg [7:0] exp_idn  [0:21];
  reg [7:0] rx_idn   [0:21];

  integer i, w_cyc, idn_errs, fl_before, fl_delta;
  integer listener_stretch    = 0;
  integer talker_nrfd_stretch = 0;
  integer talker_ndac_stretch = 0;
  reg     passed;

  initial begin
    // SCPI query: "*IDN?\n"
    scpi_cmd[0] = "*"; scpi_cmd[1] = "I"; scpi_cmd[2] = "D";
    scpi_cmd[3] = "N"; scpi_cmd[4] = "?"; scpi_cmd[5] = 8'h0A;

    // Expected IEEE-488.2 response: "TV0BIO-HARVARD,1264FF\n" (22 bytes)
    exp_idn[ 0] = "T"; exp_idn[ 1] = "V"; exp_idn[ 2] = "0"; exp_idn[ 3] = "B";
    exp_idn[ 4] = "I"; exp_idn[ 5] = "O"; exp_idn[ 6] = "-"; exp_idn[ 7] = "H";
    exp_idn[ 8] = "A"; exp_idn[ 9] = "R"; exp_idn[10] = "V"; exp_idn[11] = "A";
    exp_idn[12] = "R"; exp_idn[13] = "D"; exp_idn[14] = ","; exp_idn[15] = "1";
    exp_idn[16] = "2"; exp_idn[17] = "6"; exp_idn[18] = "4"; exp_idn[19] = "F";
    exp_idn[20] = "F"; exp_idn[21] = 8'h0A;

    for (i = 0; i < 22; i = i + 1) rx_idn[i] = 8'h00;

    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: Pass +HEX_FILE=<path>");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence with ui_in[7:6] = 2'b10 static across reset!
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    // Wait for firmware UART 0x55 (BIO-9/10/11 initialized & .text.hot 100% warmed!)
    while (!got_ready_55 && !got_fail && cyc < 100000) @(posedge clk);
    if (!got_ready_55) begin
      $display("RESULT T19_GPIB_IEEE488 FAIL reason=no_ready_55 cyc=%0d fail=0x%02h", cyc, fail_code);
      $fflush;
      $finish;
    end
    repeat (16) @(posedge clk);

    // Verify clean idle bus state before arming protocol monitors
    if (dut_dav_n !== 1'b1 || dut_nrfd_n !== 1'b1 || dut_ndac_n !== 1'b1 || uio_oe !== 8'h00) begin
      $display("[ERR IDLE cyc=%0d] Bad idle GPIB state DAV#=%b NRFD#=%b NDAC#=%b uio_oe=0x%02h",
               cyc, dut_dav_n, dut_nrfd_n, dut_ndac_n, uio_oe);
      proto_errs = proto_errs + 1;
    end

    bus_armed      = 1'b1;
    in_ah_active   = 1'b1;
    fl_before      = u_flash.txns_03 + u_flash.txns_eb;
    hot_roi_active = 1'b1;

    // -------------------------------------------------------------------------
    // PHASE 1: Address & Listen ("*IDN?\n" with EOI#=0 on '\n' + Listener stretch!)
    // -------------------------------------------------------------------------
    gpib_ctrl_send_byte(GPIB_UNL,  1'b1, 1'b0, w_cyc);
    gpib_ctrl_send_byte(GPIB_MLA5, 1'b1, 1'b0, w_cyc);
    $display("[GPIB cyc=%0d] Addressed Listener addr=5 (UNL 0x3F, MLA 0x25)", cyc);
    $fflush;

    for (i = 0; i < 6; i = i + 1) begin
      gpib_ctrl_send_byte(scpi_cmd[i], 1'b0, (i == 5), w_cyc);
      if (w_cyc > listener_stretch) listener_stretch = w_cyc;
      $display("[GPIB LISTEN cyc=%0d] byte[%0d]=0x%02h eoi=%b nrfd_wait=%0d cyc",
               cyc, i, scpi_cmd[i], (i == 5), w_cyc);
    end
    $fflush;

    // -------------------------------------------------------------------------
    // PHASE 2: Talk ("TV0BIO-HARVARD,1264FF\n") w/ 400-cyc NRFD# & NDAC# stretches!
    // -------------------------------------------------------------------------
    gpib_ctrl_send_byte(GPIB_UNL,  1'b1, 1'b0, w_cyc);
    gpib_ctrl_send_byte(GPIB_MTA5, 1'b1, 1'b0, w_cyc);
    $display("[GPIB cyc=%0d] Addressed Talker addr=5 (UNL 0x3F, MTA 0x45)", cyc);
    $fflush;

    // Controller releases DIO, enters Acceptor ANRS (NRFD#=0, NDAC#=0), deasserts ATN#=1
    // DUT leaves Acceptor mode to become Talker -> releasing NRFD_OUT#/NDAC_OUT#=1 is required!
    in_ah_active = 1'b0;
    @(negedge clk);
    tb_dio_oe = 1'b0;
    tb_nrfd_n = 1'b0;
    tb_ndac_n = 1'b0;
    tb_atn_n  = 1'b1;

    // Wait for DUT to observe ATN#=1 and release its Listener lines (NRFD_OUT#=1, NDAC_OUT#=1)
    begin : wait_talk_rel
      integer tr;
      tr = 0;
      while ((dut_nrfd_n !== 1'b1 || dut_ndac_n !== 1'b1) && tr < 64) begin
        @(posedge clk);
        tr = tr + 1;
      end
    end
    in_talk_phase = 1'b1;

    for (i = 0; i < 22; i = i + 1) begin : talk_loop
      integer ns, ds;
      ns = (i == 3) ? 400 : 0; // Deliberate 400-cyc NRFD#=0 stretch on byte 3 ('B')
      ds = (i == 7) ? 400 : 0; // Deliberate 400-cyc NDAC#=0 stretch on byte 7 ('H')
      gpib_ctrl_recv_byte(rx_idn[i], ns, ds);
      if (ns > 0) talker_nrfd_stretch = ns;
      if (ds > 0) talker_ndac_stretch = ds;
    end

    in_talk_phase = 1'b0;
    $display("[GPIB TALK cyc=%0d] Received 22B SCPI *IDN? response (nrfd_stretch=%0d, ndac_stretch=%0d)",
             cyc, talker_nrfd_stretch, talker_ndac_stretch);
    $fflush;

    // Wait for DUT Talker to release DIO tri-state & hold DAV#=1
    begin : wait_dio_rel
      integer dr;
      dr = 0;
      while ((uio_oe !== 8'h00 || dut_dav_n !== 1'b1) && dr < 64) begin
        @(posedge clk);
        dr = dr + 1;
      end
      if (uio_oe !== 8'h00 || dut_dav_n !== 1'b1) begin
        $display("[ERR TALK-REL cyc=%0d] DUT did not release DIO/DAV# (uio_oe=0x%02h DAV#=%b)",
                 cyc, uio_oe, dut_dav_n);
        cont_errs = cont_errs + 1;
      end
    end

    // Controller releases its Acceptor lines before sending UNT (0x5F)
    @(negedge clk);
    tb_nrfd_n = 1'b1;
    tb_ndac_n = 1'b1;
    repeat (4) @(posedge clk);

    // -------------------------------------------------------------------------
    // PHASE 3: Untalk (UNT 0x5F) & Hot-ROI Flash Transaction Audit
    // -------------------------------------------------------------------------
    in_ah_active = 1'b1;
    gpib_ctrl_send_byte(GPIB_UNT, 1'b1, 1'b0, w_cyc);
    fl_delta       = (u_flash.txns_03 + u_flash.txns_eb) - fl_before;
    hot_roi_active = 1'b0;
    in_ah_active   = 1'b0; // DUT leaves Acceptor mode back to Idle upon ATN#=1!

    @(negedge clk);
    tb_dio_oe = 1'b0;
    tb_atn_n  = 1'b1;
    $display("[GPIB cyc=%0d] UNT (0x5F) complete (hot_flash_txns=%0d, fl_delta=%0d)",
             cyc, hot_flash_txns, fl_delta);
    $fflush;

    // Wait for firmware clean exit UART 0xAA from crt0.S
    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    // Verify exact 22-byte SCPI *IDN? response string
    idn_errs = 0;
    for (i = 0; i < 22; i = i + 1) begin
      if (rx_idn[i] !== exp_idn[i]) begin
        $display("[ERR IDN[%0d]] got=0x%02h exp=0x%02h", i, rx_idn[i], exp_idn[i]);
        idn_errs = idn_errs + 1;
      end
    end

    passed = got_ready_55 && got_aa && !got_fail &&
             (idn_errs == 0) &&
             (listener_stretch >= 350) &&
             (talker_nrfd_stretch >= 400) &&
             (talker_ndac_stretch >= 400) &&
             (proto_errs == 0) && (cont_errs == 0) &&
             (hot_flash_txns == 0) && (fl_delta == 0) &&
             (uio_oe === 8'h00) && (dut_dav_n === 1'b1) &&
             (u_flash.err_illegal_cmd == 0) && (u_flash.err_r1_mode == 0);

    if (passed) begin
      $display("=========================================================================");
      $display("RESULT T19_GPIB_IEEE488 PASS clk_mhz=48.0 addr=5 rx_cmd=\"*IDN?\" tx_idn=\"TV0BIO-HARVARD,1264FF\" listener_stretch=%0d talker_nrfd_stretch=%0d talker_ndac_stretch=%0d proto_errs=0 cont_errs=0 hot_flash_txns=0 cyc=%0d",
               listener_stretch, talker_nrfd_stretch, talker_ndac_stretch, cyc);
      $display("=========================================================================");
    end else begin
      $display("=========================================================================");
      $display("RESULT T19_GPIB_IEEE488 FAIL rdy55=%b aa=%b fail=0x%02h idn_errs=%0d stretch=%0d/%0d/%0d proto=%0d cont=%0d hot_fl=%0d fl_delta=%0d uio_oe=0x%02h dav=%b cyc=%0d",
               got_ready_55, got_aa, fail_code, idn_errs,
               listener_stretch, talker_nrfd_stretch, talker_ndac_stretch,
               proto_errs, cont_errs, hot_flash_txns, fl_delta, uio_oe, dut_dav_n, cyc);
      $display("=========================================================================");
    end
    $fflush;
    $finish;
  end
endmodule
