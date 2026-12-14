`timescale 1ns/1ps
// =============================================================================
// Track 12 Deliverable 1 TB: ARM ADIv5.2 Serial Wire Debug (SWD) Host Probe
//   Clock: 48.0 MHz | bootPort = 2'b10 (1-bit SPI Flash, uio[7:0] free!)
//   Wire-Level Behavioral ARM CoreSight SW-DP + MEM-AP Target Model:
//     - Enforces Line Reset (>=50x1) + 0xE79E JTAG-to-SWD switch + Line Reset
//       (>=50x1) + >=2 idle 0s before entering SWD-ACTIVE state!
//     - Asserts ZERO SWDIO bus contention (DUT & Target never drive together)
//       across every single ARM ADIv5.2 H->T and T->H Trn turnaround clock!
//     - Verifies even parity on every Request and every 32-bit Write payload!
//     - Injects 1 genuine ACK=3'b010 (WAIT) on first MEM-AP DRW Write to verify
//       clean ADIv5.2 WAIT retry without contention!
//     - Verifies DP IDCODE=0x2BA01477, DP CTRL/STAT=0x50000000, DP SELECT=0,
//       MEM-AP TAR=0x20001000, MEM-AP DRW Write=0xCAFE1234, Posted MEM-AP DRW
//       Read + DP RDBUFF Readback=0xCAFE1234, SWCLK >= 1.5 MHz,
//       hot_flash_txns == 0, and HW UART 0xAA!
// =============================================================================
module tb_t12_swd;
  reg clk = 1'b0, rst_n = 1'b1, ena = 1'b1;
  always #10.416667 clk = ~clk; // 48.0 MHz

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10 (1-bit SPI Flash on uo_out/ui_in[0], uio[7:0] free!)
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  // ARM SWD Bidirectional Bus (uio[0]=SWCLK, uio[1]=SWDIO w/ weak pull-up)
  reg  tgt_swdio_oe  = 1'b0;
  reg  tgt_swdio_out = 1'b1;

  wire swclk     = uio_oe[0] ? uio_out[0] : 1'b0;
  wire swdio_bus = uio_oe[1] ? uio_out[1] : (tgt_swdio_oe ? tgt_swdio_out : 1'b1);

  // Hold ui_in[7:6] = 2'b10 static across reset!
  wire [7:0] ui_in  = {2'b10, 1'b0, 1'b1, 3'b000, fl_sd_out[1]};
  wire [7:0] uio_in = {6'b111111, swdio_bus, swclk};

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

  // HW UART TX Monitor (uo_out[4], baudDiv=8)
  wire       hw_rx_v;
  wire [7:0] hw_rx_b;
  uart_rx_mon #(.BAUD_DIV(8)) u_umon (
    .clk(clk), .rst_n(rst_n), .tx_pin(uo_out[4]),
    .rx_valid(hw_rx_v), .rx_byte(hw_rx_b)
  );

  integer cyc = 0;
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  // ===========================================================================
  // Behavioral ARM CoreSight SW-DP + MEM-AP Target Model (ADIv5.2 Wire-Level)
  // ===========================================================================
  localparam [3:0]
    ST_RESET1   = 4'd0,
    ST_SWITCH   = 4'd1,
    ST_RESET2   = 4'd2,
    ST_INIT_IDL = 4'd3,
    ST_IDLE     = 4'd4,
    ST_REQ      = 4'd5,
    ST_TRN_H2T  = 4'd6,
    ST_ACK      = 4'd7,
    ST_RD_DATA  = 4'd8,
    ST_WR_DATA  = 4'd9;

  reg [3:0]  st = ST_RESET1;
  reg        prev_swclk   = 1'b0;
  reg        prev_fl_cs_n = 1'b1;

  // Line reset & JTAG-to-SWD 0xE79E detector
  integer    ones_cnt     = 0;
  integer    zeros_cnt    = 0;
  reg [15:0] sw_sr        = 16'h0000;
  integer    sw_bits      = 0;
  reg        switch_ok    = 1'b0;

  // Active SWD transaction state
  reg [7:0]  req_sr       = 8'h00;
  integer    bit_cnt      = 0;
  reg        cur_ap       = 1'b0;
  reg        cur_rnw      = 1'b0;
  reg [1:0]  cur_addr     = 2'b00;
  reg [2:0]  ack_val      = 3'b001;
  reg [31:0] rd_data      = 32'h0;
  reg [31:0] wr_sr        = 32'h0;

  // CoreSight DP + MEM-AP architectural registers & target SRAM word @ 0x20001000
  localparam [31:0] CORESIGHT_IDCODE = 32'h2BA01477;
  reg [31:0] dp_ctrl_stat = 32'h00000000;
  reg [31:0] dp_select    = 32'hFFFFFFFF;
  reg [31:0] dp_rdbuff    = 32'h00000000;
  reg [31:0] ap_tar       = 32'h00000000;
  reg [31:0] mem_word     = 32'h00000000;
  reg        wait_injected = 1'b0;

  // Verification counters & SWCLK frequency meter
  integer    contention_errs = 0;
  integer    parity_errs     = 0;
  integer    proto_errs      = 0;
  integer    hot_flash_txns  = 0;
  integer    txns_ok         = 0;
  integer    wait_retries    = 0;
  reg        saw_idcode_rd   = 1'b0;
  reg        saw_rdbuff_rd   = 1'b0;
  reg [31:0] last_idcode     = 32'h0;
  reg [31:0] last_mem_rd     = 32'h0;

  integer    last_rise_cyc   = -1;
  integer    swclk_edges     = 0;
  integer    swclk_cyc_sum   = 0;
  integer    swclk_per_min   = 999999;
  integer    swclk_per_max   = 0;
  reg        swd_ever_active = 1'b0;

  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (!rst_n) begin
      prev_swclk      <= 1'b0;
      prev_fl_cs_n    <= 1'b1;
      tgt_swdio_oe    <= 1'b0;
      tgt_swdio_out   <= 1'b1;
      st              <= ST_RESET1;
      ones_cnt        <= 0;
      zeros_cnt       <= 0;
      sw_bits         <= 0;
      last_rise_cyc   <= -1;
    end else begin
      // 1. Assert ZERO SWDIO bus contention on EVERY single clock cycle!
      if (uio_oe[1] === 1'b1 && tgt_swdio_oe === 1'b1) begin
        $display("ERROR [T12_ARM_SWD cyc=%0d]: SWDIO BUS CONTENTION! uio_oe[1]=1 & tgt_swdio_oe=1", cyc);
        contention_errs <= contention_errs + 1;
      end

      // 2. Assert ZERO Flash CS0# refills during active SWD bit-shifting (uio_oe[0]==1)!
      if (uio_oe[0] === 1'b1) begin
        swd_ever_active <= 1'b1;
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          $display("ERROR [T12_ARM_SWD cyc=%0d]: Flash CS0# refill during active SWD session!", cyc);
          hot_flash_txns <= hot_flash_txns + 1;
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 3. HW UART Monitor
      if (hw_rx_v) begin
        $display("[T12_ARM_SWD cyc=%0d] HW_UART=0x%02h", cyc, hw_rx_b);
        if (hw_rx_b == 8'hAA) got_aa <= 1'b1;
        else if ((hw_rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= hw_rx_b;
        end
      end

      // 4. SWCLK Rising-Edge Sampling & Target State Machine
      if (prev_swclk === 1'b0 && swclk === 1'b1) begin : swd_posedge
        integer dt;
        reg [7:0]  full_req;
        reg        req_par;
        reg [31:0] next_rd;
        reg [2:0]  next_ack;

        // Measure active bit-shift SWCLK period (exclude inter-phase gaps > 64 cyc)
        if (last_rise_cyc >= 0) begin
          dt = cyc - last_rise_cyc;
          if (dt > 0 && dt <= 64) begin
            swclk_edges   <= swclk_edges + 1;
            swclk_cyc_sum <= swclk_cyc_sum + dt;
            if (dt < swclk_per_min) swclk_per_min <= dt;
            if (dt > swclk_per_max) swclk_per_max <= dt;
          end
        end
        last_rise_cyc <= cyc;

        case (st)
          ST_RESET1: begin
            tgt_swdio_oe <= 1'b0;
            if (swdio_bus === 1'b1) begin
              ones_cnt <= ones_cnt + 1;
            end else begin
              if (ones_cnt >= 50) begin
                // Bit 0 of 0xE79E is 0 -> capture first bit of 16-bit switch sequence!
                sw_sr   <= {1'b0, 15'h0};
                sw_bits <= 1;
                st      <= ST_SWITCH;
                $display("[SWD cyc=%0d] Line Reset #1 OK (%0d consecutive 1s), capturing 16b switch...",
                         cyc, ones_cnt);
              end else begin
                ones_cnt <= 0;
              end
            end
          end

          ST_SWITCH: begin
            tgt_swdio_oe <= 1'b0;
            sw_sr   <= {swdio_bus, sw_sr[15:1]};
            if (sw_bits == 15) begin
              if ({swdio_bus, sw_sr[15:1]} === 16'hE79E) begin
                $display("[SWD cyc=%0d] JTAG-to-SWD Switch 0xE79E VERIFIED!", cyc);
                ones_cnt <= 0;
                st       <= ST_RESET2;
              end else begin
                $display("ERROR [SWD cyc=%0d]: Bad switch seq 0x%04h (exp 0xE79E)",
                         cyc, {swdio_bus, sw_sr[15:1]});
                proto_errs <= proto_errs + 1;
                ones_cnt   <= 0;
                st         <= ST_RESET1;
              end
            end else begin
              sw_bits <= sw_bits + 1;
            end
          end

          ST_RESET2: begin
            tgt_swdio_oe <= 1'b0;
            if (swdio_bus === 1'b1) begin
              ones_cnt <= ones_cnt + 1;
            end else begin
              if (ones_cnt >= 50) begin
                zeros_cnt <= 1;
                st        <= ST_INIT_IDL;
                $display("[SWD cyc=%0d] Line Reset #2 OK (%0d consecutive 1s), waiting >=2 idle 0s...",
                         cyc, ones_cnt);
              end else begin
                $display("ERROR [SWD cyc=%0d]: Short Line Reset #2 (%0d < 50)", cyc, ones_cnt);
                proto_errs <= proto_errs + 1;
                ones_cnt   <= 0;
                st         <= ST_RESET1;
              end
            end
          end

          ST_INIT_IDL: begin
            tgt_swdio_oe <= 1'b0;
            if (swdio_bus === 1'b0) begin
              if (zeros_cnt + 1 >= 2) begin
                switch_ok <= 1'b1;
                st        <= ST_IDLE;
                $display("[SWD cyc=%0d] Target entered SWD-ACTIVE state!", cyc);
              end else begin
                zeros_cnt <= zeros_cnt + 1;
              end
            end else begin
              $display("ERROR [SWD cyc=%0d]: Expected >=2 idle 0s after Line Reset #2!", cyc);
              proto_errs <= proto_errs + 1;
              st         <= ST_RESET1;
            end
          end

          ST_IDLE: begin
            tgt_swdio_oe <= 1'b0;
            if (swdio_bus === 1'b1) begin
              // Start bit (bit 0) of 8-bit ADIv5.2 Request
              req_sr  <= 8'h01;
              bit_cnt <= 1;
              st      <= ST_REQ;
            end
          end

          ST_REQ: begin
            tgt_swdio_oe <= 1'b0;
            if (bit_cnt < 7) begin
              req_sr[bit_cnt] <= swdio_bus;
              bit_cnt         <= bit_cnt + 1;
            end else begin
              // Posedge 8: Park bit (bit 7)
              full_req = {swdio_bus, req_sr[6:0]};
              req_par  = ^full_req[4:1];
              if (full_req[0] !== 1'b1 || full_req[6] !== 1'b0 || full_req[7] !== 1'b1) begin
                $display("ERROR [SWD cyc=%0d]: Bad Request framing 0x%02h", cyc, full_req);
                proto_errs <= proto_errs + 1;
              end
              if (full_req[5] !== req_par) begin
                $display("ERROR [SWD cyc=%0d]: Request parity error req=0x%02h", cyc, full_req);
                parity_errs <= parity_errs + 1;
              end

              cur_ap   <= full_req[1];
              cur_rnw  <= full_req[2];
              cur_addr <= full_req[4:3];

              // Decide ACK & read payload
              next_ack = 3'b001; // OK
              next_rd  = 32'h00000000;
              if (full_req[1] == 1'b1 && full_req[2] == 1'b0 && full_req[4:3] == 2'b11 && !wait_injected) begin
                // Inject 1 genuine ADIv5.2 WAIT (3'b010) on first MEM-AP DRW Write!
                next_ack       = 3'b010;
                wait_injected <= 1'b1;
                wait_retries  <= wait_retries + 1;
                $display("[SWD cyc=%0d] REQ=0x%02h (AP WR DRW) -> Injecting genuine ACK=WAIT (3'b010)!",
                         cyc, full_req);
              end else if (full_req[2] == 1'b1) begin
                // READ request
                if (full_req[1] == 1'b0 && full_req[4:3] == 2'b00) begin
                  next_rd       = CORESIGHT_IDCODE;
                  saw_idcode_rd <= 1'b1;
                  last_idcode   <= CORESIGHT_IDCODE;
                  $display("[SWD cyc=%0d] REQ=0x%02h (DP RD IDCODE) -> ACK=OK data=0x%08h",
                           cyc, full_req, next_rd);
                end else if (full_req[1] == 1'b0 && full_req[4:3] == 2'b01) begin
                  next_rd = dp_ctrl_stat;
                  $display("[SWD cyc=%0d] REQ=0x%02h (DP RD CTRL/STAT) -> ACK=OK data=0x%08h",
                           cyc, full_req, next_rd);
                end else if (full_req[1] == 1'b0 && full_req[4:3] == 2'b11) begin
                  next_rd       = dp_rdbuff;
                  saw_rdbuff_rd <= 1'b1;
                  last_mem_rd   <= dp_rdbuff;
                  $display("[SWD cyc=%0d] REQ=0x%02h (DP RD RDBUFF) -> ACK=OK data=0x%08h",
                           cyc, full_req, next_rd);
                end else if (full_req[1] == 1'b1 && full_req[4:3] == 2'b11) begin
                  // MEM-AP DRW Posted Read: returns prior RDBUFF, loads mem[TAR] into RDBUFF!
                  next_rd    = dp_rdbuff;
                  dp_rdbuff <= (ap_tar == 32'h20001000) ? mem_word : 32'hDEADBEEF;
                  $display("[SWD cyc=%0d] REQ=0x%02h (AP RD DRW posted @0x%08h) -> ACK=OK prev=0x%08h next_rdbuff=0x%08h",
                           cyc, full_req, ap_tar, next_rd, (ap_tar == 32'h20001000) ? mem_word : 32'hDEADBEEF);
                end
              end else begin
                $display("[SWD cyc=%0d] REQ=0x%02h (%s WR A[3:2]=%b) -> ACK=OK",
                         cyc, full_req, full_req[1] ? "AP" : "DP", full_req[4:3]);
              end

              ack_val <= next_ack;
              rd_data <= next_rd;
              st      <= ST_TRN_H2T;
            end
          end

          ST_TRN_H2T: begin
            // Posedge 9 (Trn H->T): verify Host already released SWDIO, then drive ACK[0]!
            if (uio_oe[1] === 1'b1) begin
              $display("ERROR [SWD cyc=%0d]: Host still driving SWDIO at H->T Trn posedge!", cyc);
              contention_errs <= contention_errs + 1;
            end
            tgt_swdio_oe  <= 1'b1;
            tgt_swdio_out <= ack_val[0];
            bit_cnt       <= 1;
            st            <= ST_ACK;
          end

          ST_ACK: begin
            if (bit_cnt < 3) begin
              tgt_swdio_out <= ack_val[bit_cnt];
              bit_cnt       <= bit_cnt + 1;
            end else begin
              // Posedge 12: Host sampled ACK[2] before this edge!
              if (ack_val != 3'b001) begin
                // Non-OK (WAIT): T->H Turnaround -> release SWDIO & return to IDLE!
                tgt_swdio_oe <= 1'b0;
                st           <= ST_IDLE;
              end else if (cur_rnw == 1'b1) begin
                // READ: drive DATA[0] immediately!
                tgt_swdio_oe  <= 1'b1;
                tgt_swdio_out <= rd_data[0];
                bit_cnt       <= 1;
                st            <= ST_RD_DATA;
              end else begin
                // WRITE: T->H Turnaround -> release SWDIO & capture 32b WDATA + Parity!
                tgt_swdio_oe <= 1'b0;
                wr_sr        <= 32'h0;
                bit_cnt      <= 0;
                st           <= ST_WR_DATA;
              end
            end
          end

          ST_RD_DATA: begin
            if (bit_cnt < 32) begin
              tgt_swdio_out <= rd_data[bit_cnt];
              bit_cnt       <= bit_cnt + 1;
            end else if (bit_cnt == 32) begin
              tgt_swdio_out <= ^rd_data; // Even parity
              bit_cnt       <= 33;
            end else begin
              // Posedge 45: T->H Turnaround -> release SWDIO!
              tgt_swdio_oe <= 1'b0;
              txns_ok      <= txns_ok + 1;
              st           <= ST_IDLE;
            end
          end

          ST_WR_DATA: begin
            tgt_swdio_oe <= 1'b0;
            if (bit_cnt < 32) begin
              wr_sr[bit_cnt] <= swdio_bus;
              bit_cnt        <= bit_cnt + 1;
            end else begin
              // Posedge 45: check even parity of 32-bit write payload & commit!
              if (swdio_bus !== (^wr_sr)) begin
                $display("ERROR [SWD cyc=%0d]: Write data parity mismatch! data=0x%08h got=%b exp=%b",
                         cyc, wr_sr, swdio_bus, ^wr_sr);
                parity_errs <= parity_errs + 1;
              end else begin
                if (!cur_ap && cur_addr == 2'b01) begin
                  // Set CSYSPWRUPACK (bit 31) | CDBGPWRUPACK (bit 29) on power-up request
                  dp_ctrl_stat <= wr_sr | ((wr_sr & 32'h50000000) << 1);
                  $display("[SWD cyc=%0d]   Committed DP CTRL/STAT = 0x%08h (parity OK)", cyc, wr_sr);
                end else if (!cur_ap && cur_addr == 2'b10) begin
                  dp_select <= wr_sr;
                  $display("[SWD cyc=%0d]   Committed DP SELECT    = 0x%08h (parity OK)", cyc, wr_sr);
                end else if (cur_ap && cur_addr == 2'b01) begin
                  ap_tar <= wr_sr;
                  $display("[SWD cyc=%0d]   Committed MEM-AP TAR   = 0x%08h (parity OK)", cyc, wr_sr);
                end else if (cur_ap && cur_addr == 2'b11) begin
                  if (ap_tar == 32'h20001000) mem_word <= wr_sr;
                  $display("[SWD cyc=%0d]   Committed MEM-AP DRW   = 0x%08h @ 0x%08h (parity OK)",
                           cyc, wr_sr, ap_tar);
                end
              end
              txns_ok <= txns_ok + 1;
              st      <= ST_IDLE;
            end
          end

          default: st <= ST_IDLE;
        endcase
      end

      prev_swclk <= swclk;
    end
  end

  reg [8*512-1:0] hex_path;
  real swclk_mhz;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: +HEX_FILE=<path> required");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory reset sequence (ui_in[7:6] = 2'b10 held static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;

    while (!got_aa && !got_fail && cyc < 120000) @(posedge clk);
    repeat (20) @(posedge clk);

    swclk_mhz = (swclk_cyc_sum > 0) ? (48.0 * swclk_edges / swclk_cyc_sum) : 0.0;

    $display("======================================================================");
    $display("TRACK 12 DELIVERABLE 1: ARM ADIv5.2 SWD PROBE WIRE REPORT @ 48.0 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0xAA=%b fail=%b(0x%02h) | Flash 0x03=%0d errs=%0d/%0d",
             cyc, got_aa, got_fail, fail_code, u_flash.txns_03, u_flash.err_illegal_cmd, u_flash.err_r1_mode);
    $display("SWD Switch 0xE79E=%b | SWCLK=%.3f MHz (per=%0d..%0d cyc, edges=%0d)",
             switch_ok, swclk_mhz, swclk_per_min, swclk_per_max, swclk_edges);
    $display("DP IDCODE=0x%08h | CTRL/STAT=0x%08h | SELECT=0x%08h | TAR=0x%08h | MEM=0x%08h | RDBUFF=0x%08h",
             last_idcode, dp_ctrl_stat, dp_select, ap_tar, mem_word, last_mem_rd);
    $display("txns_ok=%0d wait_retries=%0d contention_errs=%0d parity_errs=%0d proto_errs=%0d hot_flash_txns=%0d",
             txns_ok, wait_retries, contention_errs, parity_errs, proto_errs, hot_flash_txns);

    if (got_aa && !got_fail && switch_ok && swd_ever_active &&
        saw_idcode_rd && last_idcode == CORESIGHT_IDCODE &&
        (dp_ctrl_stat & 32'h50000000) == 32'h50000000 &&
        dp_select == 32'h00000000 && ap_tar == 32'h20001000 &&
        mem_word == 32'hCAFE1234 && saw_rdbuff_rd && last_mem_rd == 32'hCAFE1234 &&
        txns_ok == 7 && wait_retries == 1 &&
        contention_errs == 0 && parity_errs == 0 && proto_errs == 0 &&
        hot_flash_txns == 0 && swclk_mhz >= 1.5 &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0) begin
      $display("RESULT T12_ARM_SWD PASS clk_mhz=48.0 swclk_mhz=%.3f idcode=0x%08h wait_retries=%0d mem_rd=0x%08h txns=%0d contention_errs=%0d parity_errs=%0d hot_flash_txns=%0d cyc=%0d",
               swclk_mhz, last_idcode, wait_retries, last_mem_rd, txns_ok,
               contention_errs, parity_errs, hot_flash_txns, cyc);
    end else begin
      $display("RESULT T12_ARM_SWD FAIL clk_mhz=48.0 swclk_mhz=%.3f idcode=0x%08h wait_retries=%0d mem_rd=0x%08h txns=%0d contention_errs=%0d parity_errs=%0d proto_errs=%0d hot_flash_txns=%0d got_aa=%b fail=0x%02h cyc=%0d",
               swclk_mhz, last_idcode, wait_retries, last_mem_rd, txns_ok,
               contention_errs, parity_errs, proto_errs, hot_flash_txns, got_aa, fail_code, cyc);
    end
    $finish;
  end
endmodule
