`timescale 1ns/1ps
// =============================================================================
// Track 21 Deliverable 2 TB: IEEE 1149.1 4-Wire JTAG TAP Target +
//                            ISO/IEC 14443-A (106 kbps) NFC PICC Tag
// Strictly 8-port blackbox tt_um_tv0bio_harvard (Pass-5D RTL & Slow SDF GLS!)
//   Clock    : 48.0 MHz (20.833333 ns/cyc, #10.416667 half-period)
//   bootPort : 2'b10 (1-bit SPI Flash on uo_out[0,1,3] & ui_in[0];
//              ui_in = 8'h80 | {7'b0, fl_sd_out[1]} — ZERO ui_in[5:1] jumpers!)
//   uio[3:0] : IEEE 1149.1 4-Wire JTAG (0=TCK, 1=TMS, 2=TDI, 3=TDO)
//   uio[4]   : NFC_MOD_OUT (active-low 100% ASK Modified Miller TX, 453 cyc/bit, 128-cyc pause)
//   uio[5]   : NFC_SUBCARRIER_IN (847.5 kHz, 56-cyc period, 224-cyc half-bit OOK Manchester)
//   uo_out[5]: BIO-9 hot-loop ROI (asserts hot_flash_txns == 0 during JTAG & NFC!)
//   uo_out[4]: HW UART TX (8N1, baudDiv=8 -> 0x22 telemetry + crt0 0xAA PASS)
// =============================================================================
module tb_t21_jtag_nfc;
  localparam real    CLK_HALF_NS    = 10.416667; // 48.0 MHz exact
  localparam integer MAX_CYC        = 400000;
  localparam integer NFC_TX_BIT_CYC = 453;
  localparam integer NFC_SUB_HALF   = 28;  // 56-cyc subcarrier period (857 kHz)
  localparam integer NFC_RX_HBIT    = 224; // 4 subcarrier cycles per half-bit

  localparam [31:0] EXP_IDCODE     = 32'h12645456;
  localparam [31:0] EXP_BYPASS_PAT = 32'hA55AC33C;
  localparam [15:0] EXP_BSR_IN     = 16'hCAFE;
  localparam [15:0] EXP_BSR_OUT    = 16'hBEEF;

  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  always #CLK_HALF_NS clk = ~clk;

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b10: 1-bit SPI Flash on uo_out[0]=CS#, uo_out[1]=SCK, uo_out[3]=MOSI, ui_in[0]=MISO
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  // Strictly ui_in = 8'h80 + Flash MISO on ui_in[0] (ZERO ui_in[5:1] jumpers!)
  wire [7:0] ui_in = {2'b10, 5'b00000, fl_sd_out[1]};

  // JTAG & NFC pins on uio[5:0]
  wire jtag_tck = (uio_oe[0] === 1'b1) ? (uio_out[0] === 1'b1) : 1'b0;
  wire jtag_tms = (uio_oe[1] === 1'b1) ? (uio_out[1] === 1'b1) : 1'b1;
  wire jtag_tdi = (uio_oe[2] === 1'b1) ? (uio_out[2] === 1'b1) : 1'b0;
  wire nfc_mod  = (uio_oe[4] === 1'b1) ? (uio_out[4] === 1'b1) : 1'b1;

  reg  jtag_tdo_out = 1'b0;
  reg  nfc_sub_out  = 1'b0;

  // #1 (1 ns) delay on uio_in avoids #0 combinational feedback loops in iverilog!
  wire [7:0] uio_in;
  assign #1 uio_in = {2'b00, nfc_sub_out, nfc_mod, jtag_tdo_out, jtag_tdi, jtag_tms, jtag_tck};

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
  uart_rx_mon u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  wire bio9_roi = (uo_out[5] === 1'b1);

  integer   cyc            = 0;
  reg       reset_done     = 1'b0;
  reg       prev_fl_cs_n   = 1'b1;
  integer   hot_flash_txns = 0;

  reg       got_aa         = 1'b0;
  reg       got_fail       = 1'b0;
  reg [7:0] fail_code      = 8'h00;
  reg [7:0] uart_log [0:31];
  integer   uart_cnt       = 0;

  // ===========================================================================
  // PART A: Full 16-State IEEE 1149.1 JTAG TAP Target Controller
  // ===========================================================================
  localparam [3:0]
    TAP_TLR    = 4'd0,  TAP_RTI    = 4'd1,
    TAP_SEL_DR = 4'd2,  TAP_CAP_DR = 4'd3,  TAP_SH_DR  = 4'd4,
    TAP_EX1_DR = 4'd5,  TAP_PAU_DR = 4'd6,  TAP_EX2_DR = 4'd7,  TAP_UPD_DR = 4'd8,
    TAP_SEL_IR = 4'd9,  TAP_CAP_IR = 4'd10, TAP_SH_IR  = 4'd11,
    TAP_EX1_IR = 4'd12, TAP_PAU_IR = 4'd13, TAP_EX2_IR = 4'd14, TAP_UPD_IR = 4'd15;

  localparam [3:0]
    IR_EXTEST = 4'h0,
    IR_IDCODE = 4'h1,
    IR_BYPASS = 4'hF;

  reg [3:0]  tap_st      = TAP_TLR;
  reg [3:0]  ir_reg      = IR_IDCODE;
  reg [3:0]  ir_sr       = 4'h1;
  reg [31:0] id_sr       = EXP_IDCODE;
  reg        bypass_sr   = 1'b0;
  reg [15:0] bsr_sr      = EXP_BSR_IN;
  reg [15:0] bsr_pins_out= 16'h0000;
  reg        prev_tck    = 1'b0;

  // JTAG wire-level verification tracking
  integer    tck_clocks         = 0;
  reg        saw_idcode_shift   = 1'b0;
  reg        saw_bypass_ir      = 1'b0;
  reg        saw_extest_ir      = 1'b0;
  reg        saw_extest_update  = 1'b0;
  reg [31:0] bypass_in_cap      = 32'h0;
  integer    bypass_shift_cnt   = 0;
  integer    idcode_shift_cnt   = 0;
  integer    extest_shift_cnt   = 0;

  always @(posedge clk) begin : core_and_jtag
    reg [3:0] nxt_tap;
    cyc <= cyc + 1;

    if (!rst_n || !reset_done) begin
      prev_fl_cs_n <= 1'b1;
      prev_tck     <= 1'b0;
      tap_st       <= TAP_TLR;
      ir_reg       <= IR_IDCODE;
      jtag_tdo_out <= 1'b0;
    end else begin
      // 1. Hot-ROI Flash CS0# Monitor (BIO-9 = uo_out[5])
      if (bio9_roi) begin
        if (prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
          hot_flash_txns <= hot_flash_txns + 1;
          $display("[FLASH MISS cyc=%0d] Flash CS0# fell while BIO-9 ROI=1!", cyc);
          $fflush;
        end
      end
      prev_fl_cs_n <= fl_cs_n;

      // 2. HW UART TX Monitor (telemetry starts with 0x22 [14B], followed by crt0 0xAA)
      if (rx_v) begin
        $display("[T21-JTAG-NFC cyc=%0d] UART=0x%02h", cyc, rx_b);
        $fflush;
        if (uart_cnt < 32) begin
          uart_log[uart_cnt] <= rx_b;
          uart_cnt           <= uart_cnt + 1;
        end
        if (uart_cnt == 0 && (rx_b & 8'hF0) == 8'hF0) begin
          got_fail  <= 1'b1;
          fail_code <= rx_b;
        end else if (uart_cnt == 14) begin
          if (rx_b == 8'hAA) got_aa <= 1'b1;
          else begin
            got_fail  <= 1'b1;
            fail_code <= rx_b;
          end
        end
      end

      // 3. IEEE 1149.1 JTAG TAP Rising-Edge State & Shift Logic
      if (!prev_tck && jtag_tck) begin
        tck_clocks <= tck_clocks + 1;

        // Data/IR register actions on posedge TCK in current state
        case (tap_st)
          TAP_TLR: begin
            ir_reg <= IR_IDCODE;
          end
          TAP_CAP_DR: begin
            if (ir_reg == IR_IDCODE) begin
              id_sr            <= EXP_IDCODE;
              idcode_shift_cnt <= 0;
            end else if (ir_reg == IR_BYPASS) begin
              bypass_sr        <= 1'b0;
              bypass_shift_cnt <= 0;
              bypass_in_cap    <= 32'h0;
            end else if (ir_reg == IR_EXTEST) begin
              bsr_sr           <= EXP_BSR_IN;
              extest_shift_cnt <= 0;
            end
          end
          TAP_SH_DR: begin
            if (ir_reg == IR_IDCODE) begin
              id_sr            <= {jtag_tdi, id_sr[31:1]};
              idcode_shift_cnt <= idcode_shift_cnt + 1;
              if (idcode_shift_cnt == 31) saw_idcode_shift <= 1'b1;
            end else if (ir_reg == IR_BYPASS) begin
              bypass_sr        <= jtag_tdi;
              if (bypass_shift_cnt < 32) bypass_in_cap[bypass_shift_cnt] <= jtag_tdi;
              bypass_shift_cnt <= bypass_shift_cnt + 1;
            end else if (ir_reg == IR_EXTEST) begin
              bsr_sr           <= {jtag_tdi, bsr_sr[15:1]};
              extest_shift_cnt <= extest_shift_cnt + 1;
            end
          end
          TAP_CAP_IR: begin
            ir_sr <= 4'b0001; // IEEE 1149.1 mandatory [1:0] == 2'b01!
          end
          TAP_SH_IR: begin
            ir_sr <= {jtag_tdi, ir_sr[3:1]};
          end
          default: ;
        endcase

        // Next-state transition (full 16-state IEEE 1149.1 TAP FSM)
        case (tap_st)
          TAP_TLR:    nxt_tap = jtag_tms ? TAP_TLR    : TAP_RTI;
          TAP_RTI:    nxt_tap = jtag_tms ? TAP_SEL_DR : TAP_RTI;
          TAP_SEL_DR: nxt_tap = jtag_tms ? TAP_SEL_IR : TAP_CAP_DR;
          TAP_CAP_DR: nxt_tap = jtag_tms ? TAP_EX1_DR : TAP_SH_DR;
          TAP_SH_DR:  nxt_tap = jtag_tms ? TAP_EX1_DR : TAP_SH_DR;
          TAP_EX1_DR: nxt_tap = jtag_tms ? TAP_UPD_DR : TAP_PAU_DR;
          TAP_PAU_DR: nxt_tap = jtag_tms ? TAP_EX2_DR : TAP_PAU_DR;
          TAP_EX2_DR: nxt_tap = jtag_tms ? TAP_UPD_DR : TAP_SH_DR;
          TAP_UPD_DR: nxt_tap = jtag_tms ? TAP_SEL_DR : TAP_RTI;
          TAP_SEL_IR: nxt_tap = jtag_tms ? TAP_TLR    : TAP_CAP_IR;
          TAP_CAP_IR: nxt_tap = jtag_tms ? TAP_EX1_IR : TAP_SH_IR;
          TAP_SH_IR:  nxt_tap = jtag_tms ? TAP_EX1_IR : TAP_SH_IR;
          TAP_EX1_IR: nxt_tap = jtag_tms ? TAP_UPD_IR : TAP_PAU_IR;
          TAP_PAU_IR: nxt_tap = jtag_tms ? TAP_EX2_IR : TAP_PAU_IR;
          TAP_EX2_IR: nxt_tap = jtag_tms ? TAP_UPD_IR : TAP_SH_IR;
          TAP_UPD_IR: nxt_tap = jtag_tms ? TAP_SEL_DR : TAP_RTI;
          default:    nxt_tap = TAP_TLR;
        endcase
        tap_st <= nxt_tap;
      end

      // 4. IEEE 1149.1 JTAG TAP Falling-Edge TDO & Update Latches
      if (prev_tck && !jtag_tck) begin
        if (tap_st == TAP_SH_IR) begin
          jtag_tdo_out <= ir_sr[0];
        end else if (tap_st == TAP_SH_DR) begin
          if (ir_reg == IR_IDCODE)      jtag_tdo_out <= id_sr[0];
          else if (ir_reg == IR_BYPASS) jtag_tdo_out <= bypass_sr;
          else if (ir_reg == IR_EXTEST) jtag_tdo_out <= bsr_sr[0];
          else                          jtag_tdo_out <= 1'b0;
        end else if (tap_st == TAP_UPD_IR) begin
          ir_reg <= ir_sr;
          if (ir_sr == IR_BYPASS) saw_bypass_ir <= 1'b1;
          if (ir_sr == IR_EXTEST) saw_extest_ir <= 1'b1;
          $display("[PART-A JTAG cyc=%0d] Update-IR = 0x%1h", cyc, ir_sr);
          $fflush;
        end else if (tap_st == TAP_UPD_DR) begin
          if (ir_reg == IR_EXTEST) begin
            bsr_pins_out      <= bsr_sr;
            saw_extest_update <= 1'b1;
            $display("[PART-A JTAG cyc=%0d] Update-DR EXTEST boundary pins = 0x%04h (shifts=%0d)",
                     cyc, bsr_sr, extest_shift_cnt);
            $fflush;
          end else if (ir_reg == IR_IDCODE) begin
            $display("[PART-A JTAG cyc=%0d] IDCODE Shift-DR complete (%0d bits)", cyc, idcode_shift_cnt);
            $fflush;
          end else if (ir_reg == IR_BYPASS) begin
            $display("[PART-A JTAG cyc=%0d] BYPASS Shift-DR complete (in=0x%08h, shifts=%0d)",
                     cyc, bypass_in_cap, bypass_shift_cnt);
            $fflush;
          end
        end
      end
      prev_tck <= jtag_tck;
    end
  end

  // ===========================================================================
  // PART B: Authentic ISO/IEC 14443-A (106 kbps) NFC PICC Tag Model
  //   - Decodes PCD Modified Miller (453 cyc/bit, 128-cyc pause, Seq X/Y/Z + EoC)
  //   - Verifies odd parity + ISO 14443-A CRC_A (poly 0x8408, init 0x6363)
  //   - Responds with 847.5 kHz (56-cyc period, 224-cyc half-bit) OOK Manchester!
  // ===========================================================================
  function automatic [15:0] iso14443a_crc_a(
    input [7:0] b0, input [7:0] b1, input [7:0] b2, input [7:0] b3,
    input [7:0] b4, input [7:0] b5, input [7:0] b6, input integer len
  );
    reg [15:0] crc;
    reg [7:0]  cur;
    integer i, k;
    begin
      crc = 16'h6363;
      for (i = 0; i < len; i = i + 1) begin
        case (i)
          0: cur = b0; 1: cur = b1; 2: cur = b2; 3: cur = b3;
          4: cur = b4; 5: cur = b5; 6: cur = b6; default: cur = 8'h00;
        endcase
        crc = crc ^ {8'h00, cur};
        for (k = 0; k < 8; k = k + 1) begin
          if (crc[0]) crc = (crc >> 1) ^ 16'h8408;
          else        crc = (crc >> 1);
        end
      end
      iso14443a_crc_a = crc;
    end
  endfunction

  // PICC OOK Manchester transmitter: sends 1 bit (1=Seq D mod 1st half, 0=Seq E mod 2nd half)
  task picc_send_manch_bit(input reg b);
    integer p;
    begin
      if (b) begin
        // Seq D: 4 subcarrier pulses (56 cyc each) in 1st half, quiet 2nd half
        for (p = 0; p < 4; p = p + 1) begin
          nfc_sub_out = 1'b1;
          repeat (NFC_SUB_HALF) @(posedge clk);
          nfc_sub_out = 1'b0;
          repeat (NFC_SUB_HALF) @(posedge clk);
        end
        nfc_sub_out = 1'b0;
        repeat (NFC_RX_HBIT) @(posedge clk);
      end else begin
        // Seq E: quiet 1st half, 4 subcarrier pulses in 2nd half
        nfc_sub_out = 1'b0;
        repeat (NFC_RX_HBIT) @(posedge clk);
        for (p = 0; p < 4; p = p + 1) begin
          nfc_sub_out = 1'b1;
          repeat (NFC_SUB_HALF) @(posedge clk);
          nfc_sub_out = 1'b0;
          repeat (NFC_SUB_HALF) @(posedge clk);
        end
      end
    end
  endtask

  task picc_send_byte(input [7:0] val);
    integer bi;
    reg odd_par;
    begin
      odd_par = ~(^val); // Odd parity: total 1s across 9 bits is odd!
      for (bi = 0; bi < 8; bi = bi + 1) picc_send_manch_bit(val[bi]);
      picc_send_manch_bit(odd_par);
    end
  endtask

  task picc_send_eoc;
    begin
      nfc_sub_out = 1'b0;
      repeat (2 * NFC_RX_HBIT) @(posedge clk);
    end
  endtask

  // Modified Miller PCD -> PICC receiver
  reg [127:0] mm_bits;
  integer     mm_nbits;
  integer     mm_pause_min = 9999;
  integer     mm_pause_max = 0;
  integer     mm_proto_errs = 0;
  integer     nfc_par_errs  = 0;
  reg         nfc_reqa_ok   = 1'b0;
  reg         nfc_ac_ok     = 1'b0;
  reg         nfc_sel_ok    = 1'b0;

  task picc_recv_miller;
    integer t_soc, t_slot, t_p_fall, t_p_rise, pw, rel, c;
    reg     prev_b, got_eoc, saw_p;
    integer seq;
    begin
      mm_bits  = 128'd0;
      mm_nbits = 0;

      // Wait for SoC pause falling edge on uio[4] (nfc_mod == 0)
      while (nfc_mod !== 1'b0) @(posedge clk);
      t_soc = cyc;
      while (nfc_mod === 1'b0) @(posedge clk);
      pw = cyc - t_soc;
      if (pw < mm_pause_min) mm_pause_min = pw;
      if (pw > mm_pause_max) mm_pause_max = pw;
      if (pw < 100 || pw > 156) begin
        $display("[NFC ERR cyc=%0d] Bad SoC pause width=%0d (exp 128)", cyc, pw);
        mm_proto_errs = mm_proto_errs + 1;
      end

      // Decode subsequent 453-cyc slots starting at t_soc + 453 (with -40 cyc early capture window)
      t_slot  = t_soc + NFC_TX_BIT_CYC;
      prev_b  = 1'b0;
      got_eoc = 1'b0;

      while (!got_eoc && mm_nbits < 120) begin
        // Wait until slot window [t_slot - 40 .. t_slot + 413)
        while (cyc < (t_slot - 40)) @(posedge clk);
        saw_p    = 1'b0;
        t_p_fall = 0;
        t_p_rise = 0;
        for (c = 0; c < NFC_TX_BIT_CYC; c = c + 1) begin
          if (!saw_p && nfc_mod === 1'b0) begin
            saw_p    = 1'b1;
            t_p_fall = cyc;
          end else if (saw_p && t_p_rise == 0 && nfc_mod === 1'b1) begin
            t_p_rise = cyc;
            pw       = t_p_rise - t_p_fall;
            if (pw < mm_pause_min) mm_pause_min = pw;
            if (pw > mm_pause_max) mm_pause_max = pw;
            if (pw < 100 || pw > 156) begin
              $display("[NFC ERR cyc=%0d] Bad pause width=%0d (exp 128)", cyc, pw);
              mm_proto_errs = mm_proto_errs + 1;
            end
          end
          @(posedge clk);
        end

        if (!saw_p) begin
          seq = 2; // Seq Y (no pause)
        end else begin
          rel = t_p_fall - t_slot;
          if (rel < 113) seq = 0;      // Seq Z (pause near 0)
          else           seq = 1;      // Seq X (pause near 226)
        end

        if (seq == 1) begin
          mm_bits[mm_nbits] = 1'b1;
          mm_nbits = mm_nbits + 1;
          prev_b   = 1'b1;
        end else if (seq == 0) begin
          if (prev_b == 1'b1) begin
            $display("[NFC ERR cyc=%0d] Illegal Seq Z after '1'!", cyc);
            mm_proto_errs = mm_proto_errs + 1;
          end
          mm_bits[mm_nbits] = 1'b0;
          mm_nbits = mm_nbits + 1;
          prev_b   = 1'b0;
        end else begin
          // Seq Y
          if (prev_b == 1'b1) begin
            mm_bits[mm_nbits] = 1'b0;
            mm_nbits = mm_nbits + 1;
            prev_b   = 1'b0;
          end else begin
            // Seq Y following '0' => authentic ISO 14443-2 EoC! Pop EoC '0' bit!
            if (mm_nbits > 0) mm_nbits = mm_nbits - 1;
            got_eoc = 1'b1;
          end
        end
        t_slot = t_slot + NFC_TX_BIT_CYC;
      end
    end
  endtask

  // Extract standard 9-bit byte from mm_bits and verify odd parity
  reg [7:0] nfc_rx_bytes [0:15];
  task unpack_and_check_bytes(input integer nbytes);
    integer bi, k;
    reg [8:0] w9;
    begin
      for (bi = 0; bi < nbytes; bi = bi + 1) begin
        w9 = 9'd0;
        for (k = 0; k < 9; k = k + 1) w9[k] = mm_bits[bi * 9 + k];
        if ((^w9) !== 1'b1) begin
          $display("[NFC PAR ERR] byte %0d=0x%02h par=%b (expected odd!)", bi, w9[7:0], w9[8]);
          nfc_par_errs = nfc_par_errs + 1;
        end
        nfc_rx_bytes[bi] = w9[7:0];
      end
    end
  endtask

  initial begin : picc_tag_responder
    reg [15:0] exp_sel_crc, rx_sel_crc, sak_crc;

    // Wait for Part A JTAG EXTEST to complete before engaging PICC tag
    @(posedge saw_extest_update);
    repeat (64) @(posedge clk);

    // -------------------------------------------------------------------------
    // STEP 1: REQA (7-bit 0x26) -> ATQA [0x04, 0x00]
    // -------------------------------------------------------------------------
    picc_recv_miller();
    $display("[PART-B NFC STEP 1 cyc=%0d] PICC received %0d bits: 0x%02h (exp REQA 7b 0x26)",
             cyc, mm_nbits, mm_bits[6:0]);
    $fflush;
    if (mm_nbits == 7 && mm_bits[6:0] == 7'h26) begin
      nfc_reqa_ok = 1'b1;
      repeat (1000) @(posedge clk); // Clean FDT turnaround
      picc_send_manch_bit(1'b1);    // SoC = Seq D
      picc_send_byte(8'h04);        // ATQA byte 0
      picc_send_byte(8'h00);        // ATQA byte 1
      picc_send_eoc();
      $display("[PART-B NFC STEP 1 cyc=%0d] PICC transmitted ATQA [0x04, 0x00]!", cyc);
      $fflush;
    end else begin
      mm_proto_errs = mm_proto_errs + 1;
    end

    // -------------------------------------------------------------------------
    // STEP 2: ANTICOLLISION [0x93, 0x20] -> UID [0x54, 0x56, 0x12, 0x64] + BCC 0x74
    // -------------------------------------------------------------------------
    picc_recv_miller();
    if (mm_nbits == 18) unpack_and_check_bytes(2);
    $display("[PART-B NFC STEP 2 cyc=%0d] PICC received %0d bits: [0x%02h, 0x%02h] (exp [0x93, 0x20])",
             cyc, mm_nbits, nfc_rx_bytes[0], nfc_rx_bytes[1]);
    $fflush;
    if (mm_nbits == 18 && nfc_rx_bytes[0] == 8'h93 && nfc_rx_bytes[1] == 8'h20) begin
      nfc_ac_ok = 1'b1;
      repeat (1000) @(posedge clk);
      picc_send_manch_bit(1'b1);    // SoC = Seq D
      picc_send_byte(8'h54);        // UID0
      picc_send_byte(8'h56);        // UID1
      picc_send_byte(8'h12);        // UID2
      picc_send_byte(8'h64);        // UID3
      picc_send_byte(8'h74);        // BCC = 0x54 ^ 0x56 ^ 0x12 ^ 0x64 = 0x74
      picc_send_eoc();
      $display("[PART-B NFC STEP 2 cyc=%0d] PICC transmitted UID=0x54561264 + BCC=0x74!", cyc);
      $fflush;
    end else begin
      mm_proto_errs = mm_proto_errs + 1;
    end

    // -------------------------------------------------------------------------
    // STEP 3: SELECT [0x93, 0x70, 54, 56, 12, 64, 74, crc_lo, crc_hi] -> SAK 0x08 + CRC_A
    // -------------------------------------------------------------------------
    picc_recv_miller();
    if (mm_nbits == 81) unpack_and_check_bytes(9);
    exp_sel_crc = iso14443a_crc_a(
      nfc_rx_bytes[0], nfc_rx_bytes[1], nfc_rx_bytes[2], nfc_rx_bytes[3],
      nfc_rx_bytes[4], nfc_rx_bytes[5], nfc_rx_bytes[6], 7
    );
    rx_sel_crc = {nfc_rx_bytes[8], nfc_rx_bytes[7]};
    $display("[PART-B NFC STEP 3 cyc=%0d] PICC received %0d bits SELECT [0x%02h 0x%02h uid=%02h%02h%02h%02h bcc=%02h] crc=0x%04h (exp=0x%04h)",
             cyc, mm_nbits, nfc_rx_bytes[0], nfc_rx_bytes[1],
             nfc_rx_bytes[2], nfc_rx_bytes[3], nfc_rx_bytes[4], nfc_rx_bytes[5],
             nfc_rx_bytes[6], rx_sel_crc, exp_sel_crc);
    $fflush;
    if (mm_nbits == 81 && nfc_rx_bytes[0] == 8'h93 && nfc_rx_bytes[1] == 8'h70 &&
        nfc_rx_bytes[2] == 8'h54 && nfc_rx_bytes[3] == 8'h56 &&
        nfc_rx_bytes[4] == 8'h12 && nfc_rx_bytes[5] == 8'h64 &&
        nfc_rx_bytes[6] == 8'h74 && rx_sel_crc == exp_sel_crc) begin
      nfc_sel_ok = 1'b1;
      sak_crc    = iso14443a_crc_a(8'h08, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, 1);
      repeat (1000) @(posedge clk);
      picc_send_manch_bit(1'b1);    // SoC = Seq D
      picc_send_byte(8'h08);        // SAK = 0x08
      picc_send_byte(sak_crc[7:0]); // CRC_A lo (0xB6)
      picc_send_byte(sak_crc[15:8]);// CRC_A hi (0xDD)
      picc_send_eoc();
      $display("[PART-B NFC STEP 3 cyc=%0d] PICC transmitted SAK=0x08 + CRC_A=0x%04h!", cyc, sak_crc);
      $fflush;
    end else begin
      mm_proto_errs = mm_proto_errs + 1;
    end
  end

  reg [8*512-1:0] hex_path;
  reg [31:0] rep_idcode, rep_uid;
  reg [15:0] rep_extest_cap, rep_atqa;
  reg [7:0]  rep_sak;
  integer    errs;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("ERROR: missing +HEX_FILE=...");
      $finish;
    end
    $readmemh(hex_path, u_flash.mem);

    // Mandatory Pass-5D gated-FF reset sequence (ui_in[7:6]=2'b10 static across reset!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1'b1;

    while (!got_aa && !got_fail && cyc < MAX_CYC) @(posedge clk);
    repeat (16) @(posedge clk);

    rep_idcode     = (uart_cnt >= 14) ? {uart_log[1], uart_log[2], uart_log[3], uart_log[4]} : 32'h0;
    rep_extest_cap = (uart_cnt >= 14) ? {uart_log[5], uart_log[6]} : 16'h0;
    rep_atqa       = (uart_cnt >= 14) ? {uart_log[7], uart_log[8]} : 16'h0;
    rep_uid        = (uart_cnt >= 14) ? {uart_log[9], uart_log[10], uart_log[11], uart_log[12]} : 32'h0;
    rep_sak        = (uart_cnt >= 14) ? uart_log[13] : 8'h00;

    $display("======================================================================");
    $display("TRACK 21 DELIVERABLE 2: IEEE 1149.1 JTAG + ISO 14443-A NFC WIRE REPORT");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0xAA=%b fail=%b(0x%02h) cnt=%0d | Flash 0x03=%0d errs=%0d/%0d hot_flash_txns=%0d",
             cyc, got_aa, got_fail, fail_code, uart_cnt,
             u_flash.txns_03, u_flash.err_illegal_cmd, u_flash.err_r1_mode, hot_flash_txns);
    $display("JTAG: tck=%0d idcode=0x%08h bypass_in=0x%08h (shifts=%0d) extest=0x%04h/0x%04h",
             tck_clocks, rep_idcode, bypass_in_cap, bypass_shift_cnt, rep_extest_cap, bsr_pins_out);
    $display("NFC : reqa=%b ac=%b sel=%b pause=%0d..%0d cyc proto_err=%0d par_err=%0d atqa=0x%04h uid=0x%08h sak=0x%02h",
             nfc_reqa_ok, nfc_ac_ok, nfc_sel_ok, mm_pause_min, mm_pause_max,
             mm_proto_errs, nfc_par_errs, rep_atqa, rep_uid, rep_sak);

    errs = 0;
    if (!got_aa || got_fail || uart_cnt != 15 || uart_log[0] != 8'h22 || uart_log[14] != 8'hAA) errs = errs + 1;
    if (hot_flash_txns != 0 || u_flash.txns_03 == 0 ||
        u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0) errs = errs + 1;
    if (!saw_idcode_shift || rep_idcode != EXP_IDCODE) errs = errs + 1;
    if (!saw_bypass_ir || bypass_in_cap != EXP_BYPASS_PAT || bypass_shift_cnt != 33) errs = errs + 1;
    if (!saw_extest_ir || !saw_extest_update || rep_extest_cap != EXP_BSR_IN || bsr_pins_out != EXP_BSR_OUT) errs = errs + 1;
    if (!nfc_reqa_ok || !nfc_ac_ok || !nfc_sel_ok || mm_proto_errs != 0 || nfc_par_errs != 0) errs = errs + 1;
    if (rep_atqa != 16'h0400 || rep_uid != 32'h54561264 || rep_sak != 8'h08) errs = errs + 1;

    if (errs == 0) begin
      $display("RESULT T21_JTAG_NFC PASS clk_mhz=48.0 jtag_idcode=0x%08x jtag_bypass_ok=1 jtag_extest=0x%04x/0x%04x nfc_atqa=0x%04x nfc_uid=0x%08x nfc_sak=0x%02x nfc_crca_ok=1 hot_flash_txns=0 cyc=%0d",
               rep_idcode, rep_extest_cap, bsr_pins_out, rep_atqa, rep_uid, rep_sak, cyc);
    end else begin
      $display("RESULT T21_JTAG_NFC FAIL errs=%0d got_aa=%b fail=0x%02h idcode=0x%08h byp=0x%08h/%0d ext=0x%04x/0x%04x nfc=%b%b%b pe=%0d/%0d hot_fl=%0d cyc=%0d",
               errs, got_aa, fail_code, rep_idcode, bypass_in_cap, bypass_shift_cnt,
               rep_extest_cap, bsr_pins_out, nfc_reqa_ok, nfc_ac_ok, nfc_sel_ok,
               mm_proto_errs, nfc_par_errs, hot_flash_txns, cyc);
    end
    $fflush;
    $finish;
  end
endmodule
