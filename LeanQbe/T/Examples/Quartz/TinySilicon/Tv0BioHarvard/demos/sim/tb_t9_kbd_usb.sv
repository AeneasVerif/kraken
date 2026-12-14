`timescale 1ns/1ps
// =============================================================================
// Track 9 Demo 2 TB: Deep-Sleep 4x3 Keyboard Matrix -> USB 1.1 HID Keyboard Bridge
//   - 48.000 MHz clock -> EXACT 32.00 cycles / 1.5 Mbps Low-Speed USB bit
//   - bootPort = 2'b10 (1-bit SPI Flash on uo[0,1,3]/ui[0], HW UART TX on uo[4])
//   - uio[0] = USB D+, uio[1] = USB D- (1.5k PU; Pass-5D edgeSrcUio=1 ZERO ui_in jumpers!)
//   - 4x3 Diode-Isolated NKRO Matrix:
//       Cols 0..2 = uio[4:2] (open-drain LOW), Col 3 = uo_out[5] (BIO-9 active-LOW!)
//       Rows 0..2 = uio[7:5] (pull-ups, AON EXTI active-LOW wake inputs!)
//   - Phase 1: Verifies true clock-gated WFI sleep (0 Flash txns), AON EXTI_PEND
//              wake, 4-sample vertical-counter NKRO debounce rejecting transient
//              glitch 'T' + bounce on 'J', latching 2-key chord 'J'+'S' [0x0d,0x16]
//   - Phase 2: Full USB 1.1 HID enumeration + SET_IDLE(0) + 63B HID Report Desc
//              (0x22) + Unsupported Request STALL(0x1E) + 2-bit Keep-Alive SE0 +
//              live EP1 IN NKRO chord [00 00 0d 16 00 00 00 00] + Release + NAK!
//   - Strict 8-port blackbox DUT (ZERO internal peeks!) + `ifdef USE_SDF` support!
// =============================================================================
module tb_t9_kbd_usb;
  reg clk   = 1'b0;
  reg rst_n = 1'b1;
  reg ena   = 1'b1;

  always #10.416667 clk = ~clk; // 48.000 MHz exact

  // USB 1.1 PIDs
  localparam [7:0] PID_OUT   = 8'hE1;
  localparam [7:0] PID_IN    = 8'h69;
  localparam [7:0] PID_SETUP = 8'h2D;
  localparam [7:0] PID_DATA0 = 8'hC3;
  localparam [7:0] PID_DATA1 = 8'h4B;
  localparam [7:0] PID_ACK   = 8'hD2;
  localparam [7:0] PID_NAK   = 8'h5A;
  localparam [7:0] PID_STALL = 8'h1E;

  localparam integer BIT_CYC   = 32;
  localparam integer INTER_PKT = 96; // 3.0 bit times between Host Token EOP J and Host DATA

  // DUT ports
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // Host bidirectional USB driver ({D-, D+}: 2'b10=J, 2'b01=K, 2'b00=SE0)
  reg        host_oe  = 1'b0;
  reg  [1:0] host_drv = 2'b10;

  wire [1:0] usb_bus = host_oe ? host_drv :
                       (uio_oe[0] | uio_oe[1]) ? {uio_oe[1] ? uio_out[1] : 1'b1,
                                                  uio_oe[0] ? uio_out[0] : 1'b0} :
                       2'b10;
  wire usb_dp = usb_bus[0];
  wire usb_dm = usb_bus[1];

  // 4x3 Diode-Isolated NKRO Keyboard Matrix:
  //   Cols 0..2 = uio[4:2] open-drain LOW, Col 3 = uo_out[5] (BIO-9 active-LOW)
  //   Rows 0..2 = uio[7:5] external pull-ups (active-LOW when closed key & col LOW)
  reg [3:0] key_mat [0:2];
  initial begin
    key_mat[0] = 4'b0000;
    key_mat[1] = 4'b0000;
    key_mat[2] = 4'b0000;
  end

  wire [3:0] col_low = {
    (uo_out[5] === 1'b0),
    (uio_oe[4] & ~uio_out[4]),
    (uio_oe[3] & ~uio_out[3]),
    (uio_oe[2] & ~uio_out[2])
  };

  wire row0 = ~(|(key_mat[0] & col_low));
  wire row1 = ~(|(key_mat[1] & col_low));
  wire row2 = ~(|(key_mat[2] & col_low));

  // bootPort = 2'b10: Flash on uo[0]=CS0#, uo[1]=SCK, uo[3]=MOSI, ui[0]=MISO; uo[4]=UART TX
  wire       fl_cs_n     = uo_out[0];
  wire       fl_sck      = uo_out[1];
  wire [3:0] fl_sd_in    = {3'b000, uo_out[3]};
  wire [3:0] fl_sd_in_oe = 4'b0001;

  // Pass-5D ZERO-JUMPER proof: ui_in[5:1] = 5'b00000 (edgeSrcUio=1 on uio[1:0]!)
  wire [7:0] ui_in  = {2'b10, 5'b00000, fl_sd_out[1]};
  wire [7:0] uio_in = {row2, row1, row0, ~col_low[2], ~col_low[1], ~col_low[0], usb_dm, usb_dp};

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

  // Global counters & monitors
  integer cyc = 0;
  reg     got_wfi_51   = 1'b0;
  reg     got_mat_53   = 1'b0;
  reg     got_ready_55 = 1'b0;
  reg     got_pass_aa  = 1'b0;
  reg     got_fail     = 1'b0;
  reg [7:0] fail_code  = 8'h00;

  reg [1:0] mat_cap_st   = 2'd0;
  reg [7:0] mat_key_cnt  = 8'h00;
  reg [7:0] mat_key0     = 8'h00;
  reg [7:0] mat_key1     = 8'h00;

  integer err_contention = 0;
  integer err_bitstuff   = 0;
  integer err_nrzi       = 0;
  integer err_eop        = 0;
  integer err_crc16      = 0;
  integer err_proto      = 0;
  integer err_turnaround = 0;

  // Hard Flash CS0# activity monitor across ALL active USB packet/turnaround ROIs!
  reg     in_hot_roi     = 1'b0;
  reg     prev_fl_cs_n   = 1'b1;
  integer hot_flash_txns = 0;
  integer fl03_before    = 0;
  integer fl03_delta     = 0;

  integer host_tx_stuffs = 0;
  integer dev_tx_stuffs  = 0;
  integer min_turn_cyc   = 999999;
  integer max_turn_cyc   = 0;
  integer last_turn_cyc  = 0;
  integer t_host_eop_j   = 0;
  integer dev_pkts_rx    = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (rst_n) begin
      if (in_hot_roi && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0) begin
        hot_flash_txns <= hot_flash_txns + 1;
        $display("[ERR HOT-FLASH-MISS cyc=%0d] Flash CS0# asserted during active USB ROI!", cyc);
      end
      prev_fl_cs_n <= fl_cs_n;
      if (host_oe && (uio_oe[1:0] != 2'b00)) begin
        err_contention <= err_contention + 1;
        $display("[ERR CONTENTION cyc=%0d] host_oe=1 while dev uio_oe[1:0]=%b!", cyc, uio_oe[1:0]);
      end
      if (rx_v) begin
        $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
        case (mat_cap_st)
          2'd0: begin
            if (rx_b == 8'h51)      got_wfi_51 <= 1'b1;
            else if (rx_b == 8'h53) mat_cap_st <= 2'd1;
            else if (rx_b == 8'h55) got_ready_55 <= 1'b1;
            else if (rx_b == 8'hAA) got_pass_aa <= 1'b1;
            else if ((rx_b & 8'hF0) == 8'hF0) begin
              got_fail  <= 1'b1;
              fail_code <= rx_b;
            end
          end
          2'd1: begin mat_key_cnt <= rx_b; mat_cap_st <= 2'd2; end
          2'd2: begin mat_key0    <= rx_b; mat_cap_st <= 2'd3; end
          2'd3: begin mat_key1    <= rx_b; mat_cap_st <= 2'd0; got_mat_53 <= 1'b1; end
        endcase
      end
    end
  end

  // ===========================================================================
  // Independent Bitwise USB 1.1 CRC-5 & CRC-16 Reference Functions (Spec §8.3.5)
  // ===========================================================================
  function [4:0] usb_crc5_ref;
    input [10:0] data11;
    reg [4:0] c;
    integer i;
    begin
      c = 5'h1F;
      for (i = 0; i < 11; i = i + 1) begin
        if (c[0] ^ data11[i]) c = (c >> 1) ^ 5'h14;
        else                  c = (c >> 1);
      end
      usb_crc5_ref = ~c;
    end
  endfunction

  reg [7:0] tx_buf [0:15];
  reg [7:0] rx_buf [0:15];
  integer   rx_len;

  function [15:0] usb_crc16_buf;
    input integer use_rx;
    input integer plen;
    reg [15:0] c;
    reg [7:0]  b;
    integer i, j;
    begin
      c = 16'hFFFF;
      for (i = 0; i < plen; i = i + 1) begin
        b = use_rx ? rx_buf[1 + i] : tx_buf[1 + i];
        for (j = 0; j < 8; j = j + 1) begin
          if (c[0] ^ b[j]) c = (c >> 1) ^ 16'hA001;
          else             c = (c >> 1);
        end
      end
      usb_crc16_buf = ~c;
    end
  endfunction

  // Wait until external Flash CS0# pin (uo_out[0]) has been idle HIGH for 3,500
  // consecutive cycles (min 6,000 cyc total) -> DUT cold handler + 4-line warm-up done!
  task wait_dut_ready;
    integer total_c, idle_c;
    begin
      total_c = 0;
      idle_c  = 0;
      while ((total_c < 6000 || idle_c < 3500) && total_c < 80000) begin
        @(posedge clk);
        total_c = total_c + 1;
        if (fl_cs_n === 1'b1) idle_c = idle_c + 1;
        else                  idle_c = 0;
      end
    end
  endtask

  // ===========================================================================
  // Host Wire-Level USB 1.1 Low-Speed Transmitter (Exact 32 cyc/bit, NRZI + Stuff)
  // ===========================================================================
  task usb_host_se0_strobe;
    input integer se0_cycles;
    input reg     is_reset;
    begin
      @(negedge clk);
      host_drv = 2'b00; // SE0
      host_oe  = 1'b1;
      repeat (se0_cycles) @(posedge clk);
      @(negedge clk);
      host_drv = 2'b10; // J
      repeat (BIT_CYC) @(posedge clk);
      @(negedge clk);
      host_oe  = 1'b0;
      if (is_reset)
        $display("[HOST cyc=%0d] BUS RESET complete (SE0=%0d cyc = %.2f us)", cyc, se0_cycles, se0_cycles * 20.833333 / 1000.0);
      else
        $display("[HOST cyc=%0d] KEEP-ALIVE SE0 complete (SE0=%0d cyc = %.2f us, < t_DRST)", cyc, se0_cycles, se0_cycles * 20.833333 / 1000.0);
    end
  endtask

  task usb_host_send_pkt;
    input integer nbytes;
    reg [1:0] line;
    reg [7:0] b;
    integer   ones, idx, bi;
    begin
      line = 2'b10; // J
      ones = 0;
      @(negedge clk);
      host_drv = 2'b10;
      host_oe  = 1'b1;
      repeat (4) @(posedge clk);

      for (idx = -1; idx < nbytes; idx = idx + 1) begin
        b = (idx == -1) ? 8'h80 : tx_buf[idx];
        for (bi = 0; bi < 8; bi = bi + 1) begin
          if (b[bi] == 1'b0) begin
            line = line ^ 2'b11;
            ones = 0;
          end else begin
            ones = ones + 1;
          end
          @(negedge clk);
          host_drv = line;
          repeat (BIT_CYC) @(posedge clk);

          if (ones == 6) begin
            ones = 0;
            line = line ^ 2'b11;
            host_tx_stuffs = host_tx_stuffs + 1;
            @(negedge clk);
            host_drv = line;
            repeat (BIT_CYC) @(posedge clk);
          end
        end
      end

      // EOP: SE0 for 2 bit times (64 cyc) + J for 1 bit time (32 cyc)
      @(negedge clk);
      host_drv = 2'b00;
      repeat (2 * BIT_CYC) @(posedge clk);
      @(negedge clk);
      host_drv     = 2'b10;
      t_host_eop_j = cyc;
      repeat (BIT_CYC) @(posedge clk);
      @(negedge clk);
      host_oe = 1'b0;
    end
  endtask

  task usb_host_send_token;
    input [7:0] pid;
    input [6:0] addr;
    input [3:0] ep;
    reg [10:0] d11;
    reg [4:0]  c5;
    reg [15:0] tok;
    begin
      d11 = {ep, addr};
      c5  = usb_crc5_ref(d11);
      tok = {c5, d11};
      tx_buf[0] = pid;
      tx_buf[1] = tok[7:0];
      tx_buf[2] = tok[15:8];
      usb_host_send_pkt(3);
    end
  endtask

  task usb_host_send_data;
    input [7:0]   pid;
    input integer plen;
    reg [15:0] c16;
    begin
      tx_buf[0] = pid;
      c16 = usb_crc16_buf(0, plen);
      tx_buf[1 + plen] = c16[7:0];
      tx_buf[2 + plen] = c16[15:8];
      usb_host_send_pkt(3 + plen);
    end
  endtask

  task usb_host_send_ack;
    begin
      tx_buf[0] = PID_ACK;
      usb_host_send_pkt(1);
    end
  endtask

  // ===========================================================================
  // Host Wire-Level USB 1.1 Low-Speed Receiver & Strict Protocol Checker
  // ===========================================================================
  task usb_host_recv_pkt;
    output reg ok;
    reg [1:0]  prev, cur;
    reg [7:0]  cur_byte;
    reg [15:0] calc_crc, got_crc;
    reg        nrzi_bit, saw_edge, in_eop, abort_rx;
    integer    wait_c, t_sync0, t_sample, bi, ones, bit_cnt;
    integer    t_se0_s, se0_dur, j_dur;
    begin
      ok       = 1'b0;
      abort_rx = 1'b0;
      rx_len   = 0;

      wait_c = 0;
      while (usb_bus !== 2'b01 && wait_c < 320) begin
        @(posedge clk);
        wait_c = wait_c + 1;
      end
      if (usb_bus !== 2'b01) begin
        $display("[ERR TIMEOUT cyc=%0d] No device SYNC K within 320 cyc after Host EOP J!", cyc);
        err_proto = err_proto + 1;
        abort_rx  = 1'b1;
      end

      if (!abort_rx) begin
        t_sync0       = cyc;
        last_turn_cyc = t_sync0 - t_host_eop_j;
        if (last_turn_cyc < min_turn_cyc) min_turn_cyc = last_turn_cyc;
        if (last_turn_cyc > max_turn_cyc) max_turn_cyc = last_turn_cyc;
        if (last_turn_cyc < 64 || last_turn_cyc > 240) begin
          $display("[ERR TURNAROUND cyc=%0d] turnaround=%0d cyc (%.2f bits) outside [2.0..7.5]!",
                   cyc, last_turn_cyc, last_turn_cyc / 32.0);
          err_turnaround = err_turnaround + 1;
        end

        for (bi = 0; bi < 8; bi = bi + 1) begin
          while (cyc < t_sync0 + 16 + bi * BIT_CYC) @(posedge clk);
          cur = usb_bus;
          if (bi < 7) begin
            if (cur !== ((bi & 1) ? 2'b10 : 2'b01)) begin
              $display("[ERR NRZI SYNC cyc=%0d] bit %0d expected %b got %b",
                       cyc, bi, (bi & 1) ? 2'b10 : 2'b01, cur);
              err_nrzi = err_nrzi + 1;
            end
          end else begin
            if (cur !== 2'b01) begin
              $display("[ERR NRZI SYNC cyc=%0d] bit 7 expected K(01) got %b", cyc, cur);
              err_nrzi = err_nrzi + 1;
            end
          end
        end

        prev     = 2'b01;
        t_sample = t_sync0 + 16 + 7 * BIT_CYC;
        ones     = 1;
        bit_cnt  = 0;
        cur_byte = 8'h00;
        in_eop   = 1'b0;
        t_se0_s  = 0;

        while (!in_eop) begin
          saw_edge = 1'b0;
          while (cyc < t_sample + BIT_CYC && !saw_edge) begin
            @(posedge clk);
            cur = usb_bus;
            if (cur === 2'b11) begin
              $display("[ERR NRZI SE1 cyc=%0d] Illegal SE1 state!", cyc);
              err_nrzi = err_nrzi + 1;
            end else if (cur === 2'b00 && t_se0_s == 0) begin
              t_se0_s = cyc;
            end else if (cur === (prev ^ 2'b11)) begin
              if ((cyc - t_sample) < 12 || (cyc - t_sample) > 20) begin
                $display("[ERR BIT-TIMING cyc=%0d] Edge delta=%0d cyc (expected ~16)", cyc, cyc - t_sample);
                err_nrzi = err_nrzi + 1;
              end
              saw_edge = 1'b1;
              t_sample = cyc + 16;
              prev     = cur;
              nrzi_bit = 1'b0;
              while (cyc < t_sample) @(posedge clk);
            end
          end

          if (!saw_edge) begin
            t_sample = cyc;
            cur      = usb_bus;
            if (cur === 2'b00) begin
              in_eop = 1'b1;
            end else if (cur === prev) begin
              nrzi_bit = 1'b1;
            end else begin
              $display("[ERR NRZI cyc=%0d] Unexpected bus state %b (prev=%b)", cyc, cur, prev);
              err_nrzi = err_nrzi + 1;
              in_eop   = 1'b1;
            end
          end

          if (!in_eop) begin
            if (ones == 6) begin
              if (nrzi_bit !== 1'b0) begin
                $display("[ERR BITSTUFF cyc=%0d] Missing stuffed 0 after 6 ones!", cyc);
                err_bitstuff = err_bitstuff + 1;
              end else begin
                dev_tx_stuffs = dev_tx_stuffs + 1;
              end
              ones = 0;
            end else begin
              if (nrzi_bit) ones = ones + 1;
              else          ones = 0;
              cur_byte = {nrzi_bit, cur_byte[7:1]};
              bit_cnt  = bit_cnt + 1;
              if (bit_cnt == 8) begin
                if (rx_len < 16) rx_buf[rx_len] = cur_byte;
                rx_len   = rx_len + 1;
                bit_cnt  = 0;
                cur_byte = 8'h00;
              end
            end
          end
        end

        if (t_se0_s == 0) t_se0_s = cyc;
        while (usb_bus === 2'b00 && (cyc - t_se0_s) < 200) @(posedge clk);
        se0_dur = cyc - t_se0_s;
        if (se0_dur < 56 || se0_dur > 72 || usb_bus !== 2'b10) begin
          $display("[ERR EOP cyc=%0d] SE0 dur=%0d cyc (expected ~64), post-SE0=%b", cyc, se0_dur, usb_bus);
          err_eop = err_eop + 1;
        end
        j_dur = 0;
        while (uio_oe[1:0] != 2'b00 && j_dur < 64) begin
          if (usb_bus !== 2'b10) err_eop = err_eop + 1;
          @(posedge clk);
          j_dur = j_dur + 1;
        end
        if (j_dur < 24 || j_dur > 40 || uio_oe[1:0] != 2'b00) begin
          $display("[ERR EOP J-REL cyc=%0d] J drive dur=%0d cyc (expected ~32), uio_oe=%b", cyc, j_dur, uio_oe[1:0]);
          err_eop = err_eop + 1;
        end

        if (bit_cnt != 0 || rx_len == 0) begin
          $display("[ERR FRAME cyc=%0d] bit_cnt=%0d rx_len=%0d", cyc, bit_cnt, rx_len);
          err_proto = err_proto + 1;
          abort_rx  = 1'b1;
        end
        if (!abort_rx && (rx_buf[0][7:4] ^ rx_buf[0][3:0]) !== 4'hF) begin
          $display("[ERR PID cyc=%0d] Invalid PID check nibble: 0x%02h", cyc, rx_buf[0]);
          err_proto = err_proto + 1;
          abort_rx  = 1'b1;
        end
        if (!abort_rx && (rx_buf[0] == PID_DATA0 || rx_buf[0] == PID_DATA1)) begin
          if (rx_len < 3) begin
            $display("[ERR DATA LEN cyc=%0d] rx_len=%0d < 3", cyc, rx_len);
            err_proto = err_proto + 1;
            abort_rx  = 1'b1;
          end else begin
            calc_crc = usb_crc16_buf(1, rx_len - 3);
            got_crc  = {rx_buf[rx_len - 1], rx_buf[rx_len - 2]};
            if (calc_crc !== got_crc) begin
              $display("[ERR CRC16 cyc=%0d] calc=0x%04h got=0x%04h (len=%0d)", cyc, calc_crc, got_crc, rx_len - 3);
              err_crc16 = err_crc16 + 1;
              abort_rx  = 1'b1;
            end
          end
        end

        if (!abort_rx) begin
          dev_pkts_rx = dev_pkts_rx + 1;
          ok = 1'b1;
        end
      end
    end
  endtask

  // ===========================================================================
  // Control Transaction Helpers (with Hard Hot-ROI Flash CS0# Checks!)
  // ===========================================================================
  reg pkt_ok;

  task do_setup_txn;
    input  [6:0] addr;
    input  [7:0] b0, b1, b2, b3, b4, b5, b6, b7;
    output       ok;
    begin
      ok          = 1'b0;
      fl03_before = u_flash.txns_03;
      in_hot_roi  = 1'b1;
      usb_host_send_token(PID_SETUP, addr, 4'd0);
      repeat (INTER_PKT) @(posedge clk);
      tx_buf[1]=b0; tx_buf[2]=b1; tx_buf[3]=b2; tx_buf[4]=b3;
      tx_buf[5]=b4; tx_buf[6]=b5; tx_buf[7]=b6; tx_buf[8]=b7;
      usb_host_send_data(PID_DATA0, 8);
      usb_host_recv_pkt(pkt_ok);
      in_hot_roi = 1'b0;
      fl03_delta = u_flash.txns_03 - fl03_before;
      if (fl03_delta != 0) err_proto = err_proto + 1;
      if (!pkt_ok || rx_len != 1 || rx_buf[0] != PID_ACK) begin
        $display("[ERR SETUP] Expected ACK, got ok=%b len=%0d pid=0x%02h", pkt_ok, rx_len, rx_buf[0]);
        err_proto = err_proto + 1;
      end else begin
        ok = (fl03_delta == 0);
        $display("[USB TXN] SETUP(addr=%0d) [%02h %02h %02h %02h %02h %02h %02h %02h] -> ACK (turn=%0d cyc = %.2f bits, flash_03_delta=%0d)",
                 addr, b0, b1, b2, b3, b4, b5, b6, b7, last_turn_cyc, last_turn_cyc / 32.0, fl03_delta);
      end
      wait_dut_ready();
    end
  endtask

  task do_out_zlp_status;
    input  [6:0] addr;
    output       ok;
    begin
      ok          = 1'b0;
      fl03_before = u_flash.txns_03;
      in_hot_roi  = 1'b1;
      usb_host_send_token(PID_OUT, addr, 4'd0);
      repeat (INTER_PKT) @(posedge clk);
      usb_host_send_data(PID_DATA1, 0);
      usb_host_recv_pkt(pkt_ok);
      in_hot_roi = 1'b0;
      fl03_delta = u_flash.txns_03 - fl03_before;
      if (fl03_delta != 0) err_proto = err_proto + 1;
      if (!pkt_ok || rx_len != 1 || rx_buf[0] != PID_ACK) begin
        $display("[ERR STATUS OUT] Expected ACK, got ok=%b len=%0d pid=0x%02h", pkt_ok, rx_len, rx_buf[0]);
        err_proto = err_proto + 1;
      end else begin
        ok = (fl03_delta == 0);
        $display("[USB TXN] OUT(addr=%0d,ep=0) DATA1 ZLP -> ACK (turn=%0d cyc = %.2f bits, flash_03_delta=%0d)",
                 addr, last_turn_cyc, last_turn_cyc / 32.0, fl03_delta);
      end
      wait_dut_ready();
    end
  endtask

  task do_in_zlp_status;
    input  [6:0] addr;
    output       ok;
    begin
      ok          = 1'b0;
      fl03_before = u_flash.txns_03;
      in_hot_roi  = 1'b1;
      usb_host_send_token(PID_IN, addr, 4'd0);
      usb_host_recv_pkt(pkt_ok);
      if (!pkt_ok || rx_len != 3 || rx_buf[0] != PID_DATA1) begin
        in_hot_roi = 1'b0;
        $display("[ERR STATUS IN] Expected DATA1 ZLP, got ok=%b len=%0d pid=0x%02h", pkt_ok, rx_len, rx_buf[0]);
        err_proto = err_proto + 1;
      end else begin
        repeat (48) @(posedge clk);
        usb_host_send_ack();
        in_hot_roi = 1'b0;
        fl03_delta = u_flash.txns_03 - fl03_before;
        if (fl03_delta != 0) err_proto = err_proto + 1;
        else ok = 1'b1;
        $display("[USB TXN] IN(addr=%0d,ep=0) -> DATA1 ZLP (CRC16=0x%02h%02h) -> ACK (turn=%0d cyc = %.2f bits, flash_03_delta=%0d)",
                 addr, rx_buf[2], rx_buf[1], last_turn_cyc, last_turn_cyc / 32.0, fl03_delta);
      end
      wait_dut_ready();
    end
  endtask

  // ===========================================================================
  // Main Test Sequence: Phase 1 (WFI + EXTI + 4x3 Matrix) -> Phase 2 (USB 1.1)
  // ===========================================================================
  reg [8*512-1:0] hex_path;
  reg [7:0] dev_desc_rx [0:17];
  reg [7:0] cfg_desc_rx [0:33];
  reg [7:0] hid_rpt_rx  [0:62];
  reg [7:0] exp_hid_rpt [0:62];
  reg [7:0] ep1_k0 = 8'h00, ep1_k1 = 8'h00;

  reg     wfi_exti_wake = 1'b0;
  reg     set_idle_ok   = 1'b0;
  reg     stall_ok      = 1'b0;
  reg     keepalive_ok  = 1'b0;
  reg     got_release   = 1'b0;
  reg     got_nak       = 1'b0;
  reg     setup_ok      = 1'b0;
  reg     status_ok     = 1'b0;
  integer hid_rpt_len   = 0;
  integer hid_rpt_errs  = 0;
  integer i, off, chunk, exp_pid, wfi_fl0, wfi_idle_c, sc_cnt;

  initial begin
    // Populate expected 63-byte USB HID 1.11 Appendix B.1 Boot Keyboard Report Descriptor
    exp_hid_rpt[ 0]=8'h05; exp_hid_rpt[ 1]=8'h01; exp_hid_rpt[ 2]=8'h09; exp_hid_rpt[ 3]=8'h06;
    exp_hid_rpt[ 4]=8'hA1; exp_hid_rpt[ 5]=8'h01; exp_hid_rpt[ 6]=8'h05; exp_hid_rpt[ 7]=8'h07;
    exp_hid_rpt[ 8]=8'h19; exp_hid_rpt[ 9]=8'hE0; exp_hid_rpt[10]=8'h29; exp_hid_rpt[11]=8'hE7;
    exp_hid_rpt[12]=8'h15; exp_hid_rpt[13]=8'h00; exp_hid_rpt[14]=8'h25; exp_hid_rpt[15]=8'h01;
    exp_hid_rpt[16]=8'h75; exp_hid_rpt[17]=8'h01; exp_hid_rpt[18]=8'h95; exp_hid_rpt[19]=8'h08;
    exp_hid_rpt[20]=8'h81; exp_hid_rpt[21]=8'h02; exp_hid_rpt[22]=8'h95; exp_hid_rpt[23]=8'h01;
    exp_hid_rpt[24]=8'h75; exp_hid_rpt[25]=8'h08; exp_hid_rpt[26]=8'h81; exp_hid_rpt[27]=8'h01;
    exp_hid_rpt[28]=8'h95; exp_hid_rpt[29]=8'h05; exp_hid_rpt[30]=8'h75; exp_hid_rpt[31]=8'h01;
    exp_hid_rpt[32]=8'h05; exp_hid_rpt[33]=8'h08; exp_hid_rpt[34]=8'h19; exp_hid_rpt[35]=8'h01;
    exp_hid_rpt[36]=8'h29; exp_hid_rpt[37]=8'h05; exp_hid_rpt[38]=8'h91; exp_hid_rpt[39]=8'h02;
    exp_hid_rpt[40]=8'h95; exp_hid_rpt[41]=8'h01; exp_hid_rpt[42]=8'h75; exp_hid_rpt[43]=8'h03;
    exp_hid_rpt[44]=8'h91; exp_hid_rpt[45]=8'h01; exp_hid_rpt[46]=8'h95; exp_hid_rpt[47]=8'h06;
    exp_hid_rpt[48]=8'h75; exp_hid_rpt[49]=8'h08; exp_hid_rpt[50]=8'h15; exp_hid_rpt[51]=8'h00;
    exp_hid_rpt[52]=8'h25; exp_hid_rpt[53]=8'h65; exp_hid_rpt[54]=8'h05; exp_hid_rpt[55]=8'h07;
    exp_hid_rpt[56]=8'h19; exp_hid_rpt[57]=8'h00; exp_hid_rpt[58]=8'h29; exp_hid_rpt[59]=8'h65;
    exp_hid_rpt[60]=8'h81; exp_hid_rpt[61]=8'h00; exp_hid_rpt[62]=8'hC0;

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

    // =========================================================================
    // PHASE 1: Microwatt Deep-Sleep WFI + AON EXTI_PEND Wake + 4x3 Matrix NKRO
    // =========================================================================
    while (!got_wfi_51 && !got_fail && cyc < 100000) @(posedge clk);
    if (!got_wfi_51) begin
      $display("RESULT T9_KBD_MATRIX_USB FAIL reason=NO_WFI_51 cyc=%0d fail=0x%02h", cyc, fail_code);
      $finish;
    end

    // Wait for Flash CS0# idle >= 600 cycles -> DUT is clock-gated asleep in WFI!
    wfi_idle_c = 0;
    while (wfi_idle_c < 600 && cyc < 150000) begin
      @(posedge clk);
      if (fl_cs_n === 1'b1) wfi_idle_c = wfi_idle_c + 1;
      else                  wfi_idle_c = 0;
    end

    // Verify all 4 matrix columns held LOW during WFI and ZERO Flash txns for 400 cyc!
    wfi_fl0 = u_flash.txns_03;
    if (col_low !== 4'b1111) begin
      $display("[ERR WFI] Expected all 4 cols LOW before WFI, got col_low=%b", col_low);
      err_proto = err_proto + 1;
    end
    repeat (400) @(posedge clk);
    if (u_flash.txns_03 !== wfi_fl0) begin
      $display("[ERR WFI] Flash activity detected during WFI deep sleep! delta=%0d", u_flash.txns_03 - wfi_fl0);
      err_proto = err_proto + 1;
    end else begin
      $display("[PHASE 1 cyc=%0d] Confirmed WFI deep sleep (col_low=4'b1111, 0 Flash txns over 400 cyc)", cyc);
    end

    // Press 2-key NKRO chord 'J' (r=0,c=1) + 'S' (r=1,c=3 BIO-9!) + transient bounce glitch 'T' (r=2,c=0)!
    @(negedge clk);
    key_mat[0] = 4'b0010; // 'J' (0x0D)
    key_mat[1] = 4'b1000; // 'S' (0x16) on Col 3 (BIO-9 uo_out[5]!)
    key_mat[2] = 4'b0001; // 'T' (0x17) transient bounce glitch (1 scan only!)
    $display("[PHASE 1 cyc=%0d] Asserted physical keys: 'J'(r0,c1) + 'S'(r1,c3/BIO-9) + bounce glitch 'T'(r2,c0)", cyc);

    // Wait for DUT to wake from WFI and release Col 3 (BIO-9 uo_out[5] 0 -> 1)!
    begin : wait_wake
      integer w;
      w = 0;
      while (uo_out[5] !== 1'b1 && w < 20000) begin
        @(posedge clk);
        w = w + 1;
      end
      if (uo_out[5] === 1'b1 && u_flash.txns_03 >= wfi_fl0) begin
        wfi_exti_wake = 1'b1;
        $display("[PHASE 1 cyc=%0d] WFI AON EXTI_PEND wake confirmed! (cols released after %0d cyc)", cyc, w);
      end else begin
        $display("[ERR WFI WAKE] DUT did not wake from WFI on row press!");
        err_proto = err_proto + 1;
      end
    end

    // Synchronize contact bounce & release to BIO-9 (uo_out[5]) matrix scan strobes!
    // Scan #1 completes on first (negedge -> posedge) of uo_out[5]:
    @(negedge uo_out[5]);
    @(posedge uo_out[5]);
    // Bounce after Scan #1: drop transient glitch 'T' AND bounce 'J' open for 1 scan!
    @(negedge clk);
    key_mat[0] = 4'b0000; // 'J' contact bounce open!
    key_mat[1] = 4'b1000; // 'S' steady
    key_mat[2] = 4'b0000; // 'T' glitch gone!
    $display("[PHASE 1 cyc=%0d] Post-Scan #1 bounce: dropped glitch 'T', bounced 'J' open", cyc);

    // Scan #2 completes:
    @(negedge uo_out[5]);
    @(posedge uo_out[5]);
    // Hold 'J' + 'S' steadily for Scans #3..#8 (4+ consecutive samples -> debounces cleanly!)
    @(negedge clk);
    key_mat[0] = 4'b0010; // 'J' steady closed!
    key_mat[1] = 4'b1000; // 'S' steady closed!
    key_mat[2] = 4'b0000;
    $display("[PHASE 1 cyc=%0d] Post-Scan #2 steady hold: 'J' + 'S' 2-key NKRO chord", cyc);

    for (sc_cnt = 3; sc_cnt <= 8; sc_cnt = sc_cnt + 1) begin
      @(negedge uo_out[5]);
      @(posedge uo_out[5]);
    end

    // Release all keys after Scan #8 so debouncer verifies clean key release!
    @(negedge clk);
    key_mat[0] = 4'b0000;
    key_mat[1] = 4'b0000;
    key_mat[2] = 4'b0000;
    $display("[PHASE 1 cyc=%0d] Post-Scan #8 released all physical keys", cyc);

    // Wait for Phase 1 UART telemetry (0x53) + Phase 2 USB Ready (0x55)!
    while (!got_ready_55 && !got_fail && cyc < 350000) @(posedge clk);
    if (!got_ready_55 || !got_mat_53 || mat_key_cnt != 8'd2 || mat_key0 != 8'h0D || mat_key1 != 8'h16) begin
      $display("RESULT T9_KBD_MATRIX_USB FAIL reason=PHASE1_BAD cyc=%0d rdy55=%b mat53=%b cnt=%0d k=[0x%02h,0x%02h] fail=0x%02h",
               cyc, got_ready_55, got_mat_53, mat_key_cnt, mat_key0, mat_key1, fail_code);
      $finish;
    end
    $display("[CHECK OK cyc=%0d] Phase 1 NKRO Debounce verified: glitch 'T' rejected, latched 2-key chord [0x%02h, 0x%02h] ('J'+'S')!",
             cyc, mat_key0, mat_key1);

    // Wait for hot USB PHY 4-line I-Cache warm-up
    wait_dut_ready();

    // =========================================================================
    // PHASE 2: Upgraded Plug-and-Play Low-Speed USB 1.1 HID Enumeration & Reports
    // =========================================================================
    // STEP 1: USB Bus Reset (SE0 = 160 cyc > 120 cyc t_DRST)
    usb_host_se0_strobe(160, 1'b1);
    wait_dut_ready();

    // STEP 2: GET_DESCRIPTOR (Device, 18B, addr=0, ep=0)
    do_setup_txn(7'd0, 8'h80, 8'h06, 8'h00, 8'h01, 8'h00, 8'h00, 8'h12, 8'h00, setup_ok);
    off     = 0;
    exp_pid = PID_DATA1;
    for (chunk = 0; chunk < 3; chunk = chunk + 1) begin
      fl03_before = u_flash.txns_03;
      in_hot_roi  = 1'b1;
      usb_host_send_token(PID_IN, 7'd0, 4'd0);
      usb_host_recv_pkt(pkt_ok);
      if (!pkt_ok || rx_buf[0] != exp_pid || rx_len != ((chunk < 2) ? 11 : 5)) begin
        in_hot_roi = 1'b0;
        $display("[ERR DEV DESC chunk=%0d] ok=%b pid=0x%02h exp=0x%02h len=%0d", chunk, pkt_ok, rx_buf[0], exp_pid, rx_len);
        err_proto = err_proto + 1;
      end else begin
        for (i = 0; i < rx_len - 3; i = i + 1) dev_desc_rx[off + i] = rx_buf[1 + i];
        off = off + (rx_len - 3);
        repeat (48) @(posedge clk);
        usb_host_send_ack();
        in_hot_roi = 1'b0;
        fl03_delta = u_flash.txns_03 - fl03_before;
        if (fl03_delta != 0) err_proto = err_proto + 1;
        $display("[USB TXN] IN(addr=0,ep=0) DEV[%0d] -> DATA%0d (%0dB) -> ACK (turn=%0d cyc, flash_03_delta=%0d)",
                 chunk, (rx_buf[0] == PID_DATA1) ? 1 : 0, rx_len - 3, last_turn_cyc, fl03_delta);
      end
      exp_pid = (exp_pid == PID_DATA1) ? PID_DATA0 : PID_DATA1;
      wait_dut_ready();
    end
    do_out_zlp_status(7'd0, status_ok);
    if (dev_desc_rx[0] != 8'd18 || dev_desc_rx[1] != 8'h01 || {dev_desc_rx[9], dev_desc_rx[8]} != 16'h1209 || {dev_desc_rx[11], dev_desc_rx[10]} != 16'h03FF) begin
      $display("[ERR DEV DESC] Mismatch!");
      err_proto = err_proto + 1;
    end else begin
      $display("[CHECK OK] Device Descriptor verified: 18B USB 1.10, VID=0x1209 PID=0x03FF");
    end

    // STEP 3: SET_ADDRESS(5)
    do_setup_txn(7'd0, 8'h00, 8'h05, 8'h05, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, setup_ok);
    do_in_zlp_status(7'd0, status_ok);
    if (!setup_ok || !status_ok) begin
      $display("RESULT T9_KBD_MATRIX_USB FAIL reason=SET_ADDRESS_FAILED cyc=%0d", cyc);
      $finish;
    end
    $display("[CHECK OK] SET_ADDRESS(5) complete -> switching host to addr=5");

    // STEP 4: GET_DESCRIPTOR (Config+IF+HID+EP1, 34B, wLength=0x00FF exercises Host bit-stuffing!)
    do_setup_txn(7'd5, 8'h80, 8'h06, 8'h00, 8'h02, 8'h00, 8'h00, 8'hFF, 8'h00, setup_ok);
    off     = 0;
    exp_pid = PID_DATA1;
    for (chunk = 0; chunk < 5; chunk = chunk + 1) begin
      fl03_before = u_flash.txns_03;
      in_hot_roi  = 1'b1;
      usb_host_send_token(PID_IN, 7'd5, 4'd0);
      usb_host_recv_pkt(pkt_ok);
      if (!pkt_ok || rx_buf[0] != exp_pid || rx_len != ((chunk < 4) ? 11 : 5)) begin
        in_hot_roi = 1'b0;
        $display("[ERR CFG DESC chunk=%0d] ok=%b pid=0x%02h exp=0x%02h len=%0d", chunk, pkt_ok, rx_buf[0], exp_pid, rx_len);
        err_proto = err_proto + 1;
      end else begin
        for (i = 0; i < rx_len - 3; i = i + 1) cfg_desc_rx[off + i] = rx_buf[1 + i];
        off = off + (rx_len - 3);
        repeat (48) @(posedge clk);
        usb_host_send_ack();
        in_hot_roi = 1'b0;
        fl03_delta = u_flash.txns_03 - fl03_before;
        if (fl03_delta != 0) err_proto = err_proto + 1;
        $display("[USB TXN] IN(addr=5,ep=0) CFG[%0d] -> DATA%0d (%0dB) -> ACK (turn=%0d cyc, flash_03_delta=%0d)",
                 chunk, (rx_buf[0] == PID_DATA1) ? 1 : 0, rx_len - 3, last_turn_cyc, fl03_delta);
      end
      exp_pid = (exp_pid == PID_DATA1) ? PID_DATA0 : PID_DATA1;
      wait_dut_ready();
    end
    do_out_zlp_status(7'd5, status_ok);
    if (cfg_desc_rx[0] != 8'd9 || cfg_desc_rx[1] != 8'h02 || {cfg_desc_rx[3], cfg_desc_rx[2]} != 16'd34 || cfg_desc_rx[25] != 8'h3F) begin
      $display("[ERR CFG DESC] Mismatch!");
      err_proto = err_proto + 1;
    end else begin
      $display("[CHECK OK] Config/Interface/HID/EP1 Descriptors verified (34B, HID Report len=63)");
    end

    // STEP 5 (NEW!): SET_IDLE(0) (21 0A 00 00 00 00 00 00 -> Status ZLP!)
    do_setup_txn(7'd5, 8'h21, 8'h0A, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, setup_ok);
    do_in_zlp_status(7'd5, status_ok);
    if (setup_ok && status_ok) begin
      set_idle_ok = 1'b1;
      $display("[CHECK OK] SET_IDLE(0) complete (DATA1 ZLP -> ACK)!");
    end else begin
      err_proto = err_proto + 1;
    end

    // STEP 6 (NEW!): GET_DESCRIPTOR (HID Report 0x22, 63B -> 8 chunks: 7x8B + 1x7B!)
    do_setup_txn(7'd5, 8'h81, 8'h06, 8'h00, 8'h22, 8'h00, 8'h00, 8'h3F, 8'h00, setup_ok);
    off     = 0;
    exp_pid = PID_DATA1;
    for (chunk = 0; chunk < 8; chunk = chunk + 1) begin
      fl03_before = u_flash.txns_03;
      in_hot_roi  = 1'b1;
      usb_host_send_token(PID_IN, 7'd5, 4'd0);
      usb_host_recv_pkt(pkt_ok);
      if (!pkt_ok || rx_buf[0] != exp_pid || rx_len != ((chunk < 7) ? 11 : 10)) begin
        in_hot_roi = 1'b0;
        $display("[ERR HID RPT chunk=%0d] ok=%b pid=0x%02h exp=0x%02h len=%0d", chunk, pkt_ok, rx_buf[0], exp_pid, rx_len);
        err_proto = err_proto + 1;
      end else begin
        for (i = 0; i < rx_len - 3; i = i + 1) hid_rpt_rx[off + i] = rx_buf[1 + i];
        off = off + (rx_len - 3);
        repeat (48) @(posedge clk);
        usb_host_send_ack();
        in_hot_roi = 1'b0;
        fl03_delta = u_flash.txns_03 - fl03_before;
        if (fl03_delta != 0) err_proto = err_proto + 1;
        $display("[USB TXN] IN(addr=5,ep=0) HID_RPT[%0d] -> DATA%0d (%0dB) -> ACK (turn=%0d cyc, flash_03_delta=%0d)",
                 chunk, (rx_buf[0] == PID_DATA1) ? 1 : 0, rx_len - 3, last_turn_cyc, fl03_delta);
      end
      exp_pid = (exp_pid == PID_DATA1) ? PID_DATA0 : PID_DATA1;
      wait_dut_ready();
    end
    do_out_zlp_status(7'd5, status_ok);
    hid_rpt_len = off;
    for (i = 0; i < 63; i = i + 1) begin
      if (hid_rpt_rx[i] !== exp_hid_rpt[i]) begin
        $display("[ERR HID RPT] byte[%0d] got=0x%02h exp=0x%02h", i, hid_rpt_rx[i], exp_hid_rpt[i]);
        hid_rpt_errs = hid_rpt_errs + 1;
      end
    end
    if (hid_rpt_len == 63 && hid_rpt_errs == 0) begin
      $display("[CHECK OK] 63-byte Standard Boot Keyboard HID Report Descriptor verified 63/63 bytes!");
    end else begin
      err_proto = err_proto + 1;
    end

    // STEP 7 (NEW!): Unsupported Request (GET_DESCRIPTOR type=0xFF) -> STALL (0x1E)!
    do_setup_txn(7'd5, 8'h80, 8'h06, 8'h00, 8'hFF, 8'h00, 8'h00, 8'h08, 8'h00, setup_ok);
    fl03_before = u_flash.txns_03;
    in_hot_roi  = 1'b1;
    usb_host_send_token(PID_IN, 7'd5, 4'd0);
    usb_host_recv_pkt(pkt_ok);
    in_hot_roi  = 1'b0;
    fl03_delta  = u_flash.txns_03 - fl03_before;
    if (fl03_delta != 0) err_proto = err_proto + 1;
    if (!pkt_ok || rx_len != 1 || rx_buf[0] != PID_STALL) begin
      $display("[ERR STALL] Expected STALL(0x1E), got ok=%b len=%0d pid=0x%02h", pkt_ok, rx_len, rx_buf[0]);
      err_proto = err_proto + 1;
    end else begin
      stall_ok = (fl03_delta == 0);
      $display("[USB TXN] IN(addr=5,ep=0) UNSUPPORTED -> STALL (0x1E) verified! (turn=%0d cyc = %.2f bits, flash_03_delta=%0d)",
               last_turn_cyc, last_turn_cyc / 32.0, fl03_delta);
    end
    wait_dut_ready();

    // STEP 8: SET_CONFIGURATION(1) (also proves SETUP cleanly clears EP0 STALL!)
    do_setup_txn(7'd5, 8'h00, 8'h09, 8'h01, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, setup_ok);
    do_in_zlp_status(7'd5, status_ok);
    if (setup_ok && status_ok) begin
      $display("[CHECK OK] SET_CONFIGURATION(1) complete -> device CONFIGURED!");
    end

    // STEP 9 (NEW!): Host Keep-Alive SE0 (2-bit SE0 = 64 cyc = 1.33 us, MUST NOT reset!)
    usb_host_se0_strobe(2 * BIT_CYC, 1'b0);
    wait_dut_ready();

    // STEP 10: EP1 IN Live Debounced Matrix NKRO Report Delivery (addr=5, ep=1)
    //   Also proves dev_addr=5 & configured=1 survived Keep-Alive SE0 cleanly!
    // Poll #1: Live 2-key NKRO chord [00 00 0d 16 00 00 00 00] ('J' + 'S')!
    fl03_before = u_flash.txns_03;
    in_hot_roi  = 1'b1;
    usb_host_send_token(PID_IN, 7'd5, 4'd1);
    usb_host_recv_pkt(pkt_ok);
    if (!pkt_ok || rx_buf[0] != PID_DATA0 || rx_len != 11 ||
        rx_buf[1] != 8'h00 || rx_buf[2] != 8'h00 ||
        rx_buf[3] != 8'h0D || rx_buf[4] != 8'h16 || rx_buf[5] != 8'h00) begin
      in_hot_roi = 1'b0;
      $display("[ERR EP1 #1] ok=%b pid=0x%02h len=%0d rep=[%02h %02h %02h %02h %02h %02h %02h %02h]",
               pkt_ok, rx_buf[0], rx_len, rx_buf[1], rx_buf[2], rx_buf[3], rx_buf[4],
               rx_buf[5], rx_buf[6], rx_buf[7], rx_buf[8]);
      err_proto = err_proto + 1;
    end else begin
      ep1_k0 = rx_buf[3];
      ep1_k1 = rx_buf[4];
      keepalive_ok = 1'b1;
      repeat (48) @(posedge clk);
      usb_host_send_ack();
      in_hot_roi = 1'b0;
      fl03_delta = u_flash.txns_03 - fl03_before;
      if (fl03_delta != 0) err_proto = err_proto + 1;
      $display("[USB TXN] IN(addr=5,ep=1) #1 -> DATA0 LIVE NKRO [%02h %02h %02h %02h %02h %02h %02h %02h] ('J'+'S') -> ACK (turn=%0d cyc, flash_03_delta=%0d)",
               rx_buf[1], rx_buf[2], rx_buf[3], rx_buf[4], rx_buf[5], rx_buf[6], rx_buf[7], rx_buf[8],
               last_turn_cyc, fl03_delta);
    end
    wait_dut_ready();

    // Poll #2: Key Release [00 00 00 00 00 00 00 00] (DATA1)
    fl03_before = u_flash.txns_03;
    in_hot_roi  = 1'b1;
    usb_host_send_token(PID_IN, 7'd5, 4'd1);
    usb_host_recv_pkt(pkt_ok);
    if (!pkt_ok || rx_buf[0] != PID_DATA1 || rx_len != 11 ||
        rx_buf[1] != 8'h00 || rx_buf[3] != 8'h00 || rx_buf[4] != 8'h00) begin
      in_hot_roi = 1'b0;
      $display("[ERR EP1 #2] ok=%b pid=0x%02h len=%0d", pkt_ok, rx_buf[0], rx_len);
      err_proto = err_proto + 1;
    end else begin
      got_release = 1'b1;
      repeat (48) @(posedge clk);
      usb_host_send_ack();
      in_hot_roi = 1'b0;
      fl03_delta = u_flash.txns_03 - fl03_before;
      if (fl03_delta != 0) err_proto = err_proto + 1;
      $display("[USB TXN] IN(addr=5,ep=1) #2 -> DATA1 HID [00 00 00 00 00 00 00 00] (KEY RELEASE) -> ACK (turn=%0d cyc, flash_03_delta=%0d)",
               last_turn_cyc, fl03_delta);
    end
    wait_dut_ready();

    // Poll #3: No more keys -> Device MUST respond NAK (0x5A)!
    fl03_before = u_flash.txns_03;
    in_hot_roi  = 1'b1;
    usb_host_send_token(PID_IN, 7'd5, 4'd1);
    usb_host_recv_pkt(pkt_ok);
    in_hot_roi  = 1'b0;
    fl03_delta  = u_flash.txns_03 - fl03_before;
    if (fl03_delta != 0) err_proto = err_proto + 1;
    if (!pkt_ok || rx_buf[0] != PID_NAK || rx_len != 1) begin
      $display("[ERR EP1 #3] Expected NAK(0x5A), got ok=%b pid=0x%02h len=%0d", pkt_ok, rx_buf[0], rx_len);
      err_proto = err_proto + 1;
    end else begin
      got_nak = 1'b1;
      $display("[USB TXN] IN(addr=5,ep=1) #3 -> NAK (0x5A) (turn=%0d cyc, flash_03_delta=%0d)",
               last_turn_cyc, fl03_delta);
    end

    // Wait for crt0.S PASS byte 0xAA on HW UART TX
    begin : wait_aa
      integer w;
      w = 0;
      while (!got_pass_aa && !got_fail && w < 40000) begin
        @(posedge clk);
        w = w + 1;
      end
    end
    repeat (16) @(posedge clk);

    // =========================================================================
    // Final Strict Assertions & Exact PASS Summary
    // =========================================================================
    if (got_wfi_51 && got_mat_53 && got_ready_55 && got_pass_aa && !got_fail &&
        wfi_exti_wake && ep1_k0 == 8'h0D && ep1_k1 == 8'h16 &&
        hid_rpt_len == 63 && hid_rpt_errs == 0 &&
        set_idle_ok && stall_ok && keepalive_ok && got_release && got_nak &&
        hot_flash_txns == 0 &&
        err_contention == 0 && err_bitstuff == 0 && err_nrzi == 0 &&
        err_eop == 0 && err_crc16 == 0 && err_proto == 0 && err_turnaround == 0 &&
        u_flash.err_illegal_cmd == 0 && u_flash.err_r1_mode == 0 &&
        dev_tx_stuffs >= 1 && host_tx_stuffs >= 1) begin
      $display("=========================================================================");
      $display("RESULT T9_KBD_MATRIX_USB PASS clk_mhz=48.0 wfi_exti_wake=%0d nkro_keys=[0x%02h,0x%02h] usb_pkts=%0d hid_rpt_desc_len=%0d set_idle=%0d stall_ok=%0d keepalive_ok=%0d hot_flash_txns=%0d cyc=%0d",
               wfi_exti_wake, ep1_k0, ep1_k1, dev_pkts_rx, hid_rpt_len,
               set_idle_ok, stall_ok, keepalive_ok, hot_flash_txns, cyc);
      $display("=========================================================================");
    end else begin
      $display("=========================================================================");
      $display("RESULT T9_KBD_MATRIX_USB FAIL clk_mhz=48.0 wfi=%0d nkro=[0x%02h,0x%02h] pkts=%0d rpt=%0d/%0d idle=%0d stall=%0d ka=%0d rel=%0d nak=%0d hot_fl=%0d errs=(cont=%0d bs=%0d nrzi=%0d eop=%0d crc=%0d proto=%0d turn=%0d) aa=%b fail=0x%02h cyc=%0d",
               wfi_exti_wake, ep1_k0, ep1_k1, dev_pkts_rx, hid_rpt_len, hid_rpt_errs,
               set_idle_ok, stall_ok, keepalive_ok, got_release, got_nak, hot_flash_txns,
               err_contention, err_bitstuff, err_nrzi, err_eop, err_crc16, err_proto, err_turnaround,
               got_pass_aa, fail_code, cyc);
      $display("=========================================================================");
    end
    $finish;
  end
endmodule
